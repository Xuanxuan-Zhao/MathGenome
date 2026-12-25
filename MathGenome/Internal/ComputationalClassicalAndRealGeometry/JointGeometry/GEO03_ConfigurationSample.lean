import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_ConfigurationSample
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.ConfigurationSample

open ConfigurationSampleSpec RealizationSpec OrderedRing
open ProjectiveRealizationSpec
open RealizationEquationsSpec (assignmentOfCoordinates valuation)
open Specs.CAD.Truth (Prefix realPoint matrixTruth)
open Specs.CAD.Verify Specs.CADQE
open scoped BigOperators

open private castFixed from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_ConfigurationSample
open private forall_mem_iff_get incident_iff_pairing
  point_eq_iff_minors line_eq_iff_minors from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RealizationEquations
open private chart_apply normalized_of_last_eq_one normalized_unique satisfiesOrientation_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D03_03
open private matrixTruth_correct from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Truth
open private readPoint_exact termCode_exact evalCode_real_exact schedule_ofPrefix_wellFormed
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Verify

def encodeMatrix : MatrixType := @matrix
def encodeSentence : SentenceType := @sentence
def verifySample : CheckType := @checkSample
def sampleConfiguration : SolveType := @solve

private noncomputable abbrev value {n : ℕ} (x : Fin n → ℝ) (t : Term ℚ n) : ℝ :=
  t.eval (algebraMap ℚ ℝ) x

private theorem fold_qf {n : ℕ} (fs : List (Formula ℚ n))
    (h : ∀ f ∈ fs, f.IsQF) : (fs.foldr Formula.conj .verum).IsQF := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    have hs := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp [Formula.IsQF, Formula.isQF] at hf hs ⊢
    exact ⟨hf, hs⟩

theorem matrix_qf : MatrixQF := by
  intro p l G
  unfold matrix
  apply fold_qf
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff]
  exact ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

private theorem fold_realizes {n : ℕ} (fs : List (Formula ℚ n)) (y : Fin n → ℝ) :
    (fs.foldr Formula.conj .verum).realize (algebraMap ℚ ℝ) y ↔
      ∀ f ∈ fs, f.realize (algebraMap ℚ ℝ) y := by
  induction fs with
  | nil => simp [Formula.realize, Formula.interpret]
  | cons f fs ih =>
    change (f.realize (algebraMap ℚ ℝ) y ∧
      (fs.foldr Formula.conj .verum).realize (algebraMap ℚ ℝ) y) ↔ _
    simp [ih]

private theorem value_sub {n : ℕ} (x : Fin n → ℝ) (t s : Term ℚ n) :
    value x (termSub t s) = value x t - value x s := by
  simp [termSub, Term.eval, sub_eq_add_neg]

private theorem value_sum {n : ℕ} (x : Fin n → ℝ) (ts : List (Term ℚ n)) :
    value x (termSum ts) = (ts.map (value x)).sum := by
  induction ts with
  | nil => simp [termSum, Term.eval]
  | cons t ts ih =>
    change value x t + value x (termSum ts) = _
    simp [ih]

private theorem value_rename {n m : ℕ} (t : Term ℚ n) (r : Fin n → Fin m) (x : Fin m → ℝ) :
    value x (t.rename r) = value (x ∘ r) t :=
  Term.eval_rename t r _ x

private noncomputable def sumSquares {n : ℕ} (x : Fin n → ℝ) (ts : List (Term ℚ n)) : ℝ :=
  (ts.map fun t => value x t * value x t).sum

private theorem sumSquares_nonneg {n : ℕ} (x : Fin n → ℝ) (ts : List (Term ℚ n)) :
    0 ≤ sumSquares x ts := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (mul_self_nonneg (value x t)) ih

private theorem sumSquares_zero_iff {n : ℕ} (x : Fin n → ℝ) (ts : List (Term ℚ n)) :
    sumSquares x ts = 0 ↔ ∀ t ∈ ts, value x t = 0 := by
  induction ts with
  | nil => simp [sumSquares]
  | cons t ts ih =>
    change (value x t * value x t + sumSquares x ts = 0) ↔ _
    rw [add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (sumSquares_nonneg x ts),
      mul_self_eq_zero, ih]
    simp

private theorem sumSquares_ne_zero {n : ℕ} (x : Fin n → ℝ) (ts : List (Term ℚ n)) :
    sumSquares x ts ≠ 0 ↔ ∃ t ∈ ts, value x t ≠ 0 := by
  classical
  rw [ne_eq, sumSquares_zero_iff]
  push Not
  rfl

private theorem holds_querySign (s : SignType) (r : ℝ) :
    (querySign s).holds r ↔ SignType.sign r = s := by
  cases s with
  | neg => exact (sign_eq_neg_one_iff (a := r)).symm
  | zero => exact (sign_eq_zero_iff (a := r)).symm
  | pos => exact (sign_eq_one_iff (a := r)).symm

private def checks {p l : ℕ} (G : Input p l) (x : Fin (repArity p l) → ℝ) : Prop :=
  (∀ t ∈ equations G, value x t = 0) ∧
  (∀ ts ∈ nonzeroClauses G, ∃ t ∈ ts, value x t ≠ 0) ∧
  (∀ q ∈ G.orientations,
    SignType.sign (value x (determinant (chartRow G q.first) (chartRow G q.second)
      (chartRow G q.third))) = q.sign)

private theorem matrix_realizes {p l : ℕ} (G : Input p l) (y : Fin (arity G) → ℝ) :
    (matrix G).realize (algebraMap ℚ ℝ) y ↔
      ((∀ t ∈ equations G, value (representatives (G := G) y) t = 0) ∧
        (∀ i : Fin (nonzeroClauses G).length, y (Fin.natAdd (repArity p l) i) *
          sumSquares (representatives (G := G) y) ((nonzeroClauses G).get i) = 1)) ∧
      (∀ q ∈ G.orientations,
        SignType.sign (value (representatives (G := G) y)
          (determinant (chartRow G q.first) (chartRow G q.second) (chartRow G q.third))) =
            q.sign) := by
  unfold matrix
  rw [fold_realizes]
  have zero_holds (r : ℝ) : Sign.zero.holds r ↔ r = 0 := Iff.rfl
  simp only [List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_ofFn_iff, Formula.realize, Formula.interpret, value_rename,
    zero_holds, value_sub, Term.eval, map_one, value_sum, List.map_map, Function.comp_def,
    sub_eq_zero, holds_querySign, representatives, sumSquares]

private theorem matrix_projection {p l : ℕ} (G : Input p l) (x : Fin (repArity p l) → ℝ) :
    (∃ y : Fin (arity G) → ℝ, representatives (G := G) y = x ∧
      (matrix G).realize (algebraMap ℚ ℝ) y) ↔ checks G x := by
  constructor
  · rintro ⟨y, hy, hm⟩
    rw [matrix_realizes, hy] at hm
    refine ⟨hm.1.1, (forall_mem_iff_get _ _).mpr (fun i => ?_), hm.2⟩
    apply (sumSquares_ne_zero _ _).mp
    intro hz
    have h := hm.1.2 i
    rw [hz, mul_zero] at h
    exact zero_ne_one h
  · rintro ⟨he, hc, hs⟩
    let z (i : Fin (nonzeroClauses G).length) :=
      (sumSquares x ((nonzeroClauses G).get i))⁻¹
    have hz (i : Fin (nonzeroClauses G).length) :
        sumSquares x ((nonzeroClauses G).get i) ≠ 0 :=
      (sumSquares_ne_zero _ _).mpr ((forall_mem_iff_get _ _).mp hc i)
    let y : Fin (arity G) → ℝ := Fin.append x z
    have hy : representatives (G := G) y = x := funext fun i => Fin.append_left x z i
    refine ⟨y, hy, (matrix_realizes G y).mpr ?_⟩
    rw [hy]
    exact ⟨⟨he, fun i => by
      change Fin.append x z (Fin.natAdd (repArity p l) i) * _ = 1
      rw [Fin.append_right]
      exact inv_mul_cancel₀ (hz i)⟩, hs⟩

private theorem value_pairing {p l : ℕ} (x : Fin (repArity p l) → ℝ) (q : Fin p × Fin l) :
    value x (pairing q) = ∑ k, lineRow (p := p) x q.2 k * pointRow (l := l) x q.1 k := by
  simp only [pairing, value_sum, List.map_ofFn, List.sum_ofFn, Function.comp_apply, coordinate, pointRow, lineRow, Term.eval]

private theorem value_minors_zero {n : ℕ} (x : Fin n → ℝ) (u v : Fin 3 → Term ℚ n) :
    (∀ t ∈ minors u v, value x t = 0) ↔
      ∀ i j, value x (u i) * value x (v j) - value x (u j) * value x (v i) = 0 := by
  simp only [minors, List.forall_mem_flatMap, List.forall_mem_map, List.mem_finRange, forall_const,
    value_sub, Term.eval]

private theorem value_minors_nonzero {n : ℕ} (x : Fin n → ℝ) (u v : Fin 3 → Term ℚ n) :
    (∃ t ∈ minors u v, value x t ≠ 0) ↔
      ¬ ∀ i j, value x (u i) * value x (v j) - value x (u j) * value x (v i) = 0 := by
  classical
  rw [← value_minors_zero]
  push Not
  rfl

private theorem value_chartRow {p l : ℕ} (G : Input p l) (chart : OrientedChart ℝ)
    (hm : G.ChartMatches chart) (x : Fin (repArity p l) → ℝ) (i : Fin p) (k : Fin 3) :
    value x (chartRow G i k) = chart (pointRow (l := l) x i) k := by
  rw [chart_apply]
  simp only [chartRow, value_sum, List.map_ofFn, List.sum_ofFn, Function.comp_apply, coordinate, pointRow, Term.eval]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun r => r * _) (hm k j))

private theorem value_determinant {n : ℕ} (x : Fin n → ℝ) (a b c : Fin 3 → Term ℚ n) :
    value x (determinant a b c) =
      Matrix.det ![fun j => value x (a j), fun j => value x (b j), fun j => value x (c j)] := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![fun j => value x (a j), fun j => value x (b j), fun j => value x (c j)]
  have h₀ : M 0 = fun j => value x (a j) := rfl
  have h₁ : M 1 = fun j => value x (b j) := rfl
  have h₂ : M 2 = fun j => value x (c j) := rfl
  change _ = M.det
  rw [Matrix.det_fin_three]
  simp only [h₀, h₁, h₂, determinant, Term.eval, value_sub]
  ring

private theorem representative_clauses {p l : ℕ} (x : Fin (repArity p l) → ℝ) :
    (∀ i : Fin (p + l), ∃ t ∈ List.ofFn (coordinate (finSumFinEquiv.symm i)), value x t ≠ 0) ↔
      (∀ i, pointRow (l := l) x i ≠ 0) ∧ (∀ j, lineRow (p := p) x j ≠ 0) := by
  rw [← finSumFinEquiv.forall_congr_right]
  simp only [Equiv.symm_apply_apply, Sum.forall]
  classical
  have row (a : Fin p ⊕ Fin l) :
      (∃ k, value x (coordinate a k) ≠ 0) ↔ (fun k => value x (coordinate a k)) ≠ 0 := by
    rw [Ne, funext_iff]
    push Not
    rfl
  have clause (a : Fin p ⊕ Fin l) :
      (∃ t ∈ List.ofFn (coordinate a), value x t ≠ 0) ↔ ∃ k, value x (coordinate a k) ≠ 0 := by
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
      exact ⟨k, h⟩
    · rintro ⟨k, h⟩
      exact ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, h⟩
  simp only [clause, row]
  rfl

set_option maxHeartbeats 1000000 in
private theorem geometry_checks {p l : ℕ} (G : Input p l) (chart : OrientedChart ℝ)
    (hm : G.ChartMatches chart) (x : Fin (repArity p l) → ℝ) :
    checks G x ↔ Realizes G chart x := by
  classical
  let u := pointRow (l := l) x
  let v := lineRow (p := p) x
  have valPoint (i : Fin p) (j : Fin 3) : value x (coordinate (Sum.inl i : Fin p ⊕ Fin l) j) = u i j := rfl
  have valLine (i : Fin l) (j : Fin 3) : value x (coordinate (Sum.inr i : Fin p ⊕ Fin l) j) = v i j := rfl
  have valFixed (w : NonzeroCoordinates (⊤ : Subfield ℚ)) (j : Fin 3) :
      value x (fixedRow w j) = (includeCoordinates _ (castFixed w)).val j := rfl
  have normal (i : Fin p) : value x (termSub (chartRow G i 2) (.const 1)) = 0 ↔
      chart (u i) 2 = 1 := by
    rw [value_sub, value_chartRow G chart hm]
    simpa only [Term.eval, map_one] using (sub_eq_zero : chart (u i) 2 - 1 = 0 ↔ _)
  simp only [checks, equations, nonzeroClauses, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, exists_eq_left, List.mem_finRange, forall_const, representative_clauses,
    value_pairing, value_minors_zero, value_minors_nonzero, valPoint, valLine, valFixed,
    normal, value_determinant, value_chartRow G chart hm]
  constructor
  · rintro ⟨⟨⟨⟨hi, hfp⟩, hfl⟩, hn⟩, ⟨⟨⟨⟨hp, hl⟩, hni⟩, hdp⟩, hdl⟩, hs⟩
    let P (i : Fin p) : NonzeroCoordinates ℝ := ⟨u i, hp i⟩
    let L (j : Fin l) : NonzeroCoordinates ℝ := ⟨v j, hl j⟩
    refine ⟨hp, hl, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, hn⟩
    · exact fun q hq => (incident_iff_pairing (P q.1) (L q.2)).mpr (hi q hq)
    · exact fun q hq => mt (incident_iff_pairing (P q.1) (L q.2)).mp (hni q hq)
    · exact fun q hq => mt (point_eq_iff_minors (P q.1) (P q.2)).mp (hdp q hq)
    · exact fun q hq => mt (line_eq_iff_minors (L q.1) (L q.2)).mp (hdl q hq)
    · rintro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact (point_eq_iff_minors (P r.1) (includeCoordinates _ (castFixed r.2))).mpr (hfp r hr)
    · rintro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact (line_eq_iff_minors (L r.1) (includeCoordinates _ (castFixed r.2))).mpr (hfl r hr)
    · intro q hq
      obtain ⟨h₁, h₂, h₃⟩ := hn q hq
      exact ⟨_, _, _, normalized_of_last_eq_one chart (P q.first) h₁,
        normalized_of_last_eq_one chart (P q.second) h₂,
        normalized_of_last_eq_one chart (P q.third) h₃, hs q hq⟩
  · rintro ⟨hp, hl, ⟨⟨hi, hni, hdp, hdl, hfp, hfl⟩, hs⟩, hn⟩
    let P (i : Fin p) : NonzeroCoordinates ℝ := ⟨u i, hp i⟩
    let L (j : Fin l) : NonzeroCoordinates ℝ := ⟨v j, hl j⟩
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hn⟩, ⟨⟨⟨⟨hp, hl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact fun q hq => (incident_iff_pairing (P q.1) (L q.2)).mp (hi q hq)
    · intro q hq i j
      have hmem : (q.1, castFixed q.2) ∈ G.realGeometry.fixedPoints :=
        List.mem_map.mpr ⟨q, hq, rfl⟩
      exact (point_eq_iff_minors (P q.1) (includeCoordinates _ (castFixed q.2))).mp
        (hfp (q.1, castFixed q.2) hmem) i j
    · intro q hq i j
      have hmem : (q.1, castFixed q.2) ∈ G.realGeometry.fixedLines :=
        List.mem_map.mpr ⟨q, hq, rfl⟩
      exact (line_eq_iff_minors (L q.1) (includeCoordinates _ (castFixed q.2))).mp
        (hfl (q.1, castFixed q.2) hmem) i j
    · exact fun q hq => mt (incident_iff_pairing (P q.1) (L q.2)).mpr (hni q hq)
    · exact fun q hq => mt (point_eq_iff_minors (P q.1) (P q.2)).mpr (hdp q hq)
    · exact fun q hq => mt (line_eq_iff_minors (L q.1) (L q.2)).mpr (hdl q hq)
    · intro q hq
      obtain ⟨a, b, c, ha, hb, hc, hd⟩ := hs q hq
      obtain ⟨h₁, h₂, h₃⟩ := hn q hq
      rw [normalized_unique chart ha (normalized_of_last_eq_one chart (P q.first) h₁),
        normalized_unique chart hb (normalized_of_last_eq_one chart (P q.second) h₂),
        normalized_unique chart hc (normalized_of_last_eq_one chart (P q.third) h₃)] at hd
      exact hd

theorem encoding_correct : EncodingCorrect := by
  intro p l G chart hm x
  exact (matrix_projection G x).trans (geometry_checks G chart hm x)

private theorem addExistentials_only {k : ℕ} (n : ℕ) (b : Prefix k n)
    (hb : b.existsOnly) : (addExistentials n b).existsOnly := by
  induction n with
  | zero => exact hb
  | succ n ih => exact ih (.step .ex b) hb

private theorem existsOnly_realizes {k n : ℕ} (b : Prefix k n)
    (hb : b.existsOnly) (f : Formula ℚ k) :
    (∃ x, (b.formula f).realize (algebraMap ℚ ℝ) x) ↔
      ∃ y, f.realize (algebraMap ℚ ℝ) y := by
  induction b with
  | done => rfl
  | step q b ih =>
    cases q with
    | all => exact False.elim hb
    | ex =>
      rw [← ih hb]
      change (∃ x t, (b.formula f).realize (algebraMap ℚ ℝ) (Fin.snoc x t)) ↔ _
      exact ⟨fun ⟨x, t, h⟩ => ⟨_, h⟩, fun ⟨y, h⟩ =>
        ⟨Fin.init y, y (Fin.last _), by rwa [Fin.snoc_init_self]⟩⟩

private theorem normalized_representatives {p l : ℕ} (G : Input p l) (chart : OrientedChart ℝ)
    (hm : G.ChartMatches chart) :
    (∃ x, Realizes G chart x) ↔ ∃ a, IsOrientedRealization G.realGeometry chart G.orientations a := by
  constructor
  · rintro ⟨x, hp, hl, h, _⟩
    exact ⟨_, h⟩
  · rintro ⟨a, ha⟩
    obtain ⟨pcoords, lcoords, hrep, _, hs⟩ :=
      (ProjectiveRealization.oriented_assignment_iff G.realGeometry chart G.orientations
        (algebraMap ℚ ℝ) G.chart hm a).mp ha
    have hn := (satisfiesOrientation_iff chart (algebraMap ℚ ℝ)
      G.chart hm (fun i => (pcoords i).val) (fun j => (lcoords j).val) G.orientations).mp hs
    let x := valuation (fun i => (pcoords i).val) (fun j => (lcoords j).val) ∘ coordinateIndex.symm
    have hp i : pointRow (l := l) x i = (pcoords i).val := by
      funext k
      simp [pointRow, x, valuation]
    have hl i : lineRow (p := p) x i = (lcoords i).val := by
      funext k
      simp [lineRow, x, valuation]
    refine ⟨x, fun i => hp i ▸ (pcoords i).property, fun j => hl j ▸ (lcoords j).property, ?_, ?_⟩
    · have hP : (fun i => (⟨pointRow (l := l) x i, hp i ▸ (pcoords i).property⟩ :
          NonzeroCoordinates ℝ)) = pcoords := funext fun i => Subtype.ext (hp i)
      have hL : (fun j => (⟨lineRow (p := p) x j, hl j ▸ (lcoords j).property⟩ :
          NonzeroCoordinates ℝ)) = lcoords := funext fun j => Subtype.ext (hl j)
      rwa [hP, hL, hrep]
    · intro q hq
      simp only [hp]
      exact ⟨(hn q hq).1, (hn q hq).2.1, (hn q hq).2.2.1⟩

theorem sentence_correct : SentenceCorrect := by
  intro p l G chart hm
  rw [← normalized_representatives G chart hm]
  have h := existsOnly_realizes (existentialPrefix (arity G))
    (addExistentials_only _ .done trivial) (matrix G)
  have hs : (sentence G).realize (algebraMap ℚ ℝ) Fin.elim0 ↔
      ∃ y, (matrix G).realize (algebraMap ℚ ℝ) y := by
    rw [← h]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨x, hx⟩ => (Subsingleton.elim x Fin.elim0) ▸ hx⟩
  rw [hs]
  exact ⟨fun ⟨y, hy⟩ => ⟨_, (encoding_correct G chart hm _).mp ⟨y, rfl, hy⟩⟩,
    fun ⟨x, hx⟩ => by
      obtain ⟨y, _, hy⟩ := (encoding_correct G chart hm x).mpr hx
      exact ⟨y, hy⟩⟩

theorem check_correct : CheckCorrect := by
  intro B hB p l G s
  have exactSigns (x : Fin (arity G) → B.Code) :
      matrixTruth (fun t => B.ops.sign (evalCode B x (termCode t))) (matrix G) = true ↔
        (matrix G).realize (algebraMap ℚ ℝ) (realPoint (fun i => hB.value (x i))) := by
    apply matrixTruth_correct _ _ _ (matrix_qf G)
    intro t _
    rw [evalCode_real_exact B hB, termCode_exact]
  constructor
  · intro h
    cases hread : readPoint B s with
    | none => simp [checkSample, hread] at h
    | some x =>
      refine ⟨_, (readPoint_exact B hB s _).mp ⟨x, hread, rfl⟩, (exactSigns x).mp ?_⟩
      simpa [checkSample, hread] using h
  · rintro ⟨a, ha, hm⟩
    obtain ⟨x, hx, rfl⟩ := (readPoint_exact B hB s a).mpr ha
    simpa [checkSample, hx] using (exactSigns x).mpr hm

theorem sample_realizes : SampleRealizes := by
  intro p l G chart hm a ha
  exact (encoding_correct G chart hm _).mp ⟨_, rfl, ha⟩

private theorem append_done {k n : ℕ} (b : Prefix k n) : b.append .done = b := by
  induction b with
  | done => rfl
  | step _ _ ih => simp [Prefix.append, ih]

theorem sampling_for (B : Backend) (run : Schedule 0 → RawTree 0)
    (hB : B.Exact) (hr : ComputesTrees B run) : SamplingFor B run := by
  intro p l G chart hm
  let block := existentialPrefix (arity G)
  let d : PrenexData (arity G) := ⟨arity G, .done, matrix G⟩
  let schedule := Schedule.ofPrefix (matrix G) block
  have ha : block.append d.binders = block := append_done block
  have hw := JointGeometry.CAD.QE.verifiedWitness B hB block d (run schedule)
    (addExistentials_only _ .done trivial) (matrix_qf G) (by
      change verifier B (Schedule.ofPrefix (matrix G) (block.append d.binders))
        (run schedule) = true
      rw [ha]
      exact hr schedule (schedule_ofPrefix_wellFormed _ (matrix_qf G) _ true))
  have accepted (s) (hs : witnessFrom block (run schedule) = some s) :
      checkSample B G s = true := by
    obtain ⟨hlen, a, hden, hmat⟩ := hw.2 s hs
    exact (check_correct B hB G s).mpr ⟨a, ⟨hlen, hden⟩, hmat⟩
  have hsolve : solve B run G = witnessFrom block (run schedule) := by
    change (witnessFrom block (run schedule)).filter (checkSample B G) = _
    cases h : witnessFrom block (run schedule) with
    | none => rfl
    | some s => simp [Option.filter, accepted s h]
  constructor
  · rw [hsolve]
    exact hw.1.trans (sentence_correct G chart hm)
  · intro s hs
    have hc := accepted s (hsolve ▸ hs)
    obtain ⟨a, hden, hmat⟩ := (check_correct B hB G s).mp hc
    exact ⟨hc, a, hden, sample_realizes G chart hm a hmat⟩

theorem effective_configuration_sampling : EffectiveConfigurationSampling := by
  obtain ⟨C⟩ := JointGeometry.GEO02_C05_06_Compare.rationalContextExists
  let A := JointGeometry.GEO02_C05_06.algorithms C
  let B := JointGeometry.CAD.Verify.algebraicBackend C A
  let run := JointGeometry.CAD.QE.compute C A
  have hB : B.Exact := JointGeometry.CAD.Verify.algebraicBackend_exact C A
  have hr : ComputesTrees B run := JointGeometry.CAD.QE.compute_correct C A
  exact ⟨B, run, ⟨hB⟩, hr, sampling_for B run hB hr⟩

end JointGeometry.ConfigurationSample
