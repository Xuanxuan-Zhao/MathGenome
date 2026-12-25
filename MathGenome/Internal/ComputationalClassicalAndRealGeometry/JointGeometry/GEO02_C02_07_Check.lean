import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_07_Check

namespace JointGeometry.Groebner.BasisCheck

open Specs.GEO02.BasisCheck Specs.GEO02.Division
open Specs.JointGeometry.Groebner (isGroebnerBasisValue isBoundedPairRepresentationValue)
open CodedDivision (zero add mul sub eqb leader single sum denote_sum denote_mul
  denote_sub denote_single denote_zero eqb_true leader_degree leader_coeff)
open scoped BigOperators

universe u v
variable {n : ℕ} {K : Type u} [Field K] {m : MonomialOrder.{0,v} (Fin n)}
variable (E : EffectiveField K) (c : Comparison m)
local notation "S" => Stored E c.toStorageOrder
local notation "P" => MvPolynomial (Fin n) K

private def rowSum {d : ℕ} (row : Fin d → S) : S :=
  sum E c ((List.finRange d).map row)

@[simp] private theorem denote_rowSum {d : ℕ} (row : Fin d → S) :
    denote (rowSum E c row) = ∑ i, denote (row i) := by
  rw [rowSum, denote_sum, List.map_map,
    ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rfl

private def combine (H : List S) (q : Fin H.length → S) : S :=
  rowSum E c fun i => mul E c (q i) (H.get i)

@[simp] private theorem denote_combine (H : List S) (q : Fin H.length → S) :
    denote (combine E c H q) = linearCombination H q := by
  simp [combine, linearCombination]

private def oneCode : {a // E.toScalarCoding.Valid a} :=
  ⟨E.oneCode, ⟨1, E.one_correct⟩⟩

@[simp] private theorem oneCode_value : E.toScalarCoding.value (oneCode E).val = 1 := by
  simp [oneCode, ScalarCoding.value, E.one_correct]

private def monic (g : S) : Bool :=
  let a := (leader E c g).2
  (E.equal.run (a.val, E.oneCode) ⟨a.property, (oneCode E).property⟩).val

@[simp] private theorem monic_exact (g : S) :
    monic E c g = true ↔ m.leadingCoeff (denote g) = 1 := by
  unfold monic
  rw [(E.equal.run _ _).property, ← show (oneCode E).val = E.oneCode from rfl,
    oneCode_value, leader_coeff]

private theorem nonzero_of_monic {g : P} (h : m.leadingCoeff g = 1) : g ≠ 0 := by
  rintro rfl
  simp at h

private def pairLCM (g h : S) : Exponent n :=
  (leader E c g).1 ⊔ (leader E c h).1

private def critical (g h : S) : S :=
  let a := pairLCM E c g h
  sub E c (mul E c (single E c (a - (leader E c g).1) (oneCode E)) g)
    (mul E c (single E c (a - (leader E c h).1) (oneCode E)) h)

private theorem exp_apply (a : Exponent n) (i : Fin n) :
    Exponent.toFinsupp a i = a i := rfl

private theorem exp_sub (a b : Exponent n) :
    Exponent.toFinsupp (a - b) = Exponent.toFinsupp a - Exponent.toFinsupp b := by
  ext i
  simp [exp_apply, Finsupp.tsub_apply]

@[simp] private theorem pairLCM_exact (g h : S) :
    Exponent.toFinsupp (pairLCM E c g h) = m.degree (denote g) ⊔ m.degree (denote h) := by
  rw [← leader_degree E c g, ← leader_degree E c h]
  ext i
  simp only [pairLCM, exp_apply, Finsupp.sup_apply, Pi.sup_apply]

private theorem critical_exact (g h : S)
    (hg : m.leadingCoeff (denote g) = 1) (hh : m.leadingCoeff (denote h) = 1) :
    denote (critical E c g h) = criticalPolynomial m (denote g) (denote h) := by
  rw [criticalPolynomial_of_monic m _ _ hg hh]
  simp [critical, exp_sub]

private def checkPair (G : List S) (g h : S) (q : Fin G.length → S) : Bool :=
  eqb E c (critical E c g h) (combine E c G q) &&
    decide (∀ i, let p := mul E c (q i) (G.get i)
                 (eqb E c p (zero E c) || c.less (leader E c p).1 (pairLCM E c g h)) = true)

def check (F G : List S) (A : Certificate F G) : Bool :=
  decide (∀ i : Fin G.length, monic E c (G.get i) = true) &&
  decide (∀ i, eqb E c (G.get i) (combine E c F (A.candidateInInput i)) = true) &&
  decide (∀ i, eqb E c (F.get i) (combine E c G (A.inputInCandidate i)) = true) &&
  decide (∀ i j : Fin G.length, checkPair E c G (G.get i) (G.get j) (A.pairs i j) = true)

private theorem checkPair_exact (G : List S) (g h : S) (q : Fin G.length → S)
    (hg : m.leadingCoeff (denote g) = 1) (hh : m.leadingCoeff (denote h) = 1) :
    checkPair E c G g h q = true ↔
      criticalPolynomial m (denote g) (denote h) = linearCombination G q ∧
      ∀ i, let p := denote (q i) * denote (G.get i)
           p ≠ 0 → m.toSyn (m.degree p) <
             m.toSyn (m.degree (denote g) ⊔ m.degree (denote h)) := by
  simp only [checkPair, Bool.and_eq_true, eqb_true, critical_exact E c g h hg hh,
    denote_combine, decide_eq_true_eq, Bool.or_eq_true, denote_zero, c.exact_lt,
    leader_degree, denote_mul, pairLCM_exact]
  classical
  simp [or_iff_not_imp_left]

theorem check_exact (F G : List S) (A : Certificate F G) :
    check E c F G A = true ↔ ValidCertificate F G A := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, monic_exact, eqb_true, denote_combine]
  constructor
  · rintro ⟨⟨⟨hm, ha⟩, hb⟩, hp⟩
    exact ⟨fun i => ⟨nonzero_of_monic (hm i), hm i⟩, ha, hb,
      fun i j => (checkPair_exact E c G _ _ _ (hm i) (hm j)).mp (hp i j)⟩
  · rintro ⟨hm, ha, hb, hp⟩
    exact ⟨⟨⟨fun i => (hm i).2, ha⟩, hb⟩,
      fun i j => (checkPair_exact E c G _ _ _ (hm i).2 (hm j).2).mpr (hp i j)⟩

local notation "values" => List.map (denote (E := E) (o := c.toStorageOrder))
private noncomputable def generatedIdeal (H : List S) : Ideal P :=
  Ideal.span {p | p ∈ values H}

local notation "ideal(" H ")" => generatedIdeal E c H

private noncomputable def castIndex (H : List S) : Fin (values H).length ≃ Fin H.length :=
  finCongr (List.length_map _)

@[simp] private theorem get_value (H : List S) (i : Fin (values H).length) :
    (values H).get i = denote (H.get (castIndex E c H i)) := by
  simp [castIndex]

private theorem combination_map (H : List S) (q : Fin H.length → S) :
    linearCombination H q = ∑ i : Fin (values H).length,
      denote (q (castIndex E c H i)) * (values H).get i := by
  symm
  exact Fintype.sum_equiv (castIndex E c H) _ _ (fun i => by rw [get_value])

private theorem mem_ideal_iff (H : List S) (p : P) :
    p ∈ ideal(H) ↔ ∃ q : Fin H.length → P, (∑ i, q i * denote (H.get i)) = p := by
  unfold generatedIdeal
  rw [show {g : P | g ∈ values H} = Set.range (fun i : Fin H.length => denote (H.get i)) by
    ext g
    constructor
    · intro hg
      rcases List.mem_map.mp hg with ⟨s, hs, rfl⟩
      rcases List.mem_iff_get.mp hs with ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact List.mem_map_of_mem (List.get_mem H i)]
  exact Ideal.mem_span_range_iff_exists_fun

private theorem combination_mem (H : List S) (q : Fin H.length → S) :
    linearCombination H q ∈ ideal(H) :=
  (mem_ideal_iff E c H _).mpr ⟨fun i => denote (q i), rfl⟩

private theorem exists_coded_row {d : ℕ} (q : Fin d → P) :
    ∃ row : Fin d → S, ∀ i, denote (row i) = q i := by
  classical
  have h (i : Fin d) : ∃ s : S, denote s = q i := by
    obtain ⟨s, hs, hv, _⟩ := GEO02.Storage.sparseCanonical E.toEffectiveRing c.toStorageOrder (q i)
    exact ⟨⟨s, hs⟩, hv⟩
  choose row hr using h
  exact ⟨row, hr⟩

private theorem exists_combination (H : List S) {p : P} (hp : p ∈ ideal(H)) :
    ∃ row : Fin H.length → S, p = linearCombination H row := by
  obtain ⟨q, hq⟩ := (mem_ideal_iff E c H p).mp hp
  obtain ⟨row, hr⟩ := exists_coded_row E c q
  exact ⟨row, by simpa [linearCombination, hr] using hq.symm⟩

private theorem ideal_le_of_rows (F G : List S) (A : Fin G.length → Fin F.length → S)
    (hA : ∀ i, denote (G.get i) = linearCombination F (A i)) :
    ideal(G) ≤ ideal(F) := by
  unfold generatedIdeal
  apply Ideal.span_le.mpr
  intro g hg
  rcases List.mem_map.mp hg with ⟨s, hs, rfl⟩
  rcases List.mem_iff_get.mp hs with ⟨i, rfl⟩
  rw [hA i]
  exact combination_mem E c F (A i)

private theorem nonzero_of_check (F G : List S) (A : Certificate F G)
    (hv : check E c F G A = true) : ∀ g ∈ G, denote g ≠ 0 := by
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
  exact ((check_exact E c F G A).mp hv).1 i |>.1

theorem check_sound (F G : List S) (A : Certificate F G)
    (hv : check E c F G A = true) : isGroebnerBasis m (ideal(F)) (values G) := by
  obtain ⟨hm, ha, hb, hp⟩ := (check_exact E c F G A).mp hv
  have he : ideal(G) = ideal(F) :=
    le_antisymm (ideal_le_of_rows E c F G _ ha) (ideal_le_of_rows E c G F _ hb)
  rw [← he]
  apply (buchberger_iff_boundedPairs m (values G) (fun i => by rw [get_value]; exact (hm _).2)).mpr
  intro i j
  let a := castIndex E c G i
  let b := castIndex E c G j
  refine ⟨fun k => denote (A.pairs a b (castIndex E c G k)), ?_⟩
  change isBoundedPairRepresentationValue m (values G) _ _ _
  rw [get_value E c G i, get_value E c G j]
  refine ⟨(hp a b).1.trans (combination_map E c G _), ?_⟩
  intro k
  rw [get_value]
  exact (hp a b).2 _

theorem certificate_complete (F G : List S)
    (hm : ∀ g ∈ G, m.leadingCoeff (denote g) = 1)
    (hGB : isGroebnerBasis m (ideal(F)) (values G)) :
    ∃ A, check E c F G A = true := by
  classical
  have he : ideal(G) = ideal(F) := span_eq_of_isGroebnerBasis m _ _ hGB
  have hA (i : Fin G.length) : ∃ row, denote (G.get i) = linearCombination F row := by
    apply exists_combination E c
    rw [← he]
    exact Ideal.subset_span (List.mem_map_of_mem (List.get_mem _ i))
  have hB (j : Fin F.length) : ∃ row, denote (F.get j) = linearCombination G row := by
    apply exists_combination E c
    rw [he]
    exact Ideal.subset_span (List.mem_map_of_mem (List.get_mem _ j))
  have hmonic (i : Fin (values G).length) : m.leadingCoeff ((values G).get i) = 1 := by
    rw [get_value]
    exact hm _ (List.get_mem _ _)
  have hGB' : isGroebnerBasis m (ideal(G)) (values G) := he.symm ▸ hGB
  have hpair := (buchberger_iff_boundedPairs m (values G) hmonic).mp hGB'
  have hC (a b : Fin G.length) : ∃ row : Fin G.length → S,
      criticalPolynomial m (denote (G.get a)) (denote (G.get b)) = linearCombination G row ∧
      ∀ i, let p := denote (row i) * denote (G.get i)
           p ≠ 0 → m.toSyn (m.degree p) < m.toSyn
             (m.degree (denote (G.get a)) ⊔ m.degree (denote (G.get b))) := by
    let e := castIndex E c G
    obtain ⟨q, hq⟩ := hpair (e.symm a) (e.symm b)
    obtain ⟨row, hr⟩ := exists_coded_row E c (fun k => q (e.symm k))
    change isBoundedPairRepresentationValue m (values G) _ _ q at hq
    have hget (k : Fin G.length) : (values G).get (e.symm k) = denote (G.get k) := by
      rw [get_value]
      change denote (G.get (e (e.symm k))) = _
      rw [e.apply_symm_apply]
    refine ⟨row, ?_, ?_⟩
    · rw [combination_map]
      rw [hget, hget] at hq
      exact hq.1.trans (Finset.sum_congr rfl (fun i _ => by
        rw [hr]
        change q i * (values G).get i = q (e.symm (e i)) * (values G).get i
        rw [e.symm_apply_apply]))
    · intro i
      have hi := hq.2 (e.symm i)
      simpa only [hget, hr] using hi
  choose A hA using hA
  choose B hB using hB
  choose Q hQ using hC
  refine ⟨⟨A, B, Q⟩, (check_exact E c F G _).mpr
    ⟨fun i => ⟨?_, hm _ (List.get_mem _ i)⟩, hA, hB, hQ⟩⟩
  exact nonzero_of_monic (hm _ (List.get_mem _ i))

private def substitute (F G : List S) (A : Certificate F G) (q : Fin G.length → S) :
    Fin F.length → S :=
  fun j => rowSum E c fun i => mul E c (q i) (A.candidateInInput i j)

private theorem substitute_exact (F G : List S) (A : Certificate F G) (q : Fin G.length → S)
    (ha : ∀ i, denote (G.get i) = linearCombination F (A.candidateInInput i)) :
    linearCombination F (substitute E c F G A q) = linearCombination G q := by
  simp only [substitute, linearCombination, denote_rowSum, denote_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha i, linearCombination, Finset.mul_sum]
  simp only [mul_assoc]

def query (F G : List S) (A : Certificate F G) (h : check E c F G A = true)
    (f : S) : QueryResult F :=
  let (_, q, r) := CodedDivision.divide E c G f (nonzero_of_check E c F G A h)
  (r, if eqb E c r (zero E c) then some (substitute E c F G A q) else none)

theorem query_correct (F G : List S) (A : Certificate F G) (h : check E c F G A = true)
    (f : S) : QueryCorrect F G f (query E c F G A h f) := by
  have hGB := check_sound E c F G A h
  have ha := ((check_exact E c F G A).mp h).2.1
  have hd := CodedDivision.divide_correct E c G f (nonzero_of_check E c F G A h)
  unfold query
  generalize CodedDivision.divide E c G f (nonzero_of_check E c F G A h) = out at hd ⊢
  rcases out with ⟨states, q, r⟩
  have ht := (CodedDivision.trace_check E c G f states q r).mp hd.1
  have he := (CodedDivision.output_check E c G f q r).mp hd.2 |>.1
  have he' : denote f = linearCombination G q + denote r := by
    rw [combination_map]
    exact he
  refine ⟨⟨_, _, ht⟩, ?_, ?_, ?_⟩
  · change denote r = 0 ↔ denote f ∈ ideal(F)
    constructor
    · intro hr
      rw [he', hr, add_zero, ← span_eq_of_isGroebnerBasis m _ _ hGB]
      exact combination_mem E c G q
    · intro hf
      exact (isGroebnerBasis_iff_zeroRemainder m _ _ hGB.1).mp hGB _ hf _ _ _ ht
  · have hz : eqb E c r (zero E c) = true ↔ denote r = 0 := by simp
    by_cases hr : denote r = 0
    · simp [hr, hz.mpr hr]
    · simp [hr, mt hz.mp hr]
  · intro row hrow
    by_cases hz : eqb E c r (zero E c) = true
    · have hr : denote r = 0 := by simpa using hz
      simp only [hz, ite_true, Option.some.injEq] at hrow
      subst row
      simpa [hr, substitute_exact E c F G A q ha] using he'
    · simp [hz] at hrow

/-- The finite checker and the membership algorithm using ordered division. -/
def algorithms : Algorithms E c where
  check := check E c
  query := query E c
  check_exact := check_exact E c
  check_sound := check_sound E c
  certificate_complete := certificate_complete E c
  query_correct := query_correct E c

end JointGeometry.Groebner.BasisCheck

theorem JointGeometry.Groebner.effectiveBasisCheck :
    Specs.GEO02.BasisCheck.effectiveBasisCheck.{u,v} := by
  intro n K _ m E c
  exact ⟨JointGeometry.Groebner.BasisCheck.algorithms E c⟩
