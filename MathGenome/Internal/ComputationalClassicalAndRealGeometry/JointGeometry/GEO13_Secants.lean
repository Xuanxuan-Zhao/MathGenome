import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Secants
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealInstance
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

namespace JointGeometry.GEO13_Secants

open JointGeometry.OrderedRing
open Specs.JointGeometry.GEO13_Secants (Coordinates)
open Specs.JointGeometry.GEO13_C01_06 (leftCoords rightCoords)
open Filter
open scoped Topology

noncomputable section

abbrev euclideanNorm {n : ℕ} := @Specs.JointGeometry.GEO13_Secants.euclideanNorm n
abbrev secantGraph {n : ℕ} := @Specs.JointGeometry.GEO13_Secants.secantGraph n
abbrev directions {n : ℕ} := @Specs.JointGeometry.GEO13_Secants.directions n
abbrev tangentCone {n : ℕ} := @Specs.JointGeometry.GEO13_Secants.tangentCone n

variable {n : ℕ}

private abbrev unitDirection (x : Coordinates n) : Coordinates n := (euclideanNorm x)⁻¹ • x

private theorem euclideanNorm_zero : euclideanNorm (0 : Coordinates n) = 0 := norm_zero

private theorem euclideanNorm_pos {x : Coordinates n} (hx : x ≠ 0) : 0 < euclideanNorm x :=
  norm_pos_iff.mpr (fun h => hx (WithLp.toLp_injective _ h))

private theorem euclideanNorm_smul (r : ℝ) (x : Coordinates n) :
    euclideanNorm (r • x) = |r| * euclideanNorm x := by
  simp [Specs.JointGeometry.GEO13_Secants.euclideanNorm, norm_smul, Real.norm_eq_abs]

private theorem euclideanNorm_unitDirection {x : Coordinates n} (hx : x ≠ 0) :
    euclideanNorm (unitDirection x) = 1 := by
  have hp := euclideanNorm_pos hx
  rw [euclideanNorm_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private theorem unitDirection_pos_smul {r : ℝ} (hr : 0 < r) (x : Coordinates n) :
    unitDirection (r • x) = unitDirection x := by
  unfold unitDirection
  rw [euclideanNorm_smul, abs_of_pos hr, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]

private theorem continuous_euclideanNorm : Continuous (euclideanNorm (n := n)) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

private theorem continuousAt_unitDirection {x : Coordinates n} (hx : x ≠ 0) :
    ContinuousAt unitDirection x :=
  (continuous_euclideanNorm.continuousAt.inv₀ (euclideanNorm_pos hx).ne').smul continuousAt_id

private theorem left_append {m : ℕ} (x : Coordinates n) (y : Coordinates m) :
    leftCoords (Fin.append x y) = x :=
  funext fun i => Fin.append_left x y i

private theorem right_append {m : ℕ} (x : Coordinates n) (y : Coordinates m) :
    rightCoords (Fin.append x y) = y :=
  funext fun i => Fin.append_right x y i

private theorem continuous_append {X : Type*} [TopologicalSpace X] {m : ℕ}
    {f : X → Coordinates n} {g : X → Coordinates m} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Fin.append (f x) (g x)) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (motive := fun j => Continuous (fun x => Fin.append (f x) (g x) j))
    (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (continuous_apply j).comp hf
  · simp only [Fin.append_right]
    exact (continuous_apply j).comp hg

private theorem tendsto_append {ι : Type*} {l : Filter ι} {m : ℕ}
    {f : ι → Coordinates n} {g : ι → Coordinates m} {x : Coordinates n} {y : Coordinates m}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => Fin.append (f i) (g i)) l (𝓝 (Fin.append x y)) :=
  (continuous_append continuous_fst continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

theorem directions_closed {S : Set (Coordinates n)} {a : Coordinates n} :
    IsClosed (directions S a) :=
  (isClosed_eq continuous_euclideanNorm continuous_const).inter
    (isClosed_closure.preimage (continuous_append continuous_const continuous_id))

private theorem mem_cone_of_direction {S : Set (Coordinates n)} {a v : Coordinates n}
    (hv : v ≠ 0) (hu : unitDirection v ∈ directions S a) : v ∈ tangentCone S a := by
  have hp := euclideanNorm_pos hv
  exact Or.inr ⟨euclideanNorm v, hp, unitDirection v, hu, by
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]⟩

private theorem direction_of_mem_cone {S : Set (Coordinates n)} {a v : Coordinates n}
    (hv : v ≠ 0) (hc : v ∈ tangentCone S a) : unitDirection v ∈ directions S a := by
  rcases hc with h | ⟨r, hr, u, hu, rfl⟩
  · exact (hv h).elim
  · rw [unitDirection_pos_smul hr]
    unfold unitDirection
    have hnorm : euclideanNorm u = 1 := hu.1
    rwa [hnorm, inv_one, one_smul]

private theorem cone_closed (S : Set (Coordinates n)) (a : Coordinates n) :
    IsClosed (tangentCone S a) := by
  rw [← isSeqClosed_iff_isClosed]
  intro w v hw hlim
  by_cases hv : v = 0
  · exact Or.inl hv
  · apply mem_cone_of_direction hv
    exact directions_closed.mem_of_tendsto ((continuousAt_unitDirection hv).tendsto.comp hlim)
      ((hlim.eventually_ne hv).mono fun i hi => direction_of_mem_cone hi (hw i))

theorem cone_sequence {S : Set (Coordinates n)} {a v : Coordinates n}
    (_hS : IsSemialgebraic S) (_ha : a ∈ closure S) (hv : v ≠ 0) :
    v ∈ tangentCone S a ↔
      ∃ (x : ℕ → Coordinates n) (s : ℕ → ℝ),
        (∀ i, x i ∈ S) ∧ Tendsto x atTop (𝓝 a) ∧ (∀ i, 0 < s i) ∧
        Tendsto s atTop (𝓝 0) ∧ Tendsto (fun i => (s i)⁻¹ • (x i - a)) atTop (𝓝 v) := by
  constructor
  · intro hc
    have hdir := direction_of_mem_cone hv hc
    obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hdir.2
    let x : ℕ → Coordinates n := fun i => leftCoords (z i)
    have hleft : Tendsto x atTop (𝓝 a) := by
      have h := (Pi.continuous_precomp (Fin.castAdd n) (X := ℝ)).continuousAt.tendsto.comp hlim
      change Tendsto x atTop (𝓝 (leftCoords (Fin.append a (unitDirection v)))) at h
      rwa [left_append] at h
    have hright : Tendsto (fun i => rightCoords (z i)) atTop (𝓝 (unitDirection v)) := by
      have h := (Pi.continuous_precomp (Fin.natAdd n) (X := ℝ)).continuousAt.tendsto.comp hlim
      change Tendsto (fun i => rightCoords (z i)) atTop
        (𝓝 (rightCoords (Fin.append a (unitDirection v)))) at h
      rwa [right_append] at h
    let s : ℕ → ℝ := fun i => euclideanNorm (x i - a) / euclideanNorm v
    have hs : ∀ i, 0 < s i := fun i =>
      div_pos (euclideanNorm_pos (sub_ne_zero.mpr (hz i).2.1)) (euclideanNorm_pos hv)
    have hslim : Tendsto s atTop (𝓝 0) := by
      have h := continuous_euclideanNorm.continuousAt.tendsto.comp
        (hleft.sub (tendsto_const_nhds (x := a)))
      simpa only [s, Function.comp_apply, sub_self, euclideanNorm_zero, zero_div] using h.div_const (euclideanNorm v)
    refine ⟨x, s, fun i => (hz i).1, hleft, hs, hslim, ?_⟩
    have hscaled := (tendsto_const_nhds (x := euclideanNorm v)).smul hright
    rw [smul_smul, mul_inv_cancel₀ (euclideanNorm_pos hv).ne', one_smul] at hscaled
    convert hscaled using 1
    funext i
    rw [(hz i).2.2, smul_smul]
    change (euclideanNorm (x i - a) / euclideanNorm v)⁻¹ • (x i - a) = _
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
  · rintro ⟨x, s, hx, hxa, hs, _, hlim⟩
    let w : ℕ → Coordinates n := fun i => (s i)⁻¹ • (x i - a)
    change Tendsto w atTop (𝓝 v) at hlim
    apply mem_cone_of_direction hv
    refine ⟨euclideanNorm_unitDirection hv, ?_⟩
    have hunit := (continuousAt_unitDirection hv).tendsto.comp hlim
    apply mem_closure_of_tendsto (tendsto_append hxa hunit)
    filter_upwards [hlim.eventually_ne hv] with i hi
    change leftCoords (Fin.append (x i) (unitDirection (w i))) ∈ S ∧
      leftCoords (Fin.append (x i) (unitDirection (w i))) ≠ a ∧
      rightCoords (Fin.append (x i) (unitDirection (w i))) =
        unitDirection (leftCoords (Fin.append (x i) (unitDirection (w i))) - a)
    rw [left_append, right_append]
    refine ⟨hx i, fun h => hi (by simp [w, h]), ?_⟩
    exact unitDirection_pos_smul (inv_pos.mpr (hs i)) _

theorem directions_isolated {S : Set (Coordinates n)} {a : Coordinates n}
    (ha : a ∉ closure (S \ {a})) : directions S a = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun u hu => ha ?_
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hu.2
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun i => leftCoords (z i), fun i => ⟨(hz i).1, (hz i).2.1⟩, ?_⟩
  have h := (Pi.continuous_precomp (Fin.castAdd n) (X := ℝ)).continuousAt.tendsto.comp hlim
  change Tendsto (fun i => leftCoords (z i)) atTop (𝓝 (leftCoords (Fin.append a u))) at h
  rwa [left_append] at h

open private conjoin realize_conjoin from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE

private theorem semialgebraic_of_formula {m : ℕ} {S : Set (Coordinates m)} (φ : Formula ℝ m)
    (h : ∀ x, x ∈ S ↔ φ.realize (RingHom.id ℝ) x) : IsSemialgebraic S :=
  ⟨GEO13_QE.eliminate φ, GEO13_QE.eliminate_isQF φ,
    fun x => (h x).trans (GEO13_QE.eliminate_realize φ _ _).symm⟩

private def termSum {m : ℕ} (l : List (Term ℝ m)) : Term ℝ m :=
  l.foldr Term.add (.const 0)

private theorem eval_termSum {m : ℕ} (l : List (Term ℝ m)) (z : Coordinates m) :
    (termSum l).eval (RingHom.id ℝ) z = (l.map (Term.eval (RingHom.id ℝ) z)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change t.eval (RingHom.id ℝ) z + (termSum l).eval (RingHom.id ℝ) z =
      t.eval (RingHom.id ℝ) z + (l.map (Term.eval (RingHom.id ℝ) z)).sum
    rw [ih]

private def sphereFormula {m : ℕ} (u : Fin n → Fin m) : Formula ℝ m :=
  .atom .zero (.add (termSum (List.ofFn fun i => .mul (.var (u i)) (.var (u i)))) (.const (-1)))

private theorem realize_sphereFormula {m : ℕ} (u : Fin n → Fin m) (z : Coordinates m) :
    (sphereFormula u).realize (RingHom.id ℝ) z ↔ euclideanNorm (z ∘ u) = 1 := by
  change (termSum _).eval (RingHom.id ℝ) z + -1 = 0 ↔ euclideanNorm (z ∘ u) = 1
  rw [eval_termSum, List.map_ofFn, List.sum_ofFn]
  change (∑ i, z (u i) * z (u i)) + -1 = 0 ↔ _
  have hnorm : euclideanNorm (z ∘ u) ^ 2 = ∑ i, z (u i) * z (u i) := by
    change ‖(WithLp.toLp 2 (z ∘ u) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, pow_two]
  have hnn : 0 ≤ euclideanNorm (z ∘ u) := norm_nonneg _
  rw [← hnorm]
  constructor <;> intro h <;> nlinarith

private def secantEquation (a : Coordinates n) (i : Fin n) : Formula ℝ ((n + n) + 1) :=
  .atom .zero (.add (.mul (.var (Fin.last (n + n))) (.var (Fin.natAdd n i).castSucc))
    (.add (.neg (.var (Fin.castAdd n i).castSucc)) (.const (a i))))

theorem secantGraph_semialgebraic {S : Set (Coordinates n)} {a : Coordinates n}
    (hS : IsSemialgebraic S) : IsSemialgebraic (secantGraph S a) := by
  obtain ⟨φ, _, hφ⟩ := hS
  let ψ : Formula ℝ (n + n) := (φ.rename (Fin.castAdd n)).conj
    (.ex ((Formula.atom .positive (.var (Fin.last (n + n)))).conj
      ((sphereFormula (Fin.castSucc ∘ Fin.natAdd n)).conj
        (conjoin ((List.finRange n).map (secantEquation a))))))
  apply semialgebraic_of_formula ψ
  intro z
  change (leftCoords z ∈ S ∧ leftCoords z ≠ a ∧ rightCoords z = unitDirection (leftCoords z - a)) ↔
    (φ.rename (Fin.castAdd n)).realize (RingHom.id ℝ) z ∧
      ∃ r : ℝ, 0 < Fin.snoc (α := fun _ => ℝ) z r (Fin.last (n + n)) ∧
        (sphereFormula (Fin.castSucc ∘ Fin.natAdd n)).realize (RingHom.id ℝ) (Fin.snoc z r) ∧
        (conjoin ((List.finRange n).map (secantEquation a))).realize (RingHom.id ℝ) (Fin.snoc z r)
  have hrename : (φ.rename (Fin.castAdd n)).realize (RingHom.id ℝ) z ↔ leftCoords z ∈ S :=
    (Formula.realize_rename φ (Fin.castAdd n) (RingHom.id ℝ) z).trans (hφ _).symm
  rw [hrename]
  simp only [Fin.snoc_last]
  apply and_congr_right'
  simp only [realize_sphereFormula, realize_conjoin, List.forall_mem_map, List.mem_finRange,
    forall_true_left, Function.comp_def, Fin.snoc_castSucc]
  have heq (r : ℝ) :
      (∀ i, (secantEquation a i).realize (RingHom.id ℝ) (Fin.snoc z r)) ↔
        r • rightCoords z = leftCoords z - a := by
    rw [funext_iff]
    simp only [secantEquation, Formula.realize, Formula.interpret, Sign.holds, Term.eval,
      Fin.snoc_last, Fin.snoc_castSucc, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, leftCoords, rightCoords, Function.comp_apply]
    exact forall_congr' fun i => by constructor <;> intro h <;> linarith
  simp only [heq]
  change (leftCoords z ≠ a ∧ rightCoords z = unitDirection (leftCoords z - a)) ↔
    ∃ r : ℝ, 0 < r ∧ euclideanNorm (rightCoords z) = 1 ∧
      r • rightCoords z = leftCoords z - a
  constructor
  · rintro ⟨hx, he⟩
    rw [he]
    have hp := euclideanNorm_pos (sub_ne_zero.mpr hx)
    refine ⟨_, hp, euclideanNorm_unitDirection (sub_ne_zero.mpr hx), ?_⟩
    unfold unitDirection
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  · rintro ⟨r, hr, hu, h⟩
    have hnorm : euclideanNorm (leftCoords z - a) = r := by
      rw [← h, euclideanNorm_smul, abs_of_pos hr, hu, mul_one]
    have hx : leftCoords z ≠ a := by
      intro hx
      rw [hx, sub_self, euclideanNorm_zero] at hnorm
      exact hr.ne' hnorm.symm
    refine ⟨hx, ?_⟩
    unfold unitDirection
    rw [hnorm, ← h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem real_coordinateTopology (m : ℕ) :
    Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ m = (inferInstance : TopologicalSpace (Coordinates m)) :=
  congrArg (@Pi.topologicalSpace (Fin m) (fun _ => ℝ))
    (funext fun _ => (OrderTopology.topology_eq_generate_intervals (α := ℝ)).symm)

theorem directions_semialgebraic {S : Set (Coordinates n)} {a : Coordinates n}
    (hS : IsSemialgebraic S) : IsSemialgebraic (directions S a) := by
  have htop := (GEO13_C01_06.semialgebraic_topological_operations (RingHom.id ℝ)
    (secantGraph_semialgebraic (a := a) hS)).1
  rw [real_coordinateTopology] at htop
  obtain ⟨φ, _, hφ⟩ := htop
  let terms : Fin (n + n) → Term ℝ n := Fin.append (Term.const ∘ a) Term.var
  apply semialgebraic_of_formula ((sphereFormula id).conj (φ.subst terms))
  intro u
  change (euclideanNorm u = 1 ∧ Fin.append a u ∈ closure (secantGraph S a)) ↔
    (sphereFormula id).realize (RingHom.id ℝ) u ∧ (φ.subst terms).realize (RingHom.id ℝ) u
  rw [realize_sphereFormula, Formula.realize_subst, hφ]
  have hterms : (fun i => (terms i).eval (RingHom.id ℝ) u) = Fin.append a u := by
    funext i
    refine Fin.addCases (motive := fun j => (terms j).eval (RingHom.id ℝ) u = Fin.append a u j)
      (fun j => ?_) (fun j => ?_) i
    · simp only [terms, Fin.append_left, Function.comp_apply, Term.eval, RingHom.id_apply]
    · simp only [terms, Fin.append_right, Term.eval]
  rw [hterms]
  rfl

private theorem cone_semialgebraic {S : Set (Coordinates n)} {a : Coordinates n}
    (hS : IsSemialgebraic S) : IsSemialgebraic (tangentCone S a) := by
  obtain ⟨φ, _, hφ⟩ := directions_semialgebraic (a := a) hS
  let zeroFormula : Formula ℝ n :=
    conjoin ((List.finRange n).map fun i => Formula.atom .zero (.var i))
  let scaled : Fin n → Term ℝ (n + 1) := fun i => .mul (.var (Fin.last n)) (.var i.castSucc)
  apply semialgebraic_of_formula (zeroFormula.disj
    (.ex ((Formula.atom .positive (.var (Fin.last n))).conj (φ.subst scaled))))
  intro v
  change (v = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ u ∈ directions S a, v = r • u) ↔
    zeroFormula.realize (RingHom.id ℝ) v ∨
      ∃ t : ℝ, 0 < Fin.snoc (α := fun _ => ℝ) v t (Fin.last n) ∧
        (φ.subst scaled).realize (RingHom.id ℝ) (Fin.snoc v t)
  simp only [Fin.snoc_last]
  apply or_congr
  · simp only [zeroFormula, realize_conjoin, List.forall_mem_map, List.mem_finRange, forall_true_left]
    exact funext_iff
  · have hscaled (t : ℝ) :
        (φ.subst scaled).realize (RingHom.id ℝ) (Fin.snoc v t) ↔ t • v ∈ directions S a := by
      rw [Formula.realize_subst, hφ]
      have heval : (fun i => (scaled i).eval (RingHom.id ℝ) (Fin.snoc v t)) = t • v := by
        funext i
        change Fin.snoc (α := fun _ => ℝ) v t (Fin.last n) * Fin.snoc (α := fun _ => ℝ) v t i.castSucc = t * v i
        rw [Fin.snoc_last, Fin.snoc_castSucc]
      rw [heval]
    simp only [hscaled]
    constructor
    · rintro ⟨r, hr, u, hu, rfl⟩
      exact ⟨r⁻¹, inv_pos.mpr hr, by rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t⁻¹, inv_pos.mpr ht, t • v, h, by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩

theorem cone_closed_semialgebraic {S : Set (Coordinates n)} {a : Coordinates n}
    (hS : IsSemialgebraic S) (_ha : a ∈ closure S) :
    IsClosed (tangentCone S a) ∧ IsSemialgebraic (tangentCone S a) :=
  ⟨cone_closed S a, cone_semialgebraic hS⟩

end

end JointGeometry.GEO13_Secants
