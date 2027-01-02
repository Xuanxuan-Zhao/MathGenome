import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.KaplanskySelf
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Bicommutant
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Positivity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.KaplanskySelf
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.C05 Filter Topology
open private strong from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "B" => Operator H
open ExpandedFA.OperatorTopology

private lemma unrestricted (A : StarSubalgebra ℂ B) (T : B)
    (ht : T ∈ Set.centralizer (Set.centralizer (A : Set B))) (hs : IsSelfAdjoint T) :
    T ∈ @closure _ (sot H) {x : B | x ∈ A ∧ IsSelfAdjoint x} := by
  let s := {x : B | x ∈ A ∧ IsSelfAdjoint x}
  let C := @closure _ (sot H) s
  have sm (x : B) (hx : x ∈ A) (r : ℝ) : r • x ∈ A := by
    rw [← Complex.coe_smul]
    exact A.smul_mem hx _
  have cv : Convex ℝ s := by
    intro x hx y hy a b _ _ _
    exact ⟨A.add_mem (sm x hx.1 a) (sm y hy.1 b),
      ((show IsSelfAdjoint a from star_trivial _).smul hx.2).add
        ((show IsSelfAdjoint b from star_trivial _).smul hy.2)⟩
  have cc : Convex ℝ C := by
    let : TopologicalSpace B := sot H
    have : IsTopologicalAddGroup B := (strong_vector_topology ℂ H H).1
    have : ContinuousSMul ℂ B := (strong_vector_topology ℂ H H).2
    have : ContinuousConstSMul ℝ B := ⟨fun r => by
      simp_rw [← Complex.coe_smul]
      exact continuous_const_smul _⟩
    exact cv.closure
  have cl : @IsClosed _ (wot H) C := by
    rw [wot_eq_weak]
    exact (closed_convex_sets_equal ℂ H H C cc).mp (@isClosed_closure _ (sot H) s)
  rw [(IndexGeometry.AN10.C05.double_commutant H A).1, (IndexGeometry.AN10.C05.double_commutant H A).2] at ht
  have ad : @Continuous _ _ (wot H) (wot H) (fun x : B => star x) :=
    (fixedContinuity H).1
  have vt := weak_vector_topology ℂ H H
  rw [← show wot H = ExpandedFA.OperatorTopology.Spec.WeakTopologyValue ℂ H H from
    wot_eq_weak H] at vt
  let : TopologicalSpace B := wot H
  have : IsTopologicalAddGroup B := vt.1
  have : ContinuousSMul ℂ B := vt.2
  let f := fun x : B => (2⁻¹ : ℝ) • (x + star x)
  have cf : Continuous f := by
    unfold f
    simp_rw [← Complex.coe_smul]
    exact (continuous_id.add ad).const_smul ((↑(2⁻¹ : ℝ)) : ℂ)
  have sub : (A : Set B) ⊆ f ⁻¹' C := by
    intro x hx
    apply @subset_closure _ (sot H) s
    exact ⟨sm _ (A.add_mem hx (A.star_mem' hx)) _,
      (show IsSelfAdjoint (2⁻¹ : ℝ) from star_trivial _).smul (by
        unfold IsSelfAdjoint
        rw [star_add, star_star, add_comm])⟩
  have hf : f T ∈ C := closure_minimal sub (cl.preimage cf) ht
  have e : f T = T := by
    unfold f
    rw [hs.star_eq, ← two_smul ℝ T, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [e] at hf
  exact hf

private def a (t : ℝ) := 1 / (1 + t^2)
private def b (t : ℝ) := t / (1 + t^2)
private def g (t : ℝ) := b t + b t
private def j (t : ℝ) := t / (1 + Real.sqrt (1 - t^2))

private lemma ca : Continuous a :=
  continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t => by
    positivity)
private lemma cb : Continuous b :=
  continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun t => by
    positivity)
private lemma cg : Continuous g := cb.add cb
private lemma cj : Continuous j :=
  continuous_id.div (continuous_const.add (continuous_const.sub
    (continuous_id.pow 2)).sqrt) (fun t => by positivity)

private lemma boundA (x : B) : ‖cfc a x‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro t _
  rw [Real.norm_eq_abs, a, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

private lemma boundB (x : B) : ‖cfc b x‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro t _
  rw [Real.norm_eq_abs, b, abs_div, abs_of_pos (show 0 < 1 + t^2 by positivity),
    div_le_iff₀ (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg (t-1), sq_nonneg (t+1)]

private lemma boundG (x : B) : ‖cfc g x‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro t _
  rw [Real.norm_eq_abs, g, b, ← add_div, abs_div,
    abs_of_pos (show 0 < 1 + t^2 by positivity), div_le_iff₀ (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg (t-1), sq_nonneg (t+1)]

private lemma rightInverse (x : B) (hx : IsSelfAdjoint x) (hn : ‖x‖ ≤ 1) :
    cfc g (cfc j x) = x := by
  rw [← cfc_comp g j x hx cg.continuousOn cj.continuousOn]
  refine (cfc_congr (g := (id : ℝ → ℝ)) ?_).trans (cfc_id ℝ x hx)
  intro t ht
  have h := norm_apply_le_norm_cfc (id : ℝ → ℝ) x ht continuous_id.continuousOn hx
  rw [id_eq, Real.norm_eq_abs, cfc_id ℝ x hx] at h
  have hh := abs_le.mp (h.trans hn)
  have e := Real.sq_sqrt (show 0 ≤ 1 - t^2 by nlinarith [hh.1, hh.2])
  simp only [Function.comp_apply, g, b, j, id_eq]
  rw [← add_div, div_eq_iff (by positivity)]
  field_simp
  grind

private lemma identities (x : B) (hx : IsSelfAdjoint x) :
    cfc a x * x = cfc b x ∧ cfc b x * x = 1 - cfc a x := by
  have aux (f : ℝ → ℝ) (hf : Continuous f) :
      cfc f x * x = cfc (fun t => f t * t) x := by
    rw [cfc_mul f (fun t => t) x hf.continuousOn continuous_id.continuousOn, cfc_id' ℝ x hx]
  constructor
  · rw [aux a ca]
    apply cfc_congr
    intro t _
    simp [a, b, div_eq_mul_inv, mul_comm]
  · rw [eq_sub_iff_add_eq, aux b cb, ← cfc_add x (fun t => b t * t) a
        (cb.mul continuous_id).continuousOn ca.continuousOn]
    refine (cfc_congr (g := (1 : ℝ → ℝ)) ?_).trans (cfc_one ℝ x hx)
    intro t _
    simp only [b, Pi.one_apply, a]
    field_simp
    ring

/-- The real and imaginary components of the resolvent yield a difference
formula with bounded left factors even for unbounded approximating nets. -/
private lemma difference (x y : B) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    cfc b y - cfc b x =
      cfc a y * (y - x) * cfc a x - cfc b y * (y - x) * cfc b x := by
  have comm (f : ℝ → ℝ) : x * cfc f x = cfc f x * x :=
    ((Commute.refl x).cfc_real f).symm.eq
  obtain ⟨ex, fx⟩ := identities x hx
  obtain ⟨ey, fy⟩ := identities y hy
  rw [mul_sub, mul_sub, sub_mul, sub_mul, ey, fy,
    mul_assoc (cfc a y) x, mul_assoc (cfc b y) x, comm a, comm b, ex, fx,
    sub_mul, mul_sub, one_mul, mul_one]
  abel

private lemma transform (x : B) (hx : IsSelfAdjoint x) (l : Filter B)
    (hy : ∀ᶠ y in l, IsSelfAdjoint y) (hl : Tendsto id l (@nhds _ (sot H) x)) :
    Tendsto (fun y => cfc g y) l (@nhds _ (sot H) (cfc g x)) := by
  apply strong.mpr
  intro v
  have small (f : ℝ → ℝ) (hf : ∀ y : B, ‖cfc f y‖ ≤ 1) :
      Tendsto (fun y : B => (cfc f y * (y - x) * cfc f x) v) l (𝓝 0) := by
    let w := cfc f x v
    have h : Tendsto (fun y : B => y w) l (𝓝 (x w)) := strong.mp hl w
    apply squeeze_zero_norm _ (tendsto_iff_norm_sub_tendsto_zero.mp h)
    intro y
    exact ((cfc f y).le_opNorm (y w - x w)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hf y))
  have hb : Tendsto (fun y : B => cfc b y v) l (𝓝 (cfc b x v)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    have z := (small a boundA).sub (small b boundB)
    rw [sub_zero] at z
    apply z.congr'
    filter_upwards [hy] with y h
    exact congrArg (fun t : B => t v) (difference x y hx h).symm
  have e (y : B) : cfc g y = cfc b y + cfc b y :=
    cfc_add y b b cb.continuousOn cb.continuousOn
  simp_rw [e]
  exact hb.add hb

private lemma transport {s t : Set B} {x : B} (hx : x ∈ @closure _ (sot H) s)
    (f : B → B) (hm : Set.MapsTo f s t)
    (hc : ∀ l : Filter B, (∀ᶠ y in l, y ∈ s) → Tendsto id l (@nhds _ (sot H) x) →
      Tendsto f l (@nhds _ (sot H) (f x))) :
    f x ∈ @closure _ (sot H) t := by
  let : TopologicalSpace B := sot H
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact mem_closure_of_tendsto (b := 𝓝[s] x) (hc (𝓝[s] x) eventually_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds)) (eventually_mem_nhdsWithin.mono hm)

theorem selfAdjointDensity : Spec.selfAdjoint.{u} := by
  intro H _ _ _ A hA T ht hs hn
  have hj : cfc j T ∈ Set.centralizer (Set.centralizer (A : Set (Operator H))) := by
    intro m hm
    exact ((show Commute T m from (ht m hm).symm).cfc_real j).symm.eq
  have h := unrestricted A _ hj (cfc_predicate j T)
  rw [← rightInverse T hs hn]
  refine transport h (fun y => cfc g y) ?_ ?_
  · intro y hy
    exact ⟨cfc_mem (s := A) (𝕜' := ℂ) g hy.1, cfc_predicate g y, boundG y⟩
  · intro l hy hl
    exact transform _ (cfc_predicate j T) l (hy.mono fun _ h => h.2) hl

theorem positiveDensity : Spec.positive.{u} := by
  intro H _ _ _ A hA T ht hp hn
  have hpos : 0 ≤ T := by
    obtain ⟨z, hz⟩ := (IndexGeometry.AN10.C02.Positivity.starSquare _ T).mp hp
    rw [hz]
    exact star_mul_self_nonneg _
  let x := CFC.sqrt T
  have hx : IsSelfAdjoint x := (CFC.sqrt_nonneg T).isSelfAdjoint
  have he : x * x = T := CFC.sqrt_mul_sqrt_self T hpos
  have hm : x ∈ Set.centralizer (Set.centralizer (A : Set (Operator H))) := by
    unfold x
    rw [CFC.sqrt_eq_cfc]
    intro m h
    exact ((show Commute T m from (ht m h).symm).cfc_nnreal NNReal.sqrt).symm.eq
  have hb : ‖x‖ ≤ 1 := by
    have e := CStarRing.norm_star_mul_self (x := x)
    rw [hx.star_eq, he] at e
    nlinarith
  have h := selfAdjointDensity H A hA x hm hx hb
  rw [← he]
  refine transport h (fun y => y * y) ?_ ?_
  · intro y hy
    exact ⟨A.mul_mem hy.1 hy.1,
      (IndexGeometry.AN10.C02.Positivity.selfAdjointSquare _ _).mpr ⟨y, hy.2.1, rfl⟩,
      (norm_mul_le y y).trans (mul_le_one₀ hy.2.2 (norm_nonneg _) hy.2.2)⟩
  · intro l hy hl
    have bnd : ∀ᶠ y in l, ‖id y‖ ≤ 1 := hy.mono fun _ h => h.2.2
    exact ((boundedConvergence H _ l id x 1 bnd).2.2.2 id x 1 bnd).1 hl hl

end IndexGeometry.AN10.KaplanskySelf
