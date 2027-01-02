import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Faithful
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Gns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.NormingState
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C03.Faithful
open IndexGeometry.AN10.Star.Spec States.Spec
open scoped InnerProductSpace CStarAlgebra ENNReal
open private classes from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Gns
universe u v

theorem norming : Spec.Norming.{u} := NormingState.exists_norming_state

theorem kernel : Spec.Kernel.{u,v} := by
  intro A _ f _ H _ _ _ π ξ hc hf
  constructor
  · intro a
    have test (b : A) : f (star b * star a * a * b) = 0 ↔ π a (π b ξ) = 0 := by
      rw [mul_assoc (star b * star a), ← star_mul, ← classes π ξ f hf,
        inner_self_eq_zero, map_mul]
      rfl
    simp only [test]
    constructor
    · intro h b
      simp [h]
    · intro h
      change DenseRange (fun b => π b ξ) at hc
      apply ContinuousLinearMap.ext
      exact fun x => congrFun (hc.equalizer (π a).continuous
        (0 : H →L[ℂ] H).continuous (funext h)) x
  · intro h a b hab
    apply sub_eq_zero.mp
    apply h.2
    rw [← classes π ξ f hf, map_sub, hab, sub_self]
    simp

section
variable {A : Type u} [NonUnitalCStarAlgebra A] {ι : Type u}
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  (π : ∀ i, Representation A (H i))

private def diagonal (a : A) : lp H 2 →L[ℂ] lp H 2 :=
  lp.mapCLM 2 (fun i => π i a) (norm_nonneg a)
    (fun i => NonUnitalStarAlgHom.norm_apply_le (π i) a)

@[simp] private lemma diagonal_apply (a : A) (x : lp H 2) (i : ι) :
    diagonal π a x i = π i a (x i) := rfl

private def directSum : Representation A (lp H 2) where
  toFun := diagonal π
  map_zero' := by ext x i; simp
  map_add' a b := by ext x i; simp
  map_mul' a b := by ext x i; simp
  map_smul' z a := by ext x i; simp
  map_star' a := by
    apply (ContinuousLinearMap.eq_adjoint_iff (diagonal π (star a)) (diagonal π a)).mpr
    intro x y
    simp only [lp.inner_eq_tsum, diagonal_apply]
    apply tsum_congr
    intro i
    rw [map_star]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _

private lemma onSingle [DecidableEq ι] (a : A) (i : ι) (x : H i) :
    directSum π a (lp.single 2 i x) = lp.single 2 i (π i a x) := by
  change diagonal π a _ = _
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

private lemma denseSum (ξ : ∀ i, H i) (hc : ∀ i, Cyclic A (H i) (π i) (ξ i)) :
    Nondegenerate A (lp H 2) (directSum π) := by
  classical
  let M := Submodule.span ℂ {y : lp H 2 | ∃ a x, directSum π a x = y}
  have hs (i : ι) (y : H i) : lp.single 2 i y ∈ M.topologicalClosure := by
    let L := lp.singleContinuousLinearMap ℂ H 2 i
    have hsub : Set.range (fun a => π i a (ξ i)) ⊆ L ⁻¹' (M : Set (lp H 2)) := by
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨a, lp.single 2 i (ξ i), onSingle π a i (ξ i)⟩
    have hcl := closure_minimal (show Set.range (fun a => π i a (ξ i)) ⊆
        L ⁻¹' closure (M : Set (lp H 2)) from fun z hz => subset_closure (hsub hz))
      (isClosed_closure.preimage L.continuous)
    exact hcl (hc i y)
  intro x
  change x ∈ M.topologicalClosure
  apply M.isClosed_topologicalClosure.mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
  exact Filter.Eventually.of_forall fun s => M.topologicalClosure.sum_mem fun i _ => hs i (x i)
end

theorem faithfulSum : Spec.Sum.{u} := by
  classical
  intro A _
  choose H n p c π ξ h using
    (fun i : stateSpace A => Gns.existence A i.val i.property.1)
  let := n
  let := p
  let := c
  have unit (i : stateSpace A) : ‖ξ i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [(h i).2.2.2.1, i.property.2, one_pow]
  refine ⟨H, n, p, c, π, ξ, directSum π,
    fun i => ⟨(h i).2.1, unit i, (h i).2.2.1⟩, fun _ _ _ => rfl, ?_,
    denseSum π ξ (fun i => (h i).2.1)⟩
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le (directSum π) a) ?_
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨f, hf, he⟩ := norming A a ha
  let i : stateSpace A := ⟨f, hf⟩
  have he' : i.val (star a * a) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact he
  have hn : ‖π i a (ξ i)‖ = ‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), (h i).2.2.2.2.1, he']
    exact Complex.ofReal_re _
  have hb := (directSum π a).le_opNorm (lp.single 2 i (ξ i))
  rw [onSingle, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), unit, mul_one, hn] at hb
  exact hb

end IndexGeometry.AN10.C03.Faithful
