import MathGenome.Internal.RealAnalysis.D11.Ch18.RadonPredicates
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.RCLike.Basic

open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported ZeroAtInfty
universe u v

namespace JointAnalysis.AN03.Radon

theorem radon_iff :
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (μ : @Measure X (borel X)), D11.Ch18.isRadon μ ↔
    (∀ K, IsCompact K → μ K < ∞) ∧
    (∀ E, MeasurableSet[borel X] E →
      μ E = ⨅ (U : Set X) (_ : E ⊆ U) (_ : IsOpen U), μ U) ∧
    (∀ U, IsOpen U → μ U = ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsCompact K), μ K) := by
  intro X _ _ _ μ
  exact Iff.rfl

theorem cc_iff :
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : X → 𝕂),
    (∃ g : C_c(X, 𝕂), ⇑g = f) ↔ Continuous f ∧ IsCompact (closure {x | f x ≠ 0}) := by
  intro X _ 𝕂 _ f
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.continuous, g.hasCompactSupport⟩
  · rintro ⟨hf, hK⟩
    exact ⟨⟨⟨f, hf⟩, hK⟩, rfl⟩

theorem vanishes_iff :
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : X → 𝕂),
    Continuous f → (Tendsto f (cocompact X) (𝓝 0) ↔
      ∀ t : ℝ, 0 < t → IsCompact {x | t ≤ ‖f x‖}) := by
  intro X _ 𝕂 _ f hf
  rw [Metric.tendsto_nhds]
  simp only [dist_zero_right]
  constructor
  · intro h t ht
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp (h t ht)
    refine hK.of_isClosed_subset (isClosed_le continuous_const hf.norm) ?_
    intro x hx
    by_contra hne
    exact (not_lt_of_ge (show t ≤ ‖f x‖ from hx)) (hsub hne)
  · intro h t ht
    exact mem_cocompact.mpr ⟨_, h t ht, fun x hx => lt_of_not_ge (show ¬ t ≤ ‖f x‖ from hx)⟩

theorem c0_iff :
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : X → 𝕂),
    (∃ g : C₀(X, 𝕂), ⇑g = f) ↔ Continuous f ∧
      ∀ t : ℝ, 0 < t → IsCompact {x | t ≤ ‖f x‖} := by
  intro X _ 𝕂 _ f
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.continuous, (vanishes_iff g g.continuous).mp (zero_at_infty g)⟩
  · rintro ⟨hf, hK⟩
    exact ⟨⟨⟨f, hf⟩, (vanishes_iff f hf).mpr hK⟩, rfl⟩

theorem c0_complete :
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂], CompleteSpace C₀(X, 𝕂) := by
  intro X _ 𝕂 _
  infer_instance

theorem c0_norm :
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : C₀(X, 𝕂)),
    ‖f‖ = ⨆ x, ‖f x‖ := by
  intro X _ 𝕂 _ f
  exact BoundedContinuousFunction.norm_eq_iSup_norm f.toBCF

noncomputable def ccSupNorm {X : Type u} [TopologicalSpace X]
    {𝕂 : Type v} [RCLike 𝕂] (f : C_c(X, 𝕂)) : ℝ := ‖(f : C₀(X, 𝕂))‖

theorem cc_norm :
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : C_c(X, 𝕂)),
    ccSupNorm f = ⨆ x, ‖f x‖ := by
  intro X _ 𝕂 _ f
  exact c0_norm (f : C₀(X, 𝕂))

end JointAnalysis.AN03.Radon
