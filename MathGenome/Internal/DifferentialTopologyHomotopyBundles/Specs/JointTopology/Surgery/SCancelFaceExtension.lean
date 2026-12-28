import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstPresentation

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Patching
open Set Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} (l : ι → E →L[ℝ] ℝ)

/-- Agreement on all signs, including the zero stratum. -/
def sameFaces (x y : E) : Prop :=
  ∀ i, (0 ≤ l i x ↔ 0 ≤ l i y) ∧ (l i x ≤ 0 ↔ l i y ≤ 0)

/-- Smooth extension of a face-preserving germ, relative to all stationary points. -/
def extendFacesType : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} {ι : Type} (l : ι → E →L[ℝ] ℝ) {f : E → E}
    (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) (hx : ∀ x ∈ K, ∀ i, l i x = 0)
    {V : Set E} (ho : IsOpen V) (hv : K ⊆ V) (hd : ContDiffOn ℝ ∞ f V)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ f x))
    (hf : ∀ x ∈ V, (∀ i, l i x = 0) → f x = x)
    (hc : ∀ x ∈ V, sameFaces l x (f x)),
    ∃ H : E ≃ₜ E, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧
      tsupport (fun x => H x - x) ⊆ U ∧ (∀ x, sameFaces l x (H x)) ∧
      (∀ x, f x = x → H x = x) ∧ ∀ x ∈ K, H =ᶠ[𝓝 x] f

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Patching
