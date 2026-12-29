import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData

noncomputable section
open scoped CompactlySupported
open MeasureTheory Filter Topology Set
namespace A056.BoundaryVarifoldLimitSpec

/-- Vague convergence on U, testing the relative measures directly on their
own domains. Every compact test in U may be extended by zero. -/
def limit : Prop :=
  ∀ {n m : ℕ} {U s : Set (E n)} {W t : ℕ → Set (E n)}
    {V : Varifold U m} {v : ∀ i, Varifold (W i) m},
    V.IsUnitBoundary s → (∀ i, (v i).IsUnitBoundary (t i)) →
    (∀ K : Set (E n), IsCompact K → K ⊆ U → ∀ᶠ i in atTop, K ⊆ W i) →
    TendstoL1Loc U (fun i => characteristic (t i)) (characteristic s) →
    (∀ f : C_c(E n, ℝ), tsupport f ⊆ U →
      Tendsto (fun i => ∫ x, f x.val ∂(v i).weight) atTop
        (𝓝 (∫ x, f x.val ∂V.weight))) →
    ∀ F : C_c(E n × G n m, ℝ), Prod.fst '' tsupport F ⊆ U →
      Tendsto (fun i => ∫ z, F (z.1.val, z.2) ∂(v i).val) atTop
        (𝓝 (∫ z, F (z.1.val, z.2) ∂V.val))

end A056.BoundaryVarifoldLimitSpec
