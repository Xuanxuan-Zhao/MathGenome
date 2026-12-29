import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData

noncomputable section
open MeasureTheory
namespace A056.MinimizerData

abbrev CompactChange : ∀ {N : ℕ}, Set (E N) → Set (E N) → Set (E N) → Prop :=
  @A056.CompactChange

abbrev MinimizesPerimeter : ∀ {N : ℕ}, Set (E N) → Set (E N) → Prop :=
  @A056.MinimizesPerimeter

abbrev GloballyMinimizesPerimeter : ∀ {N : ℕ}, Set (E N) → Prop :=
  @A056.GloballyMinimizesPerimeter

abbrev IsUnitBoundary : ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Set (E N) → Prop :=
  @A056.Varifold.IsUnitBoundary

abbrev IsSmoothSupportPoint : ∀ {N : ℕ} {U : Set (E N)}, ℕ → Measure U → U → Prop :=
  @A056.IsSmoothSupportPoint

abbrev IsSetCone : ∀ {N : ℕ}, Set (E N) → Prop :=
  @A056.IsSetCone

end A056.MinimizerData
