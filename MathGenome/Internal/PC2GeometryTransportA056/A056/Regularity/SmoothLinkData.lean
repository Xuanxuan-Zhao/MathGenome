import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothLinkData

noncomputable section
open MeasureTheory
namespace A056.SmoothLinkData

-- Expose the same canonical geometric operations used by downstream Specs.

abbrev Embedded : ∀ {n : ℕ}, ℕ → Set (E n) → (E n → Submodule ℝ (E n)) → Prop :=
  @SmoothLink.Embedded

abbrev IsLink : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → Prop :=
  @SmoothLink.IsLink

abbrev Smooth : ∀ {n : ℕ}, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], Set (E n) → (E n → F) → Prop :=
  @SmoothLink.Smooth

abbrev TangentField : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → Prop :=
  @SmoothLink.TangentField

abbrev UnitNormal : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → Prop :=
  @SmoothLink.UnitNormal

abbrev LinkNormal : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → (E (m+1) → E (m+1)) → Prop :=
  @SmoothLink.LinkNormal

abbrev project : ∀ {n : ℕ}, (E n → Submodule ℝ (E n)) → E n → E n →L[ℝ] E n :=
  @SmoothLink.project

abbrev metric : ∀ {n : ℕ}, (E n → Submodule ℝ (E n)) → E n → E n → E n → ℝ :=
  @SmoothLink.metric

abbrev shape : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → E n → E n → E n :=
  @SmoothLink.shape

abbrev normalComponent : ∀ {n : ℕ}, Set (E n) → (E n → E n) → (E n → E n) → E n → E n → ℝ :=
  @SmoothLink.normalComponent

abbrev secondForm : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → E n → (Fin 2 → E n) → ℝ :=
  @SmoothLink.secondForm

abbrev connection : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → (E n → E n) → E n → E n :=
  @SmoothLink.connection

abbrev bracket : ∀ {n : ℕ}, Set (E n) → (E n → E n) → (E n → E n) → E n → E n :=
  @SmoothLink.bracket

abbrev curvature : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → (E n → E n) → (E n → E n) → E n → E n :=
  @SmoothLink.curvature

abbrev frame : ∀ {n : ℕ}, ∀ (T : E n → Submodule ℝ (E n)) (x : E n), Fin (Module.finrank ℝ (T x)) → E n :=
  @SmoothLink.frame

abbrev gradient : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → ℝ) → E n → E n :=
  @SmoothLink.gradient

abbrev IsTensor : ∀ {n k : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → Prop :=
  @SmoothLink.IsTensor

abbrev covariant : ∀ {n k : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → E n → (Fin (k+1) → E n) → ℝ :=
  @SmoothLink.covariant

abbrev laplacian : ∀ {n k : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → E n → (Fin k → E n) → ℝ :=
  @SmoothLink.laplacian

abbrev scalarLaplacian : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → ℝ) → E n → ℝ :=
  @SmoothLink.scalarLaplacian

abbrev tensorNorm : ∀ {n k : ℕ}, (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → E n → ℝ :=
  @SmoothLink.tensorNorm

abbrev linkArea : ∀ {m : ℕ}, Set (E (m+1)) → Measure (E (m+1)) :=
  @SmoothLink.linkArea

abbrev regularCone : ∀ {m : ℕ}, Set (E (m+1)) → Set (E (m+1)) :=
  @SmoothLink.regularCone

abbrev IsRegularCone : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → Prop :=
  @SmoothLink.IsRegularCone

abbrev coneMetric : ∀ {m : ℕ}, (E (m+1) → Submodule ℝ (E (m+1))) → E (m+1) → E (m+1) → E (m+1) → ℝ :=
  @SmoothLink.coneMetric

abbrev coneShape : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → (E (m+1) → E (m+1)) → E (m+1) → E (m+1) → E (m+1) :=
  @SmoothLink.coneShape

abbrev coneArea : ∀ {m : ℕ}, Set (E (m+1)) → Measure (E (m+1)) :=
  @SmoothLink.coneArea

abbrev linkIntegral : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → ℝ) → ℝ :=
  @SmoothLink.linkIntegral

abbrev coneIntegral : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → ℝ) → ℝ :=
  @SmoothLink.coneIntegral

end A056.SmoothLinkData
