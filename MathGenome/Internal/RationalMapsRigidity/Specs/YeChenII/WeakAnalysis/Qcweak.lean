import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Change

open Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace YeChenII.QcweakSpec

open DiskSpec QcSpec CoefficientSpec

/-- The real differential determined by its columns in the basis `1, i`. -/
def weakDifferential (dx dy : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight dx + Complex.imCLM.smulRight dy

/-- Smoothness is required only on the source and target domains. -/
def SmoothPlaneCoordinate (T : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target

/-- A biholomorphic change of coordinates between open plane sets. -/
def ConformalPlaneCoordinate (T : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  DifferentiableOn ℂ T T.source ∧ DifferentiableOn ℂ T.symm T.target

def sourcePartial (T : OpenPartialHomeomorph ℂ ℂ) (dx dy : ℂ → ℂ) (e : ℂ) :
    ℂ → ℂ :=
  fun w => weakDifferential (dx (T.symm w)) (dy (T.symm w)) (fderiv ℝ T.symm w e)

def targetPartial (F g d : ℂ → ℂ) : ℂ → ℂ :=
  fun z => fderiv ℝ F (g z) (d z)

def planeJacobian (T : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖planeDz T z‖ ^ 2 - ‖planeDbar T z‖ ^ 2

def jacobian_eq_det_type : Prop :=
  ∀ (T : ℂ → ℂ) (z : ℂ), planeJacobian T z = (fderiv ℝ T z).det

def coordinate_null_sets_type : Prop :=
  ∀ (T : OpenPartialHomeomorph ℂ ℂ), SmoothPlaneCoordinate T →
    (planeArea.restrict T.source).map T ≪ planeArea.restrict T.target ∧
    (planeArea.restrict T.target).map T.symm ≪ planeArea.restrict T.source

def source_chain_rule_type : Prop :=
  ∀ (T : OpenPartialHomeomorph ℂ ℂ) {g dx dy : ℂ → ℂ}, SmoothPlaneCoordinate T →
    HasW12Derivatives T.source g dx dy →
    HasW12Derivatives T.target (g ∘ T.symm)
      (sourcePartial T dx dy 1) (sourcePartial T dx dy Complex.I)

def inverse_dbar_type : Prop :=
  ∀ (T : OpenPartialHomeomorph ℂ ℂ) {g dx dy : ℂ → ℂ}, SmoothPlaneCoordinate T →
    (∀ z ∈ T.source, 0 < planeJacobian T z) → HasW12Derivatives T.source g dx dy →
    ∃ dx' dy', HasW12Derivatives T.target (g ∘ T.symm) dx' dy' ∧
      ∀ᵐ z ∂planeArea.restrict T.source,
        wirtingerBar (dx' (T z)) (dy' (T z)) =
          (wirtingerBar (dx z) (dy z) * planeDz T z -
            wirtingerZ (dx z) (dy z) * planeDbar T z) / (planeJacobian T z : ℂ)

def target_chain_rule_type : Prop :=
  ∀ {U V : Set ℂ} {F g dx dy : ℂ → ℂ}, IsOpen V → MapsTo g U V →
    ContDiffOn ℝ ∞ F V → ContinuousOn g U → HasW12Derivatives U g dx dy →
    HasW12Derivatives U (F ∘ g) (targetPartial F g dx) (targetPartial F g dy)

def conformal_source_equation_type : Prop :=
  ∀ (T : OpenPartialHomeomorph ℂ ℂ) {β g : ℂ → ℂ}, ConformalPlaneCoordinate T →
    (PlaneWeakBeltrami T.target β g ↔
      PlaneWeakBeltrami T.source (planeBeltramiPull T β) (g ∘ T))

def conformal_target_equation_type : Prop :=
  ∀ (F : OpenPartialHomeomorph ℂ ℂ) {U : Set ℂ} {β g : ℂ → ℂ},
    ConformalPlaneCoordinate F → ContinuousOn g U → MapsTo g U F.source →
    (PlaneWeakBeltrami U β g ↔ PlaneWeakBeltrami U β (F ∘ g))

/-- This chart law also applies to locally integrable fields with an integrable
distributional `∂̄` derivative, as used for infinitesimal deformations. -/
def vector_dbar_type : Prop :=
  ∀ (T : OpenPartialHomeomorph ℂ ℂ) {X ν : ℂ → ℂ},
    ConformalPlaneCoordinate T → HasWeakDbar T.target X ν →
    HasWeakDbar T.source (planeVectorPull T X) (planeBeltramiPull T ν)

/-- The weight can be the square of a target metric density evaluated along the map. -/
def conformal_source_energy_type : Prop :=
  ∀ (T : OpenPartialHomeomorph ℂ ℂ) (dx dy : ℂ → ℂ) (ρ : ℂ → ℝ≥0∞),
    ConformalPlaneCoordinate T →
    (∫⁻ z in T.target, ρ z * ENNReal.ofReal (‖dx z‖ ^ 2 + ‖dy z‖ ^ 2) ∂planeArea) =
      ∫⁻ w in T.source, ρ (T w) * ENNReal.ofReal
        (‖sourcePartial T.symm dx dy 1 w‖ ^ 2 +
          ‖sourcePartial T.symm dx dy Complex.I w‖ ^ 2) ∂planeArea

/-- The spherical target metric cancels a conformal target chart transition.
The hypothesis on the densities is the usual line-element transformation. -/
def conformal_target_energy_type : Prop :=
  ∀ {U V : Set ℂ} {F g dx dy : ℂ → ℂ} {ρ σ : ℂ → ℝ}, IsOpen U → IsOpen V →
    MapsTo g U V → DifferentiableOn ℂ F V →
    (∀ z ∈ V, σ (F z) * ‖deriv F z‖ = ρ z) →
    (∫⁻ z in U, ENNReal.ofReal (ρ (g z) ^ 2 * (‖dx z‖ ^ 2 + ‖dy z‖ ^ 2)) ∂planeArea) =
      ∫⁻ z in U, ENNReal.ofReal (σ (F (g z)) ^ 2 *
        (‖targetPartial F g dx z‖ ^ 2 + ‖targetPartial F g dy z‖ ^ 2)) ∂planeArea

abbrev weakDifferential_type := ℂ → ℂ → ℂ →L[ℝ] ℂ
abbrev SmoothPlaneCoordinate_type := OpenPartialHomeomorph ℂ ℂ → Prop
abbrev ConformalPlaneCoordinate_type := OpenPartialHomeomorph ℂ ℂ → Prop
abbrev sourcePartial_type := OpenPartialHomeomorph ℂ ℂ → (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ → ℂ
abbrev targetPartial_type := (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ
abbrev planeJacobian_type := (ℂ → ℂ) → ℂ → ℝ

end YeChenII.QcweakSpec
