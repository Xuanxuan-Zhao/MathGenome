import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_01

noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19

/-- Local embedded parametrization with smooth ambient coordinate functions. The left inverse makes the parametrization regular, and T is its tangent image. -/
def EmbeddedPatchAt : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → Set Z → Z → ℕ → Submodule ℝ Z → Prop :=
  fun {Z} _ _ S x d T =>
    ∃ (U : Set (E d)) (V : Set Z) (f : E d → Z) (g : Z → E d),
      IsOpen U ∧ IsOpen V ∧ x ∈ V ∧ x ∈ S ∧
      ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g V ∧
      f '' U = V ∩ S ∧ Set.LeftInvOn g f U ∧
      LinearMap.range (fderiv ℝ f (g x)).toLinearMap = T

def Expected.EmbeddedPatchAtType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → Set Z → Z → ℕ → Submodule ℝ Z → Prop

/-- Embedded half-dimensional cone in the punctured cotangent bundle, isotropic for dξ ∧ dz. -/
def ConicLagrangianPatch : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → [FiniteDimensional ℝ Z] → Set (Z × (Z →L[ℝ] ℝ)) → Prop :=
  fun {Z} _ _ _ Λ => ∀ p ∈ Λ, p.2 ≠ 0 ∧
    (∀ r : ℝ, 0 < r → (p.1, r • p.2) ∈ Λ) ∧
    ∃ T, EmbeddedPatchAt Λ p (Module.finrank ℝ Z) T ∧
      ∀ v ∈ T, ∀ w ∈ T, v.2 w.1 - w.2 v.1 = 0

def Expected.ConicLagrangianPatchType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → [FiniteDimensional ℝ Z] → Set (Z × (Z →L[ℝ] ℝ)) → Prop

/-- Full differential of the vector of frequency partials. -/
def phaseThetaDifferential : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → (Z × E N → ℝ) → Z × E N → ((Z × E N) →ₗ[ℝ] (Fin N → ℝ)) :=
  fun φ q => (fderiv ℝ (fun p j => phasePartial φ j p) q).toLinearMap

def Expected.phaseThetaDifferentialType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → (Z × E N → ℝ) → Z × E N → ((Z × E N) →ₗ[ℝ] (Fin N → ℝ))

/-- Clean phase of excess e onto Λ. The restricted differential P has image the entire target tangent space and kernel of dimension e. -/
def IsCleanPhase : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → [FiniteDimensional ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → ℕ → Set (Z × (Z →L[ℝ] ℝ)) → Prop :=
  fun {Z} _ _ _ {N} Ω φ e Λ =>
    let C := criticalSet Ω φ
    let d := Module.finrank ℝ Z
    IsPhase Ω φ ∧ e ≤ N ∧ phaseLift φ '' C = Λ ∧ ConicLagrangianPatch Λ ∧
    ∀ q ∈ C,
      let D := phaseThetaDifferential φ q
      let T := LinearMap.ker D
      let P := (fderiv ℝ (phaseLift φ) q).toLinearMap.comp T.subtype
      Module.finrank ℝ (LinearMap.range D) = N - e ∧
      EmbeddedPatchAt C q (d + e) T ∧
      EmbeddedPatchAt Λ (phaseLift φ q) d (LinearMap.range P) ∧
      Module.finrank ℝ (LinearMap.ker P) = e

def Expected.IsCleanPhaseType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → [FiniteDimensional ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → ℕ → Set (Z × (Z →L[ℝ] ℝ)) → Prop

/-- Critical points lying over a fixed cotangent point. -/
def stationaryFiber : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → (Z × (Z →L[ℝ] ℝ)) → Set (Z × E N) :=
  fun Ω φ p => criticalSet Ω φ ∩ phaseLift φ ⁻¹' {p}

def Expected.stationaryFiberType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → (Z × (Z →L[ℝ] ℝ)) → Set (Z × E N)

/-- Localized clean data for phase reduction. μ is the input amplitude order. -/
def localizedCleanPhase : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → [FiniteDimensional ℝ Z] → {N : ℕ} → Opens Z → Set (Z × E N) → (Z × E N → ℝ) → ℕ → Set (Z × (Z →L[ℝ] ℝ)) → ℝ → (Z × E N → ℂ) → Prop :=
  fun U Ω φ e Λ μ a =>
    Ω ⊆ (U : Set _) ×ˢ Set.univ ∧ IsCleanPhase Ω φ e Λ ∧
    classicalPhaseAmplitude U μ a ∧ angularLocalization Ω a ∧
    ∀ p ∈ Λ, IsCompact (stationaryFiber Ω φ p ∩ tsupport a)

def Expected.localizedCleanPhaseType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → [FiniteDimensional ℝ Z] → {N : ℕ} → Opens Z → Set (Z × E N) → (Z × E N → ℝ) → ℕ → Set (Z × (Z →L[ℝ] ℝ)) → ℝ → (Z × E N → ℂ) → Prop

end JointExpansions.AN19
