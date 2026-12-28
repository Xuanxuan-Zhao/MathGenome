import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Wirtinger
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Topology.UnitInterval

noncomputable section
open MeasureTheory

namespace FourVolumeAnalysis.AN04

/-- Local square integrability on an open set, using ordinary area. -/
def LocallyL2On (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ C : Set ℂ, IsCompact C → C ⊆ U → MemLp f 2 (volume.restrict C)

/-- Sobolev membership with specified x and y derivative representatives. -/
def HasWeakPartialsL2 (U : Set ℂ) (f p q : ℂ → ℂ) : Prop :=
  IsOpen U ∧ LocallyL2On U f ∧ LocallyL2On U p ∧ LocallyL2On U q ∧
  ∀ φ, IsPlaneTest U φ →
    planePairing U p φ = -planePairing U f (fun z => fderiv ℝ φ z 1) ∧
    planePairing U q φ = -planePairing U f (fun z => fderiv ℝ φ z Complex.I)

/-- W^{1,2}_loc(U,ℂ). Values outside U are immaterial. -/
def MemW12Loc (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ p q, HasWeakPartialsL2 U f p q

def weakWirtinger (p q : ℂ → ℂ) (z : ℂ) : ℂ :=
  (p z - Complex.I * q z) / 2

def weakDbar (p q : ℂ → ℂ) (z : ℂ) : ℂ :=
  (p z + Complex.I * q z) / 2

/-- The real differential with columns p and q in the basis (1,i). -/
def weakDifferential (p q : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (p z) + Complex.imCLM.smulRight (q z)

def weakJacobian (p q : ℂ → ℂ) (z : ℂ) : ℝ :=
  LinearMap.det (weakDifferential p q z).toLinearMap

/-- The ambient representative restricts to a homeomorphism of plane domains. -/
def IsPlaneHomeomorph (U V : Set ℂ) (f : ℂ → ℂ) : Prop :=
  IsOpen U ∧ IsConnected U ∧ IsOpen V ∧ IsConnected V ∧
  ∃ e : U ≃ₜ V, ∀ x : U, (e x : ℂ) = f x

/-- Winding +1 about zero via the change of a continuous logarithm.
No differentiability of the loop is required. -/
def WindsOncePositively (γ : unitInterval → ℂ) : Prop :=
  Continuous γ ∧ γ 0 = γ 1 ∧
  ∃ l : unitInterval → ℂ, Continuous l ∧ (∀ t, Complex.exp (l t) = γ t) ∧
    l 1 - l 0 = 2 * (Real.pi : ℂ) * Complex.I

/-- Positive local degree at every point, tested on small counterclockwise circles. -/
def PreservesPlaneOrientation (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ U, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    Metric.closedBall z r ⊆ U ∧
    WindsOncePositively (fun t =>
      f (z + (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ))) - f z)

def IsAnalyticQuasiconformal (K : ℝ) (U V : Set ℂ) (f : ℂ → ℂ) : Prop :=
  1 ≤ K ∧ IsPlaneHomeomorph U V f ∧ PreservesPlaneOrientation U f ∧
  ∃ p q, HasWeakPartialsL2 U f p q ∧
    ∀ᵐ z ∂volume.restrict U, ‖weakDifferential p q z‖ ^ 2 ≤ K * weakJacobian p q z

namespace Expected

def LocallyL2OnType := Set ℂ → (ℂ → ℂ) → Prop
def HasWeakPartialsL2Type := Set ℂ → (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop
def MemW12LocType := Set ℂ → (ℂ → ℂ) → Prop
def weakWirtingerType := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ
def weakDbarType := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ
def weakDifferentialType := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → (ℂ →L[ℝ] ℂ)
def weakJacobianType := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℝ
def IsPlaneHomeomorphType := Set ℂ → Set ℂ → (ℂ → ℂ) → Prop
def WindsOncePositivelyType := (unitInterval → ℂ) → Prop
def PreservesPlaneOrientationType := Set ℂ → (ℂ → ℂ) → Prop
def IsAnalyticQuasiconformalType := ℝ → Set ℂ → Set ℂ → (ℂ → ℂ) → Prop

end Expected
end FourVolumeAnalysis.AN04
