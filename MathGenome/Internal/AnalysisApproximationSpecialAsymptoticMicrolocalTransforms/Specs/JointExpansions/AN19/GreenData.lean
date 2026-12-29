import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! AN19 D04. Operators are specified by graphs and realization predicates.
Existence of bounded realizations is a separate analytic theorem. -/
noncomputable section
open MeasureTheory
namespace JointExpansions.AN19

def greenKernel : ℂ → E 3 → ℂ :=
  fun k z => Complex.exp (Complex.I * k * (‖z‖ : ℂ)) / (4 * Real.pi * (‖z‖ : ℂ))

def Expected.greenKernelType := ℂ → E 3 → ℂ

abbrev spaceL2 : Type :=
  Lp ℂ 2 (volume : Measure (E 3))

def Expected.spaceL2Type := Type

abbrev restrictedL2 : Set (E 3) → Type :=
  fun B => Lp ℂ 2 ((volume : Measure (E 3)).restrict B)

def Expected.restrictedL2Type := Set (E 3) → Type

def greenIntegral : Measure (E 3) → ℂ → (E 3 → ℂ) → E 3 → ℂ :=
  fun μ k f x => ∫ y, greenKernel k (x - y) * f y ∂μ

def Expected.greenIntegralType := Measure (E 3) → ℂ → (E 3 → ℂ) → E 3 → ℂ

/-- Both variables use restricted volume. In particular B can be any ball,
with arbitrary center and radius. Include convergence in the realization. -/
def isRestrictedGreen : (B : Set (E 3)) → ℂ → (restrictedL2 B →L[ℂ] restrictedL2 B) → Prop :=
  fun B k K => ∀ f : restrictedL2 B, ∀ᵐ x ∂volume.restrict B,
    Integrable (fun y => greenKernel k (x - y) * f y) (volume.restrict B) ∧
    K f x = greenIntegral (volume.restrict B) k f x

def Expected.isRestrictedGreenType := (B : Set (E 3)) → ℂ → (restrictedL2 B →L[ℂ] restrictedL2 B) → Prop

def inSchrodingerDomain : spaceL2 → Prop :=
  fun u => ∃ T : Tempered 3, memSobolev 2 T ∧
    ∀ φ : SchwartzTests 3, T φ = testPairing u φ

def Expected.inSchrodingerDomainType := spaceL2 → Prop

/-- Graph of −Δ + V − k² for bounded potentials. With bilinear tests,
the transpose of Dⱼ² is Dⱼ². Setting k = 0 gives the unshifted graph. -/
def schrodingerGraph : (E 3 → ℂ) → ℂ → spaceL2 → spaceL2 → Prop :=
  fun V k u f => inSchrodingerDomain u ∧ ∀ φ : SchwartzTests 3,
    testPairing f φ = testPairing u (fun x =>
      (∑ j : Fin 3, D j (D j φ) x) + (V x - k ^ 2) * φ x)

def Expected.schrodingerGraphType := (E 3 → ℂ) → ℂ → spaceL2 → spaceL2 → Prop

def isSchrodingerInverse : (E 3 → ℂ) → ℂ → (spaceL2 →L[ℂ] spaceL2) → Prop :=
  fun V k R => ∀ f u : spaceL2, schrodingerGraph V k u f ↔ R f = u

def Expected.isSchrodingerInverseType := (E 3 → ℂ) → ℂ → (spaceL2 →L[ℂ] spaceL2) → Prop

def isFreeInverse : ℂ → (spaceL2 →L[ℂ] spaceL2) → Prop :=
  fun k R => 0 < k.im ∧ isSchrodingerInverse 0 k R

def Expected.isFreeInverseType := ℂ → (spaceL2 →L[ℂ] spaceL2) → Prop

def hasGreenKernel : ℂ → (spaceL2 →L[ℂ] spaceL2) → Prop :=
  fun k R => ∀ f : spaceL2, ∀ᵐ x ∂(volume : Measure (E 3)),
    Integrable (fun y => greenKernel k (x - y) * f y) volume ∧
    R f x = greenIntegral volume k f x

def Expected.hasGreenKernelType := ℂ → (spaceL2 →L[ℂ] spaceL2) → Prop

def Expected.greenKernelLocallyIntegrable : Prop :=
  ∀ k : ℂ, LocallyIntegrable (greenKernel k) (euclideanVolume 3)

end JointExpansions.AN19
