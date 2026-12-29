import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeakHalfTrace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevDensity

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace JointExpansions.AN19.Flat
variable {n : ℕ}

def massRoot (k : ℝ) (η : E n) := Real.sqrt (‖η‖^2 + k^2)
def massProfile (k : ℝ) (a : E n → ℂ) (t : ℝ) (η : E n) :=
  Real.exp (-massRoot k η * t) • a η
def massFlux (k : ℝ) (a : E n → ℂ) (η : E n) := massRoot k η • a η

def massForm (k : ℝ) (u : H1 n) (φ : E (n+1) → ℂ) :=
  (∑ i, ∫ x, u.val.2 i x * conj (coordDeriv i φ x) ∂volumeX n) +
  (k : ℂ)^2 * ∫ x, u.val.1 x * conj (φ x) ∂volumeX n

def massGreen (k : ℝ) (u : H1 n) (b : E n → ℂ) : Prop :=
  ∀ φ : E (n+1) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (tsupport φ ⊆ X n → massForm k u φ = 0) ∧
    Integrable (fun η => b η * conj (tangentialFourier φ η 0)) ∧
    massForm k u φ = ((2 * (Real.pi : ℂ))^n)⁻¹ *
      ∫ η, b η * conj (tangentialFourier φ η 0)

/-- Boundary data and flux are expressed in angular Fourier coordinates.
The continuous weighted curve gives the outward derivative in H^(-1/2). -/
def Expected.poissonMass : Prop :=
  ∀ (n : ℕ) (k : ℝ), 0 < k →
  ∃ T : ySpace n ≃L[ℂ] ySpace n, isYTransform T ∧
  ∀ (f : SobolevSpace n (1/2)) (a : E n → ℂ), isSobolevRepresentative (1/2) f.val a →
  ∃ (u : H1 n) (S : ℝ → ySpace n) (W N : ℝ → ySpace n),
    representsSlices u S ∧
    (∀ t, 0 ≤ t → ⇑(T (S t)) =ᵐ[volume] massProfile k a t) ∧
    ContinuousOn W (Set.Ici 0) ∧
    (∀ t, 0 ≤ t → ⇑(W t) =ᵐ[volume] sobolevWeight (1/2) (massProfile k a t)) ∧
    hasYTransform T (u.val.2 (Fin.last n)) (fun η t => -massProfile k (massFlux k a) t η) ∧
    ContinuousOn N (Set.Ici 0) ∧
    (∀ t, 0 ≤ t → ⇑(N t) =ᵐ[volume] sobolevWeight (-(1/2)) (massProfile k (massFlux k a) t)) ∧
    (∃ g : SobolevSpace n (-(1/2)), isSobolevRepresentative (-(1/2)) g.val (massFlux k a)) ∧
    massGreen k u (massFlux k a)

end JointExpansions.AN19.Flat
