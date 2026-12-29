import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfResolvent

noncomputable section
open MeasureTheory
open scoped FourierTransform
namespace JointExpansions.AN19.Flat.Green
open SobolevCore
variable {n : ℕ}

abbrev Transform (n : ℕ) := ySpace n ≃L[ℂ] ySpace n
abbrev Data (Y : Transform n) (j : ℕ) :=
  {g : ySpace n // Integrable (boundaryDensity j (Y g))}

def laplace (F : E n → ℝ → ℂ) (η : E n) : ℂ :=
  ∫ s, (Real.exp (-s * kappa η) : ℂ) * F η s ∂halfLine

def transfer (Y : Transform n) (A : L2 n → E n → ℝ → ℂ)
    (T : L2 n → ySpace n) : Prop :=
  ∀ f, hasYTransform Y f (A f) ∧ ⇑(Y (T f)) =ᵐ[volume] laplace (A f) ∧
    Integrable (boundaryDensity 1 (Y (T f))) ∧
    (∫ η, boundaryDensity 1 (Y (T f)) η) ≤ (2 * Real.pi)^n * ‖f‖^2 / 2

def truncated (q : L2 n → H2 n) : Prop :=
  ∃ (Q : Hilbert (n+1) →L[ℂ] Hilbert (n+1))
    (r : Hilbert (n+1) →L[ℂ] L2 n) (e : L2 n →L[ℂ] Hilbert (n+1)),
    (∀ f, ∀ᵐ ξ ∂volume, (𝓕 (Q f)) (frequencyScale (n+1) ξ) =
      HalfResolvent.symbol ξ * (𝓕 f) (frequencyScale (n+1) ξ)) ∧
    (∀ f, ⇑(r f) =ᵐ[volumeX n] ⇑f) ∧
    (∀ f, ⇑(e f) =ᵐ[volume] (X n).indicator ⇑f) ∧
    ∀ f, (q f).val.1.val.1 = r (Q (e f)) ∧ weakL (q f) = f

def traces (Y : Transform n) (d b : H2 n → ySpace n) : Prop :=
  ∀ u : H2 n,
    (∀ f, compactSmoothUpTo f → representsH2 u f →
      (⇑(d u) =ᵐ[volume] fun y => f (point y 0)) ∧ ⇑(b u) =ᵐ[volume] outward f) ∧
    traceBound 3 (Y (d u)) (h2Norm u ^ 2) ∧ traceBound 1 (Y (b u)) (h2Norm u ^ 2) ∧
    ∀ v, traceBound 3 (Y (d u - d v)) (graphDistSq2 u v) ∧
      traceBound 1 (Y (b u - b v)) (graphDistSq2 u v)

/-- The subtracted term is K M B Q₊. Its negative has kernel J. -/
def solves (Y : Transform n) (A : L2 n → E n → ℝ → ℂ)
    (q : L2 n → H2 n) (K : DirichletData Y → H2 n)
    (j : ℕ) (B : H2 n → ySpace n) (m : E n → ℂ) (J : E n → ℝ → ℝ → ℂ) : Prop :=
  ∃ (M : Data Y j → DirichletData Y) (h : ∀ u, Integrable (boundaryDensity j (Y (B u))))
    (C : ℝ) (S : L2 n → Data Y j → H2 n),
    (∀ g, ∀ᵐ η, Y (M g).val η = m η * Y g.val η) ∧
    ∀ f, let P := K (M ⟨B (q f), h (q f)⟩)
         hasYTransform Y (-P.val.1.val.1)
           (fun η t => ∫ s, J η t s * A f η s ∂halfLine) ∧
         ∀ g, (S f g).val.1.val.1 =
            (q f).val.1.val.1 - P.val.1.val.1 + (K (M g)).val.1.val.1 ∧
           weakL (S f g) = f ∧ B (S f g) = g.val ∧
           h2Norm (S f g)^2 ≤ C * (‖f‖^2 + ∫ η, boundaryDensity j (Y g.val) η)

def Expected.correction : Prop :=
  ∀ n : ℕ, ∃ (Y : Transform n) (A : L2 n → E n → ℝ → ℂ)
    (T : L2 n → ySpace n) (q : L2 n → H2 n) (d b : H2 n → ySpace n)
    (K : DirichletData Y → H2 n),
    isYTransform Y ∧ (∀ a, ‖Y a‖^2 = (2 * Real.pi)^n * ‖a‖^2) ∧
    transfer Y A T ∧ truncated q ∧ traces Y d b ∧
    (∀ g, hasYTransform Y (K g).val.1.val.1 (poissonProfile (Y g.val))) ∧
    (∀ f, ∀ᵐ η, Y (d (q f)) η = Y (T f) η / (2 * kappa η) ∧
      Y (b (q f)) η = -(Y (T f) η) / 2) ∧
    solves Y A q K 3 d (fun _ => 1)
      (fun η t s => -(Real.exp (-kappa η * (t+s)) : ℂ) / (2 * kappa η)) ∧
    ∀ β : ℝ, 0 ≤ β →
      solves Y A q K 1 (fun u => b u + (β : ℂ) • d u)
        (fun η => ((kappa η : ℂ) + β)⁻¹)
        (fun η t s => ((kappa η : ℂ) - β) / (kappa η + (β : ℂ)) *
          Real.exp (-kappa η * (t+s)) / (2 * kappa η))

end JointExpansions.AN19.Flat.Green
