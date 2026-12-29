import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerDiagonalPsi

noncomputable section
open Module Topology Filter TopologicalSpace MeasureTheory
namespace JointExpansions.AN19.Bolker.DiagonalPsi
open Mixed
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
variable {n N : ℕ}
def diagonal (D : (E (n+n)) ≃L[ℝ] (E n × E n)) : Set (Cot (E (n+n))) :=
  {q | ∃ (x : E n) (ξ : E n →L[ℝ] ℝ),
    q = (D.symm (x,x), (ξ.coprod (-ξ)).comp D.toContinuousLinearMap)}

def partialTransform (k : E n × E n → ℂ) (w : E n × E n) :=
  ∫ y, Complex.exp (Complex.I * (dot (y-w.1) w.2 : ℂ)) * k (w.1,y)

def liftBase (D : E (n+n) ≃L[ℝ] (E n × E n)) (q : E (n+n) × E N) := (D q.1,q.2)

def PartialExpansion (m : ℝ) (k : ℝ → E n × E n → ℂ) : Prop :=
  (∀ X : Set (E n), IsCompact X → ∃ C d : ℝ, 0 ≤ C ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ ξ, ‖partialTransform (k ε) (x,ξ)‖ ≤ C * rho ξ ^ d) ∧
  ∃ b : Sym n, ClassicalSymbol Set.univ m b ∧
    ∀ w, Tendsto (fun ε => partialTransform (k ε) w) (𝓝[>] 0) (𝓝 (b w))

/-- The remaining single-phase stationary phase assertion. -/
def SinglePhase : Prop :=
  ∀ {n N l : ℕ} {m : ℝ} {S : Set ((E n × E n) × E N)}
    {φ : (E n × E n) × E N → ℝ} {a : (E n × E n) × E N → ℂ}
    {Γ : Set (Cot (E (n+n)))} {D : E (n+n) ≃L[ℝ] (E n × E n)},
    n ≤ l → MeasurePreserving D → Γ ⊆ diagonal D →
    Composition.NormalForm (liftBase D ⁻¹' S) (φ ∘ liftBase D) Γ (l-n)
      (a ∘ liftBase D) (m+m) →
    (∀ᶠ t in 𝓝 (0 : E N), ∀ z, a (z,t) = 0) →
    ∀ τ, FrequencyCutoff τ →
      PartialExpansion (2*m + ((l : ℝ)-n)/2) (phaseCutoffKernel φ a τ)

def embedY (D : E (n+n) ≃L[ℝ] E n × E n) (x : E n) (w : E n × E N) :=
  (D.symm (x,w.1),w.2)

def jointPhase (D : E (n+n) ≃L[ℝ] E n × E n) (φ : E (n+n) × E N → ℝ)
    (x : E n) (ξ : E n →L[ℝ] ℝ) (w : E n × E N) :=
  φ (embedY D x w) + ξ (w.1-x)


namespace Nonstationary
variable {P W : Type} [MeasureSpace W]
def osc (φ : P × W → ℝ) (r : ℝ) (q : P × W) := Complex.exp (Complex.I * r * φ q)

def integralPhase (φ : P × W → ℝ) (A : ℝ → P × W → ℂ) (r : ℝ) (p : P) :=
  ∫ w, osc φ r (p,w) * A r (p,w)


end Nonstationary
open Nonstationary
abbrev ShellParam (n : ℕ) := Cot (E n) × ℝ
abbrev ShellPoint (n N : ℕ) := ShellParam n × (E n × E N)

variable (D : E (n+n) ≃L[ℝ] E n × E n)
def shellMap (q : ShellPoint n N) := embedY D q.1.1.1 q.2
def shellPhase (φ : E (n+n) × E N → ℝ) (q : ShellPoint n N) :=
  jointPhase D φ q.1.1.1 q.1.1.2 q.2
def shellAmplitude (a : E (n+n) × E N → ℂ) (ψ τ : E N → ℂ) (r : ℝ) (q : ShellPoint n N) :=
  a ((shellMap D q).1, r • (shellMap D q).2) * (ψ q.2.2 * τ (q.1.2 • q.2.2))

def scaledParam (x η : E n) (r z : ℝ) : ShellParam n :=
  ((x,r⁻¹ • InnerProductSpace.toDual ℝ (E n) η),z)

def term (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ) (ψ τ : E N → ℂ)
    (ε : ℝ) (x η : E n) (j : ℕ) :=
  ((2:ℝ)^j)^N • integralPhase (shellPhase D φ) (shellAmplitude D a ψ τ) (2^j)
    (scaledParam x η (2^j) (ε*2^j))

def annulus (χ : E N → ℂ) (w : E N) := χ ((2:ℝ)⁻¹ • w) - χ w


def shellSymbol (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ)
    (χ τ : E N → ℂ) : Sym n :=
  fun w => phaseFactor (n+n) N * ∑' j, term D φ a (annulus χ) τ 0 w.1 w.2 j

def comparableIntegral (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ)
    (ψ : E N → ℂ) (R : ℝ) : Sym n :=
  fun p => phaseFactor (n+n) N * (R : ℂ)^N *
    ∫ w : E n × E N, Complex.exp (Complex.I * R *
      jointPhase D φ p.1 (InnerProductSpace.toDual ℝ (E n) p.2) w) *
        (a (D.symm (p.1,w.1), R • w.2) * ψ w.2)

def Expected.shell_limit : Prop :=
  ∀ {n N l : ℕ} {m : ℝ} {S : Set ((E n × E n) × E N)}
    {φ : (E n × E n) × E N → ℝ} {a : (E n × E n) × E N → ℂ}
    {Γ : Set (Cot (E (n+n)))} {D : E (n+n) ≃L[ℝ] (E n × E n)},
    n ≤ l → MeasurePreserving D → Γ ⊆ diagonal D →
    Composition.NormalForm (liftBase D ⁻¹' S) (φ ∘ liftBase D) Γ (l-n)
      (a ∘ liftBase D) (m+m) →
    (∀ᶠ t in 𝓝 (0 : E N), ∀ z, a (z,t) = 0) →
    ∀ τ, FrequencyCutoff τ →
      (∃ χ : E N → ℂ, FrequencyCutoff χ ∧ ∀ q, (a ∘ liftBase D) q * χ q.2 = 0) ∧
      ∀ χ : E N → ℂ, FrequencyCutoff χ → (∀ q, (a ∘ liftBase D) q * χ q.2 = 0) →
      (∀ x η, Summable (fun j => ‖term D (φ ∘ liftBase D) (a ∘ liftBase D)
        (annulus χ) τ 0 x η j‖)) ∧
      (∀ X : Set (E n), IsCompact X → ∃ C d : ℝ, 0 ≤ C ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ ξ,
          ‖partialTransform (phaseCutoffKernel φ a τ ε) (x,ξ)‖ ≤ C * rho ξ ^ d) ∧
      ∀ w, Tendsto (fun ε => partialTransform (phaseCutoffKernel φ a τ ε) w)
        (𝓝[>] 0) (𝓝 (shellSymbol D (φ ∘ liftBase D) (a ∘ liftBase D) χ τ w))

end JointExpansions.AN19.Bolker.DiagonalPsi
