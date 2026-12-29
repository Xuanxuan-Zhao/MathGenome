import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SpectralForms
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PeriodicFourier

noncomputable section
open MeasureTheory AN06.Fourier
open scoped ContDiff
namespace JointExpansions.AN19.Spectral.TorusEmbedding

variable {n : ℕ} (p : FormData n)
abbrev Jet := Space p × Grad p

def graph : Set (Jet p) := {z | formJet p z.1 z.2}

def smooth (L : ℝ) : Set (Jet p) := {z | ∃ φ : E n → ℂ,
  ContDiff ℝ ∞ φ ∧ periodicLift L φ ∧
  (∀ᵐ x ∂cellMeasure p, z.1 x = φ x) ∧
  ∀ j, ∀ᵐ x ∂cellMeasure p, z.2 j x = partialDeriv j φ x}

def shifted (c : ℝ) (z : Jet p) := energy p z.1 z.2 + c * ‖z.1‖ ^ 2

abbrev Basis := HilbertBasis (Frequency n) ℂ (Space p)

def wave (L : ℝ) (k : Frequency n) (x : E n) :=
  Complex.exp (Complex.I * ↑(∑ j, Periodic.freq L n k j * x j))

def modeJet (L : ℝ) (b : Basis p) (k : Frequency n) : Jet p :=
  (b k, fun j => (Complex.I * (Periodic.freq L n k j : ℂ)) • b k)

def squareFreq (L : ℝ) (k : Frequency n) := ∑ j, Periodic.freq L n k j ^ 2

def FourierGraph (L : ℝ) (b : Basis p) : Prop :=
  (∃ a : ℝ, 0 < a ∧ ∀ k, ∀ᵐ x ∂cellMeasure p, b k x = a * wave L k x) ∧
  ∀ z : Jet p, z ∈ graph p ↔ ∀ j k, inner ℂ (b k) (z.2 j) =
    Complex.I * (Periodic.freq L n k j : ℂ) * inner ℂ (b k) z.1

def Compact (L : ℝ) (b : Basis p) : Prop :=
  (∀ R : ℝ, 0 < R → ∃ s : Finset (Frequency n),
    (∀ k, k ∈ s ↔ squareFreq L k ≤ R^2) ∧
    ∀ z ∈ graph p, R^2 * ‖z.1 - ∑ k ∈ s, inner ℂ (b k) z.1 • b k‖^2 ≤
      ∑ j, ‖z.2 j‖^2) ∧
  ∀ M : ℝ, IsCompact (closure (Prod.fst '' {z ∈ graph p | ‖z‖ ≤ M}))

def Domain (L : ℝ) (b : Basis p) : Prop :=
  IsComplete (graph p) ∧ Dense (formDomain p) ∧
  (∀ u g r, formJet p u g → formJet p u r → g = r) ∧
  closure (smooth p L) = graph p ∧
  ∀ c : ℝ, (∃ B : ℝ, (∀ x ∈ p.region, |p.potential x| ≤ B) ∧ B + 1 < c) →
    (∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ z : Jet p,
      A * ‖z‖^2 ≤ shifted p c z ∧ shifted p c z ≤ D * ‖z‖^2) ∧
    ∀ z ∈ graph p, ∀ ε : ℝ, 0 < ε →
      ∃ w ∈ smooth p L, w ∈ Submodule.span ℂ (Set.range (modeJet p L b)) ∧
        shifted p c (z - w) < ε

def Expected.embedding : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (V : E n → ℝ) (hc : Continuous V) (hp : periodicLift L V),
    let P := torus hn L h hL hh V hc hp
    ∃ b : Basis P, FourierGraph P L b ∧ Domain P L b ∧ Compact P L b ∧
      ∀ v : ℝ, (∀ x, V x = v) → ∀ k,
        operatorGraph P (b k) (((v + h^2 * squareFreq L k : ℝ) : ℂ) • b k)

end JointExpansions.AN19.Spectral.TorusEmbedding
