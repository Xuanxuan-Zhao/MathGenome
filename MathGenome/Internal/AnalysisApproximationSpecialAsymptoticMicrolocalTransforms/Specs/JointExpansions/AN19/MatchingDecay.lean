import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseShells

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace JointExpansions.AN19.MatchingDecay

abbrev Base (x w : ℕ) := E x × E w
abbrev Fiber (y n m : ℕ) := E y × E n × E m
abbrev Point (x w y n m : ℕ) := ℝ × Base x w × Fiber y n m

variable {x w y n m : ℕ}

def left (p : Point x w y n m) := ((p.2.1.1,p.2.2.1),p.2.2.2.1)
def right (p : Point x w y n m) := ((p.2.2.1,p.2.1.2),p.2.2.2.2)

structure Patch (x w y n m : ℕ) where
  U : Set (E x × E y)
  V : Set (E y × E w)
  Ω : Set ((E x × E y) × E n)
  Λ : Set ((E y × E w) × E m)
  φ : (E x × E y) × E n → ℝ
  ψ : (E y × E w) × E m → ℝ
  uOpen : IsOpen U
  vOpen : IsOpen V
  sub₁ : Ω ⊆ U ×ˢ univ
  sub₂ : Λ ⊆ V ×ˢ univ
  phase₁ : NondegeneratePhase Ω φ
  phase₂ : NondegeneratePhase Λ ψ

variable (P : Patch x w y n m)

def valid (p : Point x w y n m) := left p ∈ P.Ω ∧ right p ∈ P.Λ

def firstY (p : Point x w y n m) :=
  fderiv ℝ (fun z => P.φ ((p.2.1.1,z),p.2.2.2.1)) p.2.2.1
def secondY (p : Point x w y n m) :=
  fderiv ℝ (fun z => P.ψ ((z,p.2.1.2),p.2.2.2.2)) p.2.2.1

def localized (K : Set (Point x w y n m)) : Prop :=
  IsCompact K ∧ ∀ p ∈ K, p.1 ∈ Icc (0 : ℝ) 1 ∧ valid P p ∧
    (left p ∈ criticalSet P.Ω P.φ → firstY P p ≠ 0) ∧
    (right p ∈ criticalSet P.Λ P.ψ → secondY P p ≠ 0)

def combined (p : Point x w y n m) :=
  p.1 * P.φ (left p) + (1-p.1) * P.ψ (right p)

def gradient (p : Point x w y n m) :=
  fderiv ℝ (fun h => combined P (p.1,p.2.1,h)) p.2.2

def isMatch (p : Point x w y n m) : Prop :=
  left p ∈ criticalSet P.Ω P.φ ∧ right p ∈ criticalSet P.Λ P.ψ ∧
  p.1 • firstY P p + (1-p.1) • secondY P p = 0

def Expected.geometry : Prop :=
  ∀ {x w y n m} (P : Patch x w y n m) K, localized P K →
    (∃ W : Set (Point x w y n m), IsOpen W ∧ {p ∈ K | isMatch P p} ⊆ W ∧
      ∃ c : ℝ, 0 < c ∧ ∀ p ∈ W,
        c < p.1 ∧ c < 1-p.1 ∧
        c * (p.1 * ‖(left p).2‖) < (1-p.1) * ‖(right p).2‖ ∧
        c * ((1-p.1) * ‖(right p).2‖) < p.1 * ‖(left p).2‖) ∧
    (∀ W : Set (Point x w y n m), IsOpen W → {p ∈ K | isMatch P p} ⊆ W →
      ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K \ W, c ≤ ‖gradient P p‖)

-- The cutoff includes both annular profiles, spatial localization and the
-- complementary partition function in normalized variables.
def shell (a : (E x × E y) × E n → ℂ) (b : (E y × E w) × E m → ℂ)
    (χ : Point x w y n m → ℂ) (i : ℕ × ℕ) (z : Base x w) : ℂ :=
  let R := (2:ℝ)^i.1
  let S := (2:ℝ)^i.2
  (phaseFactor (x+y) n * phaseFactor (y+w) m * ↑(R^n * S^m)) *
    ∫ h : Fiber y n m,
      let p : Point x w y n m := (R/(R+S),z,h)
      Complex.exp (Complex.I * ↑(R+S) * ↑(combined P p)) *
        (χ p * a ((z.1,h.1),R • h.2.1) * b ((h.1,z.2),S • h.2.2))

def Expected.decay : Prop :=
  ∀ {x w y n m} (P : Patch x w y n m) (μ ν : ℝ) a b,
    phaseSymbol P.U μ a → phaseSymbol P.V ν b →
    ∀ χ : Point x w y n m → ℂ, ContDiff ℝ ∞ χ →
    let K := tsupport χ ∩ {p | p.1 ∈ Icc (0:ℝ) 1}
    localized P K → (∀ p ∈ K, ¬isMatch P p) →
    (∀ i, ContDiff ℝ ∞ (shell P a b χ i)) ∧
    (∀ j M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ × ℕ, ∀ z,
      ‖iteratedFDeriv ℝ j (shell P a b χ i) z‖ ≤ C * (((2:ℝ)^i.1 + 2^i.2)^M)⁻¹) ∧
    (∀ j : ℕ, ∃ B : ℕ × ℕ → ℝ, Summable B ∧ ∀ i z,
      ‖iteratedFDeriv ℝ j (shell P a b χ i) z‖ ≤ B i) ∧
    ContDiff ℝ ∞ (fun z => ∑' i, shell P a b χ i z)

end JointExpansions.AN19.MatchingDecay
