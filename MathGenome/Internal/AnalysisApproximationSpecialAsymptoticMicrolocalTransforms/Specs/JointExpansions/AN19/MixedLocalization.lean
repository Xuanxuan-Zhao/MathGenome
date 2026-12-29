import Mathlib.Analysis.Calculus.ContDiff.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MixedCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseShells

noncomputable section
set_option synthInstance.maxSize 4096
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Mixed.Localization

variable {d N : ℕ} (I J : Submodule ℝ (E d))
abbrev Variables (N : ℕ) := J × E N
abbrev Patch (N : ℕ) := (Coord I J × Variables J N) × ℝ

def point (p : Coord I J) (u : Variables J N) : E d × E N :=
  ((p.1 : E d) + (u.1 : E d),u.2)

/-- t = L/(L+R) compactifies the ratio of the input shell L to the
output scale R. The output covector is R times p.2. -/
def reduced (φ : E d × E N → ℝ) (S : Coord I J → ℝ)
    (t : ℝ) (p : Coord I J) (u : Variables J N) :=
  t * φ (point I J p u) - (1-t) * (p.2 u.1 + S p)

/-- A smooth localizer includes the annular partition in ω, the base and mixed
cutoffs and, optionally, a cutoff away from the stationary fiber. Only its
restriction to 0 ≤ t ≤ 1 matters. -/
def Localized (Ω : Set (E d × E N)) (φ : E d × E N → ℝ)
    (W : Set (Coord I J)) (b : Patch I J N → ℂ) : Prop :=
  ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
  ∀ z ∈ tsupport b, z.2 ∈ Set.Icc (0 : ℝ) 1 →
    let q := point I J z.1.1 z.1.2
    q ∈ Ω ∧ z.1.1 ∈ W ∧ z.1.1.2 ≠ 0 ∧
    (q ∈ criticalSet Ω φ → (phaseLift φ q).2.comp J.subtypeL ≠ 0)

def Away (Ω : Set (E d × E N)) (φ : E d × E N → ℝ)
    (b : Patch I J N → ℂ) : Prop :=
  ∀ z ∈ tsupport b, z.2 ∈ Set.Ioo (0 : ℝ) 1 →
    let q := point I J z.1.1 z.1.2
    q ∈ criticalSet Ω φ →
      z.2 • (phaseLift φ q).2.comp J.subtypeL ≠ (1-z.2) • z.1.1.2

/-- Partial Fourier integral on θ=Lω after removing exp(i R S).
The common half-density normalization is left outside the integral.
ν is coordinate Lebesgue measure in y=z_J and ω. -/
def shell (ν : Measure (Variables J N)) (φ : E d × E N → ℝ)
    (a : E d × E N → ℂ) (S : Coord I J → ℝ) (b : Patch I J N → ℂ)
    (L R : ℝ) (p : Coord I J) : ℂ :=
  (L ^ N : ℝ) • ∫ u, Complex.exp (Complex.I * ((L+R : ℝ) : ℂ) *
    (reduced I J φ S (L/(L+R)) p u : ℂ)) *
      (a ((point I J p u).1,L • u.2) * b ((p,u),L/(L+R))) ∂ν

def jetNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (j : ℕ) (f : X → ℂ) (x : X) : ℝ :=
  ‖iteratedFDeriv ℝ j f x‖

def Expected : Prop :=
  ∀ {d N : ℕ} (I J : Submodule ℝ (E d)) (ν : Measure (Variables J N))
    [ν.IsAddHaarMeasure] {U : Opens (E d)} {Ω : Set (E d × E N)}
    {φ : E d × E N → ℝ} {a : E d × E N → ℂ} {μ : ℝ}
    {W : Set (Coord I J)} {S : Coord I J → ℝ} {b : Patch I J N → ℂ},
    IsPhase Ω φ → Ω ⊆ (U : Set (E d)) ×ˢ Set.univ → phaseSymbol U μ a →
    IsOpen W → ContDiffOn ℝ ∞ S W → Localized I J Ω φ W b →
    let F := shell I J ν φ a S b
    (∃ δ : ℝ, 0 < δ ∧ ∀ j M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ L R : ℝ, 1 ≤ L → 1 ≤ R → (L ≤ δ * R ∨ R ≤ δ * L ∨ Away I J Ω φ b) →
      ∀ p, jetNorm j (F L R) p ≤ C * ((L+R)^M)⁻¹) ∧
    (∀ R : ℝ, 1 ≤ R →
      ContDiff ℝ ∞ (fun p => ∑' n : ℕ, F (2^n) R p) ∧
      ∀ (j : ℕ) p, HasSum (fun n : ℕ => iteratedFDeriv ℝ j (F (2^n) R) p)
        (iteratedFDeriv ℝ j (fun x => ∑' n : ℕ, F (2^n) R x) p)) ∧
    (Away I J Ω φ b → ∀ j M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℝ, 1 ≤ R → ∀ p,
        jetNorm j (fun x => ∑' n : ℕ, F (2^n) R x) p ≤ C * (R^M)⁻¹)

end JointExpansions.AN19.Mixed.Localization
