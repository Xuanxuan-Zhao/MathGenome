import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SBirthPolynomial
import Mathlib.Analysis.SpecialFunctions.Artanh

noncomputable section
namespace JointTopology.Birth
open SmoothManifolds.ModelData Set Filter Topology
variable {k l : ℕ}

def wave (b c t : ℝ) := b * Real.tanh (b * (t-c))

def velocity (b : ℝ) (z : Space k l) : Space k l :=
  ((2 : ℝ) • z.1, (-2 : ℝ) • z.2.1, b^2 - z.2.2^2)

def pairing (z v : Space k l) : ℝ :=
  (∑ i, z.1 i * v.1 i) + (∑ i, z.2.1 i * v.2.1 i) + z.2.2 * v.2.2

def Solves (b : ℝ) (γ : ℝ → Space k l) (t : ℝ) : Prop :=
  HasDerivAt (fun a => (γ a).1) ((2 : ℝ) • (γ t).1) t ∧
  HasDerivAt (fun a => (γ a).2.1) ((-2 : ℝ) • (γ t).2.1) t ∧
  HasDerivAt (fun a => (γ a).2.2) (b^2 - (γ t).2.2^2) t

def LocalLaw (R b : ℝ) (γ : ℝ → Space k l) : Prop :=
  Continuous γ ∧ ∀ t, ‖γ t‖ ≤ R → Solves b γ t

def Connects (F : Space k l → ℝ) (R b : ℝ) (γ : ℝ → Space k l) : Prop :=
  LocalLaw R b γ ∧ Tendsto γ atBot (𝓝 (axis (-b))) ∧
  Tendsto γ atTop (𝓝 (axis b)) ∧ Antitone (F ∘ γ)

/-- Stable and unstable patches along the open connecting segment, in linear
coordinates. The two coordinate planes are also their tangent spaces. -/
def Patches (k l : ℕ) (R b : ℝ) : Prop :=
  (∀ z : Space k l, ‖z‖ < R → |z.2.2| < b →
    ((z.2.1 = 0 ↔ ∃ γ : ℝ → Space k l, γ 0 = z ∧ Tendsto γ atBot (𝓝 (axis (-b))) ∧
      ∀ t ≤ 0, ‖γ t‖ < R ∧ Solves b γ t) ∧
     (z.1 = 0 ↔ ∃ γ : ℝ → Space k l, γ 0 = z ∧ Tendsto γ atTop (𝓝 (axis b)) ∧
      ∀ t ≥ 0, ‖γ t‖ < R ∧ Solves b γ t))) ∧
  ∀ v : Space k l, ∃ u w : Space k l, u.2.1 = 0 ∧ w.1 = 0 ∧ u + w = v

def orbitType : Prop :=
  ∀ {k l : ℕ} {χ : Space k l → ℝ} {r δ C : ℝ}, Model χ r δ C →
  ∃ R η D : ℝ, 0 < R ∧ R < r ∧ 0 < η ∧ η ≤ δ ∧ D < 0 ∧
  ∀ ε ∈ Ioo (0 : ℝ) η, ∀ s ∈ Ioc (0 : ℝ) 1,
    let b := Real.sqrt (ε*s)
    let F := family χ ε s
    0 < b ∧ b < R ∧ D < F (axis b) ∧
    (∀ z, ‖z‖ ≤ R → ∀ v, pairing (velocity b z) v = -fderiv ℝ F z v) ∧
    Patches k l R b ∧
    (∀ γ : ℝ → Space k l, LocalLaw R b γ → Tendsto γ atBot (𝓝 (axis (-b))) →
      ∀ T, R ≤ ‖γ T‖ → ∃ t ≤ T, ‖γ t‖ = R ∧ F (γ t) ≤ D) ∧
    ∀ γ : ℝ → Space k l, Connects F R b γ ↔ ∃ c : ℝ, γ = fun t => axis (wave b c t)
end JointTopology.Birth
