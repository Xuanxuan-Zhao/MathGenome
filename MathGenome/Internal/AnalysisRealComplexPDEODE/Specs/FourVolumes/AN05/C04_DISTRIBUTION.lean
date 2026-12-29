import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_REGULARIZATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_SUBMEAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Mollify

noncomputable section
open MeasureTheory TopologicalSpace Filter Set Laplacian
open scoped Topology
namespace FourVolumes.AN05.DistributionLevi
variable {n : ℕ} {U : Opens (Cn n)}

def Represents (D : Opens (Cn n)) (f : Cn n → ℝ) (u : Cn n → EReal) : Prop :=
  IsPlurisubharmonicOn D u ∧ u =ᵐ[(lebesgueVolume n).restrict D] fun z => ↑(f z)

def Admits (D : Opens (Cn n)) (f : Cn n → ℝ) : Prop := ∃ u, Represents D f u

/-- Four times the Levi distribution, using the two real directions of the complex line. -/
def lineTrace (T : ScalarDistribution U ℝ) (v : Cn n) : ScalarDistribution U ℝ :=
  distDeriv v (distDeriv v T) + distDeriv (Complex.I • v) (distDeriv (Complex.I • v) T)

def Positive (T : ScalarDistribution U ℝ) : Prop :=
  ∀ v : Cn n, ∀ φ : SmoothTest U ℝ, (∀ x, 0 ≤ φ x) → 0 ≤ lineTrace T v φ

def radius (j : ℕ) : ℝ := j / ((j : ℝ) + 1)
def discTerm (r : ℝ) (z : ℂ) : ℝ := (1 - r * ‖z‖ ^ 2)⁻¹

namespace Expected
def criterion : Prop :=
  ∀ {n : ℕ} (D : Opens (Cn n)) (f : Cn n → ℝ)
    (hf : LocallyIntegrableOn f D (lebesgueVolume n)),
    Admits D f ↔ Positive (regularDistribution D f hf)

def uniqueness : Prop :=
  ∀ {n : ℕ} {D : Opens (Cn n)} {f : Cn n → ℝ} {u w : Cn n → EReal},
    Represents D f u → Represents D f w → EqOn u w D

def cone : Prop :=
  ∀ {n : ℕ} (D : Opens (Cn n)), Admits D (fun _ => 0) ∧
    ∀ f g, Admits D f → Admits D g → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Admits D (fun z => a * f z + b * g z)

def closed : Prop :=
  ∀ {n : ℕ} {D : Opens (Cn n)} {ι : Type} {l : Filter ι} [l.NeBot]
    {f : ι → Cn n → ℝ} {g : Cn n → ℝ},
    (∀ᶠ i in l, Admits D (f i)) → tendstoLocalLp D 1 f l g → Admits D g

def discExample : Prop :=
  let B := Metric.ball (0 : ℂ) 1
  (∀ j : ℕ, let r := radius j
    (∃ M : ℝ, ∀ z ∈ B, |discTerm r z| ≤ M) ∧ IntegrableOn (discTerm r) B ∧
    IsSubharmonicOn B (fun z => ↑(discTerm r z)) ∧
    ∀ z ∈ B, Δ (discTerm r) z / 4 = r * (1 + r * ‖z‖ ^ 2) / (1 - r * ‖z‖ ^ 2)^3) ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ B →
    TendstoUniformlyOn (fun j => discTerm (radius j)) (discTerm 1) atTop K) ∧
  ¬ IntegrableOn (discTerm 1) B
end Expected
end FourVolumes.AN05.DistributionLevi
