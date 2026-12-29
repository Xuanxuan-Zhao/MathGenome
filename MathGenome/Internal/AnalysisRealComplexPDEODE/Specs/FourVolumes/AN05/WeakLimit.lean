import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Weighted

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Topology
namespace FourVolumes.AN05.WeakLimit

def Weak {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : ℕ → H) (y : H) :=
  ∀ L : H →L[ℝ] ℝ, Tendsto (fun i => L (x i)) atTop (𝓝 (L y))

variable {n q : ℕ}

open Classical in
def pack (μ : Measure (Cn n)) (f : Cn n → AntiFiber n q) : Lp (AntiFiber n q) 2 μ :=
  if h : MemLp f 2 μ then h.toLp f else 0

def LocWeak (D : Opens (Cn n)) (x : ℕ → Cn n → AntiFiber n q) (y : Cn n → AntiFiber n q) :=
  memLocalLp D 2 y ∧ ∀ K : Set (Cn n), IsCompact K → K ⊆ D →
    let μ := (lebesgueVolume n).restrict K
    (∀ᶠ i in atTop, MemLp (x i) 2 μ) ∧ Weak (fun i => pack μ (x i)) (pack μ y)

namespace Expected
set_option maxHeartbeats 400000

def extract : Prop := ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : ℕ → H) (C : ℝ), (∀ i, ‖x i‖ ≤ C) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ y, Weak (x ∘ s) y

def lower : Prop := ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℕ → H} {y : H}, Weak x y → ‖y‖ₑ ≤ liminf (fun i => ‖x i‖ₑ) atTop

def weighted : Prop := ∀ {n q : ℕ} (D : Opens (Cn n)) (φ : Cn n → ℝ),
    ContinuousOn φ D → ∀ (μ : Measure (Cn n)), μ = weightedMeasure D φ → ∀ (x : ℕ → Lp (AntiFiber n q) 2 μ) (C : ℝ), (∀ i, ‖x i‖ ≤ C) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ y : Lp (AntiFiber n q) 2 μ, Weak (H := Lp (AntiFiber n q) 2 μ) (fun i => x (s i)) y ∧
      ‖y‖ₑ ≤ liminf (fun i => ‖x (s i)‖ₑ) atTop ∧ LocWeak D (fun i => ⇑(x (s i))) ⇑y

def diagonal : Prop := ∀ {n q : ℕ} (D : Opens (Cn n)) (x : ℕ → Cn n → AntiFiber n q),
    (∀ K : Set (Cn n), IsCompact K → K ⊆ D → ∃ C : ℝ, ∀ᶠ i in atTop,
      MemLp (x i) 2 ((lebesgueVolume n).restrict K) ∧
      eLpNorm (x i) 2 ((lebesgueVolume n).restrict K) ≤ ENNReal.ofReal C) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ y, LocWeak D (x ∘ s) y

def energy : Prop := ∀ {n q : ℕ} {D : Opens (Cn n)} {x : ℕ → Cn n → AntiFiber n q}
    {y : Cn n → AntiFiber n q}, LocWeak D x y → ∀ K : Set (Cn n), IsCompact K → K ⊆ D →
    ∀ ρ : Cn n → ℝ, ContinuousOn ρ K →
    let μ := ((lebesgueVolume n).restrict K).withDensity (fun z => ENNReal.ofReal (ρ z))
    eLpNorm y 2 μ ^ 2 ≤ liminf (fun i => eLpNorm (x i) 2 μ ^ 2) atTop

/-- Test the equation after moving derivatives onto the test form.
The resulting vector test on K may be any square-integrable function. -/
def equation : Prop := ∀ {n q : ℕ} {D : Opens (Cn n)} {x : ℕ → Cn n → AntiFiber n q}
    {y : Cn n → AntiFiber n q}, LocWeak D x y →
    ∀ U : ℕ → Opens (Cn n), Monotone U → D = ⨆ i, U i →
    ∀ (K : Set (Cn n)), IsCompact K → K ⊆ D → ∀ (v : Cn n → AntiFiber n q),
    MemLp v 2 ((lebesgueVolume n).restrict K) → ∀ b : ℂ,
    (∀ᶠ i in atTop, K ⊆ U i → (∫ z in K, inner ℂ (v z) (x i z) ∂lebesgueVolume n) = b) →
    (∫ z in K, inner ℂ (v z) (y z) ∂lebesgueVolume n) = b

end Expected
end FourVolumes.AN05.WeakLimit
