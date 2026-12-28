import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.WholeSobolev

noncomputable section
open MeasureTheory VariationalNotes.Sobolev
open scoped ENNReal
namespace FourVolumeAnalysis.AN17.LocalVanishing
open WholeSobolev

def q (d : ℕ) : ℝ≥0∞ := if d = 1 then ⊤ else if d = 2 then 4 else critical d
def s₀ (d : ℕ) : ℝ := 4 - 4 / (q d).toReal
abbrev Index (d : ℕ) := Fin d → ℤ
def tile {d : ℕ} (x : Domain d) : Index d := fun i => ⌊x i⌋
def cube {d : ℕ} (k : Index d) : Set (Domain d) := {x | tile x = k}
def offset {d : ℕ} (a : Fin d → Fin 3) : Index d := fun i => ((a i).val : ℤ) - 1
def triple {d : ℕ} (k : Index d) : Set (Domain d) :=
  ⋃ a : Fin d → Fin 3, cube (k + offset a)
def energy {d : ℕ} (u : Space d) (x : Domain d) : ℝ :=
  ‖scalar d u x‖ ^ 2 + ‖grad d u x‖ ^ 2
def mass {d : ℕ} (R : ℝ) (u : Space d) : ℝ :=
  ⨆ y : Domain d, ∫ x in Metric.ball y R, ‖scalar d u x‖ ^ 2
def localNorm {d : ℕ} (u : Space d) (k : Index d) (p : ℝ≥0∞) : ℝ :=
  (eLpNorm (scalar d u) p (volume.restrict (cube k))).toReal

namespace Spec

def CubeBound : Prop :=
  ∀ d, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d) (k : Index d),
    MemLp (scalar d u) (q d) (volume.restrict (cube k)) ∧
    localNorm u k (q d) ^ 2 ≤ C * ∫ x in triple k, energy u x

def Interpolate : Prop :=
  ∀ d, 1 ≤ d → ∀ (u : Space d) (k : Index d),
    MemLp (scalar d u) (ENNReal.ofReal (s₀ d)) (volume.restrict (cube k)) ∧
    localNorm u k (ENNReal.ofReal (s₀ d)) ^ s₀ d ≤
      localNorm u k 2 ^ (s₀ d - 2) * localNorm u k (q d) ^ 2

def PowerBound : Prop :=
  ∀ d, 1 ≤ d → ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ u : Space d,
    MemLp (scalar d u) (ENNReal.ofReal (s₀ d)) volume ∧
    (eLpNorm (scalar d u) (ENNReal.ofReal (s₀ d)) volume).toReal ^ s₀ d ≤
      C * mass R u ^ ((s₀ d - 2) / 2) * ‖u‖ ^ 2

end Spec
end FourVolumeAnalysis.AN17.LocalVanishing
