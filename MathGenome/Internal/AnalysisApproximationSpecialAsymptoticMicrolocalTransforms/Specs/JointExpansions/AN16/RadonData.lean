import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierData
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! AN16 C05-01 and AN19 D04-01. The applications use n ≥ 2.
Both Schwartz and continuous rapidly decreasing inputs use the same
integral formulas. The sphere retains both orientations. -/
noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ENNReal
namespace JointExpansions.AN16

abbrev Direction : ℕ → Type :=
  fun n => ↥(Metric.sphere (0 : E n) 1)

def Expected.DirectionType := ℕ → Type

def surfaceMeasure : (n : ℕ) → Measure (Direction n) :=
  fun n => (euclideanVolume n).toSphere

def Expected.surfaceMeasureType := (n : ℕ) → Measure (Direction n)

abbrev perp : {n : ℕ} → Direction n → Submodule ℝ (E n) :=
  fun v => (Submodule.span ℝ {(v : E _)}).orthogonal

def Expected.perpType := {n : ℕ} → Direction n → Submodule ℝ (E n)

def subspaceVolume : {n : ℕ} → (V : Submodule ℝ (E n)) → Measure V :=
  fun _ => volume

def Expected.subspaceVolumeType := {n : ℕ} → (V : Submodule ℝ (E n)) → Measure V

def offsetVolume : Measure ℝ :=
  volume

def Expected.offsetVolumeType := Measure ℝ

def R : {n : ℕ} → (E n → ℂ) → Direction n → ℝ → ℂ :=
  fun f ω s =>
    ∫ y : perp ω, f (s • (ω : E _) + y.val) ∂subspaceVolume (perp ω)

def Expected.RType := {n : ℕ} → (E n → ℂ) → Direction n → ℝ → ℂ

def X : {n : ℕ} → (E n → ℂ) → (v : Direction n) → perp v → ℂ :=
  fun f v y =>
    ∫ t : ℝ, f (y.val + t • (v : E _)) ∂offsetVolume

def Expected.XType := {n : ℕ} → (E n → ℂ) → (v : Direction n) → perp v → ℂ

def hyperplaneLIntegral : {n : ℕ} → (Direction n → ℝ → ℝ≥0∞) → ℝ≥0∞ :=
  fun {n} g =>
    ∫⁻ ω, (∫⁻ s, g ω s ∂offsetVolume) ∂surfaceMeasure n

def Expected.hyperplaneLIntegralType := {n : ℕ} → (Direction n → ℝ → ℝ≥0∞) → ℝ≥0∞

def lineLIntegral : {n : ℕ} → ((v : Direction n) → perp v → ℝ≥0∞) → ℝ≥0∞ :=
  fun {n} g =>
    ∫⁻ v, (∫⁻ y, g v y ∂subspaceVolume (perp v)) ∂surfaceMeasure n

def Expected.lineLIntegralType := {n : ℕ} → ((v : Direction n) → perp v → ℝ≥0∞) → ℝ≥0∞

def hyperplaneIntegral : {n : ℕ} → (Direction n → ℝ → ℂ) → ℂ :=
  fun {n} g =>
    ∫ ω, (∫ s, g ω s ∂offsetVolume) ∂surfaceMeasure n

def Expected.hyperplaneIntegralType := {n : ℕ} → (Direction n → ℝ → ℂ) → ℂ

def lineIntegral : {n : ℕ} → ((v : Direction n) → perp v → ℂ) → ℂ :=
  fun {n} g =>
    ∫ v, (∫ y, g v y ∂subspaceVolume (perp v)) ∂surfaceMeasure n

def Expected.lineIntegralType := {n : ℕ} → ((v : Direction n) → perp v → ℂ) → ℂ

end JointExpansions.AN16
