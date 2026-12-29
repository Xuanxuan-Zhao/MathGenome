import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Filter FourVolumes.EQ02
open scoped Topology Matrix
noncomputable section
namespace Specs.FourVolumes.EQ02.D03_02

abbrev domain (E : Type) : Set (ℝ × E) := Ici 0 ×ˢ univ
def scalar (t x : ℝ) := -x / (1 + t)
def decay (s a t : ℝ) := (1 + s) * a / (1 + t)

def scalarExample : Prop :=
  StabilityReference (domain ℝ) scalar 0 ∧
  (∀ s ≥ 0, ∀ a, MaximalClassicalSolution (domain ℝ) scalar (Ici 0) (decay s a) ∧
    decay s a s = a ∧
    ∀ I x, ClassicalIVP (domain ℝ) scalar I x s a → EqOn x (decay s a) I) ∧
  UniformlyStable (domain ℝ) scalar ∧
  (∀ I x, MaximalClassicalSolution (domain ℝ) scalar I x →
    I = Ici 0 ∧ Tendsto x atTop (𝓝 0)) ∧
  ¬ UniformlyLocallyAttractive (domain ℝ) scalar

abbrev V := EuclideanSpace ℝ (Fin 2)
def A (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-2, t; 0, -2]
def U (t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (-2 * (t - s)) • !![1, (t^2 - s^2)/2; 0, 1]
def triangular (t : ℝ) (v : V) : V := WithLp.toLp 2 (A t *ᵥ v.ofLp)
def transfer (s : ℝ) (v : V) (t : ℝ) : V := WithLp.toLp 2 (U t s *ᵥ v.ofLp)

def triangularExample : Prop :=
  StabilityReference (domain V) triangular 0 ∧
  (∀ s ≥ 0, ∀ v, MaximalClassicalSolution (domain V) triangular (Ici 0) (transfer s v) ∧
    transfer s v s = v ∧
    ∀ I x, ClassicalIVP (domain V) triangular I x s v → EqOn x (transfer s v) I) ∧
  (∀ s ≥ 0, ∃ C > 0, ∀ r > 0, ExponentialEstimateAt (domain V) triangular s r C 1) ∧
  ¬ UniformlyStable (domain V) triangular

end Specs.FourVolumes.EQ02.D03_02
