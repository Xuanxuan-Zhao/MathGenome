import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.UniformRadius
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MixedGerm

noncomputable section
open Filter Topology Metric FourVolumes.EQ01.Series.Spec
namespace FourVolumes.EQ01.D01_06.Spec
abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Point (d : ℕ) := Option (Fin d) → ℝ
variable {d N : ℕ}

def place (t : ℝ) (x : Space d) : Point d := fun i => i.elim t x

def equation (q : Fin N → ℕ) (F : MixedRhs d q ℝ)
    (u : Point d → Fin N → ℝ) (y : Point d) : Prop :=
  ∀ i, (partialAt none)^[q i] (fun w => u w i) y =
    F (arguments (y none) (fun j => y (some j))
      (fun r => mixedPartial (jetIndex r) (fun w => u w r.1) y)) i

def traceData (q : Fin N → ℕ) (g : MixedData d q ℝ)
    (u : Point d → Fin N → ℝ) (x : Space d) : Prop :=
  ∀ j (l : Fin (q j)), (partialAt none)^[l.val] (fun w => u w j) (place 0 x) = g j l x

def glueType : Prop :=
  ∀ {d N : ℕ} (q : Fin N → ℕ) (F : MixedRhs d q ℝ) (g : MixedData d q ℝ)
    (S : Set (Space d)), IsOpen S → (∀ x ∈ S, MixedAnalytic q x F g) →
    ∃ (U : Set (Point d)) (u : Point d → Fin N → ℝ),
      IsOpen U ∧ AnalyticOnNhd ℝ u U ∧ (∀ y ∈ U, equation q F u y) ∧
      (∀ x ∈ S, place 0 x ∈ U ∧ traceData q g u x ∧
        ∀ v, MixedSolution q x F g v → SameGerm (place 0 x) v u) ∧
      ∀ K ⊆ S, IsCompact K → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ K, ∀ t : ℝ, |t| < δ → place t x ∈ U

def linearType : Prop := UniformRadius.Spec.uniformType

def datum (x : ℝ) := 1 + x^2
def pole (x : ℝ) := (datum x)⁻¹
def profile (t x : ℝ) := datum x / (1 - t * datum x)

def movingPoleType : Prop :=
  (∀ x, profile 0 x = datum x) ∧
  (∀ t x, t ≠ pole x →
    AnalyticAt ℝ (fun p : ℝ × ℝ => profile p.1 p.2) (t,x) ∧
    HasDerivAt (fun s => profile s x) (profile t x ^ 2) t) ∧
  (∀ x, 0 < pole x ∧ 1 - pole x * datum x = 0 ∧ datum x ≠ 0) ∧
  Tendsto pole atTop (𝓝 0) ∧
  ∀ δ : ℝ, 0 < δ → ¬ ∃ v : ℝ → ℝ → ℝ, (∀ x, v 0 x = datum x) ∧
    ∀ x, AnalyticOnNhd ℝ (fun t => v t x) (ball 0 δ) ∧
      ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt (fun s => v s x) (v t x ^ 2) t

end FourVolumes.EQ01.D01_06.Spec
