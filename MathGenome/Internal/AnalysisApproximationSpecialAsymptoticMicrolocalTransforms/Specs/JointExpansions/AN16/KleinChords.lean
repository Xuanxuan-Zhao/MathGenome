import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.KleinData
noncomputable section
open JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16.KleinChords

def Expected.positive : Prop :=
  ∀ (X : Hyperboloid) (V : ↥(hyperbolicTangent X)), V.val ≠ 0 → 0 < hyperbolicMetric X V V

def Expected.disk : Prop :=
  (∀ X, kleinProjection X ∈ kleinDisk ∧ kappaAmbient (kleinProjection X) = X.val) ∧
  (∀ x, kleinProjection (kappa x) = x.val) ∧
  ContDiff ℝ ∞ (kleinProjection ∘ upperGraph) ∧ ContDiffOn ℝ ∞ kappaAmbient kleinDisk

def Expected.normal : Prop :=
  ∀ (γ : ℝ → Hyperboloid) (t : ℝ),
    inducedDerivative γ (hyperbolicVelocity γ) t = 0 ↔
    ∃ a : ℝ, deriv (hyperbolicVelocity γ) t = a • (γ t).val

def Expected.solution : Prop :=
  ∀ (X : Hyperboloid) (V : Minkowski), V ∈ hyperbolicTangent X → lorentz V V = 1 →
  ∃ γ : ℝ → Hyperboloid, IsCompleteUnitGeodesic γ ∧ γ 0 = X ∧ hyperbolicVelocity γ 0 = V ∧
    (∀ t, (γ t).val = Real.cosh t • X.val + Real.sinh t • V) ∧
    ∀ δ, IsCompleteUnitGeodesic δ → δ 0 = X → hyperbolicVelocity δ 0 = V → δ = γ

def Expected.chords : Prop :=
  (∀ γ : CompleteUnitGeodesic, ∃ (w : Direction 2) (p : ℝ), |p| < 1 ∧
    Set.range γ.val = {X | dot X.val.2 w.val = p * X.val.1} ∧
    Set.BijOn kleinProjection (Set.range γ.val) {x ∈ kleinDisk | dot x w.val = p}) ∧
  (∀ (w : Direction 2) (p : ℝ), |p| < 1 → ∃ γ : CompleteUnitGeodesic,
    Set.range γ.val = {X | dot X.val.2 w.val = p * X.val.1} ∧
    Set.BijOn kleinProjection (Set.range γ.val) {x ∈ kleinDisk | dot x w.val = p})

end JointExpansions.AN16.KleinChords
