import MathGenome.Internal.SingleVariableAnalysis.Specs.SingleVariableAnalysis.Ch15.RsDensity

/-! R057-D03-239. Bounded integrands in the smooth mesh estimate. -/
namespace Specs.NotesR057.D03.U239
open Set SingleVariableAnalysis.Ch08.Partitions SingleVariableAnalysis.Ch15
open _root_.SingleVariableAnalysis.Riemann

def boundedComparison : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ), a ≤ b → ∀ (f : ℝ → E) (α g : ℝ → ℝ),
    BddAbove ((fun x => ‖f x‖) '' Icc a b) →
    (∀ x ∈ Icc a b, HasDerivWithinAt α (g x) (Icc a b) x) →
    ContinuousOn g (Icc a b) →
    ∀ (P : PartitionData a b) (t : taggingValue P),
    ‖RsSums.sumValue P t f α - sumValue P t (fun x => g x • f x)‖ ≤
      RsExistence.supNorm a b f * RsDensity.derivativeModulus a b g (meshValue P) * (b - a)

def singletonSums : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ℝ → E) (α g : ℝ → ℝ) (P : PartitionData a a) (t : taggingValue P),
    P.n = 0 ∧ RsSums.sumValue P t f α = 0 ∧ sumValue P t (fun x => g x • f x) = 0

def rationalExample : Prop :=
  let f := (range ((↑) : ℚ → ℝ)).indicator (fun _ => (1 : ℝ))
  ∀ a b : ℝ, a < b →
    BddAbove ((fun x => ‖f x‖) '' Icc a b) ∧
    ∀ x ∈ Icc a b, ¬ ContinuousWithinAt f (Icc a b) x

end Specs.NotesR057.D03.U239
