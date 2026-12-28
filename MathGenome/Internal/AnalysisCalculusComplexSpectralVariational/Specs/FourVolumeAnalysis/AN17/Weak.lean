import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Existence.ReflexiveDirectMethod

open Filter VariationalNotes.Existence.Specs
open scoped Topology
universe u v
namespace FourVolumeAnalysis.AN17.Specs

def weakTendsto_iff : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type v} {l : Filter ι} (a : ι → X) (x : X),
    Tendsto (fun i => toWeakSpace ℝ X (a i)) l (𝓝 (toWeakSpace ℝ X x)) ↔
      ∀ f : X →L[ℝ] ℝ, Tendsto (fun i => f (a i)) l (𝓝 (f x))

def weakSequentiallyClosed_iff : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X),
    WeakSequentiallyClosed K ↔
      ∀ (a : ℕ → X) (x : X), (∀ n, a n ∈ K) →
        (∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (a n)) atTop (𝓝 (f x))) → x ∈ K

def weakClosed_iff : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X),
    @IsClosed X (weakTopology X) K ↔ IsClosed (toWeakSpace ℝ X '' K)

def weakCompact_iff : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X),
    @IsCompact X (weakTopology X) K ↔ IsCompact (toWeakSpace ℝ X '' K)

def weakSubsequence : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    IsReflexive X → ∀ a : ℕ → X, Bornology.IsBounded (Set.range a) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ x : X,
        Tendsto (fun n => toWeakSpace ℝ X (a (k n))) atTop (𝓝 (toWeakSpace ℝ X x))

def weakCompact_closedBall : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    IsReflexive X → ∀ (c : X) (r : ℝ),
      @IsCompact X (weakTopology X) (Metric.closedBall c r)

end FourVolumeAnalysis.AN17.Specs
