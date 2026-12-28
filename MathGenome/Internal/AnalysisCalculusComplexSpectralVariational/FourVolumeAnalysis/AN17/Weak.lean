import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Weak
import MathGenome.Internal.VariationalMethods.VariationalNotes.Existence.ReflexiveWeakCompactness

open Filter VariationalNotes.Existence.Specs
open scoped Topology
universe u v
namespace FourVolumeAnalysis.AN17
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem weakTendsto_iff {ι : Type v} {l : Filter ι} (a : ι → X) (x : X) :
    Tendsto (fun i => toWeakSpace ℝ X (a i)) l (𝓝 (toWeakSpace ℝ X x)) ↔
      ∀ f : X →L[ℝ] ℝ, Tendsto (fun i => f (a i)) l (𝓝 (f x)) := by
  have hi : Function.Injective (topDualPairing ℝ X).flip := by
    intro y z h
    apply (VariationalNotes.Existence.canonicalEvaluation_isometry X).injective
    exact ContinuousLinearMap.ext fun f => DFunLike.congr_fun h f
  exact WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ X).flip
    (f := fun i => toWeakSpace ℝ X (a i)) (x := toWeakSpace ℝ X x) hi

theorem weakSequentiallyClosed_iff (K : Set X) :
    WeakSequentiallyClosed K ↔
      ∀ (a : ℕ → X) (x : X), (∀ n, a n ∈ K) →
        (∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (a n)) atTop (𝓝 (f x))) → x ∈ K := by
  constructor
  · exact fun h a x ha ht => h a x ha ((weakTendsto_iff a x).2 ht)
  · exact fun h a x ha ht => h a x ha ((weakTendsto_iff a x).1 ht)

theorem weakClosed_iff (K : Set X) :
    @IsClosed X (weakTopology X) K ↔ IsClosed (toWeakSpace ℝ X '' K) := by
  suffices ∀ S : Set (WeakSpace ℝ X),
      @IsClosed _ (TopologicalSpace.induced id (instTopologicalSpaceWeakSpace ℝ X)) S ↔
        IsClosed (id '' S) from this K
  intro S
  rw [induced_id, Set.image_id]

theorem weakCompact_iff (K : Set X) :
    @IsCompact X (weakTopology X) K ↔ IsCompact (toWeakSpace ℝ X '' K) := by
  suffices ∀ S : Set (WeakSpace ℝ X),
      @IsCompact _ (TopologicalSpace.induced id (instTopologicalSpaceWeakSpace ℝ X)) S ↔
        IsCompact (id '' S) from this K
  intro S
  rw [induced_id, Set.image_id]

variable [CompleteSpace X]

theorem weakSubsequence (h : IsReflexive X) (a : ℕ → X)
    (ha : Bornology.IsBounded (Set.range a)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ x : X,
      Tendsto (fun n => toWeakSpace ℝ X (a (k n))) atTop (𝓝 (toWeakSpace ℝ X x)) :=
  VariationalNotes.Existence.reflexive_weak_subsequence X h a ha

theorem weakCompact_closedBall (h : IsReflexive X) (c : X) (r : ℝ) :
    @IsCompact X (weakTopology X) (Metric.closedBall c r) :=
  (weakCompact_iff _).2 (VariationalNotes.Existence.reflexive_closedBall_isWeaklyCompact X h c r)

end FourVolumeAnalysis.AN17
