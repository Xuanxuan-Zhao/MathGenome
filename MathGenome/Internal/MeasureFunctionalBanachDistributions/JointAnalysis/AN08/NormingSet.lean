import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NormingSet
import Mathlib.Analysis.Normed.Module.HahnBanach

open MeasureTheory
namespace JointAnalysis.AN08.NormingSet
universe u v w

variable {𝕜 : Type u} {X : Type v} {Y : Type w}
  [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

abbrev IsNorming (K : Set (WeakDual 𝕜 X)) : Prop := Spec.normingValue K

noncomputable abbrev evaluation (K : Set (WeakDual 𝕜 X)) : X →ₗ[𝕜] C(K, 𝕜) :=
  Spec.evaluationValue K

abbrev Dominates [CompleteSpace X] [CompleteSpace Y]
    (K : Set (WeakDual 𝕜 X)) [MeasurableSpace K] [BorelSpace K]
    (T : X →L[𝕜] Y) (p c : ℝ) (μ : Measure K) : Prop :=
  Spec.dominationValue K T p c μ

theorem norm_evaluation (K : Set (WeakDual 𝕜 X)) (h : IsNorming K) (x : X) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp h.2.1
    ‖evaluation K x‖ = ‖x‖ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp h.2.1
  exact (ContinuousMap.norm_eq_iSup_norm (evaluation K x)).trans (h.2.2.2 x).symm

theorem fullBall (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : IsNorming {φ : WeakDual 𝕜 X | ‖φ.toStrongDual‖ ≤ 1} := by
  let K := {φ : WeakDual 𝕜 X | ‖φ.toStrongDual‖ ≤ 1}
  have hz : (0 : WeakDual 𝕜 X) ∈ K := by simp [K]
  refine ⟨⟨0, hz⟩, ?_, fun _ h => h, ?_⟩
  · simpa [Metric.closedBall, Set.preimage] using
      WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1
  intro x
  have bound (φ : K) : ‖φ.val x‖ ≤ ‖x‖ := by
    exact (φ.val.toStrongDual.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) φ.property)
  obtain ⟨f, hf, hx⟩ := exists_dual_vector'' 𝕜 x
  let ψ : K := ⟨f.toWeakDual, hf⟩
  have : Nonempty K := ⟨ψ⟩
  apply le_antisymm _ (ciSup_le bound)
  have hb : BddAbove (Set.range fun φ : K => ‖φ.val x‖) :=
    ⟨‖x‖, by rintro _ ⟨φ, rfl⟩; exact bound φ⟩
  have he : ‖x‖ = ‖ψ.val x‖ := by
    change ‖x‖ = ‖f x‖
    rw [hx, RCLike.norm_ofReal, abs_norm]
  exact he.le.trans (le_ciSup hb ψ)

end JointAnalysis.AN08.NormingSet
