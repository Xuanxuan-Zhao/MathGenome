import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorEvaluation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.PolarSeminorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_01

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN07.TensorEvaluation
open TensorEvaluationSpec D03_01

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]

theorem compactDisk [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [T2Space E]
    (hE : ExpandedFA.P1.LCS 𝕜 E) (p : Seminorm 𝕜 E) (hp : Continuous p) :
    CompactSpace (Disk p) := by
  let : TopologicalSpace (E →L[𝕜] 𝕜) := ExpandedFA.P1.Alaoglu.Spec.weakStarTopology 𝕜 E
  have hc : IsCompact (dualDisk p) :=
    (PolarSeminorm.diskProperties 𝕜 E hE p hp).2.2.2.1
  have ht : Continuous (StrongDual.toWeakDual : (E →L[𝕜] 𝕜) → WeakDual 𝕜 E) :=
    continuous_induced_dom
  have he : StrongDual.toWeakDual '' dualDisk p =
      {φ : WeakDual 𝕜 E | φ.toStrongDual ∈ dualDisk p} := by
    ext φ
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · exact fun h => ⟨φ.toStrongDual, h, rfl⟩
  exact isCompact_iff_compactSpace.mp (he ▸ hc.image ht :
    IsCompact {φ : WeakDual 𝕜 E | φ.toStrongDual ∈ dualDisk p})

variable (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)

theorem continuousEvaluation (u : E ⊗[𝕜] F) :
    Continuous fun z : Disk p × Disk q =>
      productEval z.1.val.toStrongDual z.2.val.toStrongDual u := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    exact ((WeakDual.eval_continuous x).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((WeakDual.eval_continuous y).comp (continuous_subtype_val.comp continuous_snd))
  | add u v hu hv =>
    simp only [map_add]
    exact hu.add hv

def evaluation : E ⊗[𝕜] F →ₗ[𝕜] C(Disk p × Disk q, 𝕜) where
  toFun u := ⟨_, continuousEvaluation p q u⟩
  map_add' u v := ContinuousMap.ext fun z =>
    map_add (productEval z.1.val.toStrongDual z.2.val.toStrongDual) u v
  map_smul' a u := ContinuousMap.ext fun z =>
    map_smul (productEval z.1.val.toStrongDual z.2.val.toStrongDual) a u

theorem norm_evaluation [CompactSpace (Disk p × Disk q)] (u : E ⊗[𝕜] F) :
    ‖evaluation p q u‖ = injective p q u := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  unfold iSup injective D03_01Spec.injectiveValue
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨⟨φ, ψ⟩, rfl⟩
    exact ⟨_, φ.property, _, ψ.property, rfl⟩
  · rintro ⟨φ, hφ, ψ, hψ, rfl⟩
    exact ⟨(⟨StrongDual.toWeakDual φ, hφ⟩, ⟨StrongDual.toWeakDual ψ, hψ⟩), rfl⟩

theorem representation : TensorEvaluationSpec.representation := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF p q hp hq
  let := compactDisk hE p hp
  let := compactDisk hF q hq
  exact ⟨inferInstance, inferInstance, evaluation p q, fun u =>
    ⟨fun _ => rfl, norm_evaluation p q u⟩⟩

theorem normDisk : TensorEvaluationSpec.normDisk := by
  intro 𝕜 E _ _ _
  ext f
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    exact f.opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]
      exact h x
  · intro h x
    exact (f.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h)

end JointAnalysis.AN07.TensorEvaluation
