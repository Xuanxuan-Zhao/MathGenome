import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.EpsRealization
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorEvaluation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_06
import Mathlib.Analysis.Normed.Module.WeakDual

open scoped TensorProduct
open UniformSpace
noncomputable section
namespace JointAnalysis.AN08.EpsRealization
open AN07 AN07.TensorTopologySpec AN07.D03_01Spec C06_01 EpsRealizationSpec

variable {𝕜 X Y U V : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]

theorem extendIsometry [CompleteSpace Y] (L : X →ₗᵢ[𝕜] Y) :
    ∃ T : Completion X →ₗᵢ[𝕜] Y, (∀ x : X, T x = L x) ∧
      Set.range T = closure (Set.range L) := by
  let j : X →ₗᵢ[𝕜] Completion X := Completion.toComplₗᵢ
  have hd : DenseRange j := Completion.denseRange_coe
  obtain ⟨S, he, _, _⟩ := C01_02.extension 𝕜 X (Completion X) Y j hd L.toContinuousLinearMap
  have hs (x : X) : S (j x) = L x := DFunLike.congr_fun he x
  have hn (z : Completion X) : ‖S z‖ = ‖z‖ := by
    refine hd.induction_on z (isClosed_eq S.continuous.norm continuous_norm) ?_
    intro x
    rw [hs, L.norm_map, j.norm_map]
  let T : Completion X →ₗᵢ[𝕜] Y := ⟨S.toLinearMap, hn⟩
  refine ⟨T, hs, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine hd.induction_on z (isClosed_closure.preimage T.continuous) ?_
    exact fun x => subset_closure ⟨x, (hs x).symm⟩
  · apply closure_minimal _ T.isometry.isClosedEmbedding.isClosed_range
    rintro _ ⟨x, rfl⟩
    exact ⟨j x, hs x⟩

theorem compactBall (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    CompactSpace (Ball 𝕜 X) := by
  change CompactSpace ↥(WeakDual.toStrongDual ⁻¹' dualDisk (normSeminorm 𝕜 X))
  rw [TensorEvaluation.normDisk 𝕜 X]
  exact isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : X →L[𝕜] 𝕜) 1)

theorem realization : EpsRealizationSpec.realization := by
  intro K E F _ _ _ _ _
  let := compactBall K E
  let := compactBall K F
  let L := TensorEvaluation.evaluation (normSeminorm K E) (normSeminorm K F)
  let I : Space false K E F →ₗᵢ[K] C(Ball K E × Ball K F, K) :=
    ⟨L, fun u => TensorEvaluation.norm_evaluation _ _ u⟩
  obtain ⟨T, ht, hr⟩ := extendIsometry I
  refine ⟨D03_02.tensorCore false K E F, D03_02.tensorTopology_eq false K E F,
    inferInstance, T, ?_, ?_⟩
  · intro u z
    exact DFunLike.congr_fun (ht u) z
  · refine hr.trans (congrArg closure ?_)
    change (↑(LinearMap.range L) : Set C(Ball K E × Ball K F, K)) = _
    apply congrArg (fun P : Submodule K C(Ball K E × Ball K F, K) => (P : Set C(Ball K E × Ball K F, K)))
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      induction u with
      | tmul x y => exact Submodule.subset_span ⟨x, y, fun _ => rfl⟩
      | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    · apply Submodule.span_le.mpr
      rintro f ⟨x, y, h⟩
      exact ⟨x ⊗ₜ[K] y, ContinuousMap.ext fun z => (h z).symm⟩

theorem map_le (A : X →ₗᵢ[𝕜] U) (B : Y →ₗᵢ[𝕜] V) (u : X ⊗[𝕜] Y) :
    epsNorm (TensorProduct.map A.toLinearMap B.toLinearMap u) ≤ epsNorm u := by
  have h := TensorMaps.map_le false A.toContinuousLinearMap B.toContinuousLinearMap
    (normSeminorm 𝕜 U) (normSeminorm 𝕜 V) u
  have ha : (normSeminorm 𝕜 U).comp A.toContinuousLinearMap.toLinearMap = normSeminorm 𝕜 X :=
    DFunLike.ext _ _ fun x => A.norm_map x
  have hb : (normSeminorm 𝕜 V).comp B.toContinuousLinearMap.toLinearMap = normSeminorm 𝕜 Y :=
    DFunLike.ext _ _ fun y => B.norm_map y
  rw [ha, hb] at h
  exact h

theorem map_eq (A : X →ₗᵢ[𝕜] U) (B : Y →ₗᵢ[𝕜] V) (u : X ⊗[𝕜] Y) :
    epsNorm (TensorProduct.map A.toLinearMap B.toLinearMap u) = epsNorm u := by
  refine le_antisymm (map_le A B u) ?_
  let M := LinearMap.range A.toLinearMap
  let N := LinearMap.range B.toLinearMap
  let a := A.equivRange
  let b := B.equivRange
  let v : M ⊗[𝕜] N := TensorProduct.map a.toLinearEquiv.toLinearMap b.toLinearEquiv.toLinearMap u
  have hi : TensorProduct.map M.subtype N.subtype v =
      TensorProduct.map A.toLinearMap B.toLinearMap u := by
    unfold v
    rw [TensorProduct.map_map]
    rfl
  have hr := D03_06.restriction M N (normSeminorm 𝕜 U) (normSeminorm 𝕜 V)
    continuous_norm continuous_norm v
  rw [hi] at hr
  refine le_trans ?_ hr.ge
  have H := map_le a.symm.toLinearIsometry b.symm.toLinearIsometry v
  have he : TensorProduct.map a.symm.toLinearIsometry.toLinearMap
      b.symm.toLinearIsometry.toLinearMap v = u := by
    unfold v
    clear H hr hi v
    induction u with
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
      change a.symm (a x) ⊗ₜ[𝕜] b.symm (b y) = _
      rw [a.symm_apply_apply, b.symm_apply_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [he] at H
  exact H

theorem inclusions : EpsRealizationSpec.inclusions := by
  intro K E F G H _ _ _ _ _ _ _ _ _ A B
  let L : Space false K E F →ₗᵢ[K] Space false K G H :=
    ⟨TensorProduct.map A.toLinearMap B.toLinearMap, fun u => map_eq A B u⟩
  obtain ⟨T, ht, _⟩ := extendIsometry ((inclusion false K G H).comp L)
  exact ⟨D03_02.tensorCore false K E F, D03_02.tensorTopology_eq false K E F,
    D03_02.tensorCore false K G H, D03_02.tensorTopology_eq false K G H, T, ht⟩

end JointAnalysis.AN08.EpsRealization
