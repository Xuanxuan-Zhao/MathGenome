import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.ApproxInjectivity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.TensorFunctors
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PiLinearize
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_05
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN08.ApproxInjectivity
open AN07 AN07.TensorTopologySpec C06_01 PiLinearize TensorFunctors

variable {𝕜 X Z : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

private theorem product_extension (f : Z →L[𝕜] 𝕜) (g : X →L[𝕜] 𝕜) :
    ∃ L : Injective 𝕜 Z X →L[𝕜] 𝕜, ∀ z x,
      L (inclusion false 𝕜 Z X (z ⊗ₜ[𝕜] x)) = f z * g x := by
  let p := (normSeminorm 𝕜 𝕜).comp f.toLinearMap
  let q := (normSeminorm 𝕜 𝕜).comp g.toLinearMap
  let T : Space false 𝕜 Z X →ₗ[𝕜] 𝕜 := D03_01.productEval f g
  have bound (t : Space false 𝕜 Z X) :
      ‖T t‖ ≤ (‖f‖ + 1) * (‖g‖ + 1) * ‖t‖ := by
    refine (TensorEstimates.eval_le_injective p q (φ := f) (ψ := g)
      (fun _ => le_rfl) (fun _ => le_rfl) t).trans ?_
    apply TensorTopology.tensor_bound false p q (by positivity) (by positivity)
    · exact fun z => (f.le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · exact fun x => (g.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨L, he, _⟩ := C01_02.extension 𝕜 _ _ 𝕜 (inclusion false 𝕜 Z X)
    (dense_inclusion false 𝕜 Z X) (T.mkContinuous _ bound)
  exact ⟨L, fun z x => DFunLike.congr_fun he (z ⊗ₜ[𝕜] x)⟩

private theorem expansion (F : X →L[𝕜] X)
    (hF : FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap)) :
    ∃ (n : ℕ) (g : Fin n → X →L[𝕜] 𝕜) (y : Fin n → X),
      ∀ x, F x = ∑ i, g i x • y i := by
  let R := LinearMap.range F.toLinearMap
  let b := Module.finBasis 𝕜 R
  let T : X →L[𝕜] R := F.rangeRestrict
  refine ⟨_, fun i => ((b.coord i).toContinuousLinearMap).comp T, fun i => b i, ?_⟩
  intro x
  have he := congrArg R.subtype (b.sum_repr (T x))
  rw [map_sum] at he
  exact he.symm

private theorem map_embed (F : X →L[𝕜] X) (z : Z) (x : X) :
    TensorFunctors.map true (ContinuousLinearMap.id 𝕜 Z) F (embed (z ⊗ₜ[𝕜] x)) =
      embed (z ⊗ₜ[𝕜] F x) :=
  map_inclusion true (ContinuousLinearMap.id 𝕜 Z) F (z ⊗ₜ[𝕜] x)

theorem finite_rank_kernel (u : Projective 𝕜 Z X) (hu : comparison 𝕜 Z X u = 0)
    (F : X →L[𝕜] X) (hF : FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap)) :
    TensorFunctors.map true (ContinuousLinearMap.id 𝕜 Z) F u = 0 := by
  classical
  let M := TensorFunctors.map true (ContinuousLinearMap.id 𝕜 Z) F
  obtain ⟨f,hf,_⟩ := C04_01.normingTest 𝕜 _ (normSeminorm 𝕜 (Projective 𝕜 Z X))
    continuous_norm (M u)
  obtain ⟨n,g,y,hex⟩ := expansion F hF
  choose L hL using fun i => product_extension ((PiLinearize.restrict f).flip (y i)) (g i)
  have eq : f.comp M = (∑ i, L i).comp (comparison 𝕜 Z X) := by
    apply ext_tmul
    intro z x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    unfold M
    rw [map_embed, hex, TensorProduct.tmul_sum, map_sum, map_sum]
    change _ = (∑ i, L i) (comparison 𝕜 Z X (inclusion true 𝕜 Z X (z ⊗ₜ[𝕜] x)))
    rw [comparison_inclusion, sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hL, TensorProduct.tmul_smul, map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hz : f (M u) = 0 := by
    change f.comp M u = 0
    rw [eq, ContinuousLinearMap.comp_apply, hu, map_zero]
  change M u = 0
  exact norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp (hf.symm.trans hz))

theorem comparison_injective (h : HasApproximationProperty 𝕜 X) :
    Function.Injective (comparison 𝕜 Z X) := by
  suffices ∀ u, comparison 𝕜 Z X u = 0 → u = 0 by
    intro a b hab
    exact sub_eq_zero.mp (this (a - b) (by rw [map_sub, hab, sub_self]))
  intro u hu
  by_contra hne
  obtain ⟨z,x,hs,_,hz,hx⟩ := C06_04.exists_null_series 𝕜 Z X u
  change HasSum (fun i => embed (z i ⊗ₜ[𝕜] x i)) u at hs
  let C := ∑' i, ‖z i‖
  have hc : 0 < C + 1 := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => norm_nonneg _) one_pos
  let δ := ‖u‖ / (C + 1)
  have hd : 0 < δ := div_pos (norm_pos_iff.mpr hne) hc
  obtain ⟨F,hF,herr⟩ := (ExpandedFA.Compactness.hasApproximationProperty_iff_pointwise
    𝕜 X).mp h _ hx.isCompact_insert_range δ hd
  let M := TensorFunctors.map true (ContinuousLinearMap.id 𝕜 Z) F
  have hm : M u = 0 := finite_rank_kernel u hu F hF
  have bound : ‖u - M u‖ ≤ C * δ := by
    apply (hs.sub (M.hasSum hs)).norm_le_of_bounded (hz.hasSum.mul_right δ)
    intro i
    unfold M
    rw [map_embed, ← map_sub, ← TensorProduct.tmul_sub]
    refine (embed_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_sub_rev]
    exact (herr (x i) (Set.mem_insert_of_mem _ (Set.mem_range_self i))).le
  rw [hm, sub_zero] at bound
  have he : (C + 1) * δ = ‖u‖ := mul_div_cancel₀ _ hc.ne'
  linarith

theorem injectivity : ApproxInjectivitySpec.injectivity := by
  intro K E _ _ _ _ h G _ _ _
  exact ⟨fun b => D03_02.tensorCore b K G E, fun b => D03_02.tensorTopology_eq b K G E,
    comparison K G E, norm_comparison_le K G E, comparison_inclusion K G E,
    comparison_injective h⟩

end JointAnalysis.AN08.ApproxInjectivity
