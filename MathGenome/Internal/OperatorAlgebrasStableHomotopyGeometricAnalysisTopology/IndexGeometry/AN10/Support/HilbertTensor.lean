import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HilbertTensor
import Mathlib.Topology.MetricSpace.UniformConvergence

noncomputable section
namespace IndexGeometry.AN10.HilbertTensor
open UniformSpace Filter
open scoped TensorProduct Classical Topology InnerProductSpace
universe u v w

variable {K : Type u} {L : Type v}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {I : Type u}

theorem productInner : Spec.productInner.{u,v} := by
  intro K L _ _ _ _ x z y t
  simp [simple]

theorem norm_simple (x : K) (y : L) : ‖simple x y‖ = ‖x‖ * ‖y‖ := by
  simp [simple]

theorem amp_simple (X : K →L[ℂ] K) (x : K) (y : L) :
    amp L X (simple x y) = simple (X x) y := by
  unfold amp simple
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

theorem norm_amp_le (L : Type v) [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (X : K →L[ℂ] K) : ‖amp L X‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a =>
    rw [amp, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact ((X.rTensor L).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (X.norm_rTensor_le L) (norm_nonneg _))

theorem ampliation : Spec.ampliation.{u,v} := by
  intro K L _ _ _ _ X
  refine ⟨amp_simple X, norm_amp_le L X, fun h => le_antisymm (norm_amp_le L X) ?_⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : L)
  refine X.opNorm_le_bound (norm_nonneg (amp L X)) fun x => ?_
  have H := (amp L X).le_opNorm (simple x y)
  rw [amp_simple, norm_simple, norm_simple, ← mul_assoc] at H
  exact le_of_mul_le_mul_right H (norm_pos_iff.mpr hy)

theorem norm_delta (i : I) : ‖delta i‖ = 1 := by
  rw [delta, lp.norm_single (by norm_num), norm_one]

theorem matrixUnits : Spec.matrixUnits.{u,v} := by
  intro I L _ _ i j
  have h (x : Scalar I) : unitOp i j x = lp.single 2 i (x j) := rfl
  have n : ‖unitOp i j‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [h, lp.norm_single (by norm_num), one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x j
    · have H := (unitOp i j).le_opNorm (delta j)
      rw [norm_delta, mul_one, h, lp.norm_single (by norm_num)] at H
      simpa [delta, lp.single_apply] using H
  refine ⟨h, n, fun hl => ((ampliation (Scalar I) L (unitOp i j)).2.2 hl).trans n, ?_⟩
  intro k y
  rw [amp_simple, h]
  by_cases e : k = j
  · subst k
    simp [delta, lp.single_apply]
  · simp [delta, lp.single_apply, e, simple]

def simpleLeft (y : L) : K →L[ℂ] Tensor K L :=
  Completion.toComplL.comp ((TensorProduct.mkL ℂ K L).flip y)

def leg (L : Type v) [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (i : I) : L →ₗᵢ[ℂ] Tensor (Scalar I) L where
  toLinearMap := (Completion.toComplL.comp (TensorProduct.mkL ℂ (Scalar I) L (delta i))).toLinearMap
  norm_map' y := by
    change ‖simple (delta i) y‖ = ‖y‖
    rw [norm_simple, norm_delta, one_mul]

theorem identification : Spec.identification.{u,v} := by
  intro I L _ _ _
  have orth : OrthogonalFamily ℂ (fun _ : I => L) (leg L) := by
    intro i j hij y z
    change ⟪simple (delta i) y, simple (delta j) z⟫_ℂ = 0
    rw [productInner (Scalar I) L]
    simp [delta, lp.inner_single_left, lp.single_apply, hij]
  let V := orth.linearIsometry
  have closed : IsClosed (Set.range V) := V.isometry.isClosedEmbedding.isClosed_range
  have onto : Function.Surjective V := by
    intro z
    change z ∈ Set.range V
    refine Completion.induction_on z closed ?_
    intro a
    induction a using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by rw [map_add, hx, hy, Completion.coe_add]⟩
    | tmul x y =>
      let T : Scalar I →L[ℂ] Tensor (Scalar I) L := simpleLeft y
      have h := T.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top x)
      apply closed.mem_of_tendsto h
      apply Eventually.of_forall
      intro s
      refine ⟨∑ i ∈ s, x i • (lp.single 2 i y : SumSpace I L), ?_⟩
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, show V (lp.single 2 i y) = leg L i y from
        orth.linearIsometry_apply_single y]
      have hx : (lp.single 2 i (x i) : Scalar I) = x i • delta i := by
        rw [delta, ← lp.single_smul, smul_eq_mul, mul_one]
      exact ((congrArg T hx).trans (map_smul T (x i) (delta i))).symm
  refine ⟨(LinearIsometryEquiv.ofSurjective V onto).symm, fun i y => ?_⟩
  apply (LinearIsometryEquiv.ofSurjective V onto).symm_apply_eq.mpr
  exact (orth.linearIsometry_apply_single y (i := i)).symm

theorem cut_apply (s : Finset I) (x : Scalar I) :
    cut s x = ∑ i ∈ s, lp.single 2 i (x i) := by
  rw [cut, sum_apply]
  rfl

theorem tendsto_cut (x : Scalar I) : Tendsto (fun s => cut s x) atTop (𝓝 x) := by
  simp_rw [cut_apply]
  exact lp.hasSum_single ENNReal.ofNat_ne_top x

theorem norm_cut_le (s : Finset I) : ‖cut s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, cut_apply]
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  apply le_of_not_gt
  intro h
  have H := Real.rpow_lt_rpow (norm_nonneg _) h hp
  rw [lp.norm_sum_single hp] at H
  exact H.not_ge (sum_le_hasSum s (fun i _ => by positivity) (lp.hasSum_norm hp x))

theorem norm_compress_le (X : Scalar I →L[ℂ] Scalar I) (s : Finset I) :
    ‖compress X s‖ ≤ ‖X‖ := by
  unfold compress
  calc
    _ ≤ ‖cut s * X‖ * ‖cut s‖ := norm_mul_le _ _
    _ ≤ (1 * ‖X‖) * 1 := mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_cut_le s) (norm_nonneg X)))
      (norm_cut_le s) (norm_nonneg (cut s)) (by positivity)
    _ = _ := by simp

theorem tendsto_compress (X : Scalar I →L[ℂ] Scalar I) (x : Scalar I) :
    Tendsto (fun s => compress X s x) atTop (𝓝 (X x)) := by
  have h : Tendsto (fun s => X (cut s x)) atTop (𝓝 (X x)) :=
    (X.continuous.tendsto x).comp (tendsto_cut x)
  have h₀ : Tendsto (fun s => cut s (X (cut s x) - X x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun s => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp h)
    exact ((cut s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_cut_le s))
  change Tendsto (fun s => cut s (X (cut s x))) atTop (𝓝 (X x))
  simpa only [map_sub, sub_add_cancel, zero_add] using h₀.add (tendsto_cut (X x))

theorem tendsto_amp {A : Type w} {l : Filter A} {Y : A → K →L[ℂ] K}
    {X : K →L[ℂ] K} (bound : ∀ a, ‖Y a‖ ≤ ‖X‖)
    (lim : ∀ x, Tendsto (fun a => Y a x) l (𝓝 (X x))) (z : Tensor K L) :
    Tendsto (fun a => amp L (Y a) z) l (𝓝 (amp L X z)) := by
  have eqc : Equicontinuous (fun a => ⇑(amp L (Y a))) :=
    (LipschitzWith.uniformEquicontinuous _ ‖X‖₊ (fun a =>
      (amp L (Y a)).lipschitzWith.weaken (show ‖amp L (Y a)‖ ≤ ‖X‖ from
        (norm_amp_le L _).trans (bound a)))).equicontinuous
  refine Completion.induction_on z (eqc.isClosed_setOfPred_tendsto (amp L X).continuous) ?_
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    change Tendsto (fun a => amp L (Y a) (simple x y)) l (𝓝 (amp L X (simple x y)))
    simp_rw [amp_simple]
    exact ((simpleLeft y : K →L[ℂ] Tensor K L).continuous.tendsto (X x)).comp (lim x)
  | add x y hx hy =>
    simp only [Completion.coe_add, map_add]
    exact hx.add hy

theorem compressions : Spec.compressions.{u,v} := by
  intro I L _ _ X
  exact ⟨fun s => ⟨norm_compress_le X s, (norm_amp_le L _).trans (norm_compress_le X s)⟩,
    tendsto_compress X, tendsto_amp (norm_compress_le X) (tendsto_compress X)⟩

end IndexGeometry.AN10.HilbertTensor
