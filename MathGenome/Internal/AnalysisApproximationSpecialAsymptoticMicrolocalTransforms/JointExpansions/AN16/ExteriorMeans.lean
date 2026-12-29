import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ExteriorMeans
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.RotationMeasure
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.D02_02
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
open MeasureTheory Filter Set JointExpansions.AN19
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology
namespace JointExpansions.AN16.ExteriorMeans
open RotationMeasure
variable {n : ℕ} [NeZero n]

private abbrev prob (n : ℕ) := normalized (induced n)
private instance prob_inst : IsProbabilityMeasure (prob n) := by
  obtain ⟨_,_,_,_,_,h,_⟩ := haar n
  exact h

private def rot (Q : O n) := (rotation Q).toContinuousLinearEquiv.toContinuousLinearMap
private lemma crot : Continuous (@rot n) := by
  let L : M n ≃ₗ[ℝ] (E n →L[ℝ] E n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  exact L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val

section
variable {B D : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  (f : SchwartzMap (E n) B) (z : E n) (L : O n → B →L[ℝ] D)

private def family (x : E n) (Q : O n) := L Q (f (z + rot Q x))
private def avg (x : E n) := ∫ Q, family f z L x Q ∂prob n

private lemma cfam (hl : Continuous L) (x : E n) : Continuous (family f z L x) :=
  hl.clm_apply (f.continuous.comp (continuous_const.add (crot.clm_apply continuous_const)))

private lemma bound (hl : Continuous L) (k : ℕ) :
    ∃ C : ℝ, ∀ x Q, (1+‖x‖)^k * ‖family f z L x Q‖ ≤ C := by
  obtain ⟨d,hd⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuousOn
  have hd0 := (norm_nonneg _).trans (hd 1 (mem_univ _))
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0))
    (k := k) (n := 0) le_rfl le_rfl f
  simp only [norm_iteratedFDeriv_zero] at h
  refine ⟨_,fun x Q => le_trans ?_ (mul_le_mul_of_nonneg_left (h (z + rot Q x))
    (show 0 ≤ (1+‖z‖)^k * d by positivity))⟩
  have hx : 1 + ‖x‖ ≤ (1+‖z‖) * (1+‖z + rot Q x‖) := by
    have he : ‖rot Q x‖ = ‖x‖ := (rotation Q).norm_map x
    have ht := norm_sub_le (z + rot Q x) z
    rw [add_sub_cancel_left, he] at ht
    nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg (z + rot Q x))]
  rw [mul_mul_mul_comm, ← mul_pow]
  unfold family
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hx k)
    (((L Q).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hd Q (mem_univ _))
      (norm_nonneg _))) (norm_nonneg _) (by positivity)

private def nextL (Q : O n) : (E n →L[ℝ] B) →L[ℝ] (E n →L[ℝ] D) :=
  (ContinuousLinearMap.compL ℝ (E n) B D (L Q)).comp
    ((ContinuousLinearMap.compL ℝ (E n) (E n) B).flip (rot Q))

private lemma cnext (hl : Continuous L) : Continuous (nextL L) :=
  ((ContinuousLinearMap.compL ℝ (E n) B D).continuous.comp hl).clm_comp
    ((ContinuousLinearMap.compL ℝ (E n) (E n) B).flip.continuous.comp crot)

variable [FiniteDimensional ℝ D]
private lemma derivAvg (hl : Continuous L) (x : E n) :
    HasFDerivAt (avg f z L)
      (avg (SchwartzMap.fderivCLM ℝ _ _ f) z (nextL L) x) x := by
  let g := SchwartzMap.fderivCLM ℝ _ _ f
  obtain ⟨C,h⟩ := bound g z _ (cnext L hl) 0
  simp only [pow_zero,one_mul] at h
  obtain ⟨b,hb⟩ := bound f z L hl 0
  simp only [pow_zero,one_mul] at hb
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := family f z L) (F' := family g z (nextL L)) (s := univ)
    univ_mem (Eventually.of_forall fun y => (cfam f z L hl y).aestronglyMeasurable)
    ((integrable_const b).mono' (cfam f z L hl x).aestronglyMeasurable
      (Eventually.of_forall (hb x)))
    (cfam g z _ (cnext L hl) x).aestronglyMeasurable
    (Eventually.of_forall fun Q y _ => h y Q) (integrable_const C)
  exact Eventually.of_forall fun Q y _ => (L Q).hasFDerivAt.comp y
    ((f.differentiable _).hasFDerivAt.comp y ((rot Q).hasFDerivAt.const_add z))

private lemma estimates (hl : Continuous L) (j : ℕ) :
    ContDiff ℝ j (avg f z L) ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x,
      ‖x‖^k * ‖iteratedFDeriv ℝ j (avg f z L) x‖ ≤ C := by
  induction j generalizing B D with
  | zero =>
    refine ⟨?_, fun k => ?_⟩
    · rw [Nat.cast_zero,contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun x => (derivAvg f z L hl x).continuousAt
    obtain ⟨C,h⟩ := bound f z L hl k
    refine ⟨C,fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have e : ‖‖x‖^k‖ = ‖x‖^k := Real.norm_of_nonneg (by positivity)
    have a := norm_integral_le_of_norm_le (μ := prob n)
      (f := fun Q => ‖x‖^k • family f z L x Q) (integrable_const C)
      (Eventually.of_forall fun Q => by
        rw [norm_smul,e]
        exact le_trans (by gcongr; linarith) (h x Q))
    simpa only [integral_smul,norm_smul,e,integral_const,probReal_univ,one_smul,avg] using a
  | succ j ih =>
    have e : fderiv ℝ (avg f z L) =
        avg (SchwartzMap.fderivCLM ℝ _ _ f) z (nextL L) :=
      funext fun x => (derivAvg f z L hl x).fderiv
    obtain ⟨a,b⟩ := ih (SchwartzMap.fderivCLM ℝ _ _ f) _ (cnext L hl)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,e]
    simp only [← norm_iteratedFDeriv_fderiv,e]
    exact ⟨⟨fun x => (derivAvg f z L hl x).differentiableAt,by simp,a⟩,b⟩
end

private lemma changePlane (f : E n → ℂ) (z : E n) (Q : O n) (w : Direction n) (s : ℝ) :
    (∫ y : perp w, f (z + rotation Q (s • w.val + y.val))) =
      R f (act Q w) (s + dot z (act Q w).val) := by
  let v := act Q w
  let t := dot z v.val
  let u : perp v := ⟨z - t • v.val, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_comm z v.val]
    simp [t,dot]⟩
  let e := LinearIsometryEquiv.submoduleMap (perp w) (rotation Q)
  have hm : (perp w).map (rotation Q).toLinearEquiv.toLinearMap = perp v := by
    ext x
    obtain ⟨y,rfl⟩ := (rotation Q).surjective x
    rw [Submodule.mem_map_equiv]
    change (rotation Q).symm (rotation Q y) ∈ perp w ↔ rotation Q y ∈ perp v
    rw [LinearIsometryEquiv.symm_apply_apply]
    unfold perp
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact Iff.of_eq (congrArg (· = 0) ((rotation Q).inner_map_map w.val y)).symm
  let g := fun x : E n => f (z + s • v.val + x)
  have he := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y => g y.val)
  change (∫ y : perp w, g (rotation Q y.val)) =
    ∫ y : (perp w).map (rotation Q).toLinearEquiv.toLinearMap, g y.val at he
  have he2 := he.trans (congrArg (fun V : Submodule ℝ (E n) => ∫ y : V, g y.val) hm)
  change _ = ∫ y : perp v, f ((s+t) • v.val + y.val)
  rw [← integral_add_left_eq_self _ u]
  refine Eq.trans ?_ (he2.trans ?_)
  · apply integral_congr_ae
    filter_upwards with y
    simp only [g,v,act,map_add,map_smul,add_assoc]
  · apply integral_congr_ae
    filter_upwards with y
    unfold g
    congr 1
    simp only [Submodule.coe_add,u,add_smul]
    abel

private lemma planeInt (f : SchwartzMap (E n) ℂ) (z : E n) (w : Direction n) (s : ℝ) :
    Integrable (Function.uncurry fun (y : perp w) (Q : O n) =>
      f (z + rot Q (s • w.val + y.val))) (volume.prod (prob n)) := by
  let k := Module.finrank ℝ (perp w) + 1
  obtain ⟨C,h⟩ := bound f z (fun _ => ContinuousLinearMap.id ℝ ℂ) continuous_const k
  have hi := (integrable_one_add_norm (μ := (volume : Measure (perp w))) (r := k)
    (by simp [k])).const_mul C
  apply (hi.comp_fst (prob n)).mono'
  · apply Continuous.aestronglyMeasurable
    exact f.continuous.comp (continuous_const.add ((crot.comp continuous_snd).clm_apply
      (continuous_const.add (continuous_subtype_val.comp continuous_fst))))
  filter_upwards with p
  obtain ⟨y,Q⟩ := p
  change ‖f (z + rot Q (s • w.val + y.val))‖ ≤ C * (1+‖y‖)^(-(k:ℝ))
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  have ho : ⟪s • w.val,y.val⟫ = 0 := by
    rw [real_inner_smul_left,Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
      mul_zero]
  have hy : ‖y‖ ≤ ‖s • w.val + y.val‖ := by
    change ‖y.val‖ ≤ _
    nlinarith [norm_add_sq_eq_norm_sq_add_norm_sq_real ho, norm_nonneg (s • w.val + y.val),
      sq_nonneg ‖s • w.val‖]
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hy 1) k) (norm_nonneg _))
    (h (s • w.val + y.val) Q)

private lemma orbitMean (f : SchwartzMap (E n) ℂ) (z : E n) (w : Direction n) (r : ℝ) :
    (∫ Q : O n, f (z + rot Q (r • w.val)) ∂prob n) =
      ∫ θ : Direction n, f (z + r • θ.val) ∂normalized (surfaceMeasure n) := by
  have hc : Continuous (fun Q : O n => act Q w) :=
    (contAct (k := n)).comp (f := fun Q : O n => (Q,w)) (by fun_prop)
  have hg : Continuous (fun θ : Direction n => f (z + r • θ.val)) :=
    f.continuous.comp (f := fun θ : Direction n => z + r • θ.val) (by fun_prop)
  rw [← sphereOrbit w,integral_map hc.measurable.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with Q
  rw [map_smul]
  rfl

private def axis (n : ℕ) [NeZero n] : Direction n :=
  ⟨EuclideanSpace.single (0 : Fin n) (1 : ℝ), by simp⟩

theorem average : Expected.average := by
  intro n hn f z
  let : NeZero n := ⟨by omega⟩
  let L := fun _ : O n => ContinuousLinearMap.id ℝ ℂ
  have h := estimates f z L continuous_const
  let F : SchwartzMap (E n) ℂ :=
    ⟨avg f z L,contDiff_infty.mpr (fun j => (h j).1),fun k j => (h j).2 k⟩
  let m := fun r : ℝ => ∫ θ : Direction n, f (z + r • θ.val) ∂normalized (surfaceMeasure n)
  have he : ∀ (w : Direction n) (r : ℝ), F (r • w.val) = m r := orbitMean f z
  refine ⟨F,fun t => m (Real.sqrt t),act,fun _ _ => rfl,fun _ => rfl,?_,?_,he⟩
  · intro y
    change F y = m (Real.sqrt (‖y‖ ^ 2))
    rw [Real.sqrt_sq (norm_nonneg _)]
    obtain ⟨w,hw⟩ : ∃ w : Direction n, ‖y‖ • w.val = y := by
      by_cases hy : y = 0
      · exact ⟨axis n, by simp [hy]⟩
      · exact ⟨⟨NormedSpace.normalize y, by simp [hy]⟩,NormedSpace.norm_smul_normalize y⟩
    exact (congrArg F hw.symm).trans (he w _)
  · intro w s
    refine (integral_integral_swap (planeInt f z w s)).trans ?_
    apply integral_congr_ae
    exact Eventually.of_forall fun Q => changePlane f z Q w s

theorem vanish : Expected.vanish := by
  intro n hn f A hA hz z r hr
  let : NeZero n := ⟨by omega⟩
  obtain ⟨F,h,a,_,_,hrad,hR,hm⟩ := average hn f z
  have h0 : 0 ≤ A + ‖z‖ := add_nonneg hA (norm_nonneg _)
  rw [← hm (axis n)]
  apply D02_02.radialSupport hn F h hrad _ h0
  · intro w s hs
    rw [hR]
    refine integral_eq_zero_of_ae ?_
    filter_upwards with Q
    apply hz
    have hb : |dot z (a Q w).val| ≤ ‖z‖ := by
      simpa [dot] using abs_real_inner_le_norm z (a Q w).val
    linarith [abs_sub (s + dot z (a Q w).val) (dot z (a Q w).val),
      show |(s + dot z (a Q w).val) - dot z (a Q w).val| = |s| by simp]
  · simpa [norm_smul,abs_of_pos (h0.trans_lt hr)] using hr

end JointExpansions.AN16.ExteriorMeans
