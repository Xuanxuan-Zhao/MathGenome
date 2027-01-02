import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LineEquator
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignDiagonal

noncomputable section
namespace IndexGeometry.GEO12.SignDiagonal
open JointExpansions.AN19 TopologicalSpace Filter MeasureTheory Topology Complex SignBlock Set SignKernel
open scoped Real ContDiff
set_option maxHeartbeats 900000
open private symbolCutoffExists from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
open private smoothIntegralAux from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LineEquator
def ray (z : E 1 × E 1) := SignBlock.principal (z.1 0) (z.2 0)

lemma cut_principal (U : Opens (E 1)) {χ : E 1 → ℂ} (hc : SymbolCutoff χ) :
    PrincipalHomogeneous U 0 (fun z => χ z.2 * ray z) ray := by
  refine BundleCalculus.homogeneousCut (U := U) ?_ ?_ hc
  · intro x _ ξ _ r hr
    simp [ray,SignBlock.principal,PiLp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left hr]
  intro p hp
  have hn : p.2 0 ≠ 0 := by
    intro h
    apply hp.2
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  let P : E 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hd : Continuous (fun z : E 1 × E 1 => z.2 0) := P.continuous.comp continuous_snd
  apply ContDiffAt.contDiffWithinAt
  rcases lt_or_gt_of_ne hn with h|h
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with z hz
    exact ite_eq_right (not_lt.mpr (le_of_lt hz))
  · have ht : ContDiff ℝ ∞ (fun z : E 1 × E 1 => twist (z.1 0)) :=
      extensionResult.2.1.comp (P.contDiff.comp contDiff_fst)
    refine ht.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact ite_eq_left hz

lemma tested_integrable {U : Opens (E 1)} {p : E 1 × E 1 × E 1 → ℂ}
    (hp : IsAmplitude U 0 p) (φ : KernelTest U) :
    Integrable (fun ξ => ∫ z, KernelLimit.tested p φ ξ z) := by
  have hr : KernelLimit.Represents U p 1 := by
    refine KernelLimit.represents_word (m := 0) hp.2.1
      (KernelLimit.blocks (List.finRange 1) (fun _ => 2)) ?_ _ ?_ ?_
    · intro l hl
      obtain ⟨α,rfl⟩ := KernelLimit.sub_blocks _ (List.nodup_finRange 1) _ _ hl
      exact KernelLimit.word_growth hp α
    · change Continuous (fun ξ => (1:ℂ) / _)
      simp_rw [KernelLimit.blocks_prod,Fin.prod_univ_one]
      exact continuous_const.div (by unfold KernelLimit.factor; fun_prop)
        (fun ξ => pow_ne_zero _ (KernelLimit.factor_ne _ ξ))
    · simp only [Real.rpow_zero,mul_one,Pi.div_apply,Pi.one_apply,KernelLimit.blocks_prod,
        Fin.prod_univ_one, norm_inv,norm_pow,one_div]
      have hi : Integrable (fun ξ : E 1 => (1 + ‖ξ‖ ^ 2) ^ (-(2:ℝ) / 2)) :=
        integrable_rpow_neg_one_add_norm_sq (by simp)
      convert hi using 1
      funext ξ
      rw [show -(2:ℝ) / 2 = -1 by norm_num,Real.rpow_neg_one,Complex.sq_norm,
        Complex.normSq_apply,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one]
      simp [KernelLimit.factor,sq]
  obtain ⟨_,h⟩ := hr
  simpa using (h φ).1

def abel (s : ℝ) (ξ : E 1) : ℂ := Real.exp (-s * ‖ξ‖)

lemma abel_limit {f : E 1 → ℂ} (hf : Integrable f) :
    Tendsto (fun s => ∫ ξ, abel s ξ * f ξ) (𝓝[>] 0) (𝓝 (∫ ξ, f ξ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖f ξ‖) _ _ hf.norm
  · apply Filter.Eventually.of_forall
    intro ξ
    have h : Continuous (fun s => abel s ξ * f ξ) := by unfold abel; fun_prop
    simpa [ContinuousWithinAt,abel] using h.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  · exact Filter.Eventually.of_forall fun s =>
      (show Continuous (abel s) by unfold abel; fun_prop).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    apply Filter.Eventually.of_forall
    intro ξ
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [abel,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hs)) (norm_nonneg _)

def damped {U : Opens (E 1)} (a : Sym 1) (φ : KernelTest U) (s : ℝ) : ℂ :=
  KernelLimit.coeff 1 * ∫ ξ, abel s ξ * ∫ z, KernelLimit.tested (KernelLimit.left a) φ ξ z

lemma left_of_abel {U : Opens (E 1)} {L : Kernel U} {a : Sym 1} (ha : IsSymbol U 0 a)
    {k : E 1 × E 1 → ℂ} (hk : ContDiffOn ℝ ∞ k (kernelDomain U : Set _))
    (he : ∀ φ : KernelTest U, Tendsto (damped a φ) (𝓝[>] 0)
      (𝓝 (L φ - kernelPairing k φ))) : HasLeftSymbol 0 L a := by
  have hp := KernelLimit.leftAmplitude ha
  obtain ⟨Q,hQ,_⟩ := KernelLimit.distributionLimit hp
  refine ⟨ha,Q,hQ,k,hk,fun φ => ?_⟩
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff 1
  have hi := tested_integrable hp φ
  have e := tendsto_nhds_unique (hQ χ hχ φ)
    (KernelLimit.convergence_of_tested hp φ hχ hi)
  have d := tendsto_nhds_unique (he φ) ((abel_limit hi).const_mul (KernelLimit.coeff 1))
  change L φ - Q φ = _
  rw [e,← d,sub_sub_cancel]

open Periodic (Plane argAt)
abbrev coord := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
lemma norm_coord (t : ℝ) : ‖(coord t : E 1)‖ = |t| := (coord.norm_map t).trans (Real.norm_eq_abs t)
def low (χ : E 1 → ℂ) (σ : ℝ) (w : ℂ) :=
  ∫ t : ℝ in Ioi 0, (1 - χ (coord (σ*t))) * exp (-w * t)

variable {χ : E 1 → ℂ} {K D : ℂ → ℂ} {U : Opens (E 1)}

lemma low_smooth (hc : SymbolCutoff χ) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    ContDiff ℝ ∞ (low χ σ) := by
  obtain ⟨R,hR⟩ := hc.2.2
  let F := fun p : ℂ × ℝ => (1 - χ (coord (σ*p.2))) * exp (-p.1 * p.2)
  have hf : ContDiff ℝ ∞ F := by
    exact (contDiff_const.sub (hc.1.comp (coord.toContinuousLinearEquiv.contDiff.comp (contDiff_const.mul contDiff_snd)))).mul ((contDiff_fst.neg.mul (ofRealCLM.contDiff.comp contDiff_snd)).cexp)
  have e : low χ σ = fun w => ∫ t in Ioc 0 R, F (w,t) := by
    ext1 w
    unfold low
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic R),
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    intro t ht
    rw [hR,sub_self,zero_mul]
    rw [norm_coord,abs_mul,
      show |σ| = 1 by rcases hs with rfl|rfl <;> simp,one_mul]
    exact lt_of_lt_of_le (not_le.mp ht) (le_abs_self _)
  rw [e]
  exact contDiff_infty.mpr fun n => smoothIntegralAux (μ := volume.restrict (Ioc 0 R))
    (isCompact_Icc (a := 0) (b := R))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h)
    continuous_id n F (fun _ _ => hf.contDiffAt)

lemma bound (hc : SymbolCutoff χ) : ∃ C : ℝ, ∀ ξ, ‖χ ξ‖ ≤ C := by
  obtain ⟨R,hR⟩ := hc.2.2
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E 1) R).exists_bound_of_continuousOn
    hc.1.continuous.continuousOn
  refine ⟨max C 1,fun ξ => ?_⟩
  by_cases h : R < ‖ξ‖
  · rw [hR ξ h,norm_one]; exact le_max_right _ _
  exact (hC ξ (by simpa using le_of_not_gt h)).trans (le_max_left _ _)

def high (χ : E 1 → ℂ) (σ : ℝ) (w : ℂ) :=
  ∫ t : ℝ in Ioi 0, χ (coord (σ*t)) * exp (-w * t)

lemma high_eq (hc : SymbolCutoff χ) (hd : RayData K D) (σ : ℝ) {w : ℂ} (hw : 0 < w.re) :
    high χ σ w = K w - (D w + low χ σ w) := by
  have hi := integrableOn_exp_mul_complex_Ioi (a := -w) (by simpa using hw) 0
  obtain ⟨C,hC⟩ := bound hc
  have hj := hi.bdd_mul (f := fun t => χ (coord (σ*t)))
    (hc.1.continuous.comp (coord.continuous.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _)
  rw [(hd.2.2 w hw).2,low]
  simp_rw [sub_mul,one_mul]
  rw [integral_sub hi hj]
  unfold high
  ring

def piece (χ : E 1 → ℂ) (σ s : ℝ) (b : ℝ → ℂ) (φ : KernelTest U) (z : Plane) :=
  high χ σ (argAt σ s z) * (b (z.1 0) * φ z)

def outer (χ : E 1 → ℂ) (s : ℝ) (φ : KernelTest U) (ξ : E 1) :=
  abel s ξ * ∫ z, KernelLimit.tested (KernelLimit.left (fun p => χ p.2 * ray p)) φ ξ z

lemma half (hc : SymbolCutoff χ) {s : ℝ} (hs : 0 < s) (φ : KernelTest U)
    {σ : ℝ} {b : ℝ → ℂ} (hb : Continuous b)
    (hσ : σ = 1 ∧ b = twist ∨ σ = -1 ∧ b = fun _ => 1) :
    Integrable (piece χ σ s b φ) ∧
    (∫ t : ℝ in Ioi 0, outer χ s φ (coord (σ*t))) = ∫ z, piece χ σ s b φ z := by
  let G := fun z : Plane => b (z.1 0) * φ z
  have hg : Continuous G := (hb.comp (by fun_prop)).mul φ.contDiff.continuous
  have hi : Integrable G := hg.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  let F := fun t : ℝ => fun z : Plane => χ (coord (σ*t)) * exp (-argAt σ s z * t) * G z
  have hf : Continuous (Function.uncurry F) := by
    have c : Continuous (fun t : ℝ => χ (coord (σ*t))) := hc.1.continuous.comp (coord.continuous.comp (continuous_const.mul continuous_id))
    change Continuous (fun p : ℝ × Plane => (fun t : ℝ => χ (coord (σ*t))) p.1 * exp (-argAt σ s p.2 * p.1) * G p.2)
    exact ((c.comp continuous_fst).mul (show Continuous (fun p : ℝ × Plane => exp (-argAt σ s p.2 * p.1)) by unfold argAt; fun_prop)).mul (hg.comp continuous_snd)
  obtain ⟨C,hC⟩ := bound hc
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    refine (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul C).mul_prod
      hi.norm).mono' hf.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry,F,norm_mul,norm_exp,mul_re,neg_re,argAt,sub_re,
      ofReal_re,ofReal_im,mul_im,I_re,I_im,sub_im,zero_mul,mul_zero,sub_zero]
    gcongr
    exact hC _
  have he : piece χ σ s b φ = fun z => ∫ t in Ioi (0 : ℝ), F t z := by
    funext z
    unfold piece high F G
    rw [integral_mul_const]
  rw [he]
  refine ⟨hF.integral_prod_right,?_⟩
  rw [← integral_integral_swap hF]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only [outer]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have hn : ‖coord (σ*t)‖ = t := by
    rw [norm_coord,abs_mul,abs_of_pos ht']
    rcases hσ with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  have hr : ray (z.1,coord (σ*t)) = b (z.1 0) := by
    rcases hσ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ray,coord,SignBlock.principal,ht',not_lt.mpr ht'.le]
  simp only [abel,hn,KernelLimit.tested,KernelLimit.left,hr,F,G,KernelLimit.wave,
    dot,PiLp.inner_apply,Fin.sum_univ_one,Real.inner_apply,PiLp.sub_apply,
    coord,OrthonormalBasis.singleton_repr,ofReal_exp,ofReal_mul,ofReal_sub,ofReal_neg,argAt]
  rw [← mul_assoc,← exp_add]
  ring_nf

def correction (χ : E 1 → ℂ) (D : ℂ → ℂ) (s : ℝ) (z : Plane) :=
  KernelLimit.coeff 1 *
    (twist (z.1 0) * (D (argAt 1 s z) + low χ 1 (argAt 1 s z)) +
      (D (argAt (-1) s z) + low χ (-1) (argAt (-1) s z)) + (1 + twist (z.1 0))/2)

lemma joint (hc : SymbolCutoff χ) (hd : RayData K D) (hu : InjOn point U)
    {p : ℝ × Plane} (hp : p.2 ∈ kernelDomain U) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Plane => correction χ D q.1 q.2) p := by
  have g {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
      ContDiffAt ℝ ∞ (fun q : ℝ × Plane =>
        D (argAt σ q.1 q.2) + low χ σ (argAt σ q.1 q.2)) p := by
    have hh : argAt σ p.1 p.2 = 0 ∨ exp (argAt σ p.1 p.2) ≠ 1 := by
      by_cases h : point p.2.1 = point p.2.2
      · have e := hu hp.1 hp.2 h
        by_cases h0 : p.1 = 0
        · left; simp [argAt,e,h0]
        right
        intro ha
        have hn := congrArg norm ha
        rw [norm_exp,norm_one,Real.exp_eq_one_iff] at hn
        exact h0 (by simpa [argAt] using hn)
      exact .inr (Periodic.arg_ne h p.1 hσ)
    exact (((hd.2.1 _ hh).contDiffAt.restrict_scalars ℝ).add
      (low_smooth hc hσ).contDiffAt).comp p
      (f := fun q : ℝ × Plane => argAt σ q.1 q.2) (by
        let P : E 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
        have c := ofRealCLM.contDiff.comp (P.contDiff (n := ∞))
        exact ((ofRealCLM.contDiff.comp contDiff_fst).sub (contDiff_const.mul
          ((c.comp (contDiff_fst.comp contDiff_snd)).sub
            (c.comp (contDiff_snd.comp contDiff_snd))))).contDiffAt)
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × Plane => twist (q.2.1 0)) p := by
    let P : E 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
    exact (extensionResult.2.1.comp (P.contDiff.comp (contDiff_fst.comp contDiff_snd))).contDiffAt
  exact contDiffAt_const.mul (((ht.mul (g (.inl rfl))).add
    (g (.inr rfl))).add ((contDiffAt_const.add ht).div_const _))

lemma corr_cont (hc : SymbolCutoff χ) (hd : RayData K D) (hu : InjOn point U)
    (φ : KernelTest U) :
    Continuous (fun p : ℝ × Plane => correction χ D p.1 p.2 * φ p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2 ∈ tsupport φ
  · exact (joint hc hd hu (p := p) (φ.tsupport_subset hp)).continuousAt.mul
      (φ.contDiff.continuous.continuousAt.comp (f := Prod.snd) continuousAt_snd)
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isClosed_tsupport φ).isOpen_compl.mem_nhds hp)] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq]

lemma split_outer (hc : SymbolCutoff χ) {s : ℝ} (hs : 0 < s) (φ : KernelTest U) :
    damped (fun p => χ p.2 * ray p) φ s =
      ∫ z, KernelLimit.coeff 1 * (piece χ 1 s twist φ z + piece χ (-1) s (fun _ => 1) φ z) := by
  obtain ⟨_,_,ha,_⟩ := cut_principal U hc
  have hi := tested_integrable (KernelLimit.leftAmplitude ha.1) φ
  have ho : Integrable (outer χ s φ) := by
    refine hi.bdd_mul (show Continuous (abel s) by unfold abel; fun_prop).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun ξ => ?_)
    rw [abel,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
  have hp := half hc hs φ extensionResult.2.1.continuous (.inl ⟨rfl,rfl⟩)
  have hn := half hc hs φ (continuous_const (y := (1:ℂ))) (.inr ⟨rfl,rfl⟩)
  have hr := (coord.measurePreserving.integrable_comp ho.aestronglyMeasurable).mpr ho
  change KernelLimit.coeff 1 * (∫ ξ, outer χ s φ ξ) = _
  rw [integral_const_mul,integral_add hp.1 hn.1,← hp.2,← hn.2,
    ← coord.measurePreserving.integral_comp coord.toHomeomorph.measurableEmbedding]
  apply congrArg (KernelLimit.coeff 1 * ·)
  refine (integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hr).symm.trans ?_
  simp only [Function.comp_def,compl_Ioi,one_mul,neg_one_mul]
  exact congrArg ((∫ t in Ioi (0:ℝ), outer χ s φ (coord t)) + ·) (by
    have h := (integral_comp_neg_Ioi 0 (fun t => outer χ s φ (coord t))).symm
    rw [neg_zero] at h
    exact h)

lemma compare (hc : SymbolCutoff χ) (hd : RayData K D) (hu : InjOn point U)
    (φ : KernelTest U) {s : ℝ} (hs : 0 < s) :
    kernelPairing (regular K s) φ - kernelPairing (correction χ D s) φ =
    damped (fun p => χ p.2 * ray p) φ s := by
  have hp := half hc hs φ extensionResult.2.1.continuous (.inl ⟨rfl,rfl⟩)
  have hn := half hc hs φ (continuous_const (y := (1:ℂ))) (.inr ⟨rfl,rfl⟩)
  have hj : Integrable (fun z => correction χ D s z * φ z) :=
    ((corr_cont hc hd hu φ).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  rw [split_outer hc hs,sub_eq_iff_eq_add]
  change (∫ z, regular K s z * φ z) = _ + ∫ z, correction χ D s z * φ z
  refine Eq.trans ?_ (integral_add ((hp.1.add hn.1).const_mul (KernelLimit.coeff 1)) hj)
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have hw (σ) : 0 < (argAt σ s z).re := by simpa [argAt] using hs
  simp only [piece,high_eq hc hd _ (hw _),regular,correction,KernelLimit.coeff,
    pow_one,ofReal_mul,ofReal_ofNat]
  simp [argAt]
  ring

theorem leftSymbol : Spec.leftSymbol := by
  intro K D hd
  obtain ⟨χ,hc⟩ := symbolCutoffExists 1
  refine ⟨χ,hc,fun U hu Q hQ => ?_⟩
  obtain ⟨_,_,ha,_⟩ := cut_principal U hc
  apply left_of_abel ha.1 (k := correction χ D 0)
  · intro z hz
    exact ((joint hc hd hu (p := (0,z)) hz).comp z
      (f := fun w => ((0:ℝ),w)) (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  intro φ
  have hi := continuousOn_integral_of_compact_support (μ := volume.prod volume)
    (s := univ) (f := fun s z => correction χ D s z * φ z)
    φ.hasCompactSupport (corr_cont hc hd hu φ).continuousOn (by
      intro s z _ hz
      simp [image_eq_zero_of_notMem_tsupport hz])
  have hl : Tendsto (fun s => kernelPairing (correction χ D s) φ) (𝓝[>] 0)
      (𝓝 (kernelPairing (correction χ D 0) φ)) :=
    (continuousOn_univ.mp hi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ((hQ φ).sub hl).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact compare hc hd hu φ hs

end IndexGeometry.GEO12.SignDiagonal
