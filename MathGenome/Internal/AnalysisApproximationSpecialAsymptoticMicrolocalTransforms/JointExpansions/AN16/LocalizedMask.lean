import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DetectorConstruction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LocalizedMask
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.HomogeneousMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MaskedMultiplier
noncomputable section
open MeasureTheory Filter Topology JointExpansions.AN19
open P102.Specs.U3.TemperedFourier (Induces regularLp_value)
open scoped ContDiff
namespace JointExpansions.AN16.LocalizedMask
open MaskedMultiplier HomogeneousMultiplier
variable {n : ℕ} {a : Direction n → ℂ}

lemma dir_val (x : E n) (h : x ≠ 0) : (dir x h).val = ‖x‖⁻¹ • x :=
  one_smul ℝ _

lemma mask_cont (ha : SmoothMask a) : Continuous a := by
  have h : Continuous (fun v : Direction n => radial a v.val) :=
    ha.continuousOn.comp_continuous continuous_subtype_val
      (fun v => Metric.ne_of_mem_sphere v.property one_ne_zero)
  refine h.congr fun v => ?_
  have hv := Metric.ne_of_mem_sphere v.property one_ne_zero
  rw [radial,dite_eq_left hv,show dir v.val hv = v by
    apply Subtype.ext
    rw [dir_val, show ‖v.val‖ = 1 by simp,inv_one,one_smul]]

def weight (a : Direction n → ℂ) (x : E n) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (n-1) * (↑(‖radial a x‖ ^ 2) + ↑(‖radial a (-x)‖ ^ 2))

lemma radial_scale (a : Direction n → ℂ) {x : E n} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    radial a (t • x) = radial a x := by
  rw [radial,dite_eq_left (smul_ne_zero ht.ne' hx),radial,dite_eq_left hx]
  congr 1
  apply Subtype.ext
  rw [dir_val,dir_val,norm_smul,Real.norm_of_nonneg ht.le,smul_smul,
    mul_inv_rev,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

lemma weight_scale (a : Direction n → ℂ) {x : E n} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    weight a (t • x) = weight a x := by
  simp only [weight,← smul_neg,radial_scale a hx ht,radial_scale a (neg_ne_zero.mpr hx) ht]

lemma angular_eq (a : Direction n → ℂ) : angular (weight a) = weight a := by
  funext x
  by_cases hx : x = 0
  · simp [angular,hx]
  exact weight_scale a hx (inv_pos.mpr (norm_pos_iff.mpr hx))

lemma weight_smooth (ha : SmoothMask a) : SmoothAngular (weight a) := by
  unfold SmoothAngular
  rw [angular_eq]
  have hn : ContDiffOn ℝ ∞ (fun x => radial a (-x)) {x | x ≠ 0} :=
    ContDiffOn.comp ha contDiff_neg.contDiffOn fun _ h => neg_ne_zero.mpr h
  unfold SmoothMask at ha
  exact contDiffOn_const.mul
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (ha.norm_sq ℝ)).add
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hn.norm_sq ℝ)))

lemma symbol_eq (hn : 2 ≤ n) (a : Direction n → ℂ) :
    symbol a = mult (1 - (n : ℝ)) (weight a) := by
  funext x
  simp only [mult,angular_eq,weight]
  by_cases hx : x = 0
  · simp [hx,symbol,radial]
  have en : dir (-x) (neg_ne_zero.mpr hx) =
      (⟨-(dir x hx).val,by simp⟩ : Direction n) := by
    apply Subtype.ext
    simp [dir_val]
  rw [radial,dite_eq_left hx,radial,dite_eq_left (neg_ne_zero.mpr hx),en,
    show 1 - (n : ℝ) = -((n-1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega),Nat.cast_one]; ring,
    Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,Complex.real_smul]
  simp only [symbol,dite_eq_left hx,dir]
  ring

lemma cut_exists (n : ℕ) : ∃ χ : E n → ℂ, Cut χ := by
  let b : ContDiffBump (0 : E n) := ⟨1,2,one_pos,one_lt_two⟩
  refine ⟨fun x => 1 - (b x : ℂ),contDiff_const.sub
    (Complex.ofRealCLM.contDiff.comp b.contDiff),?_,fun x hx => ?_⟩
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [show b x = 1 from hx]
  · simp [b.zero_of_le_dist (show b.rOut ≤ dist x 0 by simpa [b] using hx)]

lemma chosen {p F : E n → ℂ} {v : Tempered n} (h : Induces (fourierDual v) (p * F)) :
    applySymbol p F = v := by
  have H : Induces (fourierDual (applySymbol p F)) (p * F) := Classical.epsilon_spec (show ∃ w, Induces (fourierDual w) (p * F) from ⟨v,h⟩)
  have e : fourierDual (applySymbol p F) = fourierDual v :=
    ContinuousLinearMap.ext fun φ => (H φ).2.trans (h φ).2.symm
  rw [← ((TemperedTransform.dual n).2.2 (applySymbol p F)).1,e,
    ((TemperedTransform.dual n).2.2 v).1]

theorem agreement_conditional (identity : MaskedMultiplier.Expected.identity) : Expected.agreement := by
  intro n hn a ha
  let : NeZero n := ⟨by omega⟩
  obtain ⟨hi,ht⟩ := identity hn a (mask_cont ha)
  refine ⟨hi,fun f => ?_,fun u h => ?_⟩
  · obtain ⟨hf,v,hv,e⟩ := ht f
    rw [chosen (p := symbol a) (F := fourier f) e]
    exact ⟨hf,hv,e⟩
  · obtain ⟨_,_,_,_,_,hs,_⟩ := CompactTransform.compact u h
    refine ⟨hi.mul_continuous hs.continuous,?_⟩
    obtain ⟨χ,hχ⟩ := cut_exists n
    have hk := kernels (m := 1 - (n : ℝ)) (by linarith) (weight_smooth ha) hχ
    rw [← symbol_eq hn] at hk
    obtain ⟨_,_,_,_,_,_,_,_,H⟩ := hk
    obtain ⟨v,hv,_⟩ := H.2.2 u h
    rw [chosen hv]
    exact hv

lemma weight_at (a : Direction n → ℂ) (x : E n) (hx : x ≠ 0) :
    weight a x = (2 * (Real.pi : ℂ)) ^ (n-1) *
      ((↑(‖a (dir x hx)‖ ^ 2 + ‖a ⟨-(dir x hx).val,by simp⟩‖ ^ 2)) : ℂ) := by
  have en : dir (-x) (neg_ne_zero.mpr hx) =
      (⟨-(dir x hx).val,by simp⟩ : Direction n) := by
    apply Subtype.ext
    simp [dir_val]
  simp only [weight,radial,dite_eq_left hx,dite_eq_left (neg_ne_zero.mpr hx),en,Complex.ofReal_add]

lemma weight_zero {ξ : E n} (h : ξ ≠ 0)
    (h₁ : ∀ᶠ v in 𝓝 (dir ξ h), a v = 0)
    (h₂ : ∀ᶠ v in 𝓝 (⟨-(dir ξ h).val,by simp⟩ : Direction n), a v = 0) :
    ∀ᶠ y in 𝓝 ξ, weight a y = 0 := by
  let negD := fun v : Direction n => (⟨-v.val,by simp⟩ : Direction n)
  have hd : Continuous negD := by unfold negD; fun_prop
  have hh := h₁.and ((hd.tendsto (dir ξ h)).eventually h₂)
  let D := fun z : ({0}ᶜ : Set (E n)) => (homeomorphUnitSphereProd (E n) z).1
  have hc : Continuous D := (homeomorphUnitSphereProd (E n)).continuous.fst
  have hw : ∀ᶠ z in 𝓝 (⟨ξ,h⟩ : ({0}ᶜ : Set (E n))), weight a z.val = 0 := by
    filter_upwards [(hc.tendsto ⟨ξ,h⟩).eventually hh] with z hz
    rw [weight_at a _ z.property]
    change a (dir z.val z.property) = 0 ∧ a ⟨-(dir z.val z.property).val,by simp⟩ = 0 at hz
    simp [hz.1,hz.2]
  have e := (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.map_nhds_eq
    (⟨ξ,h⟩ : ({0}ᶜ : Set (E n))))
  rw [← show Filter.map Subtype.val (𝓝 (⟨ξ,h⟩ : ({0}ᶜ : Set (E n)))) = 𝓝 ξ from e]
  exact hw

lemma visible {χ : E n → ℂ} (hn : 2 ≤ n) (ha : SmoothMask a) (hc : Cut χ)
    {K : Kernel (n := n) ⊤} (hs : HasLeftSymbol (1 - (n : ℝ)) K (liftSym (χ * symbol a)))
    (x ξ : E n) (h : ξ ≠ 0)
    (hv : 0 < ‖a (dir ξ h)‖ + ‖a ⟨-(dir ξ h).val,by simp⟩‖) :
    KernelEllipticAt (1 - (n : ℝ)) K (x,ξ) := by
  have hp : 0 < ‖weight a ξ‖ := by
    rw [weight_at a ξ h]
    have hp : 0 < ‖a (dir ξ h)‖ ^ 2 + ‖a ⟨-(dir ξ h).val,by simp⟩‖ ^ 2 := by
      nlinarith [sq_pos_of_pos hv,sq_nonneg (‖a (dir ξ h)‖ - ‖a ⟨-(dir ξ h).val,by simp⟩‖)]
    exact norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (Complex.ofReal_ne_zero.mpr hp.ne'))
  let c := ‖weight a ξ‖ / 2
  let G := {z : E n × E n | z.2 ≠ 0 ∧ c < ‖weight a z.2‖}
  refine ⟨⊤,_,⟨K,⟨le_rfl,fun _ => rfl⟩,hs⟩,hs.1,G,
    ⟨⟨?_,?_⟩,h,half_lt_self hp⟩,c,2,half_pos hp,two_pos,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hw := weight_smooth ha
    rw [SmoothAngular,angular_eq] at hw
    have he := isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
      (show z.2 ≠ (0 : E n) from hz.1)
    exact (continuous_snd.continuousAt.eventually (Filter.Eventually.and he
      ((hw.continuousOn.continuousAt he).norm.eventually (lt_mem_nhds hz.2))))
  · intro z hz
    refine ⟨trivial,hz.1,fun t ht => ⟨smul_ne_zero ht.ne' hz.1,?_⟩⟩
    rw [weight_scale a hz.1 ht]
    exact hz.2
  · intro z hz hR
    change c * rho z.2 ^ (1 - (n : ℝ)) ≤ ‖χ z.2 * symbol a z.2‖
    rw [hc.2.2 _ hR,one_mul,symbol_eq hn,mult,angular_eq,norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),mul_comm c]
    have hm : 1 - (n : ℝ) ≤ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hr : ‖z.2‖ ≤ rho z.2 := Real.le_sqrt_of_sq_le (by linarith)
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz.1) hr hm)
      hz.2.le (half_pos hp).le (by positivity)

open private lowSmooth temperate from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.HomogeneousMultiplier

lemma low_output {χ G : E n → ℂ} (hc : Cut χ) (hg : LocallyIntegrable G volume) :
    let g := (1 - χ) * G
    Integrable g ∧ ∃ L : Tempered n, Induces (fourierDual L) g ∧
      SmoothOutput (restrictTest L) := by
  let c : E n → ℂ := 1 - χ
  have hcc : Continuous c := continuous_const.sub hc.1.continuous
  have hcs : HasCompactSupport c := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) 2)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    exact hx (by simp [c,hc.2.2 x h.le])
  have hi : Integrable (c * G) := hg.integrable_smul_left_of_hasCompactSupport hcc hcs
  have hm (j : ℕ) : Integrable (fun x => ‖x‖ ^ j * ‖(c * G) x‖) := by
    let d := fun x => ‖x‖ ^ j • c x
    have hd : Continuous d := (continuous_norm.pow j).smul hcc
    have hs : HasCompactSupport d := by
      apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport c) from hcs)
      intro x hx
      exact subset_tsupport c (fun hz => hx (by simp [d,hz]))
    simpa only [d,Pi.mul_apply,smul_eq_mul,norm_mul,norm_smul,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) j),mul_assoc] using
      (hg.integrable_smul_left_of_hasCompactSupport hd hs).norm
  obtain ⟨hL,_,hiL⟩ := TemperedTransform.l1 _ hi
  let B := regularLp_value (memLp_one_iff_integrable.mpr hi).toLp
  refine ⟨hi,inverseFourierDual B,?_,inverseFourier (c * G),(lowSmooth hi hm).1,
    fun φ => (hiL (P102.U4.testToSchwartz n ℂ φ)).2⟩
  rw [((TemperedTransform.dual n).2.2 B).2]
  exact hL

lemma add_output {u v : DistributionSpace (n := n) ⊤}
    (hu : SmoothOutput u) (hv : SmoothOutput v) : SmoothOutput (u+v) := by
  obtain ⟨f,hf,ef⟩ := hu
  obtain ⟨g,hg,eg⟩ := hv
  refine ⟨f+g,hf.add hg,fun φ => ?_⟩
  have hi {p : E n → ℂ} (hp : Continuous p) : Integrable (fun x => p x * φ x) :=
    (hp.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  change u φ + v φ = _
  rw [ef,eg]
  simp only [testPairing,euclideanVolume,Pi.add_apply,add_mul]
  exact (integral_add (hi hf.continuous) (hi hg.continuous)).symm

lemma split_eq {p l F : E n → ℂ} {H L : Tempered n}
    (hh : Induces (fourierDual H) (p * F)) (hl : Induces (fourierDual L) (l * F)) :
    applySymbol (p + l) F = H + L := by
  apply chosen
  intro φ
  have e : (fun x => ((p+l)*F) x * φ x) =
      (fun x => (p*F) x * φ x) + (fun x => (l*F) x * φ x) := by
    funext x
    simp [add_mul]
  rw [e]
  refine ⟨(hh φ).1.add (hl φ).1,?_⟩
  change fourierDual H φ + fourierDual L φ = _
  rw [(hh φ).2,(hl φ).2]
  exact (integral_add (hh φ).1 (hl φ).1).symm

open DetectorConstruction (Multiplier partials_vanish disp disp_schwartz sch response response_eq
  inv_pair Whole)
open KernelLimit

lemma invisible {χ : E n → ℂ} (hn : 2 ≤ n)
    {K : Kernel (n := n) ⊤} (hs : HasLeftSymbol (1 - (n : ℝ)) K (liftSym (χ * symbol a)))
    (x ξ : E n) (h : ξ ≠ 0)
    (h₁ : ∀ᶠ v in 𝓝 (dir ξ h), a v = 0)
    (h₂ : ∀ᶠ v in 𝓝 (⟨-(dir ξ h).val,by simp⟩ : Direction n), a v = 0) :
    (x,ξ) ∉ kernelMicrosupport K := by
  let D := {y : E n | y ≠ 0 ∧ weight a y = 0}
  let G := (Set.univ : Set (E n)) ×ˢ interior D
  have ho : OpenCone Set.univ G := by
    refine ⟨isOpen_univ.prod isOpen_interior,fun z hz =>
      ⟨trivial,(show z.2 ∈ D from interior_subset hz.2).1,fun t ht => ⟨trivial,?_⟩⟩⟩
    apply mem_interior_iff_mem_nhds.mpr
    have ht' : Continuous (fun y : E n => t⁻¹ • y) := by fun_prop
    have e := ht'.tendsto (t • z.2)
    rw [inv_smul_smul₀ ht.ne'] at e
    filter_upwards [e.eventually (mem_interior_iff_mem_nhds.mp hz.2)] with y hy
    have hy' : t⁻¹ • y ∈ D := hy
    have he := weight_scale a hy'.1 ht
    rw [smul_inv_smul₀ ht.ne'] at he
    exact ⟨fun eq => hy'.1 (by simp [eq]),he.trans hy'.2⟩
  have hz : (x,ξ) ∈ G := ⟨trivial,mem_interior_iff_mem_nhds.mpr
    ((eventually_ne_nhds h).and (weight_zero h h₁ h₂))⟩
  have zero (z : E n × E n) (h : z ∈ G) : liftSym (χ * symbol a) z = 0 := by
    have he : z.2 ∈ D := interior_subset h.2
    simp [liftSym,symbol_eq hn,mult,angular_eq,he.2]
  intro H
  refine H.2.2 ⟨⊤,_,_,G,⟨K,⟨le_rfl,fun _ => rfl⟩,hs⟩,hz,⟨_,hs.1⟩,ho,?_⟩
  intro s _ X B _ _ _ hXB α β
  refine ⟨0,le_rfl,fun y hy v hv t ht => ?_⟩
  have he := ho.1.eventually_mem ((ho.2 (y,v) (hXB ⟨hy,hv⟩)).2.2 t ht)
  unfold mixed
  rw [partials_vanish (he.mono zero),norm_zero,zero_mul]

lemma order_zero {p : E n → ℂ} (hn : 2 ≤ n)
    (hs : IsSymbol Set.univ (1 - (n : ℝ)) (liftSym p)) : Multiplier p := by
  refine ⟨hs.1,hs.2.1,fun K hu hk α β => ?_⟩
  obtain ⟨C,hC,hb⟩ := hs.2.2 K hu hk α β
  refine ⟨C,hC,fun x hx ξ => (hb x hx ξ).trans ?_⟩
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ rho ξ from Real.one_le_sqrt.mpr (by simp)) (by linarith)) hC

def bump (n : ℕ) : ContDiffBump (0 : E n) := ⟨1,2,one_pos,one_lt_two⟩
def diag (z : E n × E n) : ℂ := bump n (z.1-z.2)

lemma diag_cut (n : ℕ) : ProperAction.DiagonalCutoff (n := n) ⊤ diag := by
  refine ⟨(Complex.ofRealCLM.contDiff.comp ((bump n).contDiff.comp
    (contDiff_fst.sub contDiff_snd))).contDiffOn,fun x _ => ?_,fun C _ hc => ?_⟩
  · have he := (continuous_fst.sub continuous_snd : Continuous
      (fun z : E n × E n => z.1-z.2)).tendsto (x,x)
    change Tendsto _ _ (𝓝 (x - x)) at he
    rw [sub_self] at he
    filter_upwards [he.eventually (bump n).eventuallyEq_one] with z hz
    simp [diag,show bump n (z.1-z.2) = 1 from hz]
  · refine ⟨Metric.cthickening 2 C,Set.subset_univ _,hc.cthickening,fun z _ hz => ?_⟩
    have he : dist z.1 z.2 ≤ 2 := by
      by_contra! e
      exact hz (by simp [diag,(bump n).zero_of_le_dist (show (bump n).rOut ≤
        dist (z.1-z.2) 0 by rw [dist_zero_right,← dist_eq_norm]; exact e.le)])
    exact ⟨fun h => Metric.mem_cthickening_of_dist_le _ _ _ _ h (by rwa [dist_comm]),
      fun h => Metric.mem_cthickening_of_dist_le _ _ _ _ h he⟩

lemma tail_exists {p : E n → ℂ} (hp : Multiplier p) :
    ∃ k : SchwartzTests n, ∀ y, k y = (1 - (bump n y : ℂ)) * disp p y := by
  obtain ⟨k,hk⟩ := disp_schwartz hp 1 one_pos
  let b : Whole n := ⟨fun y => (bump n y : ℂ),Complex.ofRealCLM.contDiff.comp
    (bump n).contDiff,(bump n).hasCompactSupport.comp_left (g := Complex.ofReal)
      (by simp),Set.subset_univ _⟩
  have ht := DetectorConstruction.tail_growth b
  refine ⟨SchwartzMap.smulLeftCLM ℂ (DetectorConstruction.tailCut b) k,fun y => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  change (1 - (bump n y : ℂ)) * k y = _
  rcases le_total 1 ‖y‖ with h|h
  · rw [hk y h]
  · simp [(bump n).one_of_mem_closedBall (show y ∈ Metric.closedBall (0 : E n)
      (bump n).rIn by rw [Metric.mem_closedBall,dist_zero_right];exact h)]

lemma diag_smooth (n : ℕ) : ContDiff ℝ ∞ (@diag n) :=
  Complex.ofRealCLM.contDiff.comp ((bump n).contDiff.comp (contDiff_fst.sub contDiff_snd))

lemma tail_kernel {p : E n → ℂ} (hp : Multiplier p)
    {J K : Kernel (n := n) ⊤} (hj : IsAmplitudeKernel (left (liftSym p)) J)
    (hk : IsAmplitudeKernel (ProperAction.cut diag (liftSym p)) K)
    {k : SchwartzTests n} (he : ∀ y, k y = (1 - (bump n y : ℂ)) * disp p y)
    (φ : KernelTest (n := n) ⊤) :
    J φ - K φ = kernelPairing (fun z => k (z.1-z.2)) φ := by
  let ψ : KernelTest (n := n) ⊤ := ⟨fun z => diag z * φ z,
    (diag_smooth n).mul φ.contDiff,φ.hasCompactSupport.mul_left,fun _ _ => ⟨trivial,trivial⟩⟩
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have eq : K φ = J ψ := by
    apply tendsto_nhds_unique (hk χ hχ φ)
    apply (hj χ hχ ψ).congr'
    filter_upwards with ε
    apply integral_congr_ae
    filter_upwards with z
    change cutoffKernel _ _ _ z * (diag z * φ z) = _
    rw [← mul_assoc]
    congr 1
    unfold cutoffKernel inverseFourier
    rw [mul_assoc,← integral_mul_const]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [left,ProperAction.cut]
    ring
  have hs : tsupport (φ - ψ : KernelTest (n := n) ⊤) ⊆ offDiag (⊤ : TopologicalSpace.Opens (E n)) := by
    intro z hz
    refine ⟨⟨trivial,trivial⟩,fun e => ?_⟩
    have hz' := (diag_cut n).2.1 z.1 trivial
    rw [← show z = (z.1,z.1) from Prod.ext rfl e.symm] at hz'
    apply (mem_closure_iff_frequently.mp hz)
    filter_upwards [hz'] with w hw
    change ¬ φ w - diag w * φ w ≠ 0
    simp [hw]
  have ha : IsAmplitude (⊤ : TopologicalSpace.Opens (E n)) 0 (left (liftSym p)) :=
    leftAmplitude (U := ⊤) hp
  have good := good_of_amp (U := ⊤) ha
  rw [eq,← map_sub,pairing_of_uniform ha hj (limit_rule.smooth good).continuousOn _ hs hχ
    (good.uniformK hχ hs (φ - ψ).hasCompactSupport)]
  apply integral_congr_ae
  filter_upwards with z
  have hd : limitK (left (liftSym p)) z = disp p (z.1-z.2) := by
    simp only [DetectorConstruction.disp,limitK,cutoffKernel,left,liftSym,sub_zero]
  change limitK _ z * (φ z - diag z * φ z) = _
  rw [hd,he]
  unfold diag
  ring

open TemperedTransform (forward_apply inverse_apply)

lemma raw_pairing {p : E n → ℂ} (hp : Multiplier p)
    {J : Kernel (n := n) ⊤} (hj : IsAmplitudeKernel (left (liftSym p)) J)
    (u v : Whole n) :
    kernelAction J u v = testPairing (response p (sch v)) u := by
  let w := SchwartzMap.smulLeftCLM ℂ p (inverseFourierSchwartz n (sch v))
  have hi := TemperedTransform.l1 u (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)
  have hg : Integrable (p * fourier u) := by
    have e : p * fourier u = ⇑(SchwartzMap.smulLeftCLM ℂ p (fourierSchwartz n (sch u))) := by
      funext x
      rw [SchwartzMap.smulLeftCLM_apply_apply hp.growth,forward_apply]
      rfl
    rw [e]
    exact SchwartzMap.integrable _
  rw [KernelLimit.agreement (U := ⊤) (m := 0) (a := liftSym p) hp hj]
  change testPairing (inverseFourier (p * fourier u)) (sch v) = _
  rw [inv_pair _ hg]
  calc
    _ = testPairing (fourier u) w := by
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [Pi.mul_apply,w,SchwartzMap.smulLeftCLM_apply_apply hp.growth,smul_eq_mul]
      ring
    _ = _ := by
      refine (hi.2.1 w).2.symm.trans ((hi.1 (fourierSchwartz n w)).2.trans ?_)
      exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

open private tested from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction in
lemma tail_pairing (k : SchwartzTests n) (u v : Whole n) :
    kernelPairing (fun z => k (z.1-z.2)) (kernelTensor v u) =
      testPairing (response (fourier k) (sch v)) u := by
  have hfk : (fourier k).HasTemperateGrowth := by
    rw [← forward_apply]
    exact SchwartzMap.hasTemperateGrowth _
  have hi := tested (U := ⊤) (k.smooth'.comp (contDiff_fst.sub contDiff_snd)).contDiffOn
    (kernelTensor v u)
  unfold kernelPairing euclideanVolume
  unfold euclideanVolume at hi
  erw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  let τ : Whole n := ⟨fun z => v (z+y),v.contDiff.comp (contDiff_id.add contDiff_const),
    v.hasCompactSupport.comp_homeomorph (Homeomorph.addRight y),Set.subset_univ _⟩
  rw [response_eq hfk _ y τ (fun _ => rfl),← inv_pair _
    (by rw [← forward_apply];exact SchwartzMap.integrable _),(FourierScale.schwartz k).2.2.1]
  unfold testPairing euclideanVolume
  erw [← integral_mul_const,← integral_add_right_eq_self
    (fun x => k (x-y) * kernelTensor v u (x,y)) y]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_right]
  exact (mul_assoc _ _ _).symm

lemma transpose_eq {p : E n → ℂ} (hp : Multiplier p)
    {J K : Kernel (n := n) ⊤} (hj : IsAmplitudeKernel (left (liftSym p)) J)
    (hk : IsAmplitudeKernel (ProperAction.cut diag (liftSym p)) K)
    {k : SchwartzTests n} (he : ∀ y, k y = (1 - (bump n y : ℂ)) * disp p y)
    {S : Whole n →L[ℂ] Whole n} (hs : ∀ u v, kernelAction K u v = testPairing (S v) u)
    (v : Whole n) : response p (sch v) - response (fourier k) (sch v) = sch (S v) := by
  apply SchwartzMap.ext
  have e := ProperCalculus.pairing_ext
    (response p (sch v) - response (fourier k) (sch v)).continuous (S v).continuous
  refine fun x => congrFun (e fun u => ?_) x
  have eq := tail_kernel hp hj hk he (kernelTensor v u)
  change kernelAction J u v - kernelAction K u v = _ at eq
  rw [raw_pairing hp hj,hs,tail_pairing] at eq
  have hi (f : SchwartzTests n) : Integrable (fun y => f y * u y) :=
    (f.continuous.mul u.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_left
  let f := response p (sch v)
  let g := response (fourier k) (sch v)
  have eh : testPairing (f-g : SchwartzTests n) u = testPairing f u - testPairing g u := by
    change (∫ x, (f x - g x) * u x) = _
    simp_rw [sub_mul]
    exact integral_sub (hi f) (hi g)
  rw [eh]
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp eq)

lemma high_output {p : E n → ℂ} (hp : Multiplier p)
    {J K : Kernel (n := n) ⊤} (hj : IsAmplitudeKernel (left (liftSym p)) J)
    (hk : IsAmplitudeKernel (ProperAction.cut diag (liftSym p)) K)
    {A} (ha : LocalMapping.DualAction K A)
    (u : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport u))
    {H : Tempered n} (hh : Induces (fourierDual H) (p * compactFourier u h)) :
    SmoothOutput (restrictTest H - A u) := by
  obtain ⟨S,hs,es⟩ := ha
  obtain ⟨k,he⟩ := tail_exists hp
  obtain ⟨T,ht,_,hf,_,hc,M,hM⟩ := CompactTransform.compact u h
  let F := compactFourier u h
  have hg : F.HasTemperateGrowth := temperate hc M hM
  let g := SchwartzMap.smulLeftCLM ℂ F (fourierSchwartz n k)
  have hfk : (fourier k).HasTemperateGrowth := by
    rw [← forward_apply]
    exact SchwartzMap.hasTemperateGrowth _
  refine ⟨inverseFourierSchwartz n g,(inverseFourierSchwartz n g).smooth',fun v => ?_⟩
  have eq : H (sch v) = T (response p (sch v)) := by
    let w := inverseFourierSchwartz n (sch v)
    change _ = fourierDual T (SchwartzMap.smulLeftCLM ℂ p w)
    rw [← show fourierDual H w = H (sch v) from
      DFunLike.congr_fun ((TemperedTransform.dual n).2.2 H).1 (sch v),(hh w).2,(hf _).2]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [Pi.mul_apply,SchwartzMap.smulLeftCLM_apply_apply hp.growth,smul_eq_mul]
    ring
  change H (sch v) - A u v = testPairing (inverseFourierSchwartz n g) (sch v)
  rw [eq,es,← ht]
  change T _ - T (sch (S v)) = _
  rw [← transpose_eq hp hj hk he hs,map_sub,sub_sub_cancel]
  change fourierDual T (SchwartzMap.smulLeftCLM ℂ (fourier k)
    (inverseFourierSchwartz n (sch v))) = _
  rw [(hf _).2,inverse_apply,inv_pair _ g.integrable]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold g
  rw [SchwartzMap.smulLeftCLM_apply_apply hg,SchwartzMap.smulLeftCLM_apply_apply hfk,
    forward_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem localization_conditional : Expected.localization := by
  intro n hn a ha
  let : NeZero n := ⟨by omega⟩
  obtain ⟨χ,hχ⟩ := cut_exists n
  let p := χ * symbol a
  let l := (1 - χ) * symbol a
  let m := 1 - (n : ℝ)
  have hp := high (m := m) (weight_smooth ha) hχ
  have hk := kernels (m := m) (by unfold m;linarith) (weight_smooth ha) hχ
  rw [← symbol_eq hn] at hp hk
  have hs : IsSymbol Set.univ m (liftSym p) := by
    obtain ⟨_,_,h,_⟩ := hp
    exact h.1
  obtain ⟨K,hK,hproper,hleft⟩ := ProperAction.quantize (U := ⊤) hs diag (diag_cut n)
  obtain ⟨_,_,_,S,_,hS,_,_,A,_,hA,_⟩ := ProperAction.actions hproper
  have hd : LocalMapping.DualAction K A := ⟨S,fun u v => hS.1 v u,hA⟩
  refine ⟨χ,hχ,hp,diag,diag_cut n,K,hK,hproper,hleft,
    fun x ξ h => ⟨visible hn ha hχ hleft x ξ h,invisible hn hleft x ξ h⟩,A,hd,?_⟩
  intro u h
  let F := compactFourier u h
  obtain ⟨_,_,_,_,_,_,hhigh,_⟩ := hk
  obtain ⟨H,hh,_⟩ := hhigh.2.2 u h
  have hiSym := (growth (m := m) (by unfold m; linarith) (weight_smooth ha)).1
  rw [← symbol_eq hn] at hiSym
  obtain ⟨_,_,_,_,_,hF,_⟩ := CompactTransform.compact u h
  have hi : LocallyIntegrable (symbol a * compactFourier u h) volume := hiSym.mul_continuous hF.continuous
  have hl := low_output hχ hi
  rw [← mul_assoc] at hl
  obtain ⟨hiL,L,hL,hls⟩ := hl
  obtain ⟨J,hj,_⟩ := hleft.2
  have hhs := high_output (order_zero hn hs) hj hK hd u h hh
  have e : p + l = symbol a := by unfold p l;ring
  have en : N a u h = restrictTest H + restrictTest L := by
    have he := split_eq (p := p) (l := l) (F := F) hh hL
    rw [e] at he
    unfold N
    rw [he]
    rfl
  dsimp only
  rw [chosen (p := l) (F := F) hL,chosen (p := p) (F := F) hh]
  refine ⟨hiL,hL,hh,en,hls,hhs,?_⟩
  rw [en,add_sub_right_comm]
  exact add_output hhs hls

/-- Compatibility of the distributional definition with the test formula on their
common domain, using density to identify the two transforms. -/
theorem compact_agreement (identity : MaskedMultiplier.Expected.identity)
    (hn : 2 ≤ n) (ha : SmoothMask a)
    (f : SchwartzTests n) (u : DistributionSpace (n := n) ⊤)
    (h : IsCompact (relativeSupport u)) (hu : ∀ v : Whole n, u v = testPairing f v) :
    ∀ v : Whole n, N a u h v = testPairing (normal a f) v := by
  obtain ⟨T,ht,_,hf,_,hc,_⟩ := CompactTransform.compact u h
  obtain ⟨hr,hfr,_⟩ := TemperedTransform.l1 f f.integrable
  let R := regularLp_value (memLp_one_iff_integrable.mpr f.integrable).toLp
  have e : T = R := by
    apply DFunLike.coe_injective
    apply (P102.U4.testToSchwartz_denseRange n ℂ).equalizer T.continuous R.continuous
    funext v
    exact (ht v).trans ((hu v).trans (hr (sch v)).2.symm)
  have eq : compactFourier u h = fourier f := by
    apply ProperCalculus.pairing_ext hc.continuous (FourierScale.l1 f f.integrable).1
    intro v
    rw [e] at hf
    exact (hf (sch v)).2.symm.trans (hfr (sch v)).2
  intro v
  rw [N,eq]
  exact ((agreement_conditional identity hn a ha).2.1 f).2.1 (sch v) |>.2

end JointExpansions.AN16.LocalizedMask

theorem _root_.«JointExpansions».«AN16».«LocalizedMask».«agreement» : _root_.«JointExpansions».«AN16».«LocalizedMask».«Expected».«agreement» :=
  @_root_.«JointExpansions».«AN16».«LocalizedMask».«agreement_conditional» (@_root_.«JointExpansions».«AN16».«MaskedMultiplier».«identity»)
theorem _root_.«JointExpansions».«AN16».«LocalizedMask».«localization» : _root_.«JointExpansions».«AN16».«LocalizedMask».«Expected».«localization» :=
  @_root_.«JointExpansions».«AN16».«LocalizedMask».«localization_conditional»
