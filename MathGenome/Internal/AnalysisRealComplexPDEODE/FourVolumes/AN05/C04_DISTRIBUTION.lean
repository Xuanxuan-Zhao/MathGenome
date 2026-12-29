import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_DISTRIBUTION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_REGULARIZATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Filter Set Metric Topology
open scoped ContDiff ENNReal
namespace FourVolumes.AN05
open private secondRay Hess traceH traceCriterion leviTrace from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
open private ofTest testLine Test addPsh scalePsh zeroPsh from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
namespace DistributionLevi
open Regularization Mollify
variable {n : ℕ} {U : Opens (Cn n)} {f : Cn n → ℝ} {u : Cn n → EReal}

lemma scale {a : ℝ} (ha : 0 ≤ a) (h : Admits U f) :
    Admits U (fun z => a * f z) := by
  obtain ⟨w, hw, he⟩ := h
  rcases ha.eq_or_lt with rfl | hp
  · exact ⟨_, zeroPsh U.isOpen, Eventually.of_forall fun z => by simp⟩
  refine ⟨_, scalePsh hw hp, ?_⟩
  filter_upwards [he] with z hz
  simp only [hz, EReal.coe_mul]

theorem cone : Expected.cone := by
  intro n U
  refine ⟨⟨_, zeroPsh U.isOpen, Eventually.of_forall fun z => by simp⟩, ?_⟩
  intro f g hf hg a b ha hb
  obtain ⟨w, hw, ew⟩ := scale ha hf
  obtain ⟨v, hv, ev⟩ := scale hb hg
  refine ⟨_, addPsh hw hv, ?_⟩
  filter_upwards [ew,ev] with z hz ez
  simp only [hz,ez,EReal.coe_add]

lemma kernel (n : ℕ) : ∃ k : GlobalTest n ℝ, ProbabilityKernel k ∧ IsRadialMollifier k := by
  let b := fun z : Cn n => Real.smoothTransition (1 - euclideanLength z ^ 2)
  have bs : ContDiff ℝ ∞ b := by
    apply Real.smoothTransition.contDiff.comp
    apply contDiff_const.sub
    have e : (fun z : Cn n => euclideanLength z ^ 2) =
        fun z => ∑ j, ((z j).re ^ 2 + (z j).im ^ 2) := by
      funext z
      rw [euclideanLength, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun j _ => by linarith [Complex.sq_norm_sub_sq_re (z j)]
    rw [e]
    apply ContDiff.sum
    intro j _
    exact ((Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) j)).pow 2).add
      ((Complex.imCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) j)).pow 2)
  have bn : 0 ≤ b := fun _ => Real.smoothTransition.nonneg _
  have hb : Function.support b ⊆ euclideanBall 0 1 := by
    intro x hx
    change euclideanLength (x - 0) < 1
    rw [sub_zero]
    by_contra! h
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith))
  have ht : tsupport b ⊆ euclideanClosedBall 0 1 :=
    closure_minimal (fun x hx => show euclideanDist x 0 ≤ 1 from le_of_lt (hb hx)) (Radial.compact _ zero_le_one).isClosed
  have hc : HasCompactSupport b :=
    (Radial.compact _ zero_le_one).of_isClosed_subset (isClosed_tsupport _) ht
  let m := ∫ z, b z
  have hm : 0 < m := bs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc bn
    (show b 0 ≠ 0 by simp [b,euclideanLength,Real.smoothTransition.one])
  let k : GlobalTest n ℝ := ⟨fun z => m⁻¹ * b z, contDiff_const.mul bs,
    hc.mul_left,subset_univ _⟩
  have kn : ∀ z, 0 ≤ k z := fun z => mul_nonneg (inv_nonneg.mpr hm.le) (bn z)
  have ki : (∫ z, k z ∂lebesgueVolume n) = 1 := by
    change (∫ z, m⁻¹ * b z) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  have ks : Function.support k ⊆ Function.support b :=
    fun x hx e => hx (by change m⁻¹ * b x = 0; rw [e,mul_zero])
  refine ⟨k, ⟨kn,(closure_mono ks).trans ht,ki⟩, k.contDiff, kn, ?_, ks.trans hb, ki⟩
  intro z w h
  change m⁻¹ * b z = m⁻¹ * b w
  simp only [b,h]

lemma finiteComponent (h : Represents U f u) :
    ∀ x ∈ (U : Set (Cn n)), ∃ a ∈ connectedComponentIn (U : Set (Cn n)) x, u a ≠ ⊥ := by
  intro x hx
  have ho := U.isOpen.connectedComponentIn (x := x)
  have hn := ho.measure_pos (volume : Measure (Cn n)) ⟨x, mem_connectedComponentIn hx⟩
  have he := (ae_restrict_iff' U.isOpen.measurableSet).mp h.2
  have : (ae ((lebesgueVolume n).restrict (connectedComponentIn (U : Set (Cn n)) x))).NeBot :=
    ae_restrict_neBot.mpr hn.ne'
  obtain ⟨a,ha,ea⟩ := ((ae_restrict_mem ho.measurableSet).and (ae_restrict_of_ae he)).exists
  exact ⟨a,ha,by rw [ea (connectedComponentIn_subset _ _ ha)]; simp⟩

variable {k : GlobalTest n ℝ} {ε : ℝ} {z : Cn n}

lemma conv_eq (h : Represents U f u) (hf : LocallyIntegrableOn f U (lebesgueVolume n))
    (he : 0 < ε) (hz : z ∈ convolutionDomain U (scaledKernel ℝ k ε)) :
    conv u k ε z = smoothBy (regularDistribution U f hf) (scaledKernel ℝ k ε) z := by
  rw [smoothBy_eq _ _ hz, Distributions.regularDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mp h.2] with y hy
  change rescaledMollifier k ε (z-y) * (u y).toReal = scaledKernel ℝ k ε (z-y) * f y
  rw [show rescaledMollifier k ε (z-y) = scaledKernel ℝ k ε (z-y) by
    rw [scaled_real he,inv_pow]; rfl]
  by_cases e : scaledKernel ℝ k ε (z-y) = 0
  · simp [e]
  rw [hy (hz (subset_closure (show z-y ∈ Function.support (scaledKernel ℝ k ε) from e))),
    EReal.toReal_coe]

lemma localInt (h : Represents U f u) : LocallyIntegrableOn f U (lebesgueVolume n) := by
  apply ((regularization h.1 (finiteComponent h)).1.1).congr
  filter_upwards [h.2] with y hy
  simp [hy]

theorem uniqueness : Expected.uniqueness := by
  intro n U f u w hu hw z hz
  obtain ⟨k,hk,hr⟩ := kernel n
  have h (v : Cn n → EReal) (hv : Represents U f v) :
      Tendsto (fun ε => (↑(smoothBy (regularDistribution U f (localInt hu))
        (scaledKernel ℝ k ε) z) : EReal)) (𝓝[>] 0) (𝓝 (v z)) := by
    apply ((regularization hv.1 (finiteComponent hv)).2 hr |>.2.1 z hz).2.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_domain (U := U) ℝ hk
      (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)] with ε he hd
    exact congrArg (fun t : ℝ => (t : EReal)) (conv_eq hv (localInt hu) he (hd (mem_singleton z)))
  exact tendsto_nhds_unique (h u hu) (h w hw)

lemma second (T : ScalarDistribution U ℝ) (v : Cn n) (hz : z ∈ convolutionDomain U k) :
    Hess (smoothBy T k) z v v = smoothBy (distDeriv v (distDeriv v T)) k z := by
  obtain ⟨ho,hs,hd⟩ := mollifyInterior T k
  have H : (fun x => fderiv ℝ (smoothBy T k) x v) =ᶠ[𝓝 z] smoothBy (distDeriv v T) k := by
    filter_upwards [ho.mem_nhds hz] with x hx
    rw [← (hd v x hx).1, ((hs.contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)).lineDeriv_eq_fderiv]
  have h := (((hs.contDiffAt (ho.mem_nhds hz)).fderiv_right (m := 1)
    (by simp)).differentiableAt (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  rw [← ((mollifyInterior (distDeriv v T) k).2.2 v z hz).1, ← H.lineDeriv_eq,
    h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
  simp [Hess]

lemma trace_pair (T : ScalarDistribution U ℝ) (v : Cn n) (hz : z ∈ convolutionDomain U k) :
    traceH (smoothBy T k) z v = smoothBy (lineTrace T v) k z := by
  unfold traceH
  rw [second T v hz, second T _ hz, smoothBy_eq _ _ hz, smoothBy_eq _ _ hz,
    smoothBy_eq _ _ hz]
  rfl

lemma psh_smooth (T : ScalarDistribution U ℝ) (h : Positive T) (hk : ∀ x, 0 ≤ k x) :
    IsPlurisubharmonicOn (convolutionDomain U k) (fun z => ↑(smoothBy T k z)) := by
  obtain ⟨ho,hs,_⟩ := mollifyInterior T k
  apply (traceCriterion ho (hs.of_le (by simp))).mpr
  intro z hz v _
  rw [trace_pair T v hz, smoothBy_eq _ _ hz]
  exact h v _ (fun x => hk (z-x))

lemma necessary (hf : LocallyIntegrableOn f U (lebesgueVolume n)) (h : Admits U f) :
    Positive (regularDistribution U f hf) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨k,hk,hr⟩ := kernel n
  let T := regularDistribution U f hf
  intro v φ hφ
  apply ge_of_tendsto (mollifyTest (lineTrace T v) k hk φ)
  filter_upwards [self_mem_nhdsWithin, eventually_domain (U := U) ℝ hk
    φ.hasCompactSupport φ.tsupport_subset, small U.isOpen φ.hasCompactSupport
    φ.tsupport_subset] with ε he hd hs
  apply integral_nonneg
  intro x
  by_cases hx : φ x = 0
  · simp [hx]
  have hx' : x ∈ tsupport φ := subset_closure hx
  apply mul_nonneg (hφ x)
  rw [← trace_pair T v (hd hx')]
  have H : conv u k ε =ᶠ[𝓝 x] smoothBy T (scaledKernel ℝ k ε) :=
    by filter_upwards [(domain_open _).mem_nhds (hd hx')] with y hy using conv_eq hu hf he hy
  have E := H.fderiv (𝕜 := ℝ)
  unfold traceH Hess
  rw [← E.fderiv_eq (𝕜 := ℝ)]
  obtain ⟨hc,hp⟩ := ((regularization hu.1 (finiteComponent hu)).2 hr).1 ε he
  by_cases hv : v = 0
  · simp [hv]
  exact (traceCriterion hp.1 (hc.of_le (by simp))).mp hp x (hs hx') v hv

lemma inside (hr : IsRadialMollifier k) (he : 0 < ε)
    (hz : z ∈ smoothingRegion U ε) : z ∈ convolutionDomain U (scaledKernel ℝ k ε) := by
  have hs : tsupport (scaledKernel ℝ k ε) ⊆ euclideanClosedBall 0 ε := by
    apply closure_minimal _ (Radial.compact _ he.le).isClosed
    intro x hx
    have h : ε⁻¹ • x ∈ Function.support k := by
      intro e
      exact hx (by rw [scaled_real he,e,mul_zero])
    have b := hr.2.2.2.1 h
    simp only [euclideanBall,mem_ofPred_eq,euclideanDist,sub_zero,Radial.len_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr he),inv_mul_lt_iff₀ he,mul_one] at b
    simpa [euclideanClosedBall,euclideanDist] using b.le
  intro y hy
  apply region_ball hz
  have b := hs (show z-y ∈ tsupport (scaledKernel ℝ k ε) from hy)
  change euclideanLength (y-z) ≤ ε
  rw [← neg_sub]
  simpa [euclideanClosedBall,euclideanDist,euclideanLength,norm_sub_rev (z _) (y _)] using b

variable {T : ScalarDistribution U ℝ}
def reg (T : ScalarDistribution U ℝ) (k : GlobalTest n ℝ) (ε : ℝ) :=
  smoothBy T (scaledKernel ℝ k ε)

lemma iterLimit (T : ScalarDistribution U ℝ) (hk : ProbabilityKernel k)
    (hr : IsRadialMollifier k) (he : 0 < ε) (hz : z ∈ smoothingRegion U ε) :
    Tendsto (fun η => conv (fun w => ↑(reg T k η w)) k ε z) (𝓝[>] 0) (𝓝 (reg T k ε z)) := by
  unfold reg
  rw [smoothBy_eq T _ (inside hr he hz)]
  convert mollifyTest T k hk (reflectedTest U _ z (inside hr he hz)) using 1
  funext η
  apply integral_congr_ae
  filter_upwards with y
  change rescaledMollifier k ε (z-y) * (↑(reg T k η y) : EReal).toReal =
    scaledKernel ℝ k ε (z-y) * reg T k η y
  rw [EReal.toReal_coe,scaled_real he,inv_pow]
  rfl

lemma monoReg (hp : Positive T) (hk : ProbabilityKernel k) (hr : IsRadialMollifier k)
    (he : 0 < ε) (hz : z ∈ smoothingRegion U ε) {δ : ℝ} (hd : 0 < δ) (hle : δ ≤ ε) :
    reg T k δ z ≤ reg T k ε z := by
  have hz' : z ∈ smoothingRegion U δ := by
    obtain ⟨r,h,b⟩ := hz
    exact ⟨r,hle.trans_lt h,b⟩
  apply le_of_tendsto_of_tendsto (iterLimit T hk hr hd hz') (iterLimit T hk hr he hz)
  filter_upwards [self_mem_nhdsWithin, eventually_domain (U := U) ℝ hk
    (Radial.compact z he.le) (region_ball hz)] with η hη hsub
  have ps := psh_smooth T hp (scaled_nonneg hk hη)
  exact (Regularization.compare ps (fun x hx =>
    ⟨x,mem_connectedComponentIn hx,by simp⟩) hr he hsub).2 δ hd hle

lemma restrictPsh {D G : Set (Cn n)} (h : IsPlurisubharmonicOn D u)
    (hg : IsOpen G) (hs : G ⊆ D) : IsPlurisubharmonicOn G u := by
  apply ofTest hg ⟨h.2.1.1.mono hs,fun z hz => h.2.1.2 z (hs hz)⟩
  exact fun b d hd a ha => ⟨D,h.1,hs ha,fun _ hr hsub => testLine h b d hd a hr hsub⟩

lemma localPsh (h : ∀ z ∈ (U : Set (Cn n)), ∃ G : Set (Cn n), IsOpen G ∧ z ∈ G ∧
    ∃ w, IsPlurisubharmonicOn G w ∧ EqOn w u G) : IsPlurisubharmonicOn U u := by
  apply ofTest U.isOpen
  · constructor
    · intro z hz y hy
      obtain ⟨G,ho,hz',w,hw,e⟩ := h z hz
      have ht := hw.2.1.1 z hz' y (by change w z < y; rwa [e hz'])
      rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hz')] at ht
      rw [nhdsWithin_eq_nhds.mpr (U.isOpen.mem_nhds hz)]
      filter_upwards [ho.mem_nhds hz',ht] with x hx hxy
      change u x < y; change w x < y at hxy; rwa [← e hx]
    · intro z hz
      obtain ⟨G,_,hz',w,hw,e⟩ := h z hz
      rw [← e hz']
      exact hw.2.1.2 z hz'
  intro b d hd a ha
  obtain ⟨G,ho,hz,w,hw,e⟩ := h _ ha
  refine ⟨G,ho,hz,?_⟩
  intro r hr hs g hg hle
  dsimp
  rw [← e hz]
  apply testLine hw b d hd a hr hs g hg
  intro x hx
  dsimp
  rw [e (hs (sphere_subset_closedBall hx))]
  exact hle x hx

lemma limitPsh (hp : Positive T) (hk : ProbabilityKernel k) (hr : IsRadialMollifier k)
    {s : ℕ → ℝ} (ha : StrictAnti s) (hs : ∀ i, 0 < s i) (ht : Tendsto s atTop (𝓝[>] 0)) :
    ∃ w, IsPlurisubharmonicOn U w ∧ ∀ z ∈ (U : Set (Cn n)),
      Tendsto (fun i => (reg T k (s i) z : EReal)) atTop (𝓝 (w z)) := by
  let F := fun i z => (reg T k (s i) z : EReal)
  let w := fun z => limUnder atTop (fun i => F i z)
  have H (z : Cn n) (hz : z ∈ U) :
      ∃ G : Set (Cn n), IsOpen G ∧ z ∈ G ∧ ∃ v, IsPlurisubharmonicOn G v ∧
        ∀ x ∈ G, Tendsto (fun i => F i x) atTop (𝓝 (v x)) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually
      (small U.isOpen (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)))
    let G := smoothingRegion (U : Set (Cn n)) (s N)
    have ho := region_open U.isOpen (hs N)
    have sub (i : ℕ) : G ⊆ smoothingRegion U (s (i+N)) := by
      rintro x ⟨r,hr',hb⟩
      exact ⟨r,(ha.antitone (Nat.le_add_left N i)).trans_lt hr',hb⟩
    have ps (i : ℕ) : IsPlurisubharmonicOn G (F (i+N)) :=
      restrictPsh (psh_smooth T hp (scaled_nonneg hk (hs (i+N)))) ho
        (fun _ hx => inside hr (hs _) (sub i hx))
    have mono (x : Cn n) (hx : x ∈ G) : Antitone (fun i => F (i+N) x) := by
      intro i j hij
      exact EReal.coe_le_coe_iff.mpr (monoReg hp hk hr (hs _) (sub i hx) (hs _)
        (ha.antitone (Nat.add_le_add_right hij N)))
    refine ⟨G,ho,hN N le_rfl (mem_singleton z),_,pshDecreasing _ ps mono,?_⟩
    intro x hx
    exact (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_iInf (mono x hx))
  refine ⟨w,localPsh ?_,?_⟩
  · intro z hz
    obtain ⟨G,ho,hz',v,hv,h⟩ := H z hz
    exact ⟨G,ho,hz',v,hv,fun x hx => (h x hx).limUnder_eq.symm⟩
  · intro z hz
    obtain ⟨G,ho,hz',v,hv,h⟩ := H z hz
    change Tendsto _ _ (𝓝 (limUnder atTop (fun i => F i z)))
    rw [(h z hz').limUnder_eq]
    exact h z hz'

theorem criterion : Expected.criterion := by
  intro n U f hf
  refine ⟨necessary hf,fun hp => ?_⟩
  obtain ⟨k,hk,hr⟩ := kernel n
  obtain ⟨s,ha,hs,ht⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  obtain ⟨w,hw,hwlim⟩ := limitPsh hp hk hr ha hs ht
  refine ⟨w,hw,?_⟩
  have hL := mollifyLp (U := U) k hk 1 le_rfl ENNReal.one_lt_top f
    (fun K hc hsub => memLp_one_iff_integrable.mpr (hf.integrableOn_compact_subset hsub hc))
  haveI := U.isOpen.locallyCompactSpace
  obtain ⟨K,hc,he⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s := (U : Set (Cn n)))).mpr
    (by infer_instance)
  apply (ae_restrict_iUnion_iff K (fun x => w x = (f x : EReal))).mpr _ |>.filter_mono
    (by rw [he])
  intro i
  have sub : K i ⊆ (U : Set (Cn n)) := he ▸ subset_iUnion K i
  have H := (hL.2 _ (hc i) sub).2.comp ht
  obtain ⟨a,ham,hal⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero H).exists_seq_tendsto_ae
  filter_upwards [ae_restrict_mem (hc i).measurableSet,hal] with z hz hlim
  apply tendsto_nhds_unique ((hwlim z (sub hz)).comp ham.tendsto_atTop)
  apply EReal.tendsto_coe.mpr
  apply hlim.congr'
  filter_upwards [(ht.comp ham.tendsto_atTop).eventually
    (eventually_domain (U := U) ℝ hk (hc i) sub)] with j hj
  unfold reg
  simp only [Function.comp_apply] at hj
  rw [smoothBy_eq _ _ (hj hz),Distributions.regularDistribution_apply]
  rfl

def pair (φ : SmoothTest U ℝ) (g : Cn n → ℝ) := ∫ x, φ x * g x ∂lebesgueVolume n

lemma pair_limit {ι : Type} {l : Filter ι} {F : ι → Cn n → ℝ}
    (h : tendstoLocalLp U 1 F l f) (φ : SmoothTest U ℝ) :
    Tendsto (fun i => pair φ (F i)) l (𝓝 (pair φ f)) := by
  let μ := (lebesgueVolume n).restrict (tsupport φ)
  have e (g : Cn n → ℝ) : pair φ g = ∫ x, φ x * g x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])).symm
  simp only [e]
  obtain ⟨c,hc⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨hi,ht⟩ := h.2 _ φ.hasCompactSupport φ.tsupport_subset
  have hf := h.1 _ φ.hasCompactSupport φ.tsupport_subset
  apply tendsto_integral_of_L1 _ (φ.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · filter_upwards [hi] with i hi'
    exact (memLp_one_iff_integrable.mp hi').bdd_mul φ.continuous.aestronglyMeasurable
      (Eventually.of_forall hc)
  have ht' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) ht (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hi] with i hi'
  rw [eLpNorm_one_eq_lintegral_enorm (hi'.sub hf).aestronglyMeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  change ‖φ x * F i x - φ x * f x‖ₑ ≤ ENNReal.ofReal c * ‖F i x - f x‖ₑ
  rw [← mul_sub,enorm_mul]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hc x)

def twice (v : Cn n) (φ : SmoothTest U ℝ) : SmoothTest U ℝ :=
  TestFunction.lineDerivCLM ℝ v (TestFunction.lineDerivCLM (k := ⊤) ℝ v φ)
/-- The test acted on by the distribution is exactly four times the coordinate
Levi form. The two signs from distributional differentiation cancel. -/
lemma testLevi (φ : SmoothTest U ℝ) (v z : Cn n) :
    leviForm φ z v = ((twice v φ z + twice (Complex.I • v) φ z : ℝ) : ℂ) / 4 := by
  have hs : ContDiff ℝ 2 φ := φ.contDiff.of_le (by simp)
  have e (d : Cn n) : twice d φ z = Hess φ z d d := by
    have h := (((hs.contDiffAt (x := z)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const d z)
    have eq : ⇑(TestFunction.lineDerivCLM (k := ⊤) ℝ d φ) =
        fun x => fderiv ℝ φ x d := by
      funext x
      rw [Distributions.testDeriv_apply,(hs.differentiable (by decide) x).lineDeriv_eq_fderiv]
    rw [twice,Distributions.testDeriv_apply,eq,h.differentiableAt.lineDeriv_eq_fderiv,h.fderiv]
    simp [Hess]
  rw [leviTrace hs.contDiffAt,e,e]
  rfl

lemma lineTrace_apply (T : ScalarDistribution U ℝ) (v : Cn n) (φ : SmoothTest U ℝ) :
    lineTrace T v φ = T (twice v φ + twice (Complex.I • v) φ) := by
  simp only [lineTrace,ContinuousLinearMap.add_apply,Distributions.distDeriv_apply,neg_neg,map_add]
  rfl


lemma linePair (hf : LocallyIntegrableOn f U (lebesgueVolume n)) (v : Cn n) (φ : SmoothTest U ℝ) :
    lineTrace (regularDistribution U f hf) v φ =
      pair (twice v φ) f + pair (twice (Complex.I • v) φ) f := by
  simp only [lineTrace,ContinuousLinearMap.add_apply,Distributions.distDeriv_apply,
    neg_neg,Distributions.regularDistribution_apply]
  rfl

theorem closed : Expected.closed := by
  intro n U ι l hl F g ha h
  have hg : LocallyIntegrableOn g U (lebesgueVolume n) :=
    (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
      fun K hs hc => memLp_one_iff_integrable.mp (h.1 K hc hs)
  apply (criterion U g hg).mpr
  intro v φ hφ
  rw [linePair]
  apply ge_of_tendsto ((pair_limit h (twice v φ)).add (pair_limit h (twice (Complex.I • v) φ)))
  filter_upwards [ha] with i hi
  obtain ⟨u,hu⟩ := hi
  rw [← linePair (localInt hu)]
  exact necessary _ ⟨u,hu⟩ v φ hφ

open Laplacian InnerProductSpace

lemma denom {r : ℝ} (hr : r ≤ 1) {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
    0 < 1 - r * ‖x‖ ^ 2 := by
  rw [mem_ball, dist_zero_right] at hx
  nlinarith [norm_nonneg x,mul_le_mul_of_nonneg_right hr (sq_nonneg ‖x‖)]

lemma discSmooth {r : ℝ} (hr : r ≤ 1) :
    ContDiffOn ℝ 2 (discTerm r) (ball (0 : ℂ) 1) := by
  apply ContDiffOn.inv
  · exact (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ (E := ℂ)))).contDiffOn
  exact fun x hx => (denom hr hx).ne'

lemma quad (A B r : ℝ) (h : 0 < 1 - r*A) :
    deriv (deriv (fun t : ℝ => (1 - r * (A + 2*B*t + t^2))⁻¹)) 0 =
      2*r / (1-r*A)^2 + 8*r^2*B^2 / (1-r*A)^3 := by
  let q := fun t : ℝ => 1 - r * (A + 2*B*t + t^2)
  let p := fun t : ℝ => -(r * (2*B + 2*t))
  have hq (t : ℝ) : HasDerivAt q (p t) t := by
    simpa [q,p] using (((((hasDerivAt_id' t).const_mul (2*B)).const_add A).add
      ((hasDerivAt_id' t).pow 2)).const_mul r).const_sub 1
  have h0 : q 0 ≠ 0 := by simpa [q] using h.ne'
  have he : deriv (fun t => (q t)⁻¹) =ᶠ[𝓝 0] (fun t => -p t / q t ^ 2) := by
    filter_upwards [(hq 0).continuousAt.eventually_ne h0] with t ht using
      ((hq t).inv ht).deriv
  have hp : HasDerivAt p (-(r*2)) 0 := by
    simpa [p,Pi.neg_def] using ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2*B)).const_mul r).neg
  change deriv (deriv (fun t => (q t)⁻¹)) 0 = _
  rw [he.deriv_eq]
  change deriv (-p / q^2) 0 = _
  rw [(hp.neg.div ((hq 0).pow 2) (pow_ne_zero _ h0)).deriv]
  simp [p,q]
  field_simp
  ring

lemma discLap {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Δ (discTerm r) z / 4 = r * (1 + r * ‖z‖ ^ 2) / (1 - r * ‖z‖ ^ 2)^3 := by
  have hc := (discSmooth hr).contDiffAt (isOpen_ball.mem_nhds hz)
  have eq (w : ℂ) : ‖w‖ ^ 2 = w.re^2 + w.im^2 := by linarith [Complex.sq_norm_sub_sq_re w]
  have X : (fun t : ℝ => discTerm r (z + t • (1 : ℂ))) =
      fun t => (1 - r * (‖z‖^2 + 2*z.re*t + t^2))⁻¹ := by
    funext t
    simp [discTerm,eq]
    ring_nf; simp
  have Y : (fun t : ℝ => discTerm r (z + t • Complex.I)) =
      fun t => (1 - r * (‖z‖^2 + 2*z.im*t + t^2))⁻¹ := by
    funext t
    simp [discTerm,eq]
    ring_nf; simp
  have hd := denom hr hz
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  change (fderiv ℝ (fderiv ℝ (discTerm r)) z 1 1 + fderiv ℝ (fderiv ℝ (discTerm r)) z Complex.I Complex.I) / 4 = _
  rw [secondRay hc,secondRay hc,X,Y,quad _ _ _ hd,quad _ _ _ hd]
  field_simp
  rw [eq z]
  ring

lemma discUniform (K : Set ℂ) (hc : IsCompact K) (hs : K ⊆ ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun j => discTerm (radius j)) (discTerm 1) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have h : ∀ᶠ q in (𝓝 (1 : ℝ)) ×ˢ (𝓝ˢ K),
      dist (discTerm 1 q.2) (discTerm q.1 q.2) < ε := by
    apply hc.mem_prod_nhdsSet_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    have hd := (denom le_rfl (hs hx)).ne'
    have ht : ContinuousAt (fun p : ℝ × ℂ => dist (discTerm 1 p.2) (discTerm p.1 p.2))
        (1,x) := by
      unfold discTerm
      have h₁ : ContinuousAt (fun p : ℝ × ℂ => 1 - 1 * ‖p.2‖ ^ 2) (1,x) := by fun_prop
      have h₂ : ContinuousAt (fun p : ℝ × ℂ => 1 - p.1 * ‖p.2‖ ^ 2) (1,x) := by fun_prop
      exact (h₁.inv₀ hd).dist (h₂.inv₀ hd)
    exact ht.eventually (gt_mem_nhds (by simpa using he))
  have hr : Tendsto radius atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 : ℝ)
  exact hr.eventually (h.curry.mono fun r h' x hx => h'.self_of_nhdsSet x hx)

lemma divDisc : ¬ IntegrableOn (discTerm 1) (ball (0 : ℂ) 1) := by
  intro h
  let B := ball (0 : ℂ) 1
  let S := fun j => B \ ball (0 : ℂ) (radius j)
  have hr : Tendsto radius atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 : ℝ)
  have hl (j : ℕ) : radius j < 1 := by
    unfold radius
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have ha : Antitone S := by
    intro i j hij x hx
    refine ⟨hx.1,fun e => hx.2 (ball_subset_ball ?_ e)⟩
    unfold radius
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (i : ℝ) ≤ j by exact_mod_cast hij]
  have hi : (⋂ j, S j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    have hm := mem_iInter.mp hz
    obtain ⟨j,hj⟩ := (hr.eventually (lt_mem_nhds (mem_ball.mp (hm 0).1))).exists
    exact (hm j).2 (mem_ball.mpr hj)
  have hm (j) : MeasurableSet (S j) := measurableSet_ball.diff measurableSet_ball
  have ht := tendsto_setIntegral_of_antitone hm ha ⟨0,h.mono_set sdiff_subset⟩
  rw [hi,setIntegral_empty] at ht
  have hp : 0 < volume.real B := by
    exact ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
      (measure_ball_lt_top.ne)
  apply hp.not_ge
  apply ge_of_tendsto ht
  filter_upwards with j
  have h0 : 0 ≤ radius j := by unfold radius; positivity
  have hd : 0 < 1 - radius j ^ 2 := by nlinarith [hl j]
  have hf : volume (S j) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne
  have lower := setIntegral_mono_on (integrableOn_const (C := (1-radius j^2)⁻¹) hf)
    (h.mono_set sdiff_subset) (hm j) (by
      intro x hx
      have hx' := hx.2
      rw [mem_ball,dist_zero_right,not_lt] at hx'
      apply inv_anti₀ (denom le_rfl hx.1)
      nlinarith)
  rw [setIntegral_const,smul_eq_mul] at lower
  refine le_trans (le_of_eq ?_) lower
  dsimp [S,B]
  rw [measureReal_sdiff (ball_subset_ball (hl j).le) measurableSet_ball measure_ball_lt_top.ne]
  have hv : volume.real (ball (0 : ℂ) (radius j)) = radius j^2 * volume.real B := by
    rw [measureReal_def,Measure.addHaar_ball volume _ h0,Complex.finrank_real_complex,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  rw [hv]
  unfold B
  field_simp

theorem discExample : Expected.discExample := by
  refine ⟨?_,discUniform,divDisc⟩
  intro j
  let r := radius j
  have h0 : 0 ≤ r := by unfold r radius; positivity
  have hr : r < 1 := by
    unfold r radius
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hc : ContinuousOn (discTerm r) (closedBall (0 : ℂ) 1) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    exact ne_of_gt (by nlinarith [mul_le_mul_of_nonneg_left h1 h0])
  obtain ⟨c,hc'⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨⟨c,fun z hz => hc' z (ball_subset_closedBall hz)⟩,
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,
    (subharmonic_iff_laplacian_nonneg isOpen_ball (discSmooth hr.le)).mpr ?_,
    fun z hz => discLap hr.le hz⟩
  intro z hz
  have hd := denom hr.le hz
  have h : 0 ≤ Δ (discTerm r) z / 4 := by
    rw [discLap hr.le hz]
    positivity
  linarith

end DistributionLevi
end FourVolumes.AN05
