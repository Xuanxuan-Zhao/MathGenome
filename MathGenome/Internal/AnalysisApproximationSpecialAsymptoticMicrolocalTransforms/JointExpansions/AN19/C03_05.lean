import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SmoothingCompact
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_04
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN19.Fredholm
open BundleCalculus Regularity ClosedDuality CoordinateSobolev SobolevCore
open P102.U4 (WholeTests testToSchwartz zeroExtension coefficientTestProduct)
open JointAnalysis.AN11 (localize localize_spec)
open private synth growth w weight from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private J onto from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
local notation "cmap" => ClosedDuality.coords
variable {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q}
  {m s : ℝ} {P : BundleKernel D R}

lemma support_closed (P : BundleKernel D R) : IsClosed (bundleKernelSupport P) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  simp only [mem_compl_iff, bundleKernelSupport, mem_ofPred_eq, not_not] at hz
  obtain ⟨i,j,W,hi,hj,ho,hw,hs,hv⟩ := hz
  have h₁ := (A.chart i).continuousAt hi |>.comp (continuousAt_fst (p := z))
  have h₂ := (A.chart j).continuousAt hj |>.comp (continuousAt_snd (p := z))
  filter_upwards [continuousAt_fst.preimage_mem_nhds ((A.chart i).open_source.mem_nhds hi),
    continuousAt_snd.preimage_mem_nhds ((A.chart j).open_source.mem_nhds hj),
    (h₁.prodMk_nhds h₂) (ho.mem_nhds hw)] with x hx hy h
  exact fun hn => hn ⟨i,j,W,hx,hy,ho,h,hs,hv⟩

variable [CompactSpace A.Base]

lemma proper_closed (h : IsBundlePsi m P) : Proper m P :=
  ⟨⟨fun _ hc => ((support_closed P).inter (hc.isClosed.preimage continuous_fst)).isCompact,
    fun _ hc => ((support_closed P).inter (hc.isClosed.preimage continuous_snd)).isCompact⟩, h⟩

lemma smooth_null (reg : Regularity.Expected.regularity)
    (hp : IsBundlePsi m P) (he : ∀ z, BundleEllipticAt m P z)
    (u : DistributionSection D) (hu : Null P u) : SmoothOn univ u := by
  obtain ⟨y,hy,hz⟩ := hu
  apply ((reg (proper_closed hp) univ isOpen_univ (fun z _ => he z)).2 u y hy).2.mp
  intro i a χ _
  refine ⟨fun _ => 0,contDiff_const,fun φ => ⟨by simp,?_⟩⟩
  rw [hz]
  erw [(localize_spec _ χ).2]
  simp [testPairing]

lemma null_iff (act : Regularity.Expected.action) (hp : IsBundlePsi m P)
    (u : DistributionSection D) : Null P u ↔
      ∀ i v N j w, Transpose P i v N j w → ∑ k, ∑ a, u.val (j k) a (w k a) = 0 := by
  constructor
  · rintro ⟨y,hy,hz⟩ i v N j w hw
    rw [← (hy i v).2 N j w hw]
    simp [hz]
  · intro h
    obtain ⟨y,hy,_⟩ := act (proper_closed hp) u
    refine ⟨y,hy,fun i a => ?_⟩
    ext φ
    let v : Tests A i q := Pi.single a φ
    obtain ⟨N,j,w,hw⟩ := (hy i v).1
    have ee := ((hy i v).2 N j w hw).trans (h i v N j w hw)
    rw [Finset.sum_eq_single a] at ee
    · simpa [v] using ee
    · intro b _ hb
      simp [v,Pi.single_eq_of_ne hb]
    · simp

variable (L : FiniteLocalization A)

def readSection (x : coordinateRange L D s) : ClosedSobolev D s :=
  Classical.choose (show ∃ u : ClosedSobolev D s, cmap L u = x.val from x.property)

lemma read_eq (x : coordinateRange L D s) : cmap L (readSection L x) = x.val :=
  Classical.choose_spec (show ∃ u : ClosedSobolev D s, cmap L u = x.val from x.property)

lemma eval_cont (i : A.Index) (a : Fin q) (φ : TestSpace (patch A i)) :
    Continuous fun x : coordinateRange L D s => (readSection L x).val.val i a φ := by
  let χ := larger φ
  let ψ := zeroExtension ℂ le_top φ
  have hc := (synth_cont s (testToSchwartz n ℂ ψ)).comp
    ((reconstruct_cont L s D a χ).comp (continuous_subtype_val (p := fun x => x ∈ coordinateRange L D s)))
  apply hc.congr
  intro x
  dsimp only [Function.comp_apply]
  rw [← read_eq L x,reconstruct_coords]
  exact (piece_raw _ _ ((readSection L x).property i a χ) ψ).trans
    (localize_one _ χ φ (larger_eq φ))

def nullSpace (act : Regularity.Expected.action) (hp : IsBundlePsi m P) (s : ℝ) :
    Submodule ℂ (Ambient L q) :=
  Submodule.ofLinearComb {x | ∃ u : ClosedSobolev D s, Null P u.val ∧ cmap L u = x}
    ⟨_,zeroSection D s,(null_iff act hp _).mpr (by intros; simp [zeroSection]),rfl⟩ (by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b
      refine ⟨combine u v a b,(null_iff act hp _).mpr ?_,coords_combine L u v a b⟩
      intro i t N j w hw
      simp only [combine,add_apply,smul_apply,
        Finset.sum_add_distrib,← Finset.smul_sum,(null_iff act hp _).mp hu i t N j w hw,
        (null_iff act hp _).mp hv i t N j w hw,smul_zero,add_zero])

lemma null_closed (act : Regularity.Expected.action) (hp : IsBundlePsi m P) (s : ℝ) :
    IsClosed (nullSpace L act hp s : Set (Ambient L q)) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hx
  change ∀ k, ∃ u : ClosedSobolev D s, Null P u.val ∧ cmap L u = z k at hz
  choose u hu eu using hz
  have hx' : x ∈ coordinateRange L D s := (range_closed L D s).mem_of_tendsto ht
    (Eventually.of_forall fun k => ⟨u k,eu k⟩)
  let y : coordinateRange L D s := ⟨x,hx'⟩
  let f : ℕ → coordinateRange L D s := fun k => ⟨z k,u k,eu k⟩
  have hf : Tendsto f atTop (𝓝 y) := tendsto_subtype_rng.mpr ht
  refine ⟨readSection L y,(null_iff act hp _).mpr ?_,read_eq L y⟩
  intro i v N j w hw
  apply tendsto_nhds_unique (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun a _ =>
    ((eval_cont L (j k) a (w k a)).tendsto y).comp hf)
  apply tendsto_const_nhds.congr'
  filter_upwards with l
  have e : readSection L (f l) = u l := coords_injective L ((read_eq L _).trans (eu l).symm)
  simp only [Function.comp_apply,e]
  exact ((null_iff act hp _).mp (hu l) i v N j w hw).symm

open private W W_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private wave from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency
open private integralFormula from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_04
open scoped FourierTransform

omit [CompactSpace A.Base] in
lemma schwartz_piece {u : DistributionSection D} (hu : SmoothOn univ u)
    (i : A.Index) (a : Fin q) (χ : TestSpace (patch A i)) (s : ℝ) :
    ∃ f : SchwartzTests n, ⇑f = sobolevWeight s (localizedFourier (u.val i a) χ) := by
  obtain ⟨g,hg,he⟩ := hu i a (larger χ) (fun _ _ => trivial)
  let b := coefficientTestProduct ⟨g,hg.contDiffOn⟩ χ
  let p := testToSchwartz n ℂ (⟨b,b.contDiff,b.hasCompactSupport,subset_univ _⟩ : WholeTests n ℂ)
  refine ⟨W s (fourierSchwartz n p),?_⟩
  funext ξ
  rw [W_apply,weight]
  congr 1
  let η := frequencyScale n ξ
  change 𝓕 p η = JointAnalysis.AN11.Expected.localizedFourierValue (u.val i a) χ η
  unfold JointAnalysis.AN11.Expected.localizedFourierValue
  dsimp only
  rw [integralFormula]
  generalize hφ : coefficientTestProduct _ χ = φ
  have hs : tsupport φ ⊆ tsupport χ := by
    rw [← hφ]
    exact tsupport_mul_subset_right
  rw [← localize_one _ (larger χ) φ (fun x hx => larger_eq χ x (hs hx)),
    (he _).2,← hφ]
  apply integral_congr_ae
  filter_upwards with x
  have e : ∀ t : TestSpace (patch A i), zeroExtension ℂ le_top t x = t x :=
    fun t => by simp [zeroExtension,TestFunction.monoCLM_apply]
  rw [e]
  change wave η x * (g x * χ x) = g x * (wave η x * χ x)
  ring

lemma fourier_cont (i : A.Index) (a : Fin q) (χ : TestSpace (patch A i)) (ξ : E n) :
    Continuous fun x : coordinateRange L D s =>
      sobolevWeight s (localizedFourier ((readSection L x).val.val i a) χ) ξ := by
  unfold sobolevWeight localizedFourier JointAnalysis.AN11.localizedFourier
    JointAnalysis.AN11.Expected.localizedFourierValue
  exact (eval_cont (D := D) (s := s) L i a _).const_smul (rho ξ ^ s : ℝ)

open private strong_zero compact_of_weak from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SmoothingCompact

lemma finite_smooth (K : Submodule ℂ (Ambient L q)) (hc : IsClosed (K : Set (Ambient L q)))
    (h : ∀ x : K, ∃ u : ClosedSobolev D s, SmoothOn univ u.val ∧ cmap L u = x.val) :
    FiniteDimensional ℂ K := by
  let : CompleteSpace K := hc.isComplete.completeSpace_coe
  choose u hu eu using h
  let r : K → coordinateRange L D s := fun x => ⟨x.val,u x,eu x⟩
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  have er (x : K) : readSection L (r x) = u x :=
    coords_injective L ((read_eq L _).trans (eu x).symm)
  have piece (p : Fin L.count × Fin q) (x : K) :=
    schwartz_piece (hu x) (L.idx p.1) p.2 (L.cut p.1) s
  choose f hf using piece
  have eq (p : Fin L.count × Fin q) (x : K) :
      (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (f p x) = (factor n)⁻¹ • x.val p := by
    rw [← eu x]
    change (f p x).toLp 2 volume = (factor n)⁻¹ • factor n •
      ((u x).property (L.idx p.1) p.2 (L.cut p.1)).toLp _
    rw [inv_smul_smul₀ (by unfold factor; positivity)]
    apply Lp.ext
    exact ((f p x).coeFn_toLp 2 volume).trans
      ((EventuallyEq.of_eq (hf p x)).trans (MemLp.coeFn_toLp _).symm)
  have inj : Function.Injective (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (E n))) :=
    SchwartzMap.injective_toLp 2 volume
  let F (p : Fin L.count × Fin q) : K →ₗ[ℂ] SchwartzTests n :=
    { toFun := f p
      map_add' := by
        intro x y
        apply inj
        rw [map_add,eq,eq,eq]
        exact smul_add _ _ _
      map_smul' := by
        intro c x
        apply inj
        rw [map_smul,eq,eq]
        exact smul_comm _ c _ }
  have cont (p : Fin L.count × Fin q) (ξ : E n) : Continuous fun x => F p x ξ := by
    apply ((fourier_cont L (L.idx p.1) p.2 (L.cut p.1) ξ).comp hr).congr
    intro x
    dsimp only [Function.comp_apply]
    rw [er]
    exact (congrFun (hf p x) ξ).symm
  apply FiniteDimensional.of_isCompactOperator_id
  apply compact_of_weak (LinearMap.id : K →ₗ[ℂ] K)
  intro z hb hz
  apply tendsto_subtype_rng.mpr
  have ht (p : Fin L.count × Fin q) : Tendsto (fun k => (z k).val p) atTop (𝓝 0) := by
    have hh := (strong_zero (F p) (cont p) z 2 hb hz).const_smul (factor n)
    rw [smul_zero] at hh
    apply hh.congr'
    filter_upwards with k
    change factor n • (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (f p (z k)) = _
    rw [eq,smul_inv_smul₀ (by unfold factor; positivity)]
  have t : Tendsto (fun k => (z k).val.ofLp) atTop (𝓝 (0 : Ambient L q).ofLp) :=
    tendsto_pi_nhds.mpr ht
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp t

lemma smooth_member {u : ClosedSobolev D s} (hu : SmoothOn univ u.val) :
    SmoothMember u := by
  obtain ⟨M⟩ := ClosedDuality.localization A
  have piece (k : Fin M.count) (a : Fin q) :=
    schwartz_piece hu (M.idx k) a (M.cut k) s
  choose f hf using piece
  choose p hp using fun k a => onto s (f k a)
  have e : smoothTuple M s p = cmap M u := by
    apply PiLp.ext
    rintro ⟨k,a⟩
    refine congrArg (fun x : Hilbert n => factor n • x) ?_
    refine (congrArg (fun g : SchwartzTests n => g.toLp 2 volume) (hp k a)).trans ?_
    apply Lp.ext
    exact ((f k a).coeFn_toLp 2 volume).trans
      ((EventuallyEq.of_eq (hf k a)).trans (MemLp.coeFn_toLp _).symm)
  obtain ⟨v,hv,ev⟩ := project_smooth M s D p
  rw [e,project_coords] at ev
  exact coords_injective M ev ▸ hv

theorem kernel_conditional : Regularity.Expected.action → Regularity.Expected.regularity →
    Expected.kernel := by
  intro act reg n q A hA D R m P hp he
  refine ⟨smooth_null reg hp he,fun _ _ h => smooth_member (smooth_null reg hp he _ h),fun s L => ⟨nullSpace L act hp (s+m),?_,fun x => Iff.rfl⟩⟩
  apply finite_smooth (D := D) (s := s+m) L _ (null_closed L act hp _)
  rintro ⟨x,u,hu,e⟩
  exact ⟨u,smooth_null reg hp he _ hu,e⟩

open ExpandedFA.Geometry.AlternatingConvexProjections

lemma lower_weight (s : ℝ) (f : E n → ℂ) (x : E n) :
    sobolevWeight (s-1) f x = (rho x)⁻¹ • sobolevWeight s f x := by
  have h : 0 < rho x := by unfold rho; positivity
  rw [sobolevWeight,sobolevWeight,Real.rpow_sub h,Real.rpow_one,div_eq_inv_mul,smul_smul]

lemma lower_mem {f : E n → ℂ} (h : MemLp (sobolevWeight s f) 2 volume) :
    MemLp (sobolevWeight (s-1) f) 2 volume := by
  simp_rw [funext (lower_weight s f)]
  refine h.of_le ((show Continuous (fun x : E n => (rho x)⁻¹) from
    (by unfold rho; apply Continuous.inv₀ <;> first | fun_prop | intro x; positivity)).aestronglyMeasurable.smul
      h.aestronglyMeasurable) ?_
  filter_upwards with x
  have hx : 1 ≤ rho x := Real.one_le_sqrt.mpr (by nlinarith)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hx)

set_option maxHeartbeats 800000 in
lemma rellich_piece {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : E n → H →L[ℂ] ℂ) (hc : ∀ u, Continuous fun ξ => F ξ u)
    (z : ℕ → H) (hz : Weakly (𝕜 := ℂ) z 0) (hb : ∀ k, ‖z k‖ ≤ 1)
    (g : ℕ → Hilbert n) (hg : ∀ k, ⇑(g k) =ᵐ[volume] fun ξ => (rho ξ)⁻¹ • F ξ (z k))
    (v : ℕ → Hilbert n) (hv : ∀ k, ⇑(v k) =ᵐ[volume] fun ξ => F ξ (z k))
    (h1 : ∀ k, ‖v k‖ ≤ 1) : Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := (ε / 2)⁻¹
  let B := Metric.closedBall (0 : E n) R
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun x : B => F x) (fun u => by
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn
      (hc u).continuousOn
    exact ⟨M,fun x => hM _ x.property⟩)
  let f (k : ℕ) := B.indicator (fun ξ => (rho ξ)⁻¹ • F ξ (z k))
  have hf (k) : MemLp (f k) 2 volume :=
    MemLp.ae_eq (EventuallyEq.indicator (hg k)) ((Lp.memLp (g k)).indicator hB.nullMeasurableSet)
  let b (k) := (hf k).toLp (f k)
  have lim : Tendsto (fun k => ∫ x, ‖f k x‖ ^ 2) atTop (𝓝 (∫ _ : E n, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (B.indicator fun _ => |C| ^ 2)
      (fun k => (hf k).aestronglyMeasurable.norm.pow 2)
      ((integrable_indicator_iff hB).mpr (integrableOn_const (isCompact_closedBall (0 : E n) R).measure_lt_top.ne))
    · intro k
      filter_upwards with x
      unfold f
      by_cases hx : x ∈ B
      · rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),indicator_of_mem hx,indicator_of_mem hx]
        apply pow_le_pow_left₀ (norm_nonneg _)
        have hρ : 1 ≤ rho x := Real.one_le_sqrt.mpr (by nlinarith)
        rw [norm_smul,Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hρ)).trans
          (((F x).le_of_opNorm_le ((hC ⟨x,hx⟩).trans (le_abs_self _)) _).trans
            (mul_le_of_le_one_right (abs_nonneg _) (hb k)))
      · simp [hx]
    · filter_upwards with x
      unfold f
      by_cases hx : x ∈ B
      · simpa [hx] using ((hz (F x)).const_smul (rho x)⁻¹).norm.pow 2
      · simp [hx]
  rw [integral_zero] at lim
  have hlim : Tendsto (fun k => ‖b k‖) atTop (𝓝 0) := by
    have eq (k) : ‖b k‖ = Real.sqrt (∫ x, ‖f k x‖ ^ 2) := by
      rw [show b k = (hf k).toLp _ from rfl,Lp.norm_toLp,
        MemLp.eLpNorm_eq_integral_rpow_norm (by simp) (by simp) (hf k),
        ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofNat,Real.sqrt_eq_rpow]
      simp
    simp_rw [eq]
    simpa using lim.sqrt
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with k hk
  have he : ‖g k - b k‖ ≤ ε / 2 * ‖v k‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (g k) (b k),hg k,(hf k).coeFn_toLp,hv k] with x hx hxg hxf hxv
    rw [hx,Pi.sub_apply,hxg,hxv,show b k x = _ from hxf]
    unfold f
    by_cases h : x ∈ B
    · rw [indicator_of_mem h,sub_self,norm_zero]
      positivity
    rw [indicator_of_notMem h,sub_zero,norm_smul]
    have hρ : R ≤ rho x := by
      have hh : R < ‖x‖ := by simpa [B] using h
      exact hh.le.trans (Real.le_sqrt_of_sq_le (by linarith))
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hR.le.trans hρ))]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ hR hρ) |>.trans_eq
      (by simp [R])) (norm_nonneg _)
  rw [dist_zero_right]
  exact (norm_le_norm_sub_add (g k) (b k)).trans_lt (by
    linarith [mul_le_of_le_one_right (half_pos hε).le (h1 k)])

lemma read_comb (x y : coordinateRange L D s) (a b : ℂ) :
    readSection L (a • x + b • y) = combine (readSection L x) (readSection L y) a b := by
  apply coords_injective L
  rw [read_eq,coords_combine,read_eq,read_eq]
  rfl

def testCLM (i : A.Index) (a : Fin q) (φ : TestSpace (patch A i)) :
    coordinateRange L D s →L[ℂ] ℂ where
  toFun x := (readSection L x).val.val i a φ
  cont := eval_cont L i a φ
  map_add' x y := by
    rw [show readSection L (x+y) = _ from (by simpa using read_comb L x y 1 1 :
      readSection L (x+y) = combine (readSection L x) (readSection L y) 1 1)]
    simp [combine]
  map_smul' c x := by
    have e := read_comb L x x c 0
    rw [zero_smul,add_zero] at e
    rw [e]
    simp [combine]

def lower (x : ClosedSobolev D s) : ClosedSobolev D (s-1) :=
  ⟨x.val,fun i a χ => lower_mem (x.property i a χ)⟩

lemma rellich [CompleteSpace (coordinateRange L D s)] (z : ℕ → coordinateRange L D s)
    (hz : Weakly (𝕜 := ℂ) z 0) (hb : ∀ k, ‖z k‖ ≤ 1) :
    Tendsto (fun k => closedSobolevNorm L (lower (readSection L (z k)))) atTop (𝓝 0) := by
  let g (k) := cmap L (lower (readSection L (z k)))
  suffices h : Tendsto g atTop (𝓝 0) by
    simp_rw [← ClosedDuality.norm L]
    simpa [g] using h.norm
  suffices ht : ∀ p, Tendsto (fun k => g k p) atTop (𝓝 0) by
    have t : Tendsto (fun k => (g k).ofLp) atTop (𝓝 (0 : Ambient L q).ofLp) :=
      tendsto_pi_nhds.mpr ht
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp t
  rintro ⟨k,a⟩
  let i := L.idx k
  let χ := L.cut k
  let U (x : coordinateRange L D s) := (readSection L x).val.val i a
  have ev (ξ : E n) : ∃ T : coordinateRange L D s →L[ℂ] ℂ,
      ∀ x, T x = factor n • sobolevWeight s (localizedFourier (U x) χ) ξ := by
    unfold sobolevWeight localizedFourier JointAnalysis.AN11.localizedFourier
      JointAnalysis.AN11.Expected.localizedFourierValue
    dsimp only
    generalize coefficientTestProduct _ χ = φ
    exact ⟨factor n • (rho ξ ^ s : ℝ) • testCLM L i a φ,fun _ => rfl⟩
  choose F hF using ev
  have hc (x) : Continuous fun ξ => F ξ x := by
    simp_rw [hF]
    refine Continuous.const_smul (g := sobolevWeight s (localizedFourier (U x) χ)) ?_ (factor n)
    unfold sobolevWeight rho
    exact Continuous.smul (Continuous.rpow_const (by fun_prop)
      (fun t => Or.inl (by positivity))) (localized_rep (U x) χ).choose_spec.2.2
  apply rellich_piece F hc z hz hb _ _ (fun j => (z j).val (k,a)) _
    (fun j => (PiLp.norm_apply_le _ _).trans (hb j))
  · intro j
    let h := (lower (readSection L (z j))).property i a χ
    change ⇑(factor n • h.toLp _) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (factor n) (h.toLp _),h.coeFn_toLp] with ξ he he'
    rw [he,Pi.smul_apply,he',hF]
    change factor n • sobolevWeight (s-1) (localizedFourier (U (z j)) χ) ξ = _
    rw [lower_weight,smul_comm]
  · intro j
    have eq := congrArg (fun x : Ambient L q => x (k,a)) (read_eq L (z j))
    dsimp only at eq
    rw [← eq]
    let h := (readSection L (z j)).property i a χ
    change ⇑(factor n • h.toLp _) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (factor n) (h.toLp _),h.coeFn_toLp] with ξ he he'
    rw [he,Pi.smul_apply,he',hF]

def Graph (P : BundleKernel D R) {t : ℝ} (x : coordinateRange L D t)
    (y : coordinateRange L R s) : Prop :=
  Acts P (readSection L x).val (readSection L y).val

variable {t : ℝ}

lemma graph_comb {x x' : coordinateRange L D t} {y y' : coordinateRange L R s}
    (h : Graph L P x y) (h' : Graph L P x' y') (a b : ℂ) :
    Graph L P (a • x + b • x') (a • y + b • y') := by
  intro i v
  refine ⟨(h i v).1,fun N j w hw => ?_⟩
  rw [read_comb,read_comb]
  simp only [combine,add_apply,smul_apply,Finset.sum_add_distrib,← Finset.smul_sum,
    (h i v).2 N j w hw,(h' i v).2 N j w hw]

lemma graph_zero (act : Regularity.Expected.action) (hp : IsBundlePsi m P) :
    Graph L P (0 : coordinateRange L D t) (0 : coordinateRange L R s) := by
  intro i v
  obtain ⟨y,hy,_⟩ := act (proper_closed hp) (readSection L (0 : coordinateRange L D t)).val
  refine ⟨(hy i v).1,fun N j w hw => ?_⟩
  change (∑ a, testCLM (D := R) (s := s) L i a (v a) 0) =
    ∑ k, ∑ a, testCLM (D := D) (s := t) L (j k) a (w k a) 0
  simp

lemma graph_limit [CompleteSpace (coordinateRange L D t)]
    {x : ℕ → coordinateRange L D t} {y : ℕ → coordinateRange L R s}
    {u : coordinateRange L D t} {v : coordinateRange L R s}
    (h : ∀ k, Graph L P (x k) (y k)) (hx : Weakly (𝕜 := ℂ) x u)
    (hy : Tendsto y atTop (𝓝 v)) : Graph L P u v := by
  intro i φ
  refine ⟨(h 0 i φ).1,fun N j w hw => ?_⟩
  apply tendsto_nhds_unique (tendsto_finsetSum _ fun a _ =>
    ((eval_cont L i a (φ a)).tendsto v).comp hy)
  apply (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun a _ =>
    hx (testCLM L (j k) a (w k a))).congr'
  exact Eventually.of_forall fun l => ((h l i φ).2 N j w hw).symm

def kerGraph (act : Regularity.Expected.action) (hp : IsBundlePsi m P) (s t : ℝ) :
    Submodule ℂ (coordinateRange L D t) :=
  Submodule.ofLinearComb {x | Graph L P x (0 : coordinateRange L R s)}
    ⟨0,graph_zero L act hp⟩ (by
      intro x hx y hy a b
      simpa only [smul_zero,add_zero,mem_ofPred_eq] using graph_comb L
        (show Graph L P x (0 : coordinateRange L R s) from hx) hy a b)

lemma graph_estimate (est : Regularity.Expected.closedEstimate)
    (act : Regularity.Expected.action) (hp : IsBundlePsi m P) (he : ∀ z, BundleEllipticAt m P z)
    (s : ℝ) [CompleteSpace (coordinateRange L D (s+m))] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : coordinateRange L D (s+m)) (y : coordinateRange L R s),
      Graph L P x y → x ∈ (kerGraph L act hp s (s+m))ᗮ → ‖x‖ ≤ C * ‖y‖ := by
  by_contra! hn
  obtain ⟨ε,_,hpε,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let K := kerGraph L act hp s (s+m)
  have small (k) : ∃ (x : coordinateRange L D (s+m)) (y : coordinateRange L R s),
      Graph L P x y ∧ x ∈ Kᗮ ∧ ‖x‖ = 1 ∧ ‖y‖ < ε k := by
    obtain ⟨x,y,h,hx,hb⟩ := hn _ (inv_pos.mpr (hpε k))
    have hpos : 0 < ‖x‖ := lt_of_le_of_lt
      (mul_nonneg (inv_pos.mpr (hpε k)).le (norm_nonneg _)) hb
    let c := (↑(‖x‖⁻¹) : ℂ)
    refine ⟨c • x,c • y,?_,Kᗮ.smul_mem c hx,?_,?_⟩
    · simpa using graph_comb L h h c 0
    · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hpos).le,inv_mul_cancel₀ hpos.ne']
    · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hpos).le,inv_mul_lt_iff₀ hpos,mul_comm]
      exact (inv_mul_lt_iff₀ (hpε k)).mp hb
  choose x y h hk hx hy using small
  have ty : Tendsto y atTop (𝓝 0) := squeeze_zero_norm (fun k => (hy k).le) ht
  obtain ⟨u,r,hr,hu⟩ := bounded_weak_subsequence (𝕜 := ℂ) x 1 (fun k => (hx k).le)
  have hty := ty.comp hr.tendsto_atTop
  have hK : u ∈ K := graph_limit L (fun k => h (r k)) hu hty
  have ez : u = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    exact tendsto_nhds_unique (hu (innerSL ℂ u)) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun k => (K.inner_right_of_mem_orthogonal hK (hk (r k))).symm))
  rw [ez] at hu
  have hlow := rellich L _ hu (fun k => (hx (r k)).le)
  obtain ⟨C,_,hC⟩ := (est (proper_closed hp) he).2 L (-(s+m-1)) s
  rw [neg_neg] at hC
  have limit := (hty.norm.add hlow).const_mul C
  rw [norm_zero,zero_add,mul_zero] at limit
  have bad : (1 : ℝ) ≤ 0 := ge_of_tendsto' limit fun k => by
    obtain ⟨_,e⟩ := hC _ _ (h (r k)) (readSection L (y (r k))).property
      (lower (readSection L (x (r k)))).property
    rw [← ClosedDuality.norm L,← ClosedDuality.norm L,read_eq,read_eq] at e
    exact (hx (r k)).symm.le.trans e
  norm_num at bad

lemma graph_image_closed (est : Regularity.Expected.closedEstimate)
    (act : Regularity.Expected.action) (hp : IsBundlePsi m P) (he : ∀ z, BundleEllipticAt m P z)
    (s : ℝ) : IsClosed {y : coordinateRange L R s | ∃ x : coordinateRange L D (s+m),
      Graph L P x y} := by
  let : CompleteSpace (coordinateRange L D (s+m)) :=
    (range_closed L D (s+m)).isComplete.completeSpace_coe
  let K := kerGraph L act hp s (s+m)
  have hc : IsClosed (K : Set (coordinateRange L D (s+m))) := by
    apply IsSeqClosed.isClosed
    intro x u hx hu
    exact graph_limit L (y := fun _ => (0 : coordinateRange L R s)) hx
      (fun f => (f.continuous.tendsto _).comp hu) tendsto_const_nhds
  let : CompleteSpace K := hc.isComplete.completeSpace_coe
  obtain ⟨C,hC,hb⟩ := graph_estimate L est act hp he s
  apply IsSeqClosed.isClosed
  intro y v hy hv
  have lift (k) : ∃ x : coordinateRange L D (s+m), Graph L P x (y k) ∧ ‖x‖ ≤ C * ‖y k‖ := by
    obtain ⟨x,hx⟩ := hy k
    obtain ⟨u,hu,w,hw,rfl⟩ := K.exists_add_mem_mem_orthogonal x
    have h : Graph L P w (y k) := by
      have e := graph_comb L hx (show Graph L P u (0 : coordinateRange L R s) from hu) 1 (-1)
      simpa [add_comm,add_left_comm,add_assoc] using e
    exact ⟨w,h,hb _ _ h hw⟩
  choose x hx h using lift
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto y hv).exists_norm_le
  obtain ⟨u,r,hr,hu⟩ := bounded_weak_subsequence (𝕜 := ℂ) x (C*M)
    (fun k => (h k).trans (mul_le_mul_of_nonneg_left (hM _ (mem_range_self k)) hC.le))
  exact ⟨u,graph_limit L (fun k => hx (r k)) hu (hv.comp hr.tendsto_atTop)⟩

def embed (u : ClosedSobolev D s) : coordinateRange L D s := ⟨cmap L u,u,rfl⟩

lemma read_embed (u : ClosedSobolev D s) : readSection L (embed L u) = u :=
  coords_injective L (read_eq L _)

theorem closedImage_conditional : Regularity.Expected.action → Regularity.Expected.closedEstimate →
    Expected.closedImage := by
  intro act est n q A hA D R m P hp he s L
  have hc := graph_image_closed L est act hp he s
  apply IsSeqClosed.isClosed
  intro z v hz hv
  change ∀ k, ∃ (u : ClosedSobolev D (s+m)) (y : ClosedSobolev R s),
    Acts P u.val y.val ∧ cmap L y = z k at hz
  choose u y h e using hz
  have hvr : v ∈ coordinateRange L R s := (range_closed L R s).mem_of_tendsto hv
    (Eventually.of_forall fun k => ⟨y k,e k⟩)
  let b : coordinateRange L R s := ⟨v,hvr⟩
  have ht : Tendsto (fun k => embed L (y k)) atTop (𝓝 b) :=
    tendsto_subtype_rng.mpr (hv.congr' (Eventually.of_forall fun k => (e k).symm))
  have hb : ∃ x : coordinateRange L D (s+m), Graph L P x b := by
    apply hc.mem_of_tendsto ht
    refine Eventually.of_forall fun k => ⟨embed L (u k),?_⟩
    unfold Graph
    rw [read_embed,read_embed]
    exact h k
  obtain ⟨x,hx⟩ := hb
  exact ⟨readSection L x,readSection L b,hx,read_eq L b⟩

def MapsOrder (P : BundleKernel D R) (s t : ℝ) : Prop :=
  ∀ (x : ClosedSobolev D t) (y : DistributionSection R), Acts P x.val y →
    memManifoldLocalSobolev s y

lemma graph_unique (act : Regularity.Expected.action) (hp : IsBundlePsi m P)
    {x : coordinateRange L D t} {y z : coordinateRange L R s}
    (h : Graph L P x y) (h' : Graph L P x z) : y = z := by
  have e : readSection L y = readSection L z := Subtype.ext
    ((act (proper_closed hp) (readSection L x).val).unique h h')
  apply Subtype.ext
  exact (read_eq L y).symm.trans ((congrArg (cmap L) e).trans (read_eq L z))

lemma operator_of_mapping (act : Regularity.Expected.action) (hp : IsBundlePsi m P)
    (hm : MapsOrder P s t) :
    ∃ T : coordinateRange L D t →L[ℂ] coordinateRange L R s, ∀ x, Graph L P x (T x) := by
  let : CompleteSpace (coordinateRange L D t) := (range_closed L D t).isComplete.completeSpace_coe
  let : CompleteSpace (coordinateRange L R s) := (range_closed L R s).isComplete.completeSpace_coe
  have ex (x : coordinateRange L D t) : ∃ y : coordinateRange L R s, Graph L P x y := by
    obtain ⟨y,hy,_⟩ := act (proper_closed hp) (readSection L x).val
    refine ⟨embed L (⟨y,hm _ y hy⟩ : ClosedSobolev R s),?_⟩
    unfold Graph
    rw [read_embed]
    exact hy
  choose f hf using ex
  let T : coordinateRange L D t →ₗ[ℂ] coordinateRange L R s :=
    { toFun := f
      map_add' := fun x y => graph_unique L act hp (hf _) (by simpa using graph_comb L (hf x) (hf y) 1 1)
      map_smul' := fun c x => graph_unique L act hp (hf _) (by simpa using graph_comb L (hf x) (hf x) c 0) }
  have hc : Continuous T := by
    apply T.continuous_of_seq_closed_graph
    intro u x y hu hy
    exact graph_unique L act hp (graph_limit L (fun k => hf (u k))
      (fun g => (g.continuous.tendsto x).comp hu) hy) (hf x)
  exact ⟨⟨T,hc⟩,hf⟩

lemma operator_properties (act : Regularity.Expected.action) (reg : Regularity.Expected.regularity)
    (est : Regularity.Expected.closedEstimate) (hp : IsBundlePsi m P) (he : ∀ z, BundleEllipticAt m P z)
    (T : coordinateRange L D (s+m) →L[ℂ] coordinateRange L R s)
    (hT : ∀ x, Graph L P x (T x)) :
    IsClosed (Set.range T) ∧ FiniteDimensional ℂ T.ker := by
  constructor
  · have e : Set.range T = {y | ∃ x : coordinateRange L D (s+m), Graph L P x y} := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x,hT x⟩
      · rintro ⟨x,hx⟩
        exact ⟨x,graph_unique L act hp (hT x) hx⟩
    rw [e]
    exact graph_image_closed L est act hp he s
  · obtain ⟨K,hK,e⟩ := (kernel_conditional act reg hp he).2.2 s L
    have h (x : T.ker) : x.val.val ∈ K := by
      have hx := hT x.val
      rw [show T x.val = 0 from x.property] at hx
      refine (e _).mpr ⟨readSection L x.val,⟨_,hx,?_⟩,read_eq L _⟩
      intro i a
      ext φ
      exact map_zero (testCLM (D := R) (s := s) L i a φ)
    let f : T.ker →ₗ[ℂ] K :=
      { toFun := fun x => ⟨x.val.val,h x⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact FiniteDimensional.of_injective f (fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun w : K => w.val) hxy)))

lemma duality_exists (H : HermitianMetric R) (μ : PositiveDensity A) (s : ℝ) :
    ∃ d : ClosedSobolev R (-s) ≃ coordinateRange L R s, Duality L H μ s _ d := by
  obtain ⟨d,hb,ha,he⟩ := ClosedDuality.duality H μ s L
  exact ⟨d,hb,fun v w z a h => Subtype.ext (ha v w z a h),he⟩

open scoped ComplexConjugate

omit [CompactSpace A.Base] in
lemma pair_cont (H : HermitianMetric R) (μ : PositiveDensity A)
    (v : BundleSection R) (hv : SmoothSection v) (i : A.Index) (χ : TestSpace (patch A i)) :
    Continuous fun x => χ x * fiberPair (H.gram i x) (chartValue v i x)
      (chartValue v i x) * (μ.weight i x : ℂ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · have h := (patch A i).isOpen.mem_nhds (χ.tsupport_subset hx)
    apply ContinuousAt.mul
    · refine χ.contDiff.continuous.continuousAt.mul ?_
      unfold fiberPair Matrix.mulVec dotProduct
      refine tendsto_finsetSum _ fun a _ => ContinuousAt.mul ?_ ?_
      · exact Complex.continuous_conj.continuousAt.comp
          ((chart_smooth hv i a).continuousOn.continuousAt h)
      · exact tendsto_finsetSum _ fun b _ =>
          ((H.smooth i a b).continuousOn.continuousAt h).mul
          ((chart_smooth hv i b).continuousOn.continuousAt h)
    · exact Complex.continuous_ofReal.continuousAt.comp ((μ.smooth i).continuousOn.continuousAt h)
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport χ from hy)]

lemma pair_definite (H : HermitianMetric R) (μ : PositiveDensity A)
    (v : BundleSection R) (hv : SmoothSection v) (u : ClosedSobolev R s)
    (hu : RepresentsSection v u.val) (hz : hermitianPairing L H μ v v = 0) :
    cmap L u = 0 := by
  let F (k : Fin L.count) (x : E n) := L.cut k x *
    fiberPair (H.gram (L.idx k) x) (chartValue v (L.idx k) x)
      (chartValue v (L.idx k) x) * (μ.weight (L.idx k) x : ℂ)
  have hc (k) : Continuous (F k) := pair_cont H μ v hv _ _
  have hi (k) : Integrable (F k) volume := by
    apply (hc k).integrable_of_hasCompactSupport
    exact ((L.cut k).hasCompactSupport.mul_right (f' := fun x =>
      fiberPair (H.gram (L.idx k) x) (chartValue v (L.idx k) x)
        (chartValue v (L.idx k) x))).mul_right (f' := fun x => (μ.weight (L.idx k) x : ℂ))
  have pos (k x) (hχ : L.cut k x ≠ 0) (hx : chartValue v (L.idx k) x ≠ 0) :
      0 < (F k x).re := by
    have ht := (L.cut k).tsupport_subset (subset_closure (s := Function.support (L.cut k)) hχ)
    obtain ⟨him,hr⟩ := L.nonneg k x
    have hp := lt_of_le_of_ne hr (fun e => hχ (Complex.ext e.symm him))
    simp only [F,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,him,zero_mul,mul_zero,sub_zero]
    exact mul_pos (mul_pos hp (H.positive _ _ ht _ hx)) (μ.positive _ _ ht)
  have hn (k) : 0 ≤ fun x => (F k x).re := by
    intro x
    by_cases h : L.cut k x = 0
    · simp [F,h]
    by_cases e : chartValue v (L.idx k) x = 0
    · simp [F,e,fiberPair]
    exact (pos k x h e).le
  have sum : (∑ k, ∫ x, (F k x).re) = 0 := by
    have hh (k) : (∫ x, (F k x).re) = (∫ x, F k x).re := integral_re (hi k)
    simp_rw [hh]
    rw [← Complex.re_sum]
    change (hermitianPairing L H μ v v).re = 0
    rw [hz,Complex.zero_re]
  have zero (k) : (fun x => (F k x).re) = 0 := by
    apply (Continuous.ae_eq_iff_eq volume (Complex.continuous_re.comp (hc k)) (continuous_const (y := (0 : ℝ)))).mp
    apply (integral_eq_zero_iff_of_nonneg (hn k) (hi k).re).mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => integral_nonneg (hn j))).mp sum k
      (Finset.mem_univ k)
  apply PiLp.ext
  rintro ⟨k,a⟩
  obtain ⟨f,hf,he⟩ := smooth_raw hv hu a (L.cut k)
  have ef : f = 0 := by
    ext x
    rw [hf]
    by_cases h : L.cut k x = 0
    · simp [h]
    have ex : chartValue v (L.idx k) x = 0 := by
      by_contra hne
      exact (pos k x h hne).ne' (congrFun (zero k) x)
    simp [ex]
  change factor n • raw s _ (L.cut k) (u.property (L.idx k) a) = 0
  rw [he,ef,map_zero,smul_zero]

omit [CompactSpace A.Base] in
lemma smooth_mem {u : DistributionSection D} (h : SmoothOn univ u) (s : ℝ) :
    memManifoldLocalSobolev s u := by
  intro i a χ
  obtain ⟨f,hf⟩ := schwartz_piece h i a χ s
  rw [← hf]
  exact f.memLp 2 volume

open scoped QuotientGroup

lemma dual_comb (H : HermitianMetric R) (μ : PositiveDensity A)
    (d : ClosedSobolev R (-s) ≃ coordinateRange L R s) (hd : Duality L H μ s _ d)
    (x y : coordinateRange L R s) (c : ℂ) :
    d.symm (x + c • y) = combine (d.symm x) (d.symm y) 1 c := by
  apply d.injective
  rw [d.apply_symm_apply,hd.2.1 (d.symm x) (d.symm y) _ c (by rw [coords_combine,one_smul]),
    d.apply_symm_apply,d.apply_symm_apply]

lemma dual_zero (H : HermitianMetric R) (μ : PositiveDensity A)
    (d : ClosedSobolev R (-s) ≃ coordinateRange L R s) (hd : Duality L H μ s _ d) :
    cmap L (d.symm 0) = 0 := by
  have h := congrArg (cmap L) (dual_comb L H μ d hd 0 0 1)
  rw [smul_zero,add_zero,coords_combine,one_smul] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

set_option maxHeartbeats 1000000 in
lemma cokernel (act : Regularity.Expected.action) (reg : Regularity.Expected.regularity)
    (H : HermitianMetric R) (μ : PositiveDensity A)
    (d : ClosedSobolev R (-s) ≃ coordinateRange L R s) (hd : Duality L H μ s _ d)
    (S : Submodule ℂ (coordinateRange L R s)) (hS : IsClosed (S : Set (coordinateRange L R s)))
    {Q : BundleKernel R D} (hq : IsBundlePsi m Q) (he : ∀ z, BundleEllipticAt m Q z)
    (ha : ∀ v, d v ∈ Sᗮ → Null Q v.val) :
    FiniteDimensional ℂ (coordinateRange L R s ⧸ S) ∧
    ∀ y : coordinateRange L R s, ∃ v : ClosedSobolev R (-s), Null Q v.val ∧
      ∃ w : ClosedSobolev R s, w.val = v.val ∧
      ∃ z : coordinateRange L R s, z.val = cmap L w ∧ y-z ∈ S := by
  let : CompleteSpace (coordinateRange L R s) := (range_closed L R s).isComplete.completeSpace_coe
  let : CompleteSpace S := hS.isComplete.completeSpace_coe
  let v (x : Sᗮ) := d.symm x.val
  have hv (x : Sᗮ) : Null Q (v x).val := ha (v x) (by simp [v,x.property])
  have hs (x : Sᗮ) := smooth_null reg hq he _ (hv x)
  let w (x : Sᗮ) : ClosedSobolev R s := ⟨(v x).val,smooth_mem (hs x) s⟩
  have comb (x y : Sᗮ) (c : ℂ) : v (x + c • y) = combine (v x) (v y) 1 c :=
    dual_comb L H μ d hd _ _ _
  have add (x y : Sᗮ) : v (x+y) = combine (v x) (v y) 1 1 := by
    simpa using comb x y 1
  have smul (c : ℂ) (x : Sᗮ) : v (c • x) = combine (v 0) (v x) 1 c := by
    simpa using comb 0 x c
  have hz : cmap L (v 0) = 0 := dual_zero L H μ d hd
  obtain ⟨K,hK,e⟩ := (kernel_conditional act reg hq he).2.2 (-s-m) L
  rw [sub_add_cancel] at e
  let j : Sᗮ →ₗ[ℂ] K :=
    { toFun := fun x => ⟨cmap L (v x),(e _).mpr ⟨v x,hv x,rfl⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change cmap L (v (x+y)) = cmap L (v x) + cmap L (v y)
        rw [add,coords_combine,one_smul,one_smul]
      map_smul' := by
        intro c x
        apply Subtype.ext
        change cmap L (v (c • x)) = c • cmap L (v x)
        rw [smul,coords_combine,hz,smul_zero,zero_add] }
  have fin : FiniteDimensional ℂ Sᗮ := FiniteDimensional.of_injective j (by
    intro x y h
    exact Subtype.ext (d.symm.injective (coords_injective L (congrArg (fun k : K => k.val) h))))
  have zw : cmap L (w 0) = 0 := by
    have ev := add 0 0
    rw [add_zero] at ev
    have ew : w 0 = combine (w 0) (w 0) 1 1 := Subtype.ext (congrArg (fun z : ClosedSobolev R (-s) => z.val) ev)
    have hh := congrArg (cmap L) ew
    rw [coords_combine,one_smul] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  let lift : Sᗮ →ₗ[ℂ] coordinateRange L R s :=
    { toFun := fun x => embed L (w x)
      map_add' := by
        intro x y
        have ew : w (x+y) = combine (w x) (w y) 1 1 := Subtype.ext (congrArg (fun z : ClosedSobolev R (-s) => z.val) (add x y))
        apply Subtype.ext
        change cmap L (w (x+y)) = cmap L (w x) + cmap L (w y)
        rw [ew,coords_combine,one_smul,one_smul]
      map_smul' := by
        intro c x
        have ew : w (c • x) = combine (w 0) (w x) 1 c := Subtype.ext (congrArg (fun z : ClosedSobolev R (-s) => z.val) (smul c x))
        apply Subtype.ext
        change cmap L (w (c • x)) = c • cmap L (w x)
        rw [ew,coords_combine,zw,smul_zero,zero_add] }
  have inj : Function.Injective (S.mkQ.comp lift) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have mem : lift x ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hx
    obtain ⟨f,hf,ef⟩ := smooth_member (u := v x) (hs x)
    have eq := hd.2.2 (w x) (v x) f f hf hf ef ef
    have dz : d (v x) = x.val := d.apply_symm_apply _
    rw [dz] at eq
    have hzero : hermitianPairing L H μ f f = 0 :=
      eq.symm.trans (S.inner_left_of_mem_orthogonal mem x.property)
    have e0 := pair_definite L H μ f hf (v x) ef hzero
    exact Subtype.ext (d.symm.injective (coords_injective L (e0.trans hz.symm)))
  let E := S.quotientEquivOfIsCompl _ S.isCompl_orthogonal
  refine ⟨E.symm.finiteDimensional,fun y => ?_⟩
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (f := E.toLinearMap.comp (S.mkQ.comp lift))
    (E.injective.comp inj) (E (S.mkQ y))
  exact ⟨v x,hv x,w x,rfl,lift x,rfl,(Submodule.Quotient.eq S).mp (E.injective hx).symm⟩

section Adjoint
open scoped Matrix.Norms.L2Operator
open Conic MatrixEstimates

lemma ray_star [NeZero q] {a : E n × E n → Sq q} {z : E n × E n}
    (h : RayBound m a z) : RayBound m (fun w => (a w).conjTranspose) z := by
  obtain ⟨c,hc,hb⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [hb] with y hy
  have step (M : Sq q) (t : ℝ) (ht : 0 < t) (hM : t ≤ least M) :
      t ≤ least M.conjTranspose := by
    obtain ⟨hu,hi⟩ := (inverseCriterion M t ht).mp hM
    apply (inverseCriterion _ t ht).mpr
    change IsUnit (Star.star M) ∧ ‖Ring.inverse (Star.star M)‖ ≤ _
    rw [Ring.inverse_star,norm_star]
    exact ⟨hu.star,hi⟩
  exact step _ _ (mul_pos hc (Real.rpow_pos_of_pos (by unfold rho; positivity) _)) hy

omit [CompactSpace A.Base] in
lemma adjoint_elliptic {Q : BundleKernel R D} (G : HermitianMetric D) (H : HermitianMetric R)
    (he : ∀ z, BundleEllipticAt m P z)
    (hl : ∀ i V a, V ≤ patch A i → Composition.LocalMatrixSymbol V m (diagonalKernel P i) a →
        Leading V m (diagonalKernel Q i) (BundleCalculus.star G H i a)) :
    ∀ z, BundleEllipticAt m Q z := by
  intro z
  obtain ⟨i,hi,V,a,hV,ha,he'⟩ := he z
  obtain ⟨b,hb,hba⟩ := hl i V a hV ha
  refine ⟨i,hi,V,b,hV,hb,?_⟩
  obtain ⟨W,⟨hw,hwz⟩,_⟩ := he'.2
  obtain ⟨hx,hz,_⟩ := hw.2 _ hwz
  cases q with
  | zero => exact emptyRank V.isOpen _ hx hz
  | succ q =>
    have hG : Change.Frames V (G.gram i) :=
      ⟨fun j k => (G.smooth i j k).mono hV,fun t ht => (gram_unit G i t (hV ht)).ne_zero⟩
    have hH : Change.Frames V (H.gram i) :=
      ⟨fun j k => (H.smooth i j k).mono hV,fun t ht => (gram_unit H i t (hV ht)).ne_zero⟩
    have sym : EntrywiseSym (IsSymbol V m) b := by
      intro j k
      obtain ⟨_,_,h,_⟩ := hb j k
      exact h
    have diff : EntrywiseSym (IsSymbol V (m-1)) (b - BundleCalculus.star G H i a) :=
      fun j k => (hba j k).2
    apply (rayElliptic sym hx hz).mpr
    apply (rayCompare diff hx hz).mpr
    exact (frameRay hG hH hx).mp (ray_star ((rayElliptic he'.1 hx hz).mp he'))
end Adjoint


section Geometry
open scoped ComplexConjugate
omit [CompactSpace A.Base]
variable (M : FiniteLocalization A)

def partitionWeight (k : Fin M.count) (p : A.Base) :=
  (liftCut A (M.idx k) (M.cut k) p).re

lemma weight_nonneg (k : Fin M.count) (p : A.Base) : 0 ≤ partitionWeight M k p := by
  unfold partitionWeight liftCut
  by_cases h : p ∈ (A.chart (M.idx k)).source
  · rw [indicator_of_mem h]
    exact (M.nonneg k _).2
  · rw [indicator_of_notMem h]
    exact le_rfl

lemma weight_source (k : Fin M.count) (p : A.Base) (h : partitionWeight M k p ≠ 0) :
    p ∈ (A.chart (M.idx k)).source := by
  by_contra hn
  exact h (by simp [partitionWeight,liftCut,hn])

lemma positive_piece (p : A.Base) : ∃ k, 0 < partitionWeight M k p := by
  have e : ∑ k, partitionWeight M k p = 1 := by
    simpa only [partitionWeight,liftCut,Complex.re_sum,Complex.one_re] using congrArg Complex.re (M.unity p)
  by_contra! hn
  exact one_ne_zero (e.symm.trans (Finset.sum_eq_zero fun k _ =>
    le_antisymm (hn k) (weight_nonneg M k p)))

lemma smooth_piece {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : Fin M.count) (i : A.Index) (f : E n → V)
    (hf : ContDiffOn ℝ ∞ f (overlap A (M.idx k) i)) :
    ContDiffOn ℝ ∞ (fun x => partitionWeight M k ((A.chart i).symm x) • f x)
      (patch A i : Set _) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  let j := M.idx k
  have hc := (A.chart i).continuousAt_symm hx
  by_cases h : (A.chart i).symm x ∈ (A.chart j).source
  · have hm := (domain A j i).isOpen.mem_nhds (show x ∈ domain A j i from ⟨hx,h⟩)
    have hd := (A.smooth j i).contDiffAt hm
    apply ((Complex.reCLM.contDiff.contDiffAt.comp x
      ((M.cut k).contDiff.contDiffAt.comp x hd)).smul (hf.contDiffAt hm)).congr_of_eventuallyEq
    filter_upwards [hm] with y hy
    unfold partitionWeight liftCut
    rw [indicator_of_mem (show (A.chart i).symm y ∈ (A.chart (M.idx k)).source from hy.2)]
    rfl
  · let K := (A.chart j).symm '' tsupport (M.cut k)
    have hK : IsCompact K := (M.cut k).hasCompactSupport.image_of_continuousOn
      ((A.chart j).continuousOn_symm.mono (M.cut k).tsupport_subset)
    have hn : (A.chart i).symm x ∉ K := by
      rintro ⟨y,hy,ey⟩
      exact h (ey ▸ (A.chart j).map_target ((M.cut k).tsupport_subset hy))
    apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [hc.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hn)] with y hy
    suffices h0 : liftCut A j (M.cut k) ((A.chart i).symm y) = 0 by
      unfold partitionWeight
      rw [h0,Complex.zero_re,zero_smul]
    by_cases hm : (A.chart i).symm y ∈ (A.chart j).source
    · rw [liftCut,indicator_of_mem hm]
      by_contra hh
      exact hy ⟨_,subset_tsupport (M.cut k) hh,(A.chart j).left_inv hm⟩
    · exact indicator_of_notMem hm _

lemma jac_comp (i j l : A.Index) (t : E n) (h : t ∈ overlap A i j)
    (hl : t ∈ overlap A l j) :
    absJacobian (transition A l j) t =
      absJacobian (transition A l i) (transition A i j t) * absJacobian (transition A i j) t := by
  have hi : transition A i j t ∈ overlap A l i := by
    refine ⟨(transition_mem i j h).1,?_⟩
    change (A.chart i).symm (A.chart i ((A.chart j).symm t)) ∈ (A.chart l).source
    rw [(A.chart i).left_inv h.2]
    exact hl.2
  have he : transition A l j =ᶠ[𝓝 t] transition A l i ∘ transition A i j := by
    filter_upwards [(domain A i j).isOpen.mem_nhds h] with y hy
    simp only [Function.comp_apply,transition,(A.chart i).left_inv hy.2]
  have hd := ((changeChart A l i).hasFDerivAt hi).comp t ((changeChart A i j).hasFDerivAt h)
  unfold absJacobian
  rw [he.fderiv_eq]
  erw [hd.fderiv]
  change |LinearMap.det ((fderiv ℝ (transition A l i) (transition A i j t)).toLinearMap.comp
    (fderiv ℝ (transition A i j) t).toLinearMap)| = _
  rw [LinearMap.det_comp,abs_mul]

def densityFromPartition : PositiveDensity A where
  weight i t := ∑ k, partitionWeight M k ((A.chart i).symm t) *
    absJacobian (transition A (M.idx k) i) t
  smooth i := ContDiffOn.sum fun k _ => smooth_piece M k i _
    (changeChart A i (M.idx k)).inverseJacobian_smooth
  positive i t ht := by
    obtain ⟨k,hk⟩ := positive_piece M ((A.chart i).symm t)
    refine Finset.sum_pos' (fun l _ => mul_nonneg (weight_nonneg M _ _) (abs_nonneg _))
      ⟨k,Finset.mem_univ _,mul_pos hk (abs_pos.mpr ?_)⟩
    exact (changeChart A i (M.idx k)).inv_det_ne_zero ⟨ht,weight_source M k _ hk.ne'⟩
  glue i j t h := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : (A.chart i).symm (transition A i j t) = (A.chart j).symm t :=
      (A.chart i).left_inv h.2
    rw [h0,mul_assoc]
    by_cases he : partitionWeight M k ((A.chart j).symm t) = 0
    · rw [he,zero_mul,zero_mul]
    · rw [jac_comp i j (M.idx k) t h ⟨h.1,weight_source M k _ he⟩]

open scoped Matrix

def gramFromPartition (D : FrameBundle A q) (i : A.Index) (t : E n) :
    Matrix (Fin q) (Fin q) ℂ :=
  ∑ k, partitionWeight M k ((A.chart i).symm t) • ((D.S (M.idx k) i t)ᴴ * D.S (M.idx k) i t)

lemma gram_pair (D : FrameBundle A q) (i : A.Index) (t : E n) (v w : Fin q → ℂ) :
    fiberPair (gramFromPartition M D i t) v w =
      ∑ k, partitionWeight M k ((A.chart i).symm t) •
        (Star.star ((D.S (M.idx k) i t).mulVec w) ⬝ᵥ (D.S (M.idx k) i t).mulVec v) := by
  change Star.star w ⬝ᵥ (gramFromPartition M D i t).mulVec v = _
  rw [gramFromPartition,Matrix.sum_mulVec,dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mulVec,dotProduct_smul,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.star_mulVec]

lemma gram_pos (v : Fin q → ℂ) (h : v ≠ 0) : 0 < (Star.star v ⬝ᵥ v).re := by
  have e : (Star.star v ⬝ᵥ v).re = ∑ a, Complex.normSq (v a) := by
    rw [dotProduct,Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (conj (v a) * v a).re = _
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  rw [e]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨a,Finset.mem_univ _,Complex.normSq_pos.mpr ha⟩

def metricFromPartition (D : FrameBundle A q) : HermitianMetric D where
  gram := gramFromPartition M D
  smooth i a b := by
    simp only [gramFromPartition,Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply ContDiffOn.sum
    intro k _
    apply smooth_piece M k i
    exact ContDiffOn.sum fun l _ =>
      (Complex.conjCLE.contDiff.comp_contDiffOn (D.smooth _ _ l a)).mul (D.smooth _ _ l b)
  hermitian i t _ a b := by
    have e : (gramFromPartition M D i t)ᴴ = gramFromPartition M D i t := by
      simp [gramFromPartition,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul]
    exact congrArg (fun S => S a b) e.symm
  positive i t ht v hv := by
    rw [gram_pair,Complex.re_sum]
    obtain ⟨k,hk⟩ := positive_piece M ((A.chart i).symm t)
    refine Finset.sum_pos' (fun l _ => ?_) ⟨k,Finset.mem_univ _,?_⟩
    · rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      apply mul_nonneg (weight_nonneg M _ _)
      by_cases h : (D.S (M.idx l) i t).mulVec v = 0
      · simp [h]
      exact (gram_pos _ h).le
    · rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      refine mul_pos hk (gram_pos _ ?_)
      intro e
      have he := congrArg (D.S i (M.idx k) (transition A (M.idx k) i t)).mulVec e
      rw [Matrix.mulVec_mulVec,Conic.frameLeft D
        (show t ∈ Conic.overlapOpen A (M.idx k) i from ⟨ht,weight_source M k _ hk.ne'⟩),
        Matrix.one_mulVec,Matrix.mulVec_zero] at he
      exact hv he
  glue i j t h v w := by
    rw [gram_pair,gram_pair]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : (A.chart i).symm (transition A i j t) = (A.chart j).symm t :=
      (A.chart i).left_inv h.2
    rw [h0]
    by_cases he : partitionWeight M k ((A.chart j).symm t) = 0
    · rw [he,zero_smul,zero_smul]
    · rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
        D.cocycle (M.idx k) i j t h ⟨h.1,weight_source M k _ he⟩]

end Geometry

section Tests
omit [CompactSpace A.Base]
variable {i : A.Index} {f : BundleSection D} {u : DistributionSection D}

def cutSection (hf : SmoothSection f) (χ : TestSpace (patch A i)) : Tests A i q :=
  fun a => localMul χ _ (chart_smooth hf i a)

lemma eval_section (hu : RepresentsSection f u) (a : Fin q) (φ : TestSpace (patch A i)) :
    u.val i a φ = testPairing (fun x => chartValue f i x a) φ := by
  obtain ⟨g,hg,_,e⟩ := hu i a φ
  rw [e]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ patch A i
  · simp [chartValue,hx,show g x = _ from hg ⟨x,hx⟩]
  · simp [image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht))]

lemma component_eq (hf : SmoothSection f) (j : A.Index) (χ : TestSpace (patch A j))
    {x : E n} (hx : x ∈ patch A i) :
    components D i j (cutSection hf χ) x =
      liftCut A j χ ((A.chart i).symm x) • chartValue f i x := by
  unfold components liftCut
  by_cases h : (A.chart i).symm x ∈ (A.chart j).source
  · have hm : x ∈ overlap A j i := ⟨hx,h⟩
    rw [indicator_of_mem hm,indicator_of_mem h]
    let y : ↥(patch A j) := ⟨transition A j i x,(A.chart j).map_source h⟩
    have e := f.glue i j y ⟨x,hx⟩ ((A.chart j).left_inv h).symm
    have et : (fun b => cutSection hf χ b (transition A j i x)) = χ y • f.val j y := by
      funext b
      change χ y * chartValue f j y b = χ y * f.val j y b
      simp [chartValue,y.property]
    rw [et,Matrix.mulVec_smul]
    simp only [chartValue,dite_eq_left hx,e]
    rfl
  · rw [indicator_of_notMem (show x ∉ overlap A j i from fun he => h he.2),
      indicator_of_notMem h,zero_smul]

lemma component_int (hf : SmoothSection f) (j : A.Index) (χ : TestSpace (patch A j))
    (a : Fin q) (φ : TestSpace (patch A i)) :
    Integrable (fun x => components D i j (cutSection hf χ) x a * φ x) volume := by
  let b := crossCut φ χ
  let c : TestSpace (patch A i) :=
    ⟨b,b.contDiff,b.hasCompactSupport,b.tsupport_subset.trans fun _ ht => ht.1⟩
  apply (test_integrable (chart_smooth hf i a) c).congr
  filter_upwards with x
  change chartValue f i x a * crossCut φ χ x = _
  rw [cross_apply]
  by_cases h : x ∈ overlap A j i
  · rw [indicator_of_mem h,component_eq hf j χ h.1,liftCut,
      indicator_of_mem (show (A.chart i).symm x ∈ (A.chart j).source from h.2),Pi.smul_apply]
    unfold transition
    simp only [smul_eq_mul]
    ring
  · rw [indicator_of_notMem h,components,indicator_of_notMem h]
    simp

variable {ι : Type} [Fintype ι] (j : ι → A.Index) (χ : ∀ k, TestSpace (patch A (j k)))
    (one : ∀ x, ∑ k, liftCut A (j k) (χ k) x = 1)

include one in
lemma eval_partition (hf : SmoothSection f) (hu : RepresentsSection f u)
    (a : Fin q) (φ : TestSpace (patch A i)) :
    u.val i a φ = ∑ k, testPairing (fun x => components D i (j k) (cutSection hf (χ k)) x a) φ := by
  rw [eval_section hu]
  unfold testPairing euclideanVolume
  rw [← integral_finsetSum _ (fun k _ => component_int hf _ (χ k) a φ)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ patch A i
  · simp_rw [component_eq hf _ _ hx,Pi.smul_apply,← Finset.sum_smul,one,one_smul]
  · simp [image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht))]

include one in
lemma action_partition (hf : SmoothSection f) (hu : RepresentsSection f u)
    {y : DistributionSection R} (hy : Acts P u y) (v : Tests A i q) :
    ∑ a, y.val i a (v a) = ∑ k, bundleKernelAction P i (j k) (cutSection hf (χ k)) v := by
  obtain ⟨N,l,w,hw⟩ := (hy i v).1
  rw [(hy i v).2 N l w hw]
  simp_rw [hw _ _,eval_partition j χ one hf hu]
  rw [Finset.sum_comm (f := fun k b => ∑ a,
    testPairing (fun x => components D (l b) (j k) (cutSection hf (χ k)) x a) (w b a))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Tests

section Pairing
open scoped ComplexConjugate
variable (G : HermitianMetric D) (H : HermitianMetric R)
    (μ : PositiveDensity A)
omit [CompactSpace A.Base]

def dualCut {f : BundleSection D} (hf : SmoothSection f) (k : Fin L.count) :
    Tests A (L.idx k) q := fun b => localMul (L.cut k)
  (fun x => (μ.weight (L.idx k) x : ℂ) *
    conj ((G.gram (L.idx k) x).mulVec (chartValue f (L.idx k) x) b))
  ((Complex.ofRealCLM.contDiff.comp_contDiffOn (μ.smooth _)).mul
    (Complex.conjCLE.contDiff.comp_contDiffOn (by
      unfold Matrix.mulVec dotProduct
      exact ContDiffOn.sum fun a _ => (G.smooth (L.idx k) b a).mul (chart_smooth hf _ a))))

lemma dual_unique {f : BundleSection D} (hf : SmoothSection f) (k : Fin L.count)
    (v : Tests A (L.idx k) q) (hv : DualTest G μ _ (cutSection hf (L.cut k)) v) :
    v = dualCut L G μ hf k := by
  funext b
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ patch A (L.idx k)
  · rw [hv x hx b]
    have e : (fun a => cutSection hf (L.cut k) a x) =
        L.cut k x • chartValue f (L.idx k) x := rfl
    have h : conj (L.cut k x) = L.cut k x := Complex.ext rfl (by simp [(L.nonneg k x).1])
    rw [e,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,map_mul,h]
    change _ = L.cut k x * (_ * _)
    ring
  · exact (image_eq_zero_of_notMem_tsupport (fun h => hx ((v b).tsupport_subset h))).trans
      (image_eq_zero_of_notMem_tsupport (fun h => hx ((dualCut L G μ hf k b).tsupport_subset h))).symm

lemma pairing_cut {f g : BundleSection D} (hf : SmoothSection f) (hg : SmoothSection g)
    {u : DistributionSection D} (hu : RepresentsSection f u) :
    hermitianPairing L G μ f g = ∑ k, ∑ a, u.val (L.idx k) a (dualCut L G μ hg k a) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [eval_section hu]
  unfold testPairing euclideanVolume
  rw [← integral_finsetSum _ (fun a _ => test_integrable (chart_smooth hf _ a) (dualCut L G μ hg k a))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ patch A (L.idx k)
  · rw [fiber_swap G _ _ hx]
    simp only [fiberPair,map_sum,map_mul,starRingEnd_self_apply,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = _ * (L.cut k x * ((μ.weight (L.idx k) x : ℂ) *
      conj ((G.gram (L.idx k) x).mulVec (chartValue g (L.idx k) x) a)))
    ring
  · have hz := image_eq_zero_of_notMem_tsupport (fun h => hx ((L.cut k).tsupport_subset h))
    simp [hz,dualCut,localMul]

lemma smooth_adjoint {Q : BundleKernel R D} (ha : IsAdjoint G H μ P Q)
    {f w : BundleSection D} {g v : BundleSection R}
    (hf : SmoothSection f) (hw : SmoothSection w) (hg : SmoothSection g) (hv : SmoothSection v)
    {x r : DistributionSection D} {y z : DistributionSection R}
    (fx : RepresentsSection f x) (wr : RepresentsSection w r)
    (gy : RepresentsSection g y) (vz : RepresentsSection v z)
    (hP : Acts P x y) (hQ : Acts Q z r) :
    hermitianPairing L H μ g v = conj (hermitianPairing L G μ w f) := by
  rw [pairing_cut L H μ hg hv gy,pairing_cut L G μ hw hf wr]
  have ht : ∀ p, ∑ k, liftCut A (L.idx k) (L.cut k) p = 1 := L.unity
  simp_rw [action_partition L.idx L.cut ht hf fx hP,action_partition L.idx L.cut ht hv vz hQ,
    map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a,b,ea,eb,e⟩ := ha (L.idx i) (L.idx j) (cutSection hf (L.cut j))
    (cutSection hv (L.cut i))
  rw [dual_unique L G μ hf j _ ea,dual_unique L H μ hv i _ eb] at e
  exact e
end Pairing


lemma smooth_localized {u : ClosedSobolev D s} (hu : SmoothMember u) :
    SmoothOn univ u.val := by
  obtain ⟨f,hf,he⟩ := hu
  intro i a χ _
  let g := cutSection hf χ a
  refine ⟨g,g.contDiff,fun φ => ⟨test_integrable g.contDiff.contDiffOn φ,?_⟩⟩
  erw [(localize_spec _ χ).2]
  rw [eval_section he]
  apply integral_congr_ae
  filter_upwards with x
  change chartValue f i x a * (φ x * χ x) = χ x * chartValue f i x a * φ x
  ring

lemma smooth_image (reg : Regularity.Expected.regularity) (hp : Proper m P)
    (he : ∀ z, BundleEllipticAt m P z) {t : ℝ} {x : coordinateRange L D t}
    {y : coordinateRange L R s} (h : Graph L P x y) (hx : SmoothMember (readSection L x)) :
    SmoothMember (readSection L y) :=
  smooth_member (((reg hp univ isOpen_univ (fun z _ => he z)).2 _ _ h).2.mpr (smooth_localized hx))

lemma smooth_dense (D : FrameBundle A q) (s : ℝ) :
    Dense {x : coordinateRange L D s | SmoothMember (readSection L x)} := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v,hv,e⟩ := (ClosedDuality.density D s L).2 (readSection L x) ε hε
  rw [read_eq,← dist_eq_norm] at e
  exact ⟨embed L v,by simpa only [mem_ofPred_eq,read_embed] using hv,e⟩

lemma read_zero (D : FrameBundle A q) (s : ℝ) (i : A.Index) (a : Fin q) :
    (readSection L (0 : coordinateRange L D s)).val.val i a = 0 := by
  ext φ
  exact map_zero (testCLM (D := D) (s := s) L i a φ)

lemma dual_cont (H : HermitianMetric R) (μ : PositiveDensity A)
    (d : ClosedSobolev R (-s) ≃ coordinateRange L R s) (hd : Duality L H μ s _ d) :
    Continuous (fun z : coordinateRange L R (-s) => d (readSection L z)) := by
  have lin (x y : coordinateRange L R (-s)) (a : ℂ) :
      d (readSection L (x+a • y)) = d (readSection L x) + a • d (readSection L y) :=
    hd.2.1 _ _ _ _ (by rw [read_eq,read_eq,read_eq]; rfl)
  have hz : d (readSection L (0 : coordinateRange L R (-s))) = 0 := by
    have h := lin 0 0 1
    rw [smul_zero,add_zero,one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let T : coordinateRange L R (-s) →ₗ[ℂ] coordinateRange L R s :=
    { toFun := fun z => d (readSection L z)
      map_add' := fun x y => by simpa using lin x y 1
      map_smul' := fun a x => by simpa [hz] using lin 0 x a }
  obtain ⟨C,_,hC⟩ := hd.1
  refine (T.mkContinuous C ?_).continuous
  intro x
  have h := (hC (readSection L x)).1
  rw [← ClosedDuality.norm L,read_eq] at h
  exact h

open scoped ComplexConjugate

lemma by_density {X : Type} [TopologicalSpace X] {S : Set X} (h : Dense S)
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ S, f x = g x) (x : X) : f x = g x :=
  closure_minimal (show S ⊆ {x | f x = g x} from fun y hy => he y hy)
    (isClosed_eq hf hg) (h x)

lemma annihilator (act : Regularity.Expected.action) (reg : Regularity.Expected.regularity)
    {Q : BundleKernel R D} (G : HermitianMetric D) (H : HermitianMetric R) (μ : PositiveDensity A)
    (hp : Proper m P) (hq : Proper m Q) (he : ∀ z, BundleEllipticAt m P z)
    (eq : ∀ z, BundleEllipticAt m Q z) (ha : IsAdjoint G H μ P Q)
    (T : coordinateRange L D (s+m) →L[ℂ] coordinateRange L R s)
    (hT : ∀ x, Graph L P x (T x))
    (U : coordinateRange L R (-s) →L[ℂ] coordinateRange L D (-(s+m)))
    (hU : ∀ x, Graph L Q x (U x))
    (d : ClosedSobolev R (-s) ≃ coordinateRange L R s) (hd : Duality L H μ s _ d) :
    ∀ v, (∀ x, inner ℂ (d v) (T x) = 0) ↔ Null Q v.val := by
  obtain ⟨e,he'⟩ := duality_exists L G μ (s+m)
  let V (v : coordinateRange L R (-s)) := d (readSection L v)
  let W (u : coordinateRange L D (-(s+m))) := e (readSection L u)
  have cv : Continuous V := dual_cont L H μ d hd
  have cw : Continuous W := dual_cont L G μ e he'
  have pair (v : coordinateRange L R (-s)) (x : coordinateRange L D (s+m)) :
      inner ℂ (V v) (T x) = inner ℂ (W (U v)) x := by
    refine by_density (smooth_dense L D (s+m)) (f := fun x => inner ℂ (V v) (T x)) (g := fun x => inner ℂ (W (U v)) x)
      (continuous_const.inner T.continuous)
      (continuous_const.inner continuous_id) ?_ x
    intro x hx
    refine by_density (smooth_dense L R (-s)) (f := fun v => inner ℂ (V v) (T x)) (g := fun v => inner ℂ (W (U v)) x)
      (cv.inner continuous_const)
      ((cw.comp U.continuous).inner continuous_const) ?_ v
    intro v hv
    obtain ⟨w,hw,wr⟩ := smooth_image L reg hq eq (hU v) hv
    obtain ⟨g,hg,gy⟩ := smooth_image L reg hp he (hT x) hx
    obtain ⟨f,hf,fx⟩ := hx
    obtain ⟨b,hb,bz⟩ := hv
    have left := hd.2.2 _ _ g b hg hb gy bz
    have right := he'.2.2 _ _ f w hf hw fx wr
    rw [read_eq] at left right
    exact left.trans ((smooth_adjoint L G H μ ha hf hw hg hb fx wr gy bz (hT x) (hU v)).trans
      ((hermitian_symm L G μ f w).symm.trans right.symm))
  intro v
  let b := embed L v
  have eb : V b = d v := congrArg d (read_embed L v)
  have e0 : W 0 = 0 := by
    have hh : readSection L (0 : coordinateRange L D (-(s+m))) = e.symm 0 :=
      coords_injective L ((read_eq L _).trans (dual_zero L G μ e he').symm)
    unfold W
    rw [hh,e.apply_symm_apply]
  have ht := hU b
  unfold Graph at ht
  rw [show readSection L b = v from read_embed L v] at ht
  constructor
  · intro h
    have hw : W (U b) = 0 := by
      have h1 := pair b (W (U b))
      rw [eb,h] at h1
      exact (inner_self_eq_zero (𝕜 := ℂ)).mp (by simpa using h1.symm)
    have eu : U b = 0 := by
      have er := e.injective (hw.trans e0.symm)
      exact Subtype.ext ((read_eq L _).symm.trans ((congrArg (cmap L) er).trans (read_eq L _)))
    rw [eu] at ht
    exact ⟨_,ht,read_zero L _ _⟩
  · rintro ⟨r,hr,hz⟩ x
    have er := (act hq v.val).unique ht hr
    have ez : readSection L (U b) = readSection L (0 : coordinateRange L D (-(s+m))) := by
      apply Subtype.ext
      rw [er]
      apply (DistributionSection.mk.injEq _ r.glue _ _).mpr
      funext i a
      rw [hz,read_zero]
    have eu : U b = 0 := Subtype.ext
      ((read_eq L _).symm.trans ((congrArg (cmap L) ez).trans (read_eq L _)))
    rw [← eb,pair,eu,e0,inner_zero_left]

open private coord pos norm_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private coord_add from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping

lemma symbol_map {a : Sym n} (ha : IsSymbol univ m a)
    {K : Set (E n)} (hk : IsCompact K) (hs : ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0) (s : ℝ) :
    ∃ F : Hilbert n → Hilbert n, Continuous F ∧
    ∀ φ : WholeTests n ℂ, ∀ ψ : SchwartzTests n,
      synth (s-m) (F (J s (testToSchwartz n ℂ φ))) ψ = testPairing (Op a φ) ψ := by
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n s m K hk
  obtain ⟨T,ha',_,bound,hop⟩ := H 0 a ha (by
    intro x ξ hx
    simpa using hs x (by simpa using hx) ξ)
  obtain ⟨B,hB,b⟩ := C01_02.finite_bounds (ha.2.2 K (subset_univ _) hk) N
  have hb := bound B hB (by simpa only [sub_zero] using b)
  let G := fun g : Hilbert n => (coord (s-m)).symm (T (coord s g))
  have add (g k : Hilbert n) : G (g+k) = G g + G k := by
    apply (coord (s-m)).injective
    apply Subtype.ext
    rw [coord_add]
    unfold G
    simp only [Equiv.apply_symm_apply]
    exact ha' _ _ _ (coord_add s g k)
  have lip : LipschitzWith ⟨C*B,mul_nonneg hC hB⟩ G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,show G x - G y = G (x-y) from by
      symm; rw [eq_sub_iff_add_eq,← add,sub_add_cancel]]
    exact (show ‖G (x-y)‖ ≤ C*B * ‖x-y‖ from by
      simpa only [norm_eq,Equiv.symm_apply_apply] using hb (coord s (x-y)))
  refine ⟨fun g => (factor n)⁻¹ • G (factor n • g),
    (lip.continuous.comp (continuous_id.const_smul (factor n))).const_smul (factor n)⁻¹,?_⟩
  intro φ ψ
  let p := testToSchwartz n ℂ φ
  let u := coord s (factor n • J s p)
  have he : ∀ v, u.val v = testPairing φ v := by
    intro v
    change synth s ((factor n)⁻¹ • factor n • J s p) v = _
    rw [inv_smul_smul₀ (pos n).ne',synthJ]
    rfl
  change (coord (s-m) ((coord (s-m)).symm (T u))).val ψ = _
  rw [Equiv.apply_symm_apply]
  exact (hop φ u he ψ).2

section Rectangle
omit [CompactSpace A.Base]
open ProperAction
variable {i j : A.Index}

def Separated (χ : TestSpace (patch A i)) (η : TestSpace (patch A j)) : Prop :=
  ∀ x ∈ tsupport χ, ∀ y ∈ tsupport η, (A.chart i).symm x ≠ (A.chart j).symm y

def cutBy {U : TopologicalSpace.Opens (E n)} (χ : TestSpace U) (v : WholeTests n ℂ) :=
  coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ

def ambientTest {U : TopologicalSpace.Opens (E n)} (χ : TestSpace U) : WholeTests n ℂ :=
  ⟨χ,χ.contDiff,χ.hasCompactSupport,subset_univ _⟩

lemma rectangle_symbol (hp : IsBundlePsi m P) (a b : Fin q)
    (χ : TestSpace (patch A i)) (η : TestSpace (patch A j))
    (h : i = j ∨ Separated χ η) :
    ∃ p : Sym n, IsSymbol univ m p ∧ (∀ x ∉ tsupport χ, ∀ ξ, p (x,ξ) = 0) ∧
      ∀ u v : WholeTests n ℂ,
        P.val i j a b (productTest (cutBy χ v) (cutBy η u)) = testPairing (Op p u) v := by
  rcases h with rfl | h
  · obtain ⟨p,K,hp',hK,he⟩ := local_rectangle (hp.2 i a b) χ η
    obtain ⟨d,hd,hs,e⟩ := localized_amplitude hp' hK χ η
    exact ⟨d,hd,hs,fun u v => (he u v).1.trans (e u v)⟩
  let W := {z : E n × E n | z ∈ rectangle (patch A i) (patch A j) ∧
    (A.chart i).symm z.1 ≠ (A.chart j).symm z.2}
  have ho : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => inter_mem
      ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds hz.1) ?_
    have h1 := ((A.chart i).continuousAt_symm hz.1.1).comp (continuousAt_fst (p := z))
    have h2 := ((A.chart j).continuousAt_symm hz.1.2).comp (continuousAt_snd (p := z))
    exact (h1.prodMk h2).preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds hz.2)
  let S := tsupport χ ×ˢ tsupport η
  have hs : IsCompact S := χ.hasCompactSupport.prod η.hasCompactSupport
  have hw : S ⊆ W := fun z hz => ⟨⟨χ.tsupport_subset hz.1,η.tsupport_subset hz.2⟩,h _ hz.1 _ hz.2⟩
  obtain ⟨k,hk,ek⟩ := hp.1 i j a b
  obtain ⟨T,hT,hST,hTW⟩ := exists_compact_between hs ho hw
  obtain ⟨c,hc,_,hcS,ec⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hs.isClosed hST
  let g := fun z => (c z : ℂ) * k z
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases ht : z ∈ T
    · exact (Complex.ofRealCLM.contDiff.comp hc).contDiffAt.mul
        (hk.contDiffAt (ho.mem_nhds (hTW ht)))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hT.isClosed.isOpen_compl.mem_nhds ht] with w hn
    have h0 : c w = 0 := by
      by_contra he
      exact hn (interior_subset (hcS ▸ (show w ∈ Function.support c from he)))
    simp [g,h0]
  obtain ⟨p,hp',ep⟩ := smooth_amplitude hg ⊤ m
  obtain ⟨K,hK,_⟩ := KernelLimit.distributionLimit hp'
  obtain ⟨d,hd,hds,e⟩ := localized_amplitude hp' hK (ambientTest χ) (ambientTest η)
  refine ⟨d,hd,hds,fun u v => ?_⟩
  have supp : tsupport (productTest (cutBy χ v) (cutBy η u)) ⊆ S := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    change v z.1 * χ z.1 * (u z.2 * η z.2) ≠ 0 at hz
    exact ⟨subset_tsupport χ (right_ne_zero_of_mul (left_ne_zero_of_mul hz)),
      subset_tsupport η (right_ne_zero_of_mul (right_ne_zero_of_mul hz))⟩
  rw [ek _ (supp.trans hw),← e u v,kernelAction,ep K hK]
  apply integral_congr_ae
  filter_upwards with z
  change k z * (v z.1 * χ z.1 * (u z.2 * η z.2)) = g z * (v z.1 * χ z.1 * (u z.2 * η z.2))
  by_cases hz : z ∈ S
  · simp [g,(ec z).mp hz]
  · have hzero : v z.1 * χ z.1 * (u z.2 * η z.2) = 0 :=
      by exact not_not.mp (fun h => hz (supp (subset_tsupport _ h)))
    rw [hzero,mul_zero,mul_zero]
end Rectangle

section Split
omit [CompactSpace A.Base]
variable {i j : A.Index}

def subtractCut (η : TestSpace (patch A j)) (β : TestSpace (patch A i)) :
    TestSpace (patch A j) :=
  η - ⟨crossCut η β,(crossCut η β).contDiff,(crossCut η β).hasCompactSupport,
    (crossCut η β).tsupport_subset.trans fun _ h => h.1⟩

lemma lift_subtract (η : TestSpace (patch A j)) (β : TestSpace (patch A i)) (x : A.Base) :
    liftCut A j (subtractCut η β) x = liftCut A j η x * (1 - liftCut A i β x) := by
  unfold liftCut
  by_cases hx : x ∈ (A.chart j).source
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    change η (A.chart j x) - crossCut η β (A.chart j x) = _
    rw [cross_apply]
    by_cases h : x ∈ (A.chart i).source
    · have hm : A.chart j x ∈ overlap A i j := ⟨(A.chart j).map_source hx,by
        change (A.chart j).symm (A.chart j x) ∈ (A.chart i).source
        rwa [(A.chart j).left_inv hx]⟩
      rw [indicator_of_mem hm,indicator_of_mem h,transition,(A.chart j).left_inv hx]
      ring
    · have hm : A.chart j x ∉ overlap A i j := fun hv => h (by
        rw [← (A.chart j).left_inv hx]
        exact hv.2)
      rw [indicator_of_notMem hm,indicator_of_notMem h]
      ring
  · simp [hx]

lemma separated_subtract (η : TestSpace (patch A j)) (χ β : TestSpace (patch A i))
    (hb : ∀ x ∈ tsupport χ, ∀ᶠ z in 𝓝 x, β z = 1) : Separated χ (subtractCut η β) := by
  intro x hx y hy e
  have ht := (subtractCut η β).tsupport_subset hy
  have hm : y ∈ overlap A i j :=
    ⟨ht,show (A.chart j).symm y ∈ (A.chart i).source by
      rw [← e]; exact (A.chart i).map_target (χ.tsupport_subset hx)⟩
  have he : transition A i j y = x := by
    rw [transition,← e,(A.chart i).right_inv (χ.tsupport_subset hx)]
  have hc : ContinuousAt (transition A i j) y :=
    (A.smooth i j).continuousOn.continuousAt ((domain A i j).isOpen.mem_nhds hm)
  have h1 : ∀ᶠ z in 𝓝 y, subtractCut η β z = 0 := by
    filter_upwards [(domain A i j).isOpen.mem_nhds hm,
      hc.eventually (show ∀ᶠ z in 𝓝 (transition A i j y), β z = 1 by rw [he]; exact hb x hx)]
      with z hz hz'
    change η z - crossCut η β z = 0
    rw [cross_apply,indicator_of_mem (show z ∈ overlap A i j from hz),hz',mul_one,sub_self]
  obtain ⟨z,hz,hz'⟩ := (mem_closure_iff_nhds.mp hy) _ h1
  exact hz' hz

lemma split (χ : TestSpace (patch A i)) (M : FiniteLocalization A) :
    ∃ j : Option (Fin M.count) → A.Index, ∃ η : ∀ k, TestSpace (patch A (j k)),
      (∀ x, ∑ k, liftCut A (j k) (η k) x = 1) ∧ ∀ k, i = j k ∨ Separated χ (η k) := by
  obtain ⟨β,hb⟩ := ProperAction.compact_cutoff (U := patch A i) χ.hasCompactSupport χ.tsupport_subset
  let j : Option (Fin M.count) → A.Index := fun o => o.elim i M.idx
  let η : ∀ k, TestSpace (patch A (j k))
    | none => β
    | some k => subtractCut (M.cut k) β
  refine ⟨j,η,fun x => ?_,?_⟩
  · rw [Fintype.sum_option]
    change liftCut A i β x + ∑ k, liftCut A (M.idx k) (subtractCut (M.cut k) β) x = 1
    simp_rw [lift_subtract,← Finset.sum_mul]
    rw [show ∑ k, liftCut A (M.idx k) (M.cut k) x = 1 from M.unity x]
    ring
  · rintro (_|k)
    · exact Or.inl rfl
    · exact Or.inr (separated_subtract (M.cut k) χ β hb)

end Split

section Mapping
variable {i j : A.Index}

lemma one_block (hp : IsBundlePsi m P) (a b : Fin q)
    (χ : TestSpace (patch A i)) (η : TestSpace (patch A j))
    (h : i = j ∨ Separated χ η) (s : ℝ) :
    ∃ F : coordinateRange L D s → Hilbert n, Continuous F ∧
    ∀ (x : coordinateRange L D s) {f : BundleSection D} (hf : SmoothSection f),
      RepresentsSection f (readSection L x).val → ∀ v : WholeTests n ℂ,
      synth (s-m) (F x) (testToSchwartz n ℂ v) =
        P.val i j a b (productTest (cutBy χ v) (cutSection hf η b)) := by
  obtain ⟨p,hp',hs,he⟩ := rectangle_symbol hp a b χ η h
  obtain ⟨T,hc,ht⟩ := symbol_map hp' χ.hasCompactSupport hs s
  let θ := larger η
  refine ⟨fun x => T (reconstruct L s D b θ x.val),
    hc.comp ((reconstruct_cont L s D b θ).comp continuous_subtype_val),?_⟩
  intro x f hf hu v
  let φ := ambientTest (cutSection hf θ b)
  have eq : cutBy η φ = cutSection hf η b := by
    apply TestFunction.ext
    intro t
    change θ t * chartValue f j t b * η t = η t * chartValue f j t b
    by_cases hh : t ∈ tsupport η
    · rw [show θ t = 1 from larger_eq η t hh,one_mul,mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hh]
  have e : reconstruct L s D b θ x.val = J s (testToSchwartz n ℂ φ) := by
    rw [← read_eq L x,reconstruct_coords]
    apply raw_regular hu
    · intro t
      change θ t * chartValue f j t b = θ t * f.val j t b
      simp [chartValue,t.property]
    · intro t hh
      change θ t * chartValue f j t b = 0
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hh (θ.tsupport_subset ht)),zero_mul]
  dsimp only
  rw [e,ht,← eq,he]
  rfl

omit [CompactSpace A.Base] in
lemma action_single (i j : A.Index) (a : Fin q) (u : Tests A j q)
    (φ : TestSpace (patch A i)) :
    bundleKernelAction P i j u (Pi.single a φ) =
      ∑ b, P.val i j a b (productTest φ (u b)) := by
  unfold bundleKernelAction
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro c _ h
    rw [Pi.single_eq_of_ne h]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [show productTest (0 : TestSpace (patch A i)) (u b) = 0 by
      apply TestFunction.ext
      intro z
      change (0 : ℂ) * u b z.2 = 0
      rw [zero_mul],map_zero]
  · simp

include L in
lemma map_piece (hp : IsBundlePsi m P) (u : ClosedSobolev D s) (y : DistributionSection R)
    (hy : Acts P u.val y) (i : A.Index) (a : Fin q) (χ : TestSpace (patch A i)) :
    ∃ g, Piece (s-m) (y.val i a) χ g := by
  obtain ⟨j,η,one,hs⟩ := split χ L
  choose F hc he using fun k b => one_block L hp a b χ (η k) (hs k) s
  let G (x : coordinateRange L D s) := ∑ k, ∑ b, F k b x
  have hg : Continuous G := continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ => hc k b
  refine ⟨G (embed L u),fun v => ?_⟩
  let V : Tests A i q := Pi.single a (cutBy χ v)
  obtain ⟨N,l,w,hw⟩ := (hy i V).1
  have eq (x : coordinateRange L D s) :
      synth (s-m) (G x) (testToSchwartz n ℂ v) =
        ∑ k, ∑ b, (readSection L x).val.val (l k) b (w k b) := by
    refine by_density (smooth_dense L D s)
      (f := fun x => synth (s-m) (G x) (testToSchwartz n ℂ v))
      (g := fun x => ∑ k, ∑ b, (readSection L x).val.val (l k) b (w k b))
      ((synth_cont _ _).comp hg) (continuous_finsetSum _ fun k _ =>
        continuous_finsetSum _ fun b _ => eval_cont L _ _ _) ?_ x
    rintro z ⟨f,hf,hf'⟩
    unfold G
    simp_rw [synth_sum,he _ _ z hf hf' v]
    have e (k) := hw (j k) (cutSection hf (η k))
    unfold V at e
    simp_rw [action_single] at e
    simp_rw [e,eval_partition j η one hf hf']
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [eq,read_embed,← (hy i V).2 N l w hw]
  erw [(localize_spec _ _).2]
  rw [Finset.sum_eq_single a]
  · simp [V,cutBy]
  · intro c _ h
    simp [V,Pi.single_eq_of_ne h]
  · simp

lemma bundle_mapping (hp : Proper m P) (s : ℝ) : MapsOrder P s (s+m) := by
  obtain ⟨M⟩ := ClosedDuality.localization A
  intro u y hy i a χ
  obtain ⟨g,hg⟩ := map_piece M hp.2 u y hy i a χ
  rw [add_sub_cancel_right] at hg
  exact hg.raw.choose
end Mapping

/-- AN19-C03-05, with the frozen distributional calculus supplied explicitly. -/
theorem realization_conditional : Regularity.Expected.action → Regularity.Expected.regularity →
    Regularity.Expected.closedEstimate → BundleCalculus.Expected.adjoint →
    Expected.realization := by
  intro act reg est adj n q A hA D R m P hp he s L
  have pp := proper_closed hp
  obtain ⟨T,hT⟩ := operator_of_mapping L act hp (bundle_mapping pp s)
  obtain ⟨hc,hk⟩ := operator_properties L act reg est hp he T hT
  refine ⟨coordinateRange L D (s+m),coordinateRange L R s,rfl,rfl,T,?_,hc,hk,?_⟩
  · intro u x hx
    have e : readSection L x = u := coords_injective L ((read_eq L x).trans hx)
    refine ⟨readSection L (T x),?_,(read_eq L _).symm⟩
    rw [← e]
    exact hT x
  have data (G : HermitianMetric D) (H : HermitianMetric R) (μ : PositiveDensity A) :
      ∃ Q : BundleKernel R D, IsAdjoint G H μ P Q ∧ Proper m Q ∧
        (∀ z, BundleEllipticAt m Q z) ∧
        ∃ d : ClosedSobolev R (-s) ≃ coordinateRange L R s, Duality L H μ s _ d ∧
        (∀ v, (∀ x, inner ℂ (d v) (T x) = 0) ↔ Null Q v.val) ∧
        FiniteDimensional ℂ (coordinateRange L R s ⧸ T.range) ∧
        ∀ y : coordinateRange L R s, ∃ v : ClosedSobolev R (-s), Null Q v.val ∧
          ∃ w : ClosedSobolev R s, w.val = v.val ∧ ∃ z : coordinateRange L R s,
            z.val = cmap L w ∧ y-z ∈ T.range := by
    obtain ⟨Q,ha,hq,hl,_⟩ := adj G H μ pp
    have eq := adjoint_elliptic G H he hl
    obtain ⟨d,hd⟩ := duality_exists L H μ s
    have hm := bundle_mapping hq (-(s+m))
    rw [show -(s+m)+m = -s by ring] at hm
    obtain ⟨U,hU⟩ := operator_of_mapping L act hq.2 hm
    have hn := annihilator L act reg G H μ pp hq he eq ha T hT U hU d hd
    refine ⟨Q,ha,hq,eq,d,hd,hn,cokernel L act reg H μ d hd T.range hc hq.2 eq ?_⟩
    intro v hv
    exact (hn v).mp fun x => T.range.inner_left_of_mem_orthogonal ⟨x,rfl⟩ hv
  let G := metricFromPartition L D
  let H := metricFromPartition L R
  let μ := densityFromPartition L
  obtain ⟨Q,_,hq,eq,_,_,_,fin,rep⟩ := data G H μ
  refine ⟨fin,?_,?_⟩
  · intro y
    obtain ⟨v,hv,w,ew,hw⟩ := rep y
    refine ⟨w,smooth_member ?_,hw⟩
    rw [ew]
    exact smooth_null reg hq.2 eq _ hv
  · intro G' H' μ'
    obtain ⟨Q',ha,hq',eq',d,hd,hn,_,reps⟩ := data G' H' μ'
    exact ⟨Q',ha,hq',d,hd,hn,fun v hv => smooth_member (smooth_null reg hq'.2 eq' _ hv),reps⟩
end JointExpansions.AN19.Fredholm

theorem _root_.«JointExpansions».«AN19».«Fredholm».«closedImage» : _root_.«JointExpansions».«AN19».«Fredholm».«Expected».«closedImage» :=
  @_root_.«JointExpansions».«AN19».«Fredholm».«closedImage_conditional» (@_root_.«JointExpansions».«AN19».«Regularity».«action») (@_root_.«JointExpansions».«AN19».«Regularity».«closedEstimate»)
theorem _root_.«JointExpansions».«AN19».«Fredholm».«kernel» : _root_.«JointExpansions».«AN19».«Fredholm».«Expected».«kernel» :=
  @_root_.«JointExpansions».«AN19».«Fredholm».«kernel_conditional» (@_root_.«JointExpansions».«AN19».«Regularity».«action») (@_root_.«JointExpansions».«AN19».«Regularity».«regularity»)
theorem _root_.«JointExpansions».«AN19».«Fredholm».«realization» : _root_.«JointExpansions».«AN19».«Fredholm».«Expected».«realization» :=
  @_root_.«JointExpansions».«AN19».«Fredholm».«realization_conditional» (@_root_.«JointExpansions».«AN19».«Regularity».«action») (@_root_.«JointExpansions».«AN19».«Regularity».«regularity») (@_root_.«JointExpansions».«AN19».«Regularity».«closedEstimate») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«adjoint»)
