import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SmoothingCompact
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ClosedDuality
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Geometry.AlternatingConvexProjections
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ContDiff FourierTransform
namespace JointExpansions.AN19.SmoothingCompact
open SobolevCore ClosedDuality CoordinateSobolev
open private W W_apply w pos synth R cancel from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
open private integralFormula from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_04
open private wave waveNorm waveSmooth from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency
variable {n p q : ℕ} {A : SmoothAtlas n} {D : FrameBundle A q} {B : FrameBundle A p}

section Decay
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (F : H →ₗ[ℂ] SchwartzTests n) (hc : ∀ x, Continuous fun u => F u x)

private def ev (x : E n) : H →ₗ[ℂ] ℂ where
  toFun u := F u x
  map_add' u v := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

include hc in
private lemma uniform (b : ℝ) :
    ∃ g : E n → ℝ, Integrable g ∧ ∀ u, ‖u‖ ≤ b → ∀ x, ‖F u x‖ ≤ g x := by
  let N : ℝ := Module.finrank ℝ (E n) + (1 : ℝ)
  let T (x : E n) : H →L[ℂ] ℂ := w N x • (⟨ev F x,hc x⟩ : H →L[ℂ] ℂ)
  obtain ⟨C,hC⟩ := banach_steinhaus (g := T) fun u => by
    refine ⟨SchwartzMap.seminorm ℂ 0 0 (W N (F u)),fun x => ?_⟩
    change ‖w N x * F u x‖ ≤ _
    simpa only [W_apply] using (W N (F u)).norm_le_seminorm ℂ x
  have hi : Integrable (fun x : E n => ‖w (-N) x‖) := by
    have h : (Module.finrank ℝ (E n) : ℝ) < N := lt_add_one _
    convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (E n))) h using 1
    funext x
    rw [w,Complex.norm_real,rho,Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
      Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  refine ⟨_,hi.mul_const (|C| * b),fun u hu x => ?_⟩
  have e : F u x = w (-N) x * T x u := by
    change _ = w (-N) x * (w N x * F u x)
    rw [← mul_assoc,cancel,one_mul]
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_left ((T x).le_of_opNorm_le ((hC x).trans (le_abs_self _)) u
    |>.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg C))) (norm_nonneg _)

include hc in
private lemma ft_cont (ξ : E n) : Continuous fun u => fourierSchwartz n (F u) ξ := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let η := frequencyScale n ξ
  change Tendsto (fun v => 𝓕 (F v) η) (𝓝 u) (𝓝 (𝓕 (F u) η))
  simp_rw [integralFormula]
  obtain ⟨g,hg,h⟩ := uniform F hc (‖u‖+1)
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun v => ((waveSmooth η).continuous.mul (F v).continuous).aestronglyMeasurable)
    ?_ hg (Eventually.of_forall fun x => ((hc x).tendsto u).const_mul _)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖u‖))] with v hv
  filter_upwards with x
  rw [norm_mul,waveNorm,one_mul]
  exact h v (le_of_lt hv) x

open ExpandedFA.Geometry.AlternatingConvexProjections
include hc in
private lemma strong_zero (z : ℕ → H) (b : ℝ) (hb : ∀ k, ‖z k‖ ≤ b)
    (hz : Weakly (𝕜 := ℂ) z 0) :
    Tendsto (fun k => (F (z k)).toLp 2 volume) atTop (𝓝 (0 : Hilbert n)) := by
  obtain ⟨g,hg,h⟩ := uniform F hc b
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun x => (⟨ev F x,hc x⟩ : H →L[ℂ] ℂ))
    (fun u => ⟨_, (F u).norm_le_seminorm ℂ⟩)
  have hlim : Tendsto (fun k => ∫ x, ‖F (z k) x‖ ^ 2) atTop (𝓝 (∫ _ : E n, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => g x * (|C| * b))
      (fun k => ((F (z k)).continuous.norm.pow 2).aestronglyMeasurable)
      (hg.mul_const _) ?_ ?_
    · intro k
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _),sq]
      have hh : ‖F (z k) x‖ ≤ |C| * b :=
        ((⟨ev F x,hc x⟩ : H →L[ℂ] ℂ).le_of_opNorm_le ((hC x).trans (le_abs_self _)) _).trans
          (mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _))
      exact mul_le_mul (h _ (hb k) x) hh (norm_nonneg _) ((norm_nonneg _).trans (h _ (hb k) x))
    · filter_upwards with x
      have ht := hz (⟨ev F x,hc x⟩ : H →L[ℂ] ℂ)
      rw [map_zero] at ht
      change Tendsto (fun k => F (z k) x) atTop (𝓝 0) at ht
      simpa using ht.norm.pow 2
  rw [integral_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [SchwartzMap.norm_toLp' (by simp : (2 : ENNReal) ≠ 0) (by simp),
    ENNReal.toReal_ofNat,Real.rpow_two,← one_div,← Real.sqrt_eq_rpow]
  simpa using hlim.sqrt

include hc in
private lemma weighted_zero (t : ℝ) (z : ℕ → H) (b : ℝ) (hb : ∀ k, ‖z k‖ ≤ b)
    (hz : Weakly (𝕜 := ℂ) z 0) :
    Tendsto (fun k => J t (F (z k))) atTop (𝓝 (0 : Hilbert n)) := by
  let G := ((W t).comp (fourierSchwartz n)).toLinearMap.comp F
  have hG : ∀ x, Continuous fun u => G u x := by
    intro x
    change Continuous fun u => W t (fourierSchwartz n (F u)) x
    simp_rw [W_apply]
    exact (ft_cont F hc x).const_mul _
  exact strong_zero G hG z b hb hz

private lemma compact_of_weak {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : H →ₗ[ℂ] Y)
    (h : ∀ z : ℕ → H, (∀ k, ‖z k‖ ≤ 2) → Weakly (𝕜 := ℂ) z 0 →
      Tendsto (fun k => T (z k)) atTop (𝓝 0)) : IsCompactOperator T := by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  refine ⟨Metric.closedBall 0 1,Metric.closedBall_mem_nhds _ one_pos,_,?_,Subset.rfl⟩
  apply isCompact_iff_isSeqCompact.mpr
  intro y hy
  choose x hx ex using hy
  have h1 (k) : ‖x k‖ ≤ 1 := by simpa using (Metric.mem_closedBall.mp (hx k))
  obtain ⟨u,r,hr,hu⟩ := bounded_weak_subsequence (𝕜 := ℂ) x 1 h1
  have h2 : ‖u‖ ≤ 1 := by
    have e : ‖inner ℂ u u‖ ≤ ‖u‖ * 1 :=
      le_of_tendsto (hu (innerSL ℂ u)).norm (Eventually.of_forall fun k =>
        (norm_inner_le_norm u (x (r k))).trans (mul_le_mul_of_nonneg_left (h1 _) (norm_nonneg _)))
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at e
    nlinarith
  refine ⟨T u,⟨u,by simpa using h2,rfl⟩,r,hr,?_⟩
  have hz : Weakly (𝕜 := ℂ) (fun k => x (r k) - u) 0 := by
    intro f
    simp_rw [map_sub,map_zero]
    simpa using (hu f).sub_const (f u)
  have ht := h _ (fun k => (norm_sub_le _ _).trans (by linarith [h1 (r k)])) hz
  simp_rw [map_sub,ex] at ht
  simpa [Function.comp_def] using ht.add_const (T u)
end Decay

open ProperCalculus.Families
open P102.U4 (WholeTests testToSchwartzCLM extensionUsingCutoff)
variable {U V : Opens (E n)}

private def whole (χ : TestSpace U) : WholeTests n ℂ :=
  ⟨χ,χ.contDiff,χ.hasCompactSupport,subset_univ _⟩

private def row (f : E n × E n → ℂ)
    (hf : ContDiffOn ℝ ∞ f (rectangle U V : Set _)) (χ : TestSpace V)
    (x : ↥U) : WholeTests n ℂ :=
  whole (P102.U4.coefficientTestProduct ⟨fun y => f (x,y),
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨x.property,hy⟩)⟩ χ)

private lemma smooth_rows (f : E n × E n → ℂ)
    (hf : ContDiffOn ℝ ∞ f (rectangle U V : Set _)) (χ : TestSpace V)
    (S : DistributionSpace (⊤ : Opens (E n))) :
    ∃ g : E n → ℂ, ContDiffOn ℝ ∞ g U ∧ ∀ x : ↥U, g x = S (row f hf χ x) := by
  classical
  let g (x : E n) := if h : x ∈ U then S (row f hf χ ⟨x,h⟩) else 0
  refine ⟨g,?_,fun x => dite_eq_left x.property⟩
  intro x hx
  obtain ⟨c,hc⟩ := ProperAction.compact_cutoff (isCompact_singleton (x := x))
    (singleton_subset_iff.mpr hx)
  let d := larger χ
  let k (z : E n × E n) := c z.2 * d z.1 * f z.swap
  have hk : Smooth ⊤ k := by
    apply ContDiff.contDiffOn
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport d ×ˢ tsupport c
    · exact ((c.contDiff.comp contDiff_snd).mul (d.contDiff.comp contDiff_fst)).contDiffAt.mul
        ((hf.contDiffAt ((rectangle U V).isOpen.mem_nhds
          ⟨c.tsupport_subset hz.2,d.tsupport_subset hz.1⟩)).comp z (contDiff_snd.prodMk contDiff_fst).contDiffAt)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [((isClosed_tsupport d).prod (isClosed_tsupport c)).isOpen_compl.mem_nhds hz]
      with w hw
    by_cases h : w.1 ∈ tsupport d
    · have hn : w.2 ∉ tsupport c := fun h' => hw ⟨h,h'⟩
      simp [k,image_eq_zero_of_notMem_tsupport hn]
    · simp [k,image_eq_zero_of_notMem_tsupport h]
  let one : SF (⊤ : Opens (E n)) := ⟨fun _ => 1,contDiffOn_const,by simp⟩
  let P := (extensionUsingCutoff S (whole χ)).smulRight one
  have h : ContDiff ℝ ∞ (fun y : E n => field P hk [] (0,y)) := by
    have h' : ContDiff ℝ ∞ (field P hk []) :=
      contDiffOn_univ.mp (by simpa [Smooth,kernelDomain,Set.prod_univ] using field_smooth P hk [])
    exact h'.comp (contDiff_const.prodMk contDiff_id)
  apply ContDiffAt.contDiffWithinAt
  apply h.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hc x rfl,U.isOpen.mem_nhds hx] with y hy hyU
  change g y = extensionUsingCutoff S (whole χ) (col hk y) * 1
  rw [mul_one,P102.U4.extensionUsingCutoff_apply,show g y = _ from dite_eq_left hyU]
  apply congrArg S
  ext t
  change f (y,t) * χ t = (col hk y).val t * χ t
  rw [col_eq hk (by trivial) (by trivial)]
  by_cases ht : t ∈ tsupport χ
  · simp [k,hy,d,larger_eq χ t ht]
  · simp [image_eq_zero_of_notMem_tsupport ht]

variable (K : KernelData D B) (L : FiniteLocalization A) (s : ℝ)
private def input (z : Ambient L q) (k : Fin L.count) (b : Fin q) :
    DistributionSpace (⊤ : Opens (E n)) :=
  (synth s ((factor n)⁻¹ • z (k,b))).comp (testToSchwartzCLM n ℂ)

set_option maxHeartbeats 600000 in
private def evalInput (k : Fin L.count) (b : Fin q) (φ : WholeTests n ℂ) :
    Ambient L q →L[ℂ] ℂ where
  toFun z := input L s z k b φ
  map_add' z v := by
    change R n ((factor n)⁻¹ • (z (k,b) + v (k,b)))
      (W (-s) (inverseFourierSchwartz n (testToSchwartzCLM n ℂ φ))) = _
    rw [smul_add,map_add]
    rfl
  map_smul' c z := by
    change R n ((factor n)⁻¹ • c • z (k,b))
      (W (-s) (inverseFourierSchwartz n (testToSchwartzCLM n ℂ φ))) = _
    rw [smul_comm,map_smul]
    rfl
  cont := by
    change Continuous fun z : Ambient L q => synth s ((factor n)⁻¹ • z (k,b)) (testToSchwartzCLM n ℂ φ)
    exact (synth_cont s (testToSchwartzCLM n ℂ φ)).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin L.count × Fin q => Hilbert n) (k,b)).const_smul (factor n)⁻¹)

private def pieceTest (i j : A.Index) (a : Fin p) (b : Fin q)
    (x : ↥(patch A i)) (χ : TestSpace (patch A j)) :=
  row _ (K.smooth i j a b) χ x

private lemma piece_glue (i l j : A.Index) (t : ↥(patch A l)) (x : ↥(patch A i))
    (he : (A.chart i).symm x = (A.chart l).symm t) (a : Fin p) (b : Fin q)
    (χ : TestSpace (patch A j)) :
    pieceTest K i j a b x χ = ∑ c, B.S i l t a c • pieceTest K l j c b t χ := by
  ext y
  let e : WholeTests n ℂ →+ ℂ := ⟨⟨fun φ => φ y,rfl⟩,fun _ _ => rfl⟩
  refine Eq.trans ?_ (map_sum e _ _).symm
  change K.val i j a b (x,y) * χ y = ∑ c, B.S i l t a c * (K.val l j c b (t,y) * χ y)
  by_cases hy : y ∈ patch A j
  · rw [K.glue i l j t x he a b y hy,Finset.sum_mul]
    simp_rw [mul_assoc]
  · simp [image_eq_zero_of_notMem_tsupport (fun h => hy (χ.tsupport_subset h))]

private def output (z : Ambient L q) : BundleSection B where
  val i x a := ∑ k, ∑ b, input L s z k b (pieceTest K i (L.idx k) a b x (larger (L.cut k)))
  glue i l t x he := by
    funext a
    simp only [piece_glue K i l _ t x he, map_sum, map_smul,smul_eq_mul,
      Matrix.mulVec,dotProduct,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma smooth_output (z : Ambient L q) : SmoothSection (output K L s z) := by
  intro i a
  choose g hg eg using fun (k : Fin L.count) (b : Fin q) =>
    smooth_rows _ (K.smooth i (L.idx k) a b) (larger (L.cut k)) (input L s z k b)
  refine ⟨fun x => ∑ k, ∑ b, g k b x, ContDiffOn.sum fun k _ =>
    ContDiffOn.sum fun b _ => hg k b,fun x => ?_⟩
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => eg k b x

private def chartEval (i : A.Index) (a : Fin p) (x : E n) : Ambient L q →L[ℂ] ℂ := by
  classical
  exact if h : x ∈ patch A i then
    ∑ k, ∑ b, evalInput L s k b (pieceTest K i (L.idx k) a b ⟨x,h⟩ (larger (L.cut k)))
    else 0

private lemma chartEval_apply (i : A.Index) (a : Fin p) (x : E n) (z : Ambient L q) :
    chartEval K L s i a x z = chartValue (output K L s z) i x a := by
  classical
  by_cases hx : x ∈ patch A i
  · simp only [chartEval,chartValue,hx,dite_true,sum_apply]
    rfl
  · simp [chartEval,chartValue,hx]

private def profile (i : A.Index) (a : Fin p) (χ : TestSpace (patch A i)) :
    Ambient L q →ₗ[ℂ] SchwartzTests n := by
  let f (z : Ambient L q) := localMul χ _ (chart_smooth (smooth_output K L s z) i a)
  let g (z : Ambient L q) := (f z).hasCompactSupport.toSchwartzMap (f z).contDiff
  have e (z : Ambient L q) (x : E n) : g z x = χ x * chartEval K L s i a x z := by
    rw [chartEval_apply]
    rfl
  refine ⟨⟨g,?_⟩,?_⟩
  · intro z v
    ext x
    change g (z + v) x = g z x + g v x
    rw [e,e,e,map_add,mul_add]
  · intro c z
    ext x
    change g (c • z) x = c * g z x
    rw [e,e,map_smul,smul_eq_mul]
    ring

private lemma profile_cont (i : A.Index) (a : Fin p) (χ : TestSpace (patch A i)) (x : E n) :
    Continuous fun z => profile K L s i a χ z x := by
  change Continuous fun z => χ x * chartValue (output K L s z) i x a
  simp_rw [← chartEval_apply]
  exact (chartEval K L s i a x).continuous.const_mul _

private def weighted (t : ℝ) : SchwartzTests n →L[ℂ] Hilbert n :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp ((W t).comp (fourierSchwartz n))

private def operator (t : ℝ) : Ambient L q →ₗ[ℂ] Ambient L p where
  toFun z := WithLp.toLp 2 fun i => factor n • weighted t
    (profile K L s (L.idx i.1) i.2 (L.cut i.1) z)
  map_add' z v := by
    ext i : 1
    simp [smul_add]
  map_smul' c z := by
    ext i : 1
    simp [smul_comm (factor n) c]

private lemma compact_operator (t : ℝ) : IsCompactOperator (operator K L s t) := by
  apply compact_of_weak
  intro z hb hz
  let v (k : ℕ) (i : Fin L.count × Fin p) := factor n • weighted t
    (profile K L s (L.idx i.1) i.2 (L.cut i.1) (z k))
  have hv : Tendsto v atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h := (weighted_zero _ (profile_cont K L s (L.idx i.1) i.2 (L.cut i.1)) t z 2 hb hz).const_smul
      (factor n)
    rw [smul_zero] at h
    exact h
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hv

variable [CompactSpace A.Base]

open JointAnalysis.AN11 (localize localize_spec)
private lemma eval_coords (u : ClosedSobolev D s) (k : Fin L.count) (b : Fin q)
    (φ : WholeTests n ℂ) :
    input L s (ClosedDuality.coords L u) k b φ = localize (u.val.val (L.idx k) b) (L.cut k) φ := by
  let g := raw s (u.val.val (L.idx k) b) (L.cut k) (u.property (L.idx k) b)
  change synth s ((factor n)⁻¹ • factor n • g) (P102.U4.testToSchwartz n ℂ φ) = _
  rw [inv_smul_smul₀ (pos n).ne']
  exact piece_raw _ _ (u.property (L.idx k) b (L.cut k)) φ

private lemma output_coords (u : ClosedSobolev D s) (i : A.Index)
    (x : ↥(patch A i)) (a : Fin p) :
    (output K L s (ClosedDuality.coords L u)).val i x a =
      ∑ k, ∑ b, u.val.val (L.idx k) b (slice K i (L.idx k) a b x (L.cut k)) := by
  simp only [output]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  rw [eval_coords]
  refine Eq.trans ((localize_spec (u.val.val (L.idx k) b) (L.cut k)).2
    (pieceTest K i (L.idx k) a b x (larger (L.cut k)))) ?_
  apply congrArg (u.val.val (L.idx k) b)
  ext y
  change K.val i (L.idx k) a b (x,y) * larger (L.cut k) y * L.cut k y =
    K.val i (L.idx k) a b (x,y) * L.cut k y
  by_cases hy : y ∈ tsupport (L.cut k)
  · rw [larger_eq _ _ hy,mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero,mul_zero]

private lemma operator_coords (t : ℝ) (z : Ambient L q) (v : ClosedSobolev B t)
    (hv : RepresentsSection (output K L s z) v.val) :
    operator K L s t z = ClosedDuality.coords L v := by
  ext i : 1
  let j := L.idx i.1
  let χ := L.cut i.1
  change factor n • J t (profile K L s j i.2 χ z) =
    factor n • raw t (v.val.val j i.2) χ (v.property j i.2)
  refine congrArg (fun g : Hilbert n => factor n • g) (raw_regular hv i.2 χ _ ?_ ?_).symm
  · intro x
    change χ x * chartValue (output K L s z) j x i.2 = _
    simp [chartValue,j,x.property]
  · intro x hx
    change χ x * chartValue (output K L s z) j x i.2 = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (χ.tsupport_subset h)),zero_mul]

theorem compact : Expected.compact := by
  intro n p q A hA D B K L s t
  have hc := compact_operator K L s t
  refine ⟨⟨operator K L s t,hc.continuous⟩,hc,fun u => ?_⟩
  have hs := smooth_output K L s (ClosedDuality.coords L u)
  obtain ⟨v,hv⟩ := smooth_inclusion t _ hs
  exact ⟨v,_,hs,hv,operator_coords K L s t _ v hv,output_coords K L s u⟩

end JointExpansions.AN19.SmoothingCompact
