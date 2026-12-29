import Mathlib.Analysis.LocallyConvex.Separation
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SingularWeight
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D01_L2
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C05_WEYL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.WeakLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Maximal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D01_L2
noncomputable section
open MeasureTheory TopologicalSpace Filter Metric
open scoped ContDiff ENNReal Topology Classical
namespace FourVolumes.AN05.SingularWeight
open private ofTest testLine scalePsh addPsh from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
variable {n : ℕ} {D : Opens (Cn n)} {ρ : Cn n → ℝ} {a : Cn n}

lemma dist_le_euclidean (z a : Cn n) : dist z a ≤ euclideanDist z a := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => ‖(z-a) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- At each center a coordinate difference or a constant realizes the maximum.
Its logarithm supplies the line submean inequality at that center. -/
lemma truncatedLog (D : Opens (Cn n)) (a : Cn n) {r : ℝ} (hr : 0 < r) :
    IsPlurisubharmonicOn D (fun z => (Real.log (max r (dist z a)) : EReal)) := by
  have hc : Continuous (fun z => Real.log (max r (dist z a))) :=
    (continuous_const.max (continuous_id.dist continuous_const)).log fun _ =>
      (lt_of_lt_of_le hr (le_max_left _ _)).ne'
  apply ofTest D.isOpen ⟨(continuous_coe_real_ereal.comp hc).continuousOn.upperSemicontinuousOn,
    fun _ _ => EReal.coe_ne_top _⟩
  intro b d hd x hx
  let p := b + x • d
  have aux : ∃ g : Cn n → ℂ, Differentiable ℂ g ∧
      ‖g p‖ = max r (dist p a) ∧ ∀ z, ‖g z‖ ≤ max r (dist z a) := by
    by_cases h : dist p a ≤ r
    · exact ⟨fun _ => r, differentiable_const _, by simp [max_eq_left h, abs_of_pos hr],
        fun z => by simp [abs_of_pos hr]⟩
    rw [dist_eq_norm] at h
    have hi : ∃ i, ‖p-a‖ ≤ ‖(p-a) i‖ := by
      by_contra! hn
      exact lt_irrefl _ ((pi_norm_lt_iff (hr.trans (lt_of_not_ge h))).mpr hn)
    obtain ⟨i,hi⟩ := hi
    refine ⟨fun z => (z-a) i, by fun_prop, ?_, fun z => ?_⟩
    · rw [dist_eq_norm, max_eq_right (le_of_not_ge h)]
      exact le_antisymm (norm_le_pi_norm _ _) hi
    · rw [dist_eq_norm]
      exact (norm_le_pi_norm _ _).trans (le_max_right _ _)
  obtain ⟨g,hg,he,hb⟩ := aux
  refine ⟨D,D.isOpen,hx,?_⟩
  intro R hR hs f hf hm
  have H := testLine (logPSH D.isOpen ((holomorphicIff D.isOpen).mpr hg.differentiableOn))
    b d hd x hR hs f hf
  have hp := hr.trans_le (le_max_left r (dist p a))
  dsimp only [Function.comp_apply]
  rw [show b + x • d = p from rfl, ← he, ← ENNReal.log_ofReal_of_pos (he.symm ▸ hp : 0 < ‖g p‖)]
  apply H
  intro z hz
  apply le_trans _ (hm z hz)
  dsimp only [Function.comp_apply]
  have hpos := hr.trans_le (le_max_left r (dist (b + z • d) a))
  rw [← ENNReal.log_ofReal_of_pos hpos]
  exact ENNReal.log_monotone (ENNReal.ofReal_le_ofReal (hb _))

lemma cutoff {K : Set (Cn n)} {M : ℝ} (hm : ∀ z ∈ K, ρ z ≤ M)
    (hc : ContinuousOn ρ D) (ha : a ∈ D) (hl : M + 2 < ρ a) :
    ∃ r : ℝ, ∃ χ : SmoothTest D ℂ, 0 < r ∧ euclideanBall a r ⊆ (D : Set _) \ K ∧
      tsupport χ ⊆ euclideanBall a r ∧ (∀ᶠ z in 𝓝 a, χ z = 1) ∧
      (∀ z ∈ tsupport χ, M + 1 < ρ z) := by
  have h : {z | z ∈ D ∧ M + 1 < ρ z} ∈ 𝓝 a :=
    inter_mem (D.isOpen.mem_nhds ha) ((hc.continuousAt (D.isOpen.mem_nhds ha)).eventually
      (lt_mem_nhds (show M + 1 < ρ a by linarith)))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  have hb : euclideanBall a r ⊆ {z | z ∈ D ∧ M + 1 < ρ z} :=
    fun z hz => hs (mem_ball.mpr ((dist_le_euclidean z a).trans_lt hz))
  have hn : euclideanBall a r ∈ 𝓝 a := by
    have hd : Continuous (fun z => euclideanDist z a) := by
      unfold euclideanDist euclideanLength
      fun_prop
    exact hd.continuousAt.preimage_mem_nhds (gt_mem_nhds (by
      simpa [euclideanDist, euclideanLength] using hr : euclideanDist a a < r))
  obtain ⟨g,hg,hgc,hgd,_,hga⟩ := exists_contDiff_tsupport_subset (n := ⊤) hn
  let f := fun z => Real.smoothTransition (2 * g z)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (contDiff_const.mul hgd)
  have ht : tsupport f ⊆ tsupport g := by
    apply closure_mono
    intro z hz
    by_contra he
    exact hz (by simp [f, not_ne_iff.mp (show ¬g z ≠ 0 from he)])
  let χ := Maximal.realTest (Ω := D) hf (hgc.of_isClosed_subset (isClosed_tsupport f) ht)
    (fun z hz => (hb (hg (ht hz))).1)
  have hχ : tsupport χ ⊆ euclideanBall a r :=
    (tsupport_comp_subset (g := Complex.ofReal) (by simp) f).trans (ht.trans hg)
  refine ⟨r,χ,hr,fun z hz => ⟨(hb hz).1, fun hk => ?_⟩,hχ,?_,fun z hz => (hb (hχ hz)).2⟩
  · linarith [(hb hz).2,hm z hk]
  · filter_upwards [hgd.continuous.continuousAt.eventually
      (lt_mem_nhds (show (1:ℝ)/2 < g a by rw [hga]; norm_num))] with z hz
    change (Real.smoothTransition (2 * g z) : ℂ) = 1
    rw [Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]

def potential (a : Cn n) (ρ : Cn n → ℝ) (t r : ℝ) (z : Cn n) : ℝ :=
  t * ρ z + ((2*n : ℕ) : ℝ) * Real.log (max r (dist z a))

def weight (a : Cn n) (ρ : Cn n → ℝ) (t r : ℝ) (z : Cn n) : ℝ :=
  euclideanLength z ^ 2 + potential a ρ t r z

lemma continuousPotential (a : Cn n) (hc : ContinuousOn ρ D) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (potential a ρ t r) D :=
  (continuousOn_const.mul hc).add (continuousOn_const.mul
    ((continuous_const.max (continuous_id.dist continuous_const)).log fun _ =>
      (hr.trans_le (le_max_left _ _)).ne').continuousOn)

lemma continuousWeight (a : Cn n) (hc : ContinuousOn ρ D) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (weight a ρ t r) D := by
  apply ContinuousOn.add _ (continuousPotential a hc t hr)
  unfold euclideanLength
  fun_prop

lemma pshPotential (hn : 0 < n) (a : Cn n) (hρ : IsContinuousPSHExhaustion D ρ)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    IsPlurisubharmonicOn D (fun z => (potential a ρ t r z : EReal)) := by
  simp only [potential, EReal.coe_add, EReal.coe_mul]
  exact addPsh (scalePsh hρ.2.1 ht) (scalePsh (truncatedLog D a hr) (by positivity))

lemma density (a z : Cn n) (ρ : Cn n → ℝ) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (Real.exp (-weight a ρ t r z)) =
      ENNReal.ofReal (Real.exp (-(euclideanLength z ^ 2 + t * ρ z))) /
        ENNReal.ofReal (max r (dist z a)) ^ (2*n) := by
  unfold weight potential
  rw [← add_assoc, neg_add, Real.exp_add, Real.exp_neg (_ * _), Real.exp_nat_mul,
    Real.exp_log (hr.trans_le (le_max_left _ _)), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), div_eq_mul_inv]


open FourVolumes.AN05.Maximal
open private repZero from MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Weighted
def coeff (χ : SmoothTest D ℂ) : AntiIndex n 0 → SmoothTest D ℂ := fun _ => χ
def rhs (χ : SmoothTest D ℂ) (J : AntiIndex n 1) := testDelBar (spread (coeff χ)) ∅ J.val

lemma rhs_single (χ : SmoothTest D ℂ) (j : Fin n) :
    rhs χ ⟨{j}, by simp⟩ = testZBar j χ := by
  simp [rhs, testDelBar, formDerivative, Finset.sum_apply, FormCalculus.createBar,
    FormCalculus.rankSign, Finset.filter_singleton, spread, coeff]

lemma rhs_zero (χ : SmoothTest D ℂ) {z : Cn n} {c : ℂ} (he : ⇑χ =ᶠ[𝓝 z] fun _ => c) :
    pack (rhs χ) z = 0 := by
  ext J
  rcases J with ⟨J,hJ⟩
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp hJ
  change rhs χ ⟨{j},_⟩ z = 0
  have h (v : Cn n) : lineDeriv ℝ χ z v = 0 := by
    rw [he.lineDeriv_eq]
    simp [lineDeriv]
  rw [rhs_single]
  simp [testZBar,testX,testY,h]

lemma graph_cut (χ : SmoothTest D ℂ) {φ : Cn n → ℝ} (hc : ContinuousOn φ D) :
    ((packLp hc (coeff χ)).toLp _,(packLp hc (rhs χ)).toLp _) ∈ maximalGraph D φ 0 := by
  refine ⟨_,packRep hc (coeff χ),?_⟩
  have h := packRep hc (rhs χ)
  unfold rhs at h
  rw [spreadDiff] at h
  convert h using 1
  · rfl
  funext I J
  simp only [testDelBar, distDelBar, formDerivative, Finset.sum_apply,
    FormCalculus.createBar, map_sum, apply_ite (reg D), map_smul, regBar, map_zero]

lemma closed_rhs (χ : SmoothTest D ℂ) {φ : Cn n → ℝ} (hc : ContinuousOn φ D) :
    ((packLp hc (rhs χ)).toLp _,0) ∈ maximalGraph D φ 1 := by
  obtain ⟨T,_,hT⟩ := graph_cut χ hc
  refine ⟨_,hT,?_⟩
  rw [(FormCalculus.distributionIdentities T).2.2.2.1]
  exact repZero

lemma energy_eq {E : Type} [NormedAddCommGroup E] {f : Cn n → E} {μ : Measure (Cn n)}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf

lemma testEnergy {φ : Cn n → ℝ} (hc : ContinuousOn φ D) (χ : SmoothTest D ℂ) :
    ENNReal.ofReal (‖(packLp hc (rhs χ)).toLp _‖ ^ 2) =
    ∫⁻ z in D, ENNReal.ofReal (Real.exp (-φ z)) * ‖pack (rhs χ) z‖ₑ ^ 2 ∂lebesgueVolume n := by
  have hp := packLp hc (rhs χ)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_toLp, energy_eq hp.aestronglyMeasurable,
    weightedMeasure, lintegral_withDensity_eq_lintegral_mul₀' (meas hc) (hp.aestronglyMeasurable.enorm.pow_const 2)]
  rfl

/-- All truncations below δ agree on the support of the derivative.
The reference energy at t = 0 therefore works for every positive t. -/
lemma uniform_rhs (hc : ContinuousOn ρ D) (χ : SmoothTest D ℂ)
    {M δ : ℝ} (hd : 0 < δ) (he : ∀ z ∈ ball a δ, χ z = 1)
    (hs : ∀ z ∈ tsupport χ, M + 1 < ρ z) {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hle : r ≤ δ) :
    ‖(packLp (continuousWeight a hc t hr) (rhs χ)).toLp _‖ ^ 2 ≤
    ‖(packLp (continuousWeight a hc 0 hd) (rhs χ)).toLp _‖ ^ 2 * Real.exp (-t * (M+1)) := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [mul_comm (_ ^ 2) (Real.exp _), ENNReal.ofReal_mul (Real.exp_pos _).le,
    testEnergy (continuousWeight a hc t hr), testEnergy (continuousWeight a hc 0 hd), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  by_cases hz : pack (rhs χ) z = 0
  · simp [hz]
  have hz' : z ∈ tsupport χ := by
    by_contra hn
    apply hz
    apply rhs_zero χ (c := 0)
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hdz : δ ≤ dist z a := by
    by_contra! hn
    apply hz
    apply rhs_zero χ (c := 1)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hn)] with y hy using he y hy
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  unfold weight potential
  rw [max_eq_right (hle.trans hdz),max_eq_right hdz]
  nlinarith [mul_lt_mul_of_pos_left (hs z hz') ht]

lemma weightMono (D : Opens (Cn n)) (a : Cn n) (ρ : Cn n → ℝ) (t : ℝ)
    {r s : ℝ} (hr : 0 < r) (h : r ≤ s) :
    weightedMeasure D (weight a ρ t s) ≤ weightedMeasure D (weight a ρ t r) := by
  apply withDensity_mono
  filter_upwards with z
  rw [density _ _ _ _ (hr.trans_le h), density _ _ _ _ hr]
  exact ENNReal.div_le_div_left (by gcongr) _

lemma kernelChange {φ ψ : Cn n → ℝ} (hc : ContinuousOn φ D) (hd : ContinuousOn ψ D)
    (χ : SmoothTest D ℂ) (u : WeightedL2 D φ 0)
    (hu : (u,(packLp hc (rhs χ)).toLp _) ∈ maximalGraph D φ 0)
    (v : WeightedL2 D ψ 0) (he : ⇑v =ᵐ[weightedMeasure D ψ] ⇑u) :
    ((packLp hd (coeff χ)).toLp _ - v,0) ∈ maximalGraph D ψ 0 := by
  have hk := (maximalGraph D φ 0).sub_mem (graph_cut χ hc) hu
  rw [Prod.mk_sub_mk,sub_self] at hk
  obtain ⟨T,hT,hB⟩ := hk
  refine ⟨T,?_,?_⟩
  · intro I J
    obtain ⟨f,hf,hg,ht⟩ := hT I J
    refine ⟨f,hf, (aeW hd).mpr ?_,ht⟩
    filter_upwards [(aeW hc).mp hg,(aeW hd).mp he,
      (aeW hc).mp (Lp.coeFn_sub ((packLp hc (coeff χ)).toLp _) u),
      (aeW hd).mp (Lp.coeFn_sub ((packLp hd (coeff χ)).toLp _) v),
      (aeW hc).mp (packLp hc (coeff χ)).coeFn_toLp,
      (aeW hd).mp (packLp hd (coeff χ)).coeFn_toLp] with z h1 h2 h3 h4 h5 h6
    simpa only [h3,h4,Pi.sub_apply,h5,h6,h2] using h1
  · have h := uniqueRep hc _ hB
    rw [embed_zero] at h
    rw [h]
    exact repZero

/-- Separation shows that the affine constraint on the solutions survives
weak convergence in the fixed Hilbert space. -/
lemma weakKernel {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Submodule ℝ (E × F))
    (hc : IsClosed (G : Set (E × F))) (c : E) {x : ℕ → E} {y : E}
    (hw : WeakLimit.Weak x y) (hx : ∀ i, (c - x i,0) ∈ G) :
    (c - y,0) ∈ G := by
  let S : Set E := {u | (c-u,0) ∈ G}
  have hs : IsClosed S := hc.preimage (f := fun u => (c-u,0))
    ((continuous_const.sub continuous_id).prodMk continuous_const)
  have hv : Convex ℝ S := by
    intro u hu v hv α β hα hβ hab
    have h := G.add_mem
      (G.smul_mem α
        (show (c-u,0) ∈ G from hu))
      (G.smul_mem β
        (show (c-v,0) ∈ G from hv))
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, smul_sub,
      sub_add_sub_comm, ← add_smul, hab, one_smul] at h
    exact h
  by_contra hn
  obtain ⟨L,r,hL,hr⟩ := geometric_hahn_banach_closed_point hv hs (show y ∉ S from hn)
  exact (not_lt_of_ge (le_of_tendsto (hw L) (Eventually.of_forall fun i =>
    (hL (x i) (hx i)).le))) hr

def scalar (n : ℕ) : AntiFiber n 0 →L[ℂ] ℂ := antiCoord 0 ∅ ∅

lemma kernelHolo {φ : Cn n → ℝ} (hc : ContinuousOn φ D) (v : WeightedL2 D φ 0)
    (hv : (v,0) ∈ maximalGraph D φ 0) :
    ∃ F : Cn n → ℂ, HolomorphicOn F D ∧
      F =ᵐ[(lebesgueVolume n).restrict D] (fun z => scalar n (v z)) := by
  rw [graphIff hc,embed_zero] at hv
  have hz (j : Fin n) : distZBar j (embed hc v ∅ ∅) = 0 := by
    have h := congrFun (congrFun hv.symm ∅) {j}
    simpa [distDelBar,formDerivative,Finset.sum_apply,FormCalculus.createBar,
      FormCalculus.rankSign, Finset.filter_singleton] using h
  obtain ⟨F,hF,hf,he⟩ := distributionalHolomorphicity (embed hc v ∅ ∅) hz
  refine ⟨F,hF,?_⟩
  have hl := localV hc ((scalar n).comp_memLp v)
  apply (ae_restrict_iff' D.isOpen.measurableSet).mpr
  have hh := D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hl)
  suffices ∀ᵐ x ∂lebesgueVolume n, x ∈ D → (F - scalar n ∘ ⇑v) x = 0 by
    simpa [sub_eq_zero] using this
  apply hh
  intro g hd hg hs
  let t := realTest hd hg hs
  have eq := DFunLike.congr_fun he t
  change regularDistribution D _ hl t = regularDistribution D F hf t at eq
  rw [regularDistribution,regularDistribution,
    TestFunction.integralAgainstBilinCLM_eq_integral hl,
    TestFunction.integralAgainstBilinCLM_eq_integral hf] at eq
  have eq' := integral_sub (t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hf)
    (t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hl)
  rw [eq,sub_self] at eq'
  refine Eq.trans ?_ eq'
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [Pi.sub_apply, Complex.real_smul, mul_sub]; rfl)

lemma solveApprox (H : D01_L2.Expected.continuousPSH) (hn : 0 < n)
    (hρ : IsContinuousPSHExhaustion D ρ) (χ : SmoothTest D ℂ)
    {M δ : ℝ} (hd : 0 < δ) (he : ∀ z ∈ ball a δ, χ z = 1)
    (hs : ∀ z ∈ tsupport χ, M + 1 < ρ z) {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hle : r ≤ δ) :
    let ψ := weight a ρ t δ
    let c := (packLp (continuousWeight a hρ.1 t hd) (coeff χ)).toLp _
    ∃ v : WeightedL2 D ψ 0, (c-v,0) ∈ maximalGraph D ψ 0 ∧
      eLpNorm v 2 (weightedMeasure D (weight a ρ t r)) ^ 2 ≤
        ENNReal.ofReal (‖(packLp (continuousWeight a hρ.1 0 hd) (rhs χ)).toLp _‖ ^ 2 *
          Real.exp (-t * (M+1))) := by
  intro ψ c
  have hc := continuousWeight a hρ.1 t hr
  obtain ⟨u,hu,hb⟩ := H (q := 0) D _ hn ⟨ρ,hρ⟩ (continuousPotential a hρ.1 t hr)
    (pshPotential hn a hρ ht hr) _ (closed_rhs χ hc)
  have hm := (Lp.memLp u).mono_measure (weightMono D a ρ t hr hle)
  have hv := continuousWeight a hρ.1 t hd
  refine ⟨hm.toLp _, kernelChange hc hv χ u hu _ hm.coeFn_toLp,?_⟩
  have hae := (aeW hc).mpr ((aeW hv).mp hm.coeFn_toLp)
  erw [eLpNorm_congr_ae hae, ← Lp.enorm_def, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    (uniform_rhs hρ.1 χ hd he hs ht hr hle))

lemma scalar_bound (v : AntiFiber n 0) : ‖scalar n v‖ₑ ≤ ‖v‖ₑ := by
  rw [scalar,antiCoord,dite_eq_left ⟨rfl,Finset.card_empty⟩]
  exact PiLp.enorm_apply_le v _

lemma scalarSolution {φ : Cn n → ℝ} (hc : ContinuousOn φ D)
    (χ : SmoothTest D ℂ) (v : WeightedL2 D φ 0)
    (hv : ((packLp hc (coeff χ)).toLp _ - v,0) ∈ maximalGraph D φ 0) :
    ∃ u : Cn n → ℂ, ContinuousOn u D ∧ HolomorphicOn (⇑χ - u) D ∧
      ∀ᵐ z ∂(lebesgueVolume n).restrict D, ‖u z‖ₑ ≤ ‖v z‖ₑ := by
  obtain ⟨F,hF,he⟩ := kernelHolo hc _ hv
  refine ⟨⇑χ - F, χ.continuous.continuousOn.sub
    ((holomorphicIff D.isOpen).mp hF).continuousOn,by rwa [sub_sub_cancel],?_⟩
  filter_upwards [he,(aeW hc).mp (Lp.coeFn_sub ((packLp hc (coeff χ)).toLp _) v),
    (aeW hc).mp (packLp hc (coeff χ)).coeFn_toLp] with z hz h1 h2
  have h : scalar n (pack (coeff χ) z) = χ z := by
    rw [scalar,antiCoord,dite_eq_left ⟨rfl,Finset.card_empty⟩]
    rfl
  simp only [Pi.sub_apply,hz,h1,h2,map_sub,h,sub_sub_cancel]
  exact scalar_bound _

lemma localEnergy {x : ℕ → Cn n → AntiFiber n 0} {y : Cn n → AntiFiber n 0}
    (hw : WeakLimit.LocWeak D x y) {u : Cn n → ℂ}
    (hu : ∀ᵐ z ∂(lebesgueVolume n).restrict D, ‖u z‖ₑ ≤ ‖y z‖ₑ)
    {φ : Cn n → ℝ} (hc : ContinuousOn φ D) {B : ℝ≥0∞}
    (hx : ∀ᶠ i in atTop, eLpNorm (x i) 2 (weightedMeasure D φ) ^ 2 ≤ B)
    {K : Set (Cn n)} (hk : IsCompact K) (hd : K ⊆ D) :
    (∫⁻ z in K, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z)) ∂lebesgueVolume n) ≤ B := by
  let μ := (lebesgueVolume n).restrict K
  let f := fun z => ENNReal.ofReal (Real.exp (-φ z))
  have hm : AEMeasurable f μ :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hc.mono hd).neg.rexp).aemeasurable hk.measurableSet
  have hy := (hw.1 K hk hd).aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous μ f)
  have he : μ.withDensity f ≤ weightedMeasure D φ := by
    have eq : μ.withDensity f = (weightedMeasure D φ).restrict K := by
      rw [weightedMeasure,restrict_withDensity hk.measurableSet,Measure.restrict_restrict_of_subset hd]
    exact eq.le.trans Measure.restrict_le_self
  refine le_trans ?_ ((WeakLimit.energy hw K hk hd (fun z => Real.exp (-φ z))
    (hc.mono hd).neg.rexp).trans ?_)
  · change _ ≤ eLpNorm y 2 (μ.withDensity f) ^ 2
    rw [energy_eq hy,lintegral_withDensity_eq_lintegral_mul₀' hm (hy.enorm.pow_const 2)]
    apply lintegral_mono_ae
    filter_upwards [ae_mono (Measure.restrict_mono hd le_rfl) hu] with z hz
    simp only [Pi.mul_apply,f]
    rw [mul_comm]
    gcongr
  · apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hx] with i hi
    exact (pow_le_pow_left₀ zero_le (eLpNorm_mono_measure (x i) he) 2).trans hi

open private compactCover from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.WeakLimit
lemma globalEnergy {x : ℕ → Cn n → AntiFiber n 0} {y : Cn n → AntiFiber n 0}
    (hw : WeakLimit.LocWeak D x y) {u : Cn n → ℂ}
    (hu : ∀ᵐ z ∂(lebesgueVolume n).restrict D, ‖u z‖ₑ ≤ ‖y z‖ₑ)
    {φ : Cn n → ℝ} (hc : ContinuousOn φ D) {B : ℝ≥0∞}
    (hx : ∀ᶠ i in atTop, eLpNorm (x i) 2 (weightedMeasure D φ) ^ 2 ≤ B) :
    (∫⁻ z in D, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z)) ∂lebesgueVolume n) ≤ B := by
  obtain ⟨K,hK,hk,hs⟩ := compactCover D
  have he : (D : Set _) = ⋃ i, K i := by
    refine Set.Subset.antisymm (fun z hz => ?_) (Set.iUnion_subset fun i => (hk i).2)
    obtain ⟨i,hi⟩ := hs {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)
    exact Set.mem_iUnion.mpr ⟨i,hi rfl⟩
  rw [he,setLIntegral_iUnion_of_directed _ hK.directed_le]
  exact iSup_le fun i => localEnergy hw hu hc hx (hk i).1 (hk i).2

/-- The sup norm on the coordinate space yields a stronger singular density.
The final comparison uses dist_le_euclidean. -/
def singular (a : Cn n) (ρ : Cn n → ℝ) (t : ℝ) (u : Cn n → ℂ) (z : Cn n) :=
  ‖u z‖ₑ ^ 2 * (ENNReal.ofReal (Real.exp (-(euclideanLength z ^ 2 + t * ρ z))) /
    ENNReal.ofReal (dist z a) ^ (2*n))

lemma singularEnergy [NeZero n] {t : ℝ} (hc : ContinuousOn ρ D) {u : Cn n → ℂ}
    (hu : ContinuousOn u D) {B : ℝ≥0∞}
    (hb : ∀ r : ℝ, 0 < r → (∫⁻ z in D, ‖u z‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-weight a ρ t r z)) ∂lebesgueVolume n) ≤ B) :
    (∫⁻ z in D, singular a ρ t u z ∂lebesgueVolume n) ≤ B := by
  let r := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hr (i) : 0 < r i := by unfold r; positivity
  let f := fun i z => ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-weight a ρ t (r i) z))
  have hm (i) : AEMeasurable (f i) ((lebesgueVolume n).restrict D) :=
    ((hu.aestronglyMeasurable D.isOpen.measurableSet).enorm.pow_const 2).mul
      (meas (continuousWeight a hc t (hr i)))
  have ha : ∀ᵐ z ∂lebesgueVolume n, z ≠ a := by
    unfold lebesgueVolume
    simp [ae_iff]
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hm).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall fun i => hb _ (hr i)).frequently))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae ha] with z hz
  refine le_liminf_of_le (h := ?_)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (dist_pos.mpr hz))] with i hi
  unfold f singular
  rw [density _ _ _ _ (hr i),max_eq_right (show r i ≤ dist z a from hi.le)]

/-- A nonzero value would give a positive lower bound for the weighted mass
of every small ball, since the volume scales by exactly r^(2n). -/
lemma forcedZero [NeZero n] {t : ℝ} (hc : ContinuousOn ρ D) {u : Cn n → ℂ}
    (hu : ContinuousOn u D) (ha : a ∈ D)
    (hb : (∫⁻ z in D, singular a ρ t u z ∂lebesgueVolume n) < ⊤) :
    u a = 0 := by
  by_contra hn
  let b := fun z => ‖u z‖ ^ 2 * Real.exp (-(euclideanLength z ^ 2 + t * ρ z))
  have hp : 0 < b a := mul_pos (pow_pos (norm_pos_iff.mpr hn) _) (Real.exp_pos _)
  have hcont : ContinuousAt b a := by
    have h1 := hc.continuousAt (D.isOpen.mem_nhds ha)
    have h2 := hu.continuousAt (D.isOpen.mem_nhds ha)
    exact (h2.norm.pow 2).mul (((Radial.len_cont.continuousAt.pow 2).add (continuousAt_const.mul h1)).neg.rexp)
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (D.isOpen.mem_nhds ha)
    (hcont.eventually (lt_mem_nhds (half_lt_self hp))))
  let ν := ((lebesgueVolume n).restrict D).withDensity (singular a ρ t u)
  have hfin : ν Set.univ < ⊤ := by
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hb
  have hlim := tendsto_measure_biInter_gt (μ := ν) (a := (0:ℝ)) (s := ball a)
    (fun _ _ => measurableSet_ball.nullMeasurableSet)
    (fun _ _ _ h => ball_subset_ball h)
    ⟨1,one_pos,((measure_mono (Set.subset_univ _)).trans_lt hfin).ne⟩
  have hzero : ν (⋂ r, ⋂ (_ : r > (0:ℝ)), ball a r) = 0 := by
    apply measure_mono_null (t := {a})
    · intro z hz
      by_contra h
      exact lt_irrefl _ (mem_ball.mp (Set.mem_iInter₂.mp hz _ (dist_pos.mpr (show z ≠ a from h))))
    · apply withDensity_absolutelyContinuous
      exact measure_mono_null (Set.Subset.refl _) (by
        unfold lebesgueVolume
        exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) (measure_singleton a))
  rw [hzero] at hlim
  let c := ENNReal.ofReal (b a / 2)
  have hpos : 0 < c * (volume : Measure (Cn n)) (ball 0 1) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hp)).ne' (measure_ball_pos _ _ zero_lt_one).ne'
  apply hpos.not_ge
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with r (hr : 0 < r) (hrd : r < δ)
  have hsub : ball a r ⊆ D := fun z hz => (hs (ball_subset_ball hrd.le hz)).1
  let d := ENNReal.ofReal r ^ (2*n)
  have hd0 : d ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
  have hdt : d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hdim : Module.finrank ℝ (Cn n) = 2*n := by
    simp [Cn,Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  change _ ≤ ((lebesgueVolume n).restrict D).withDensity _ (ball a r)
  rw [withDensity_apply _ measurableSet_ball,Measure.restrict_restrict_of_subset hsub]
  calc
    _ = ∫⁻ _ in ball a r, c / d ∂lebesgueVolume n := by
      rw [setLIntegral_const,lebesgueVolume,Measure.addHaar_ball_of_pos _ _ hr,hdim,
        ENNReal.ofReal_pow hr.le,← mul_assoc, ENNReal.div_mul_cancel hd0 hdt]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hl : b a / 2 < b z := (hs (ball_subset_ball hrd.le hz)).2
      have hle : c ≤ ENNReal.ofReal (b z) := ENNReal.ofReal_le_ofReal hl.le
      unfold singular
      rw [div_eq_mul_inv (ENNReal.ofReal (Real.exp _)),← mul_assoc,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _),← div_eq_mul_inv]
      exact (ENNReal.div_le_div_right hle d).trans (ENNReal.div_le_div_left
        (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (mem_ball.mp hz).le) _) _)

set_option maxHeartbeats 800000 in
/-- Extract at the largest truncation radius. Local lower semicontinuity
applies at every fixed positive radius, then Fatou gives the singular bound. -/
lemma limitSolution [NeZero n] {δ t B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) (hc : ContinuousOn ρ D)
    (χ : SmoothTest D ℂ)
    (h : ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ v : WeightedL2 D (weight a ρ t δ) 0,
        ((packLp (continuousWeight a hc t hd) (coeff χ)).toLp _ - v,0) ∈
          maximalGraph D (weight a ρ t δ) 0 ∧
        eLpNorm v 2 (weightedMeasure D (weight a ρ t r)) ^ 2 ≤ ENNReal.ofReal B) :
    ∃ u : Cn n → ℂ, ContinuousOn u D ∧ HolomorphicOn (⇑χ - u) D ∧
      (∫⁻ z in D, singular a ρ t u z ∂lebesgueVolume n) ≤ ENNReal.ofReal B := by
  let r := fun i : ℕ => δ * (1 / ((i:ℝ)+1))
  have hr (i) : 0 < r i := by unfold r; positivity
  have hl (i) : r i ≤ δ := mul_le_of_le_one_right hd.le
    (one_div_le_one_div_of_le zero_lt_one (by simp) |>.trans (by norm_num))
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  choose v hv hb using fun i => h (r i) (hr i) (hl i)
  have hnorm (i) : ‖v i‖ ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    have hle := (pow_le_pow_left₀ zero_le (eLpNorm_mono_measure (v i)
      (weightMono D a ρ t (hr i) (hl i))) 2).trans (hb i)
    rw [← Lp.enorm_def, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hle
  have hφ := continuousWeight a hc t hd
  obtain ⟨s,hs,y,hw,_,hloc⟩ := WeakLimit.weighted D _ hφ _ rfl v _ hnorm
  have hy := weakKernel ((maximalGraph D (weight a ρ t δ) 0).restrictScalars ℝ)
    (closedGraph hφ 0) _ hw (fun i => hv (s i))
  obtain ⟨u,hu,hF,he⟩ := scalarSolution hφ χ y hy
  refine ⟨u,hu,hF,singularEnergy hc hu ?_⟩
  intro R hR
  apply globalEnergy hloc he (continuousWeight a hc t hR)
  filter_upwards [(ht.comp hs.tendsto_atTop).eventually (gt_mem_nhds hR)] with i hi
  exact (pow_le_pow_left₀ zero_le (eLpNorm_mono_measure (v (s i))
    (weightMono D a ρ t (hr (s i)) hi.le)) 2).trans (hb (s i))

lemma holoNear {K : Set (Cn n)} (hk : K ⊆ D) (ha : a ∈ D)
    (χ : SmoothTest D ℂ) {δ : ℝ} (hd : 0 < δ) (he : ∀ z ∈ ball a δ, χ z = 1)
    (hs : ∀ z ∈ tsupport χ, z ∉ K) {u : Cn n → ℂ} (hF : HolomorphicOn (⇑χ - u) D) :
    ∃ U : Set (Cn n), IsOpen U ∧ insert a K ⊆ U ∧ U ⊆ D ∧ HolomorphicOn u U := by
  let U := (D : Set _) ∩ (ball a δ ∪ (tsupport χ)ᶜ)
  have ho : IsOpen U := D.isOpen.inter (isOpen_ball.union (isClosed_tsupport χ).isOpen_compl)
  refine ⟨U,ho,Set.insert_subset ⟨ha,Or.inl (mem_ball_self hd)⟩
    (fun z hz => ⟨hk hz,Or.inr (fun h => hs z h hz)⟩),Set.inter_subset_left,?_⟩
  apply (holomorphicIff ho).mpr
  intro z hz
  have h : DifferentiableAt ℂ (⇑χ) z := by
    rcases hz.2 with h | h
    · apply (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds h] with y hy using he y hy
    · apply (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with y hy using
        image_eq_zero_of_notMem_tsupport hy
  have hf := ((holomorphicIff D.isOpen).mp hF).differentiableAt (D.isOpen.mem_nhds hz.1)
  simpa only [sub_sub_cancel] using (h.sub hf).differentiableWithinAt (s := U)

theorem solve_conditional (H : D01_L2.Expected.continuousPSH) : Expected.solve := by
  intro n D ρ hρ K K' _ _ _ _ hK M hm a ha hl
  have hmax : ∀ z ∈ K', ρ z ≤ M := fun z hz => hm.2 (Set.mem_image_of_mem ρ hz)
  have hn : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    subst n
    obtain ⟨x,_,hx⟩ := hm.1
    rw [Subsingleton.elim x a] at hx
    linarith
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,χ,hr,hb,hs,h1,h2⟩ := cutoff hmax hρ.1 ha hl
  obtain ⟨δ,hd,he⟩ := Metric.mem_nhds_iff.mp h1
  let C := ‖(packLp (continuousWeight a hρ.1 0 hd) (rhs χ)).toLp _‖ ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  refine ⟨r,χ,C+1,hr,hb,χ.contDiff,hs,h1,h2,by positivity,?_⟩
  intro t ht
  let B := C * Real.exp (-t * (M + 1))
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  obtain ⟨u,hu,hF,hE⟩ := limitSolution (a := a) (t := t) hd hB hρ.1 χ
    (fun s hpos hle => solveApprox H hn hρ χ hd (fun z hz => he hz) h2 ht hpos hle)
  obtain ⟨U,ho,hi,hd',hU⟩ := holoNear hK ha χ hd (fun z hz => he hz)
    (fun z hz => (hb (hs hz)).2) hF
  refine ⟨u,U,ho,hi,hd',hU,forcedZero hρ.1 hu ha (hE.trans_lt ENNReal.ofReal_lt_top),hF,?_⟩
  refine le_trans ?_ (hE.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)))
  apply lintegral_mono
  intro z
  exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_left
    (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (dist_le_euclidean z a)) _) _) zero_le

end FourVolumes.AN05.SingularWeight

theorem _root_.«FourVolumes».«AN05».«SingularWeight».«solve» : _root_.«FourVolumes».«AN05».«SingularWeight».«Expected».«solve» :=
  @_root_.«FourVolumes».«AN05».«SingularWeight».«solve_conditional» (@_root_.«FourVolumes».«AN05».«D01_L2».«continuousPSH»)
