import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_CONSTANCY_IN_MEASURE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SmallPotential
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SmoothLocalErrorData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.HarmonicKernel
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
open MeasureTheory Filter Metric Topology
open scoped ContDiff
namespace A056.LocalError
open Smoothing Disk SmallPotential LaplacianKernel

variable {m : ℕ} {K : Set (E m)}

lemma smallComponent {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : ℕ → E m → V} (hk : IsCompact K) (hv : Errors K v)
    (L : V →L[ℝ] ℝ) (hl : ∀ z, ‖L z‖ ≤ ‖z‖) :
    small K (fun n => L ∘ v n) := by
  refine ⟨fun n => ⟨L.contDiff.comp (hv.1 n).1, ?_⟩, ?_⟩
  · apply closure_minimal _ hk.isClosed
    intro y hy
    apply (hv.1 n).2
    apply subset_tsupport
    exact fun h => hy (by simp [Function.comp_apply, show v n y = 0 from h])
  · have h := ENNReal.tendsto_ofReal hv.2
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) ?_
    intro n
    have hi := (hv.1 n).1.continuous.integrable_of_hasCompactSupport
      (hk.of_isClosed_subset (isClosed_tsupport _) (hv.1 n).2) (μ := volume)
    dsimp only
    rw [ofReal_integral_norm_eq_lintegral_enorm hi,
      ← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
    exact eLpNorm_mono (L.integrable_comp hi).aestronglyMeasurable (fun x => hl (v n x))

def entry (k j : Fin m) : Mat m →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.proj k)

lemma harmonicDiff (B : Disk m) {F U : E m → ℝ} {g : Fin m → E m → ℝ}
    {e : Fin m → Fin m → E m → ℝ}
    (hf : ContDiffOn ℝ ∞ F B.domain) (hu : ContDiff ℝ ∞ U)
    (hg : ∀ j, ContDiff ℝ ∞ (g j)) (he : ∀ k j, ContDiff ℝ ∞ (e k j))
    (eq : ∀ x ∈ B.domain, ∀ j, D j F x = g j x - ∑ k, D k (e k j) x)
    (lapU : ∀ x, (∑ i, D i (D i U) x) =
      (∑ j, D j (g j) x) - ∑ j, ∑ k, D j (D k (e k j)) x) :
    ∀ x ∈ B.domain, ∑ i, D i (D i (F-U)) x = 0 := by
  intro x hx
  have hn : B.domain ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have one (j : Fin m) : D j (F-U) =ᶠ[𝓝 x]
      fun y => (g j y - ∑ k, D k (e k j) y) - D j U y := by
    filter_upwards [hn] with y hy
    have h := (hf.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    rw [D, fderiv_sub h (hu.differentiable (by simp) y)]
    exact congrArg (· - D j U y) (eq y hy j)
  have two (j : Fin m) : D j (D j (F-U)) x =
      (D j (g j) x - ∑ k, D j (D k (e k j)) x) - D j (D j U) x := by
    have hd (k : Fin m) (_ : k ∈ Finset.univ) :=
      (ds k (he k j)).differentiable (by simp) x
    have h := (hg j).differentiable (by simp) x
    rw [D, (one j).fderiv_eq, fderiv_fun_sub (h.fun_sub (DifferentiableAt.fun_sum hd))
      ((ds j hu).differentiable (by simp) x), fderiv_fun_sub h (DifferentiableAt.fun_sum hd),
      fderiv_fun_sum hd, sub_apply, sub_apply,
      sum_apply]
    rfl
  simp only [two, Finset.sum_sub_distrib, lapU, sub_self]

lemma scalarMean (B : Disk m) {H : E m → ℝ}
    (hc : ContDiffOn ℝ ∞ H B.domain)
    (hh : ∀ x ∈ B.domain, ∑ i, D i (D i H) x = 0)
    {t : ℝ} (ht : 0 < t) {x : E m} (hx : closedBall x t ⊆ B.domain) :
    H x = byFunction Set.univ H (fun y => scaledMollifier m t (x-y)) := by
  let v : E 1 := WithLp.toLp 2 (fun _ => 1)
  have harm : B.IsHarmonic (fun y => H y • v) := by
    refine ⟨hc.smul contDiffOn_const, ?_⟩
    intro y hy j
    have eq : (fun z => (H z • v) j) = H := by ext z; simp [v]
    rw [eq]
    exact hh y hy
  obtain ⟨hs,_,hn,_,hsup,_,_,hm⟩ := scaledMollifier_properties m t ht
  have rad : ∀ z w : E m, ‖z‖ = ‖w‖ → scaledMollifier m t z = scaledMollifier m t w := by
    intro z w h
    simp only [scaledMollifier, mollifier, mollifierBump, norm_smul, h]
  have he := HarmonicKernel.radialMean B _ harm x t ht hx _ hs rad hn hsup.subset hm
  unfold byFunction at he
  simp only [smul_smul, integral_smul_const] at he
  rw [by_restrict ((kernel_support ht x).trans hx) (Set.subset_univ B.domain)]
  simpa [v, byFunction] using congrArg (fun w : E 1 => w 0) he

lemma meanSub (B : Disk m) {F U : E m → ℝ}
    (hf : ContDiffOn ℝ ∞ F B.domain) (hu : ContDiff ℝ ∞ U)
    (hh : ∀ x ∈ B.domain, ∑ i, D i (D i (F-U)) x = 0)
    {t : ℝ} (ht : 0 < t) {x : E m} (hx : closedBall x t ⊆ B.domain) :
    (F-U) x = byFunction Set.univ F (fun y => scaledMollifier m t (x-y)) -
      ∫ y, U y * scaledMollifier m t (y-x) := by
  let φ := fun y => scaledMollifier m t (x-y)
  have hp : Continuous φ := (scaledMollifier_properties m t ht).1.continuous.comp
    (continuous_const.sub continuous_id)
  have eq : (∫ y, U y * scaledMollifier m t (y-x)) = byFunction Set.univ U φ := by
    simp only [byFunction, setIntegral_univ, smul_eq_mul, φ]
    apply integral_congr_ae
    filter_upwards with y
    rw [mul_comm, ← neg_sub x y, (scaledMollifier_properties m t ht).2.1]
  rw [eq, scalarMean B (H := F-U) (hf.sub hu.contDiffOn) hh ht hx]
  simp only [by_restrict (kernel_support ht x) (Set.subset_univ _) , φ]
  have hi : IntegrableOn (fun y => φ y • F y) (closedBall x t) :=
    (hp.continuousOn.smul (hf.continuousOn.mono hx)).integrableOn_compact (isCompact_closedBall _ _)
  have hj : IntegrableOn (fun y => φ y • U y) (closedBall x t) :=
    (hp.smul hu.continuous).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact (integral_congr_ae (Eventually.of_forall fun y => smul_sub (φ y) (F y) (U y))).trans
    (integral_sub hi hj)

lemma combine {f F U : ℕ → E m → ℝ} {b : ℝ} (hK : MeasurableSet K)
    (herr : TendstoInMeasure (volume.restrict K) (F-f) atTop 0)
    (hu : TendstoInMeasure (volume.restrict K) U atTop 0)
    (hav : TendstoUniformlyOn (F-U) (fun _ => b) atTop K) :
    TendstoInMeasure (volume.restrict K) f atTop (fun _ => b) := by
  refine tendstoInMeasure_iff_norm.mpr fun ε he => ?_
  have h := (tendstoInMeasure_iff_norm.mp herr (ε/3) (by positivity)).add
    (tendstoInMeasure_iff_norm.mp hu (ε/3) (by positivity))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hav (ε/3) (by positivity)] with n hn
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [ae_restrict_mem hK] with x hx
  intro hbad
  specialize hn x hx
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.sub_apply, Pi.zero_apply, sub_zero,
    Real.norm_eq_abs, Real.dist_eq] at hbad hn ⊢
  by_contra! hgood
  rcases le_abs.mp hbad with h | h <;>
    linarith [abs_lt.mp hgood.1, abs_lt.mp hgood.2, abs_lt.mp hn]

lemma integerLimit (B : Disk m) {f : ℕ → E m → ℝ} {b : ℝ}
    (h : ∀ a r, 0 ≤ r → closedBall a r ⊆ B.domain →
      TendstoInMeasure (volume.restrict (closedBall a r)) f atTop (fun _ => b))
    (hi : ∀ i, ∀ᵐ x ∂B.measure, ∃ z : ℤ, f i x = z) : ∃ z : ℤ, b = z := by
  obtain ⟨r,hr,hr'⟩ := exists_between B.radius_pos
  have hs : closedBall B.center r ⊆ B.domain := closedBall_subset_ball hr'
  obtain ⟨ns,_,ht⟩ := (h _ _ hr.le hs).exists_seq_tendsto_ae
  have ha : ∀ᵐ _x ∂volume.restrict (closedBall B.center r), b ∈ Set.range ((↑) : ℤ → ℝ) := by
    filter_upwards [ht, ae_mono (Measure.restrict_mono hs (le_refl volume))
      (ae_all_iff.mpr hi)] with x hx hix
    apply Real.isClosed_range_intCast.mem_of_tendsto hx
    exact Eventually.of_forall fun n => (hix (ns n)).imp fun z hz => hz.symm
  by_contra hn
  have hn' : b ∉ Set.range ((↑) : ℤ → ℝ) := fun ⟨z,hz⟩ => hn ⟨z,hz.symm⟩
  have hz := ae_iff.mp ha
  simp [hn', (measure_closedBall_pos volume B.center hr).ne'] at hz

lemma onSubball (B : Disk m) {f : ℕ → E m → ℝ} {b : ℝ}
    {G : ℕ → LocalVectorMeasure B.domain (E m)}
    {M : ℕ → LocalVectorMeasure B.domain (Mat m)}
    (h : Data B.domain f b G M) (a : E m) (r : ℝ) (hr : 0 ≤ r)
    (hb : closedBall a r ⊆ B.domain) :
    TendstoInMeasure (volume.restrict (closedBall a r)) f atTop (fun _ => b) := by
  have hk := isCompact_closedBall a r
  have ho : IsOpen B.domain := isOpen_ball
  obtain ⟨δ,hδ,hbig⟩ := hk.exists_cthickening_subset_open ho hb
  rw [cthickening_closedBall hδ.le hr] at hbig
  obtain ⟨s,hrs,hs⟩ := exists_between (show r < δ+r by linarith)
  let C : Disk m := ⟨B.dim_pos,a,s,hr.trans_lt hrs⟩
  obtain ⟨W,t,S,_,_,_,_,hS,hF,herr,hg,he,eq,av⟩ :=
    regularize ho h a r s (δ+r) hr hrs hs hbig
  let F := fun n => smooth (byFunction B.domain (f n)) (t n)
  let g := fun n j => (EuclideanSpace.proj j : E m →L[ℝ] ℝ) ∘ cutSmooth W (G n) (t n)
  let e := fun n k j => entry k j ∘ cutSmooth W (M n) (t n)
  have gs (j) : small S (fun n => g n j) :=
    smallComponent hS hg (EuclideanSpace.proj j) (fun z => PiLp.norm_apply_le z j)
  have es (k j) : small S (fun n => e n k j) :=
    smallComponent hS he (entry k j)
      (fun z => (PiLp.norm_apply_le (z k) j).trans (norm_le_pi_norm z k))
  let U := fun n => u (g n) (e n)
  obtain ⟨hu,hm,hp⟩ := small_potential S hS g e gs es
  refine combine (F := F) (U := U) measurableSet_closedBall ?_ (hm _ hk) ?_
  · apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr
      (fun _ => bot_le) ?_
    intro n
    dsimp only
    rw [sub_zero]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono
      (closedBall_subset_closedBall (hrs.trans hs).le) le_rfl)
  obtain ⟨d,hd,hds⟩ := exists_between (sub_pos.mpr hrs)
  have insideC (x) (hx : x ∈ closedBall a r) : closedBall x d ⊆ C.domain := by
    intro y hy
    exact mem_ball.mpr (by linarith [dist_triangle y x a, mem_closedBall.mp hy, mem_closedBall.mp hx])
  obtain ⟨hsmooth,_,hpos,_,_,hc,_,hone⟩ := scaledMollifier_properties m d hd
  have ha := (av _ hsmooth hc hpos hone (fun x hx =>
    (kernel_support hd x).trans (insideC x hx))).sub (hp _ hsmooth hc _ hk)
  rw [sub_zero] at ha
  apply ha.congr
  refine Eventually.of_forall fun n x hx => ?_
  have hf : ContDiffOn ℝ ∞ (F n) C.domain :=
    (hF n).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hs.le))
  have deq : ∀ y ∈ C.domain, ∀ j, D j (F n) y =
      g n j y - ∑ k, D k (e n k j) y := by
    intro y hy j
    refine (eq n y hy j).trans ?_
    apply congrArg (g n j y - ·)
    apply Finset.sum_congr rfl
    intro k _
    let A := cutSmooth W (M n) (t n)
    change _ = fderiv ℝ (entry k j ∘ A) y _
    have hA : DifferentiableAt ℝ A y := (he.1 n).1.differentiable (by simp) y
    rw [fderiv_comp y (entry k j).differentiableAt hA, (entry k j).fderiv]
    rfl
  have hh := harmonicDiff C hf (hu n).1 (fun j => ((gs j).1 n).1)
    (fun k j => ((es k j).1 n).1) deq (hu n).2
  exact (meanSub C hf (hu n).1 hh hd (insideC x hx)).symm

theorem constancy : constancySpec := by
  intro m B f b G M h
  exact ⟨onSubball B h, integerLimit B (onSubball B h)⟩

end A056.LocalError
