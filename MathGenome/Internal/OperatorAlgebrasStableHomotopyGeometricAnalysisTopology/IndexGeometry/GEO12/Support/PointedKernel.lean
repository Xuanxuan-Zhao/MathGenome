import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PointedKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletKernels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SmoothKernelExhaustion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletExhaustionLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PointedDistanceBarrier
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PointedCutoffTesting
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.PointedKernel
open RicciFlow Geometry Pointed DirichletKernels

local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma value_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {F : ℕ → E → ℝ} {f : E → ℝ}
    (h : smoothLimitOn S F f) {z : E} (hz : z ∈ S) :
    Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
  have hl := ((h.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).2 0).tendsto_at
    (mem_singleton z)
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] at hl
  let e := continuousMultilinearCurryFin0 ℝ E ℝ
  simpa [e,Function.comp_def] using (e.continuous.tendsto _).comp hl

variable {M : Manifold} {A : ℕ → Manifold} {q : M} {p : ∀ n, A n}
    {a b : ℝ} {g : ℝ → RiemannianMetric M} {G : ∀ n, ℝ → RiemannianMetric (A n)}
    {V : ∀ t, Volume (g t)} {W : ∀ n t, Volume (G n t)}
    {v : ∀ n, ℝ → A n → ℝ}

set_option maxHeartbeats 800000

/-- The local smooth convergence in pointed charts gives exactly the slice
data needed for identification, including at the initial time of the strip. -/
lemma slices_of_smooth_limit {w : ℕ → ℝ → M → ℝ} {U : ℝ → M → ℝ}
    (h : ∀ x : M, let e := extChartAt M.model x
      smoothLimitOn (e.target ×ˢ Ico a b)
        (fun i z => w i z.2 (e.symm z.1)) (fun z => U z.2 (e.symm z.1))) :
    ∀ t ∈ Ico a b, Continuous (U t) ∧ ∀ x : M,
      Tendsto (fun i => w i t x) atTop (𝓝 (U t x)) := by
  intro t ht
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    let e := extChartAt M.model x
    have he : ContinuousOn (fun y => (e y,t)) e.source :=
      (continuousOn_extChartAt x).prodMk continuousOn_const
    have hs : ContinuousOn (U t) e.source :=
      ((h x).1.continuousOn.comp he (fun _ hy => ⟨e.map_source hy,ht⟩)).congr
        (fun y hy => congrArg (U t) (e.left_inv hy).symm)
    exact hs.continuousAt (extChartAt_source_mem_nhds x)
  intro x
  let e := extChartAt M.model x
  have hx : x ∈ e.source := mem_extChartAt_source x
  simpa only [e, show (extChartAt M.model x).symm (extChartAt M.model x x) = x from
    e.left_inv hx] using value_limit (h x) (z := (e x,t)) ⟨e.map_source hx,ht⟩

theorem dominates_domain (C : Comparison q p) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hA : ∀ n, Closed (A n) ∧ ConnectedSpace (A n) ∧ IsFlow (G n) (Icc a b))
    (hc : flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (hv : ∀ n, KernelCompact.Kernel (W n) a b (p n) (v n))
    {σ : ℕ → ℕ} (hs : StrictMono σ) {t : ℝ} (ht : t ∈ Ico a b)
    {x : M} {l : ℝ} (hl : Tendsto (fun i => v (σ i) t (C.map (σ i) x)) atTop (𝓝 l))
    {D : Set M} (d : Domain D q) {u : ℝ → M → ℝ} (hu : Kernel V D a b q u)
    (hx : x ∈ D) : u t x ≤ l := by
  have hbd := Eventually.of_forall (f := atTop) fun n => (hA n).1.2
  obtain ⟨w,r,hw,hr,he⟩ := exists_converging_kernels C d hbd hab hg
    (Eventually.of_forall fun n => (hA n).2.2) hc V W
  let e := extChartAt M.model x
  have hx' : x ∈ e.source := mem_extChartAt_source x
  have hz : (e x,t) ∈ (e.target ∩ e.symm ⁻¹' D) ×ˢ Ico a b :=
    ⟨⟨e.map_source hx',show e.symm (e x) ∈ D by rw [e.left_inv hx']; exact hx⟩,ht⟩
  have hwlim : Tendsto (fun n => r n t (C.map n x)) atTop (𝓝 (w t x)) := by
    simpa only [e, show (extChartAt M.model x).symm (extChartAt M.model x x) = x from
      e.left_inv hx'] using value_limit (he x) hz
  rw [unique d u w hu hw t ht hx]
  apply le_of_tendsto_of_tendsto (hwlim.comp hs.tendsto_atTop) hl
  refine hs.tendsto_atTop.eventually (p := fun n => r n t (C.map n x) ≤ v n t (C.map n x)) ?_
  filter_upwards [eventual_domain C d hbd,hr] with n hd hn
  exact le_fundamental (G n) a b hab (hA n).2.2 (W n) (p n) _ univ hd
    (subset_univ _) isOpen_univ _ _ hn (unrestricted_fundamental (hv n)) t ht _ (mem_image_of_mem _ hx)

theorem dominates_limit (C : Comparison q p) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hA : ∀ n, Closed (A n) ∧ ConnectedSpace (A n) ∧ IsFlow (G n) (Icc a b))
    (hc : flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (hv : ∀ n, KernelCompact.Kernel (W n) a b (p n) (v n))
    {σ : ℕ → ℕ} (hs : StrictMono σ) {t : ℝ} (ht : t ∈ Ico a b)
    {x : M} {l : ℝ} (hl : Tendsto (fun i => v (σ i) t (C.map (σ i) x)) atTop (𝓝 l))
    {D : ℕ → Set M} (d : Exhaustion q D) {u : ℕ → ℝ → M → ℝ}
    (hu : ∀ j, Kernel V (D j) a b q (u j)) {k : ℝ}
    (hk : Tendsto (fun j => (D j).indicator (u j t) x) atTop (𝓝 k)) : k ≤ l := by
  apply le_of_tendsto hk
  filter_upwards [d.covers {x} isCompact_singleton] with j hj
  have hx := hj (mem_singleton x)
  rw [indicator_of_mem hx]
  exact dominates_domain C hab hg hA hc hv hs ht hl (d.domain j) (hu j) hx

theorem identify_slice {k : ℝ → M → ℝ} (hk : MinimalKernel V a b q k)
    {t : ℝ} (ht : t ∈ Ico a b) {U : M → ℝ} (hc : Continuous U)
    (hi : Integrable U (V t).measure.μ) (hm : (∫ x, U x ∂(V t).measure.μ) ≤ 1)
    (hle : ∀ x, k t x ≤ U x) : U = k t := by
  have hki : Integrable (k t) (V t).measure.μ := by
    by_contra hn
    exact one_ne_zero ((hk.mass t ht).symm.trans (integral_undef hn))
  have he := le_antisymm (integral_mono hki hi hle) (hm.trans_eq (hk.mass t ht).symm)
  let _ := Dirichlet.volume_positive (V t).measure
  exact (Measure.eq_of_ae_eq ((integral_eq_iff_of_ae_le hki hi
    (Eventually.of_forall hle)).mp he)
    (continuousOn_univ.mp (Boundary.spatial_slice hk.fundamental.1 ht).continuousOn) hc).symm

lemma global_mass {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {u : X → ℝ}
    (hi : ∀ j, Integrable (f j) μ) (hp : ∀ j x, 0 ≤ f j x)
    (hm : ∀ j, (∫ x, f j x ∂μ) ≤ 1)
    (hl : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x))) :
    Integrable u μ ∧ (∫ x, u x ∂μ) ≤ 1 := by
  have hn : 0 ≤ᵐ[μ] u := Eventually.of_forall fun x =>
    ge_of_tendsto (hl x) (Eventually.of_forall fun j => hp j x)
  have hfat := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun j x => ENNReal.ofReal (f j x)) fun j => (hi j).aemeasurable.ennreal_ofReal
  have hb : (∫⁻ x, ENNReal.ofReal (u x) ∂μ) ≤ ENNReal.ofReal 1 := by
    refine le_trans (le_of_eq (lintegral_congr fun x =>
      (ENNReal.tendsto_ofReal (hl x)).liminf_eq.symm)) (hfat.trans ?_)
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    apply Eventually.of_forall
    intro j
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (Eventually.of_forall (hp j))]
    exact ENNReal.ofReal_le_ofReal (hm j)
  have hu : Integrable u μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun j => (hi j).1)
      (Eventually.of_forall hl), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hu hn] at hb
  exact ⟨hu,(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hb⟩

open AdjointLimit (measure_comparison eventual_maps remove_density)

lemma pull_mass (C : Comparison q p) {D : Set M} (d : Domain D q)
    {t : ℝ} (ha : sliceAlong C (fun n => G n t) (g t))
    (hv : ∀ n, KernelCompact.Kernel (W n) a b (p n) (v n))
    (ht : t ∈ Ico a b) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n in atTop,
      let F := D.indicator (fun x => (1-ε) * v n t (C.map n x))
      Integrable F (V t).measure.μ ∧ (∫ x, F x ∂(V t).measure.μ) ≤ 1 := by
  filter_upwards [eventual_maps C d,measure_comparison C d ha (V t) (fun n => W n t)
    he he'.le] with n hc hm
  obtain ⟨hp,h1⟩ := (hv n).2.1 t ht
  have hi : Integrable (v n t) (W n t).measure.μ := by
    by_contra hn
    exact one_ne_zero (h1.symm.trans (integral_undef hn))
  have h := remove_density (hi.integrableOn (s := C.map n '' D))
    (Eventually.of_forall hp) he he' hm.1 hm.2
  have am := (hc.1.smooth.continuousOn.mono (subset_closure.trans hc.2.1)).aemeasurable
    (μ := (V t).measure.μ) d.opened.measurableSet
  dsimp only
  refine ⟨(integrable_indicator_iff d.opened.measurableSet).mpr
    ((h.1.comp_aemeasurable am).const_mul _),?_⟩
  rw [integral_indicator d.opened.measurableSet,integral_const_mul,
    ← integral_map am h.1.aestronglyMeasurable]
  exact h.2.1.trans ((integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall hp) hi).trans_eq h1)

theorem mass_of_pointed_limit (C : Comparison q p)
    {D : ℕ → Set M} (d : Exhaustion q D) (V : ∀ t, Volume (g t))
    {t : ℝ} (ha : sliceAlong C (fun n => G n t) (g t))
    (hv : ∀ n, KernelCompact.Kernel (W n) a b (p n) (v n))
    (ht : t ∈ Ico a b) {σ : ℕ → ℕ} (hs : StrictMono σ)
    {U : M → ℝ} (hl : ∀ x : M, Tendsto (fun i => v (σ i) t (C.map (σ i) x))
      atTop (𝓝 (U x))) :
    Integrable U (V t).measure.μ ∧ (∫ x, U x ∂(V t).measure.μ) ≤ 1 := by
  let ε (j : ℕ) : ℝ := (1 / ((j : ℝ) + 1)) / 2
  have hε (j) : 0 < ε j := by unfold ε; positivity
  have he (j) : ε j < 1 := by
    unfold ε
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),div_lt_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg (α := ℝ) j)]
  choose m hm using fun j => ((eventually_ge_atTop j).and (hs.tendsto_atTop.eventually
    (pull_mass (V := V) C (d.domain j) ha hv ht (hε j) (he j)))).exists
  have htop : Tendsto m atTop atTop := tendsto_atTop_mono (fun j => (hm j).1) tendsto_id
  refine global_mass (fun j => (hm j).2.1) ?_ (fun j => (hm j).2.2) ?_
  · intro j x
    exact indicator_nonneg (fun y _ => mul_nonneg (sub_nonneg.mpr (he j).le)
      (((hv _).2.1 t ht).1 _)) x
  intro x
  have hz : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (show Tendsto (fun j : ℕ => 1 / ((j : ℝ)+1)) atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).div_const (2:ℝ)
  have hh : Tendsto (fun j => (1-ε j) * v (σ (m j)) t (C.map (σ (m j)) x))
      atTop (𝓝 (U x)) := by
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub hz).mul
      ((hl x).comp htop)
  apply hh.congr'
  filter_upwards [d.covers {x} isCompact_singleton] with j hj
  rw [indicator_of_mem (hj (mem_singleton x))]

/-- The same cutoff constant works on every slice for any integrable
majorant of the zero-extended kernels, in particular their increasing limit. -/
theorem MassBound.in_ball {D : ℕ → Set M} {u : ℕ → ℝ → M → ℝ}
    (hb : MassBound V a b q D u) (hu : ∀ j, Kernel V (D j) a b q (u j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 1 ≤ L → ∀ t ∈ Ico a b, ∀ k : M → ℝ,
      Integrable k (V t).measure.μ → (∀ j x, (D j).indicator (u j t) x ≤ k x) →
      1 - c * (b-t) / L ≤ ∫ x in LengthBridge.ball (g t) q (2*L), k x ∂(V t).measure.μ := by
  obtain ⟨c,hc,h⟩ := hb
  refine ⟨c,hc,?_⟩
  intro L hL t ht k hi hle
  obtain ⟨j,hj⟩ := (h L hL).exists
  obtain ⟨K,hK,hsub,hr,hl⟩ := hj t ht
  have hn (x : M) : 0 ≤ k x :=
    (indicator_nonneg ((hu j).fundamental.2.2.1 t ht) x).trans (hle j x)
  refine hl.trans ((setIntegral_mono_on (IntegrableOn.mono_set ((hu j).integrable t ht) hsub)
    hi.integrableOn hK.measurableSet ?_).trans ?_)
  · intro x hx
    exact (indicator_of_mem (hsub hx) (u j t)).symm.le.trans (hle j x)
  · exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn)
      (Eventually.of_forall hr)

theorem mass_one {D : ℕ → Set M} (d : Exhaustion q D)
    {u : ℕ → ℝ → M → ℝ} (hu : ∀ j, Kernel V (D j) a b q (u j))
    (hg : IsFlow g (Icc a b)) (hb : MassBound V a b q D u)
    {t : ℝ} (ht : t ∈ Ico a b) {k : M → ℝ}
    (hl : ∀ x, Monotone (fun j => (D j).indicator (u j t) x) ∧
      Tendsto (fun j => (D j).indicator (u j t) x) atTop (𝓝 (k x))) :
    (∫ x, k x ∂(V t).measure.μ) = 1 := by
  let f (j : ℕ) := (D j).indicator (u j t)
  have hi (j) : Integrable (f j) (V t).measure.μ :=
    (integrable_indicator_iff (d.domain j).opened.measurableSet).mpr ((hu j).integrable t ht)
  have hn (j) (x : M) : 0 ≤ f j x := indicator_nonneg
    ((hu j).fundamental.2.2.1 t ht) x
  have he (j) : (∫ x, f j x ∂(V t).measure.μ) ≤ 1 := by
    unfold f
    rw [integral_indicator (d.domain j).opened.measurableSet]
    exact mass_le_one (d.domain j) hg (hu j) ht
  obtain ⟨hk,hm⟩ := global_mass hi hn he (fun x => (hl x).2)
  refine le_antisymm hm ?_
  have hle (j : ℕ) (x : M) : f j x ≤ k x :=
    ge_of_tendsto ((hl x).2) ((eventually_ge_atTop j).mono fun i h => (hl x).1 h)
  have hk0 (x : M) : 0 ≤ k x := (hn 0 x).trans (hle 0 x)
  obtain ⟨c,_,hc⟩ := hb.in_ball hu
  have lim : Tendsto (fun L : ℝ => 1 - c * (b-t) / L) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := c * (b-t))).div_atTop tendsto_id)
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  exact (hc L hL t ht k hk hle).trans (setIntegral_le_integral hk (Eventually.of_forall hk0))

theorem assemble (C : Comparison q p) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hA : ∀ n, Closed (A n) ∧ ConnectedSpace (A n) ∧ IsFlow (G n) (Icc a b))
    (hc : flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (hv : ∀ n, KernelCompact.Kernel (W n) a b (p n) (v n))
    {k : ℝ → M → ℝ} (hk : MinimalKernel V a b q k)
    (σ : ℕ → ℕ) (hs : StrictMono σ) (U : ℝ → M → ℝ)
    (hU : ∀ t ∈ Ico a b, Continuous (U t) ∧ ∀ x : M,
      Tendsto (fun i => v (σ i) t (C.map (σ i) x)) atTop (𝓝 (U t x)))
    (t : ℝ) (ht : t ∈ Ico a b) : (∀ x, k t x ≤ U t x) ∧ U t = k t := by
  obtain ⟨D,u,d,hu,_,hl⟩ := hk.exhaustion
  have hle (x) := dominates_limit C hab hg hA hc hv hs ht ((hU t ht).2 x)
    d hu (hl t ht x).2
  obtain ⟨hi,hm⟩ := mass_of_pointed_limit C d V (hc.2.1 t (Ico_subset_Icc_self ht))
    hv ht hs (hU t ht).2
  exact ⟨hle,identify_slice hk ht (hU t ht).1 hi hm hle⟩

open private increasing from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletExhaustionLimit

theorem of_exhaustion (C : Comparison q p) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hA : ∀ n, Closed (A n) ∧ ConnectedSpace (A n) ∧ IsFlow (G n) (Icc a b))
    (hc : flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (hv : ∀ n, KernelCompact.Kernel (W n) a b (p n) (v n))
    {D : ℕ → Set M} (d : Exhaustion q D) {u : ℕ → ℝ → M → ℝ}
    (hu : ∀ j, Kernel V (D j) a b q (u j)) (hb : MassBound V a b q D u)
    {k : ℝ → M → ℝ} (hf : Fundamental V univ a b q k)
    (hl : ∀ t ∈ Ico a b, ∀ x, Tendsto (fun j => (D j).indicator (u j t) x)
      atTop (𝓝 (k t x))) :
    ∃ K, MinimalKernel V a b q K ∧
      ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ U : ℝ → M → ℝ,
      (∀ t ∈ Ico a b, Continuous (U t) ∧ ∀ x : M,
        Tendsto (fun i => v (σ i) t (C.map (σ i) x)) atTop (𝓝 (U t x))) →
      ∀ t ∈ Ico a b, (∀ x, K t x ≤ U t x) ∧ U t = K t := by
  have hboth (t) (ht : t ∈ Ico a b) (x : M) :=
    And.intro (increasing d hg hu ht x) (hl t ht x)
  have hk : MinimalKernel V a b q k :=
    ⟨hf,fun t ht => mass_one d hu hg hb ht (hboth t ht),D,u,d,hu,hb,hboth⟩
  exact ⟨k,hk,assemble C hab hg hA hc hv hk⟩

/-- The exhaustion and its unit-mass limit are fixed before choosing any
subsequence of the pointed flows. -/
theorem identify : result := by
  intro M A q p C a b hab hb g G hg hcomplete hcurv hA hc V W v hv
  obtain ⟨D,d⟩ := SmoothKernelExhaustion.exists_exhaustion hb q
  choose u hu _ using fun j => exists_kernel g a b hab hg V (D j) q (d.domain j)
  obtain ⟨k,hf,hl⟩ := DirichletExhaustionLimit.exists_limit hab hg V D u d hu
  have hm := massBound q a b hab hb g hg hcomplete hcurv V D u d hu
  exact of_exhaustion C hab hg hA hc hv d hu hm hf hl

end IndexGeometry.GEO12.PointedKernel
