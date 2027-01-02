import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricVariation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.KernelDuality
open RicciFlow Geometry KernelCompact
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ}
open TensorCalculus Transport.Native KernelInterior.Coordinates
open Support.SpatialTimeDerivative
open private solutionSmooth chartDet detSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative
set_option maxHeartbeats 1200000

variable {J : Set ℝ} {u h ht : ℝ → M → ℝ} {t : ℝ}
abbrev Joint (J : Set ℝ) (h : ℝ → M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => h p.1 p.2) (J ×ˢ univ)

lemma slice (hh : Joint J h) (ht : t ∈ J) : ScalarOn M univ (h t) := by
  have hp : ContMDiffOn M.model (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun y : M => (t,y)) univ := contMDiffOn_const.prodMk contMDiffOn_id
  exact hh.comp hp (fun _ hx => ⟨ht,hx⟩)

lemma fixed {f : M → ℝ} (hf : ScalarOn M univ f) : Joint J (fun _ => f) :=
  hf.comp contMDiffOn_snd (fun _ hx => hx.2)

lemma gradPair (G : RiemannianMetric M) (f : M → ℝ) (y : M) (v : Tangent M y) :
    G.g y (gradient G f y) v = d f y v :=
  (G.symm y _ _).trans (metricDual M G y (mfderiv M.model 𝓘(ℝ, ℝ) f y).toLinearMap v)

lemma lapJoint (hj : Convex ℝ J) (hg : SmoothMetrics g J) (hh : Joint J h) :
    Joint J (fun s => laplacian (g s) (h s)) := by
  rintro ⟨s,x⟩ ⟨hs,hx⟩
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  let X := coordField x
  have he (i) : VectorFieldOn M U (X i) := extend_smooth _ _
  let S := J ×ˢ U
  let A := fun p : ℝ × M => Matrix.of fun j k =>
    (g p.1).g p.2 (X j p.2) (X k p.2)
  have hd (i) := spatialSmooth (F := h) ho hj
    (hh.mono (prod_mono (Subset.refl _) (subset_univ U))) (he i)
  let W (i) (p : ℝ × M) := nabla (g p.1) (X i) (gradient (g p.1) (h p.1)) p.2
  let v i (p : ℝ × M) j := coframe x j p.2 (W i p)
  have hv (i) : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p => v i p i) S := by
    let B (p : ℝ × M) j := (g p.1).g p.2 (X j p.2) (W i p)
    refine solutionSmooth (S := S) A B (v i) (fun j k => hg _ ho _ _ (he j) (he k))
      ?_ (fun p hp => chartDet _ _ _ hp.2) ?_ i
    · intro j
      have h2 := spatialSmooth (F := fun r y => d (h r) y (X j y)) ho hj (hd j) (he i)
      have cn (k) := (ConnectionTimeDerivative.connectionSmooth hj hg ho (he i) (he j) x k).mono
        (show S ⊆ _ from fun _ hp => ⟨hp.1,hp.2,hp.2⟩)
      let Z (p : ℝ × M) := nabla (g p.1) (X i) (X j) p.2
      have hz : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
          (fun p => d (h p.1) p.2 (Z p)) S := by
        have H : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
            (fun p => ∑ k, coframe x k p.2 (Z p) * d (h p.1) p.2 (X k p.2)) S :=
          fun p hp => ContMDiffWithinAt.sum fun k _ => (cn k p hp).mul (hd k p hp)
        apply H.congr
        intro p hp
        conv_lhs => rw [← coframe_span hp.2 (Z p)]
        simp only [d,map_sum,map_smul,X]
        rfl
      apply (h2.sub hz).congr
      intro p hp
      have e := compatible M (g p.1) U ho _ _ _ (he i)
        ((gradient_smooth (g p.1) (slice hh hp.1)).mono (subset_univ _)) (he j) p.2 hp.2
      simp only [gradPair] at e
      exact ((g p.1).symm _ _ _).trans (eq_sub_of_add_eq e.symm)
    · intro p hp
      funext j
      change _ = (g p.1).g p.2 (X j p.2) (W i p)
      conv_rhs => rw [← coframe_span hp.2 (W i p)]
      simp [A,v,Matrix.mulVec,dotProduct,mul_comm,X]
  have hl : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => laplacian (g p.1) (h p.1) p.2) S := by
    have H : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p => ∑ i, v i p i) S :=
      fun p hp => ContMDiffWithinAt.sum fun i _ => hv i p hp
    exact H.congr fun p hp => trace_chart (g p.1) hp.2
      (leviLinear (g p.1) (diff_of_smooth isOpen_univ (mem_univ p.2)
        (gradient_smooth (g p.1) (slice hh hp.1))))
  apply (hl (s,x) ⟨hs,mem_extChartAt_source x⟩).mono_of_mem_nhdsWithin
  exact inter_mem (mem_of_superset self_mem_nhdsWithin fun _ hp => hp.1)
    (mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (mem_extChartAt_source x))))

open private chartSmooth pull domain timeRate uniqueDomain from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative

lemma timeContinuous (hj : Convex ℝ J) (hn : J.Nontrivial) (hh : Joint J h)
    (hd : ∀ r ∈ J, ∀ x, HasDerivWithinAt (fun s => h s x) (ht r x) J r) :
    ContinuousOn (fun p : ℝ × M => ht p.1 p.2) (J ×ˢ univ) := by
  rintro ⟨s,z⟩ ⟨hs,hz⟩
  let e := extChartAt M.model z
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e z :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : ContinuousAt (fun p : ℝ × M => (p.1,e p.2)) (s,z) :=
    continuousAt_fst.prodMk (he.continuousAt.comp continuousAt_snd)
  have hu := uniqueDomain M hj hn
  have hf := (chartSmooth isOpen_univ hh hs hz (mem_extChartAt_source z)).fderivWithin_right
    (m := ∞) hu (by simp) ⟨hs,mem_range_self _⟩
  have hc := hf.continuousWithinAt.comp (f := fun p : ℝ × M => (p.1,e p.2)) (hq.continuousWithinAt (s := J ×ˢ univ))
    (by intro p hp; exact ⟨hp.1,mem_range_self _⟩)
  have eq (r : ℝ) (hr : r ∈ J) (y : M) (hy : y ∈ e.source) :
      ht r y = fderivWithin ℝ (pull h z) (domain M J) (r,e y) (1,0) := by
    have H := timeRate (mem_range_self (f := M.model) (chartAt _ z y))
      ((chartSmooth isOpen_univ hh hr (mem_univ y) hy).differentiableWithinAt
        (by simp)).hasFDerivWithinAt
    refine UniqueDiffWithinAt.eq_deriv J (uniqueDiffOn_convex hj (hj.nontrivial_iff_nonempty_interior.mp hn) r hr) (hd r hr y) ?_
    exact H.congr (fun _ _ => by change _ = h _ (e.symm (e y)); rw [e.left_inv hy])
      (by change _ = h _ (e.symm (e y)); rw [e.left_inv hy])
  apply (hc.clm_apply (continuousWithinAt_const (b := ((1 : ℝ),(0 : Model M))))).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := M.model) z).mem_nhds (mem_extChartAt_source z)))] with p hp he'
    exact eq p.1 hp.1 p.2 he'
  · exact eq s hs z (mem_extChartAt_source z)

lemma cint (hc : Closed M) {G : RiemannianMetric M} (V : Volume G)
    {f : M → ℝ} (hf : Continuous f) : Integrable f V.measure.μ := by
  let := hc.1
  let := Heat.Spectrum.finiteDensity hc V.measure
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma diffIntegral (hc : Closed M) {G : RiemannianMetric M} (V : Volume G)
    (hj : Convex ℝ J) (hn : J.Nontrivial) (hh : Joint J h)
    (hd : ∀ r ∈ J, ∀ x, HasDerivWithinAt (fun s => h s x) (ht r x) J r)
    (htj : t ∈ J) {K : Set ℝ} (hk : IsCompact K) (hv : Convex ℝ K)
    (hsub : K ⊆ J) (hm : K ∈ 𝓝[J] t) :
    HasDerivWithinAt (fun s => ∫ x, h s x ∂V.measure.μ)
      (∫ x, ht t x ∂V.measure.μ) J t := by
  let := hc.1
  have hi (s) (hs : s ∈ J) := cint hc V (continuousOn_univ.mp (slice hh hs).continuousOn)
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    ((timeContinuous hj hn hh hd).mono (prod_mono hsub (Subset.refl _)))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let F (s : ℝ) (x : M) := slope (fun r => h r x) t s
  have H : Tendsto (fun s => ∫ x, F s x ∂V.measure.μ)
      (𝓝[J \ {t}] t) (𝓝 (∫ x, ht t x ∂V.measure.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (cint hc V continuous_const) (Eventually.of_forall fun x =>
        hasDerivWithinAt_iff_tendsto_slope.mp (hd t htj x))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [F,slope_def_field]
      exact ((hi s hs.1).sub (hi t htj) |>.div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,nhdsWithin_mono t sdiff_subset hm] with s hs hsk
      apply Eventually.of_forall
      intro x
      rw [show F s x = (h s x - h t x) / (s-t) from slope_def_field (fun r => h r x) t s, norm_div,
        div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))]
      exact hv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun r => ht r x) (fun r hr => (hd r (hsub hr) x).mono hsub)
        (fun r hr => hC (r,x) ⟨hr,mem_univ _⟩) (mem_of_mem_nhdsWithin htj hm) hsk
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [F,slope_def_field,integral_div,integral_sub (hi s hs.1) (hi t htj)]

open Sobolev.Scale
open scoped ENNReal
lemma chartIntegral (hc : Closed M) {G : RiemannianMetric M} (V : Volume G)
    (o : M) {f q : M → ℝ} (hf : Continuous f)
    (hs : ∀ x ∉ (Sobolev.chart o).source, f x = 0)
    (he : ∀ x ∈ (Sobolev.chart o).source, Sobolev.rho V.density o x * f x = q x) :
    (∫ x, f x ∂V.measure.μ) = SymbolRules.raw o q := by
  let c := openChart hc o
  let r := fun y => ENNReal.ofReal (Sobolev.rho V.density o (c.symm y))
  have hr : AEMeasurable r (volume.restrict c.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((KernelInterior.rho_cont V o).comp c.continuousOn_symm c.mapsTo_symm)).aemeasurable
        c.open_target.measurableSet
  have hm := c.continuousOn.aemeasurable (μ := V.measure.μ) c.open_source.measurableSet
  have hmap : Measure.map c (V.measure.μ.restrict c.source) =
      (volume.restrict c.target).withDensity r := V.measure.formula o
  have hfm : AEStronglyMeasurable (f ∘ c.symm) (Measure.map c (V.measure.μ.restrict c.source)) := by
    rw [hmap]
    exact ((hf.comp_continuousOn c.continuousOn_symm).aestronglyMeasurable
      c.open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hi : (∫ x, f x ∂V.measure.μ) = ∫ x in c.source, f (c.symm (c x)) ∂V.measure.μ := by
    rw [← integral_indicator c.open_source.measurableSet]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ c.source
    · rw [indicator_of_mem hx,c.left_inv hx]
    · rw [indicator_of_notMem hx,hs x hx]
  erw [hi,← integral_map hm hfm,hmap,integral_withDensity_eq_integral_toReal_smul₀ hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change _ = ∫ y, c.target.indicator (q ∘ c.symm) y
  rw [integral_indicator c.open_target.measurableSet]
  apply setIntegral_congr_fun c.open_target.measurableSet
  intro y hy
  have hp := rho_pos V.density o (c.mapsTo_symm hy)
  simp only [r,ENNReal.toReal_ofReal hp.le,smul_eq_mul,Function.comp_apply]
  exact he _ (c.mapsTo_symm hy)

lemma cuts (hc : Closed M) :
    ∃ (n : ℕ) (o : Fin n → M) (χ : Fin n → M → ℝ),
      (∀ i, ScalarOn M univ (χ i)) ∧ (∀ i, tsupport (χ i) ⊆ (Sobolev.chart (o i)).source) ∧
      (∀ x, ∑ i, χ i x = 1) := by
  classical
  let := hc.1
  let U := fun o : M => (Sobolev.chart o).source
  have ho (o) : IsOpen (U o) := isOpen_extChartAt_source o
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  let e := S.equivFin.symm
  let o := fun j => (e j).val
  have hcov : univ ⊆ ⋃ j, U (o j) := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨h,hy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨e.symm ⟨y,h⟩, by simpa [o] using hy⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun j => U (o j)) (fun j => ho _) hcov
  exact ⟨S.card,o,fun j => ρ j,fun j => (ρ j).contMDiff.contMDiffOn,hρ,fun x => by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)⟩

def ratio (G H : RiemannianMetric M) (x : M) :=
  volumeDensity G x (Pi.basisFun ℝ (Fin M.dim)) /
    volumeDensity H x (Pi.basisFun ℝ (Fin M.dim))

lemma rhoRatio {G H : RiemannianMetric M} (V : Volume G) (W : Volume H)
    (o : M) {x : M} (hx : x ∈ (Sobolev.chart o).source) :
    Sobolev.rho V.density o x / Sobolev.rho W.density o x = ratio G H x := by
  have hp := (rho_pos W.density o hx).ne'
  unfold Sobolev.rho at hp ⊢
  rw [V.metric,W.metric,div_div_div_cancel_right₀ (show |(tangentCoordChange M.model x o x).toLinearMap.det| ≠ 0 by intro hz; rw [hz,div_zero] at hp; contradiction)]
  rfl

lemma ratioJoint (V : ∀ t, Volume (g t)) (hg : SmoothMetrics g J) (t : ℝ) :
    Joint J (fun s => ratio (g s) (g t)) := by
  rintro ⟨s,x⟩ ⟨hs,_⟩
  let U := (Sobolev.chart x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  have he (i) : VectorFieldOn M U (coordField x i) := extend_smooth _ _
  let A := fun p : ℝ × M => Matrix.of fun i j =>
    (g p.1).g p.2 (coordField x i p.2) (coordField x j p.2)
  have hd := detSmooth (S := J ×ˢ U) A (fun i j => hg _ ho _ _ (he i) (he j))
  have hr : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Sobolev.rho (V p.1).density x p.2) (J ×ˢ U) := by
    have H : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p => Real.sqrt (A p).det) (J ×ˢ U) :=
      fun p hp => (Real.contDiffAt_sqrt (n := ∞) (chartDet (g p.1) x p.2 hp.2)).contMDiffAt.comp_contMDiffWithinAt
        p (hd p hp)
    exact H.congr fun p hp => KernelInterior.rho_chart (V p.1) hp.2
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Sobolev.rho (V t).density x p.2) (J ×ˢ U) :=
    (rho_smooth _ _).comp contMDiffOn_snd (fun _ hp => hp.2)
  have H := (hr.div₀ hw (fun _ hp => (rho_pos _ _ hp.2).ne')).congr
    (fun p hp => (rhoRatio (V p.1) (V t) x hp.2).symm)
  apply (H (s,x) ⟨hs,mem_extChartAt_source x⟩).mono_of_mem_nhdsWithin
  exact inter_mem (mem_of_superset self_mem_nhdsWithin fun _ hp => hp.1)
    (mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (mem_extChartAt_source x))))

lemma changeVolume (hc : Closed M) {G H : RiemannianMetric M}
    (V : Volume G) (W : Volume H) {f : M → ℝ} (hf : Continuous f)
    (hr : Continuous (ratio G H)) :
    (∫ x, f x ∂V.measure.μ) = ∫ x, f x * ratio G H x ∂W.measure.μ := by
  obtain ⟨n,o,χ,hs,hsu,hu⟩ := cuts hc
  have sumInt {A : RiemannianMetric M} (B : Volume A) {k : M → ℝ} (hk : Continuous k) :
      (∫ x, k x ∂B.measure.μ) = ∑ i, ∫ x, χ i x * k x ∂B.measure.μ := by
    erw [← integral_finsetSum _ (fun i _ => cint hc B
      ((continuousOn_univ.mp (hs i).continuousOn).mul hk))]
    simp only [Pi.mul_apply,← Finset.sum_mul,hu,one_mul]
  rw [sumInt V hf,sumInt W (hf.fun_mul hr)]
  apply Finset.sum_congr rfl
  intro i _
  have hz (x) (hx : x ∉ (Sobolev.chart (o i)).source) :=
    image_eq_zero_of_notMem_tsupport (mt (@hsu i x) hx)
  have hi := continuousOn_univ.mp (hs i).continuousOn
  refine (chartIntegral hc V (o i) (hi.fun_mul hf) (fun x hx => by simp [hz x hx])
    (q := fun x => Sobolev.rho V.density (o i) x * (χ i x * f x)) (fun _ _ => rfl)).trans ?_
  symm
  apply chartIntegral hc W (o i) (hi.fun_mul (hf.fun_mul hr)) (fun x hx => by simp [hz x hx])
  intro x hx
  rw [← rhoRatio V W _ hx]
  have hp := (rho_pos W.density _ hx).ne'
  field_simp

lemma evolveRaw (hc : Closed M) (V : ∀ t, Volume (g t))
    (hg : IsFlow g J) (hj : Convex ℝ J) (hn : J.Nontrivial)
    (hu : ConjugateHeat g J u) (hh : Joint J h)
    (hd : ∀ r ∈ J, ∀ x, HasDerivWithinAt (fun s => h s x) (ht r x) J r)
    (htj : t ∈ J) {K : Set ℝ} (hk : IsCompact K) (hv : Convex ℝ K)
    (hsub : K ⊆ J) (hm : K ∈ 𝓝[J] t) :
    HasDerivWithinAt (fun s => test V u (h s) s)
      (∫ x, ht t x * u t x - h t x * laplacian (g t) (u t) x ∂(V t).measure.μ) J t := by
  let w := fun s x => h s x * u s x * ratio (g s) (g t) x
  let R := fun s x => (ht s x * u s x - h s x * laplacian (g s) (u s) x) *
    ratio (g s) (g t) x
  have hr := ratioJoint V hg.1 t
  have hw : Joint J w := (hh.mul hu.1).mul hr
  have dw (r) (hjr : r ∈ J) (x) : HasDerivWithinAt (fun s => w s x) (R r x) J r := by
    have dr := (MetricVariation.volumeFlow (x := x) hg hjr (Pi.basisFun ℝ (Fin M.dim))).div_const
      (volumeDensity (g t) x (Pi.basisFun ℝ (Fin M.dim)))
    convert ((hd r hjr x).mul (hu.2 r hjr x)).mul dr using 1
    · rfl
    unfold R ratio
    simp only [Pi.mul_apply]
    ring
  have H := diffIntegral hc (V t) hj hn hw dw htj hk hv hsub hm
  have he (r) (hjr : r ∈ J) : test V u (h r) r = ∫ x, w r x ∂(V t).measure.μ :=
    changeVolume hc (V r) (V t) (continuousOn_univ.mp ((slice hh hjr).mul
      (slice hu.1 hjr)).continuousOn) (continuousOn_univ.mp (slice hr hjr).continuousOn)
  have er (x : M) : R t x = ht t x * u t x - h t x * laplacian (g t) (u t) x := by
    have hp := (V t).density.positive x (Pi.basisFun ℝ (Fin M.dim))
    rw [(V t).metric] at hp
    simp only [R,ratio,div_self hp.ne',mul_one]
  simp_rw [er] at H
  exact H.congr he (he t htj)

lemma euclideanFlux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : ChartBasis M E) {Y : E → E} {r f : E → ℝ} {z : E}
    (hy : ContDiffAt ℝ ∞ Y z) (hr : DifferentiableAt ℝ r z) (hn : r z ≠ 0)
    (hf : DifferentiableAt ℝ f z) :
    (∑ i, fderiv ℝ (fun y => B.repr (Y y) i * (r y * f y)) z (B i)) =
    r z * (f z * ((∑ i, B.repr (fderiv ℝ Y z (B i)) i) +
      fderiv ℝ (fun y => Real.log (r y)) z (Y z)) + fderiv ℝ f z (Y z)) := by
  have de (i) : DifferentiableAt ℝ (fun y => B.repr (Y y) i) z :=
    (B.coord i).toContinuousLinearMap.differentiableAt.comp z (hy.differentiableAt (by simp))
  have ev (L : E →L[ℝ] ℝ) : ∑ i, B.repr (Y z) i * L (B i) = L (Y z) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L (B.sum_repr (Y z))
  have ee (i) : fderiv ℝ (fun y => B.repr (Y y) i * (r y * f y)) z =
      B.repr (Y z) i • fderiv ℝ (fun y => r y * f y) z +
      (r z * f z) • fderiv ℝ (fun y => B.repr (Y y) i) z :=
    fderiv_fun_mul (de i) (hr.fun_mul hf)
  simp only [ee, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,← coord_deriv Y B hy,
    Finset.sum_add_distrib,ev,← Finset.mul_sum]
  rw [fderiv_fun_mul hr hf,fderiv.log hr hn]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp
  ring

variable {G : RiemannianMetric M} {f k : M → ℝ}

def current (V : Volume G) (o : M) (Y : TangentField M) (f : M → ℝ) (i : Fin M.dim) (x : M) :=
  coframe o i x (Y x) * (Sobolev.rho V.density o x * f x)

lemma currentSum (hc : Closed M) (V : Volume G) (o : M)
    (Y : TangentField M) (hy : VectorFieldOn M univ Y) (hf : ScalarOn M univ f)
    (z : Model M) (hz : z ∈ (Sobolev.chart o).target) :
    (∑ i, fderiv ℝ (current V o Y f i ∘ (Sobolev.chart o).symm) z (Pi.single i 1)) =
    let x := (Sobolev.chart o).symm z
    Sobolev.rho V.density o x * (f x * divergence G Y x + d f x (Y x)) := by
  let c := Sobolev.chart o
  let F := c.symm.toFun
  let B := Pi.basisFun ℝ (Fin M.dim)
  let r := Sobolev.rho V.density o ∘ F
  have ho : IsOpen c.target := openTarget hc o
  have he (w) (hw : w ∈ c.target) : r w = Real.sqrt (localGram G F B w).det := by
    change Sobolev.rho V.density o (c.symm w) = _
    rw [KernelInterior.rho_chart V (c.map_target hw)]
    have e (i) : mfderiv 𝓘(ℝ, Model M) M.model F w (B i) = chartFrame o (F w) i := by
      rw [show B i = Pi.single i 1 from Pi.basisFun_apply _ _ _]
      exact KernelInterior.inverse_frame (ho.interior_eq.symm ▸ hw) i
    simp only [localGram,e]
    rfl
  have hi (w) (hw : w ∈ c.target) : (mfderiv 𝓘(ℝ, Model M) M.model F w).IsInvertible := by
    apply gram_invertible G B
    have hp : 0 < r w := rho_pos _ _ (c.map_target hw)
    rw [he w hw] at hp
    exact (Real.sqrt_pos.mp hp).ne'
  have hp (w) (hw : w ∈ c.target) (i) :
      coframe o i (F w) (Y (F w)) = B.repr (framePB F Y w) i := by
    have hm : range M.model ∈ 𝓝 w := mem_of_superset (ho.mem_nhds hw)
      (extChartAt_target_subset_range o)
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hw
    rw [mfderivWithin_of_mem_nhds hm] at h
    have E := DFunLike.congr_fun h (framePB F Y w)
    change mfderiv M.model 𝓘(ℝ, Model M) c (F w)
      (mfderiv 𝓘(ℝ, Model M) M.model F w ((framePB F Y w : Model M))) = (framePB F Y w : Model M) at E
    rw [pb_apply (hi w hw)] at E
    rw [show B.repr (framePB F Y w) i = framePB F Y w i by simp [B]]
    exact congrFun E i
  have hF : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ F z :=
    (contMDiffWithinAt_extChartAt_symm_target o hz).contMDiffAt (ho.mem_nhds hz)
  have dr : DifferentiableAt ℝ r z :=
    (((rho_smooth V.density o).contMDiffAt
      ((isOpen_extChartAt_source o).mem_nhds (c.map_target hz))).comp z hF).contDiffAt.differentiableAt
        (by simp)
  have df := (hf.contMDiffAt (x := F z) univ_mem).mdifferentiableAt (by simp)
  have dF := hF.mdifferentiableAt (by simp)
  have eq : fderiv ℝ (f ∘ F) z (framePB F Y z) = d f (F z) (Y (F z)) := by
    have e := mfderiv_comp z df dF
    rw [mfderiv_eq_fderiv] at e
    refine (DFunLike.congr_fun e (framePB F Y z)).trans ?_
    exact congrArg (fun v : Tangent M (F z) => d f (F z) v) (pb_apply (Y := Y) (hi z hz))
  have hlog : (fun w => Real.log (r w)) =ᶠ[𝓝 z]
      fun w => Real.log (Real.sqrt (localGram G F B w).det) := by
    filter_upwards [ho.mem_nhds hz] with w hw using congrArg Real.log (he w hw)
  have H := euclideanFlux B (frame_smooth Y hF (hi z hz) hy) dr
    (rho_pos V.density o (c.map_target hz)).ne'
    (mdifferentiableAt_iff_differentiableAt.mp (df.comp z dF))
  rw [eq,hlog.fderiv_eq,← divergence_pull G B Y hF
    (eventually_of_mem (ho.mem_nhds hz) hi) hy] at H
  refine Eq.trans ?_ H
  apply Finset.sum_congr rfl
  intro i _
  have hh : current V o Y f i ∘ F =ᶠ[𝓝 z]
      fun w => B.repr (framePB F Y w) i * (r w * (f ∘ F) w) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    simp only [Function.comp_apply,current,hp w hw,r]
  rw [← show B i = Pi.single i 1 from Pi.basisFun_apply _ _ _]
  exact congrArg (fun L : Model M →L[ℝ] ℝ => L (B i)) hh.fderiv_eq

lemma lapSmooth (G : RiemannianMetric M) (hk : ScalarOn M univ k) :
    ScalarOn M univ (laplacian G k) := by
  have hG : SmoothMetrics (fun _ => G) univ := fun U ho X Y hx hy =>
    (G.smooth U ho X Y hx hy).comp contMDiffOn_snd (fun _ hp => hp.2)
  exact slice (lapJoint (convex_univ) hG (fixed hk)) (mem_univ (0 : ℝ))

lemma cont {f : M → ℝ} (hf : ScalarOn M univ f) : Continuous f :=
  continuousOn_univ.mp hf.continuousOn

lemma localGreen (hc : Closed M) (V : Volume G) (o : M)
    (hf : ScalarOn M univ f) (hk : ScalarOn M univ k)
    (hs : tsupport f ⊆ (Sobolev.chart o).source) :
    (∫ x, f x * laplacian G k x + d f x (gradient G k x) ∂V.measure.μ) = 0 := by
  let := hc.1
  let Y := gradient G k
  have hy := gradient_smooth G hk
  let q := current V o Y f
  have ho := isOpen_extChartAt_source (I := M.model) o
  have hq (i) : SymbolRules.SupportedIn o (tsupport f) (q i) := by
    refine ⟨(isClosed_tsupport _).isCompact,hs,?_,?_⟩
    · intro x hx
      have h := coframe_smooth (x := o) i _ ho (Subset.refl _) Y (hy.mono (subset_univ _))
      exact (h.contMDiffAt (ho.mem_nhds (hs hx))).mul
        (((rho_smooth V.density o).contMDiffAt (ho.mem_nhds (hs hx))).mul
        (hf.contMDiffAt univ_mem))
    · intro x _ hx
      simp [q,current,image_eq_zero_of_notMem_tsupport hx]
  let p := fun i => SymbolRules.part o i (q i)
  have H : Continuous (fun x => f x * laplacian G k x + d f x (gradient G k x)) :=
    ((cont hf).mul (cont (lapSmooth G hk))).add (cont (directional_smooth isOpen_univ hf hy))
  refine (chartIntegral hc V o H ?_ (q := fun x => ∑ i, p i x) ?_).trans ?_
  · intro x hx
    have hu := mt (@hs x) hx
    have hzero : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hu
    have hd := hzero.mfderiv_eq
      (I := M.model) (I' := 𝓘(ℝ,ℝ))
    rw [mfderiv_const,ContinuousLinearMap.comp_zero] at hd
    simp only [d,hd,image_eq_zero_of_notMem_tsupport hu,zero_mul]
    exact (zero_add (0 : ℝ))
  · intro x hx
    have he := currentSum hc V o Y hy hf _ ((Sobolev.chart o).map_source hx)
    dsimp only at he
    rw [(Sobolev.chart o).left_inv hx] at he
    exact he.symm
  · rw [SymbolRules.raw_sum hc (p := p) _ (fun i _ => (hq i).derivative hc i)]
    exact Finset.sum_eq_zero fun i _ => (hq i).rawDerivativeZero hc i

lemma green (hc : Closed M) (V : Volume G) (hf : ScalarOn M univ f)
    (hk : ScalarOn M univ k) :
    (∫ x, f x * laplacian G k x ∂V.measure.μ) =
      -(∫ x, G.g x (gradient G f x) (gradient G k x) ∂V.measure.μ) := by
  obtain ⟨n,o,χ,hχ,hs,hu⟩ := cuts hc
  let w (i) := χ i * f
  have hw (i) : ScalarOn M univ (w i) := (hχ i).mul hf
  have hw' (i) : tsupport (w i) ⊆ (Sobolev.chart (o i)).source :=
    Subset.trans (closure_mono (show Function.support (w i) ⊆ Function.support (χ i) from
      fun x hx h0 => hx (by simp [w,h0]))) (hs i)
  have hall (s : Finset (Fin n)) :
      (∫ x, (∑ i ∈ s, w i) x * laplacian G k x +
        d (∑ i ∈ s, w i) x (gradient G k x) ∂V.measure.μ) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,Pi.zero_apply,zero_mul,zero_add]
      change (∫ x, d (fun _ => 0) x (gradient G k x) ∂V.measure.μ) = 0
      simp [d,mfderiv_const]
      exact integral_zero _ ℝ
    | @insert i s hi ih =>
      have hsum : ScalarOn M univ (∑ j ∈ s, w j) := by
        rw [show (∑ j ∈ s, w j) = fun x => ∑ j ∈ s, w j x by ext; simp]
        exact fun x hx => ContMDiffWithinAt.sum fun j _ => hw j x hx
      have H {v : M → ℝ} (hv : ScalarOn M univ v) :
          Integrable (fun x => v x * laplacian G k x + d v x (gradient G k x)) V.measure.μ :=
        cint hc V (((cont hv).mul (cont (lapSmooth G hk))).add
          (cont (directional_smooth isOpen_univ hv (gradient_smooth G hk))))
      rw [Finset.sum_insert hi]
      have e (x) : d (w i + ∑ j ∈ s, w j) x (gradient G k x) =
          d (w i) x (gradient G k x) + d (∑ j ∈ s, w j) x (gradient G k x) :=
        d_add (((hw i).contMDiffAt univ_mem).mdifferentiableAt (by simp))
          ((hsum.contMDiffAt univ_mem).mdifferentiableAt (by simp)) _
      simp only [Pi.add_apply,add_mul,e,add_add_add_comm (w i _ * _) (_ * _) (d (w i) _ _) _]
      rw [integral_add (H (hw i)) (H hsum),localGreen hc V _ (hw i) hk (hw' i),ih,add_zero]
  have eq : (∑ i, w i) = f := by
    funext x
    simp only [Finset.sum_apply,w,Pi.mul_apply,← Finset.sum_mul,hu,one_mul]
  have H := hall Finset.univ
  rw [eq, integral_add (cint hc V ((cont hf).fun_mul (cont (lapSmooth G hk))))
    (cint hc V (cont (directional_smooth isOpen_univ hf (gradient_smooth G hk))))] at H
  simp_rw [gradPair]
  exact eq_neg_of_add_eq_zero_left H

lemma exchange (hc : Closed M) (V : Volume G) (hf : ScalarOn M univ f)
    (hk : ScalarOn M univ k) :
    (∫ x, f x * laplacian G k x ∂V.measure.μ) =
      ∫ x, laplacian G f x * k x ∂V.measure.μ := by
  simp_rw [mul_comm (laplacian G f _) (k _)]
  rw [green hc V hf hk,green hc V hk hf]
  exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => G.symm x _ _))

lemma window (hab : a < b) (hj : J = Icc a b ∨ J = Ico a b) (htj : t ∈ J) :
    Convex ℝ J ∧ J.Nontrivial ∧ J ⊆ Icc a b ∧
    ∃ K : Set ℝ, IsCompact K ∧ Convex ℝ K ∧ K ⊆ J ∧ K ∈ 𝓝[J] t := by
  rcases hj with rfl | rfl
  · exact ⟨convex_Icc _ _, ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩,
      Subset.rfl,_,isCompact_Icc,convex_Icc _ _,Subset.rfl,self_mem_nhdsWithin⟩
  · obtain ⟨c,htc,hcb⟩ := exists_between htj.2
    have hac := htj.1.trans_lt htc
    refine ⟨convex_Ico _ _,⟨a,⟨le_rfl,hab⟩,c,⟨hac.le,hcb⟩,hac.ne⟩,Ico_subset_Icc_self,
      Icc a c,isCompact_Icc,convex_Icc _ _,fun r hr => ⟨hr.1,hr.2.trans_lt hcb⟩,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds htc)] with r hr hr' using ⟨hr.1,hr'⟩

lemma evolving (hc : Closed M) (V : ∀ t, Volume (g t))
    (hab : a < b) (hg : IsFlow g (Icc a b)) (hj : J = Icc a b ∨ J = Ico a b)
    (hu : ConjugateHeat g J u) (hh : Joint J h)
    (hd : ∀ r ∈ J, ∀ x, HasDerivWithinAt (fun s => h s x) (ht r x) J r)
    (htj : t ∈ J) :
    HasDerivWithinAt (fun s => test V u (h s) s)
      (test V u (ht t - laplacian (g t) (h t)) t) J t := by
  obtain ⟨hjc,hn,hs,K,hk,hv,hsub,hm⟩ := window hab hj htj
  have hgj : IsFlow g J := ⟨fun U ho X Y hx hy =>
    (hg.1 U ho X Y hx hy).mono (prod_mono hs (Subset.refl _)),
    fun r hr x v w => (hg.2 r (hs hr) x v w).mono hs⟩
  have htcont : Continuous (ht t) := continuousOn_univ.mp
    ((timeContinuous hjc hn hh hd).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨htj,hx⟩))
  have hf := slice hh htj
  have hk' := slice hu.1 htj
  have A := cint hc (V t) (htcont.fun_mul (cont hk'))
  have B := cint hc (V t) ((cont hf).fun_mul (cont (lapSmooth (g t) hk')))
  have C := cint hc (V t) ((cont (lapSmooth (g t) hf)).fun_mul (cont hk'))
  have H := evolveRaw hc V hgj hjc hn hu hh hd htj hk hv hsub hm
  rw [integral_sub A B,exchange hc (V t) hf hk',← integral_sub A C] at H
  simpa only [test,Pi.sub_apply,sub_mul] using H

lemma fixedTest (hc : Closed M) (V : ∀ t, Volume (g t))
    (hab : a < b) (hg : IsFlow g (Icc a b)) (hj : J = Icc a b ∨ J = Ico a b)
    (hu : ConjugateHeat g J u) (hf : ScalarOn M univ f) (htj : t ∈ J) :
    HasDerivWithinAt (test V u f) (-test V u (laplacian (g t) f) t) J t := by
  have H := evolving hc V hab hg hj hu (fixed hf) (ht := fun _ _ => 0)
    (fun r _ x => (hasDerivAt_const r (f x)).hasDerivWithinAt) htj
  simpa only [test,Pi.sub_apply,zero_sub,neg_mul,integral_neg] using! H

lemma mass (hc : Closed M) (V : ∀ t, Volume (g t))
    (hab : a < b) (hg : IsFlow g (Icc a b)) (hu : ConjugateHeat g (Icc a b) u)
    (hb : (∫ x, u b x ∂(V b).measure.μ) = 1) (htj : t ∈ Icc a b) :
    (∫ x, u t x ∂(V t).measure.μ) = 1 := by
  have hd (r) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun s => ∫ x, u s x ∂(V s).measure.μ) 0 (Icc a b) r := by
    have hn : (Icc a b).Nontrivial :=
      ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩
    have h1 : ScalarOn M univ (fun _ => (1 : ℝ)) := contMDiffOn_const
    have H := evolveRaw hc V hg (convex_Icc _ _) hn hu (fixed h1) (ht := fun _ _ => 0)
      (fun s _ _ => (hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt) hr
      isCompact_Icc (convex_Icc a b) (Subset.refl _) self_mem_nhdsWithin
    have hz := green hc (V r) h1 (slice hu.1 hr)
    have he (x : M) : (g r).g x (gradient (g r) (fun _ => 1) x) (gradient (g r) (u r) x) = 0 := by
      rw [gradPair,d,mfderiv_const]
      rfl
    simp only [he,integral_zero,neg_zero] at hz
    simp only [zero_mul,zero_sub,integral_neg,hz,neg_zero] at H
    simpa only [test,one_mul] using H
  have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) hd (C := 0) (fun _ _ => by simp) (right_mem_Icc.mpr hab.le) htj
  simpa [hb,sub_eq_zero] using H

theorem duality : result := by
  intro M hc _ g a b hab hg V _
  refine ⟨?_,?_,fun u hu hb t ht => mass hc V hab hg hu hb ht⟩
  · intro J hj u hu
    exact ⟨fun h ht hh hd t htj => evolving hc V hab hg hj hu hh hd htj,
      fun f hf t htj => fixedTest hc V hab hg hj hu hf htj⟩
  · intro f hf
    let := hc.1
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (lapJoint (convex_Icc a b) hg.1 (fixed hf)).continuousOn
    exact ⟨C,fun t ht x => hC (t,x) ⟨Ico_subset_Icc_self ht,mem_univ _⟩⟩

end IndexGeometry.GEO12.KernelDuality
