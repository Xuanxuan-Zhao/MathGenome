import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryLocalizedHeat
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold Topology ContDiff
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthFirst
open IndexGeometry.GEO12.OrdinaryDensity
namespace IndexGeometry.GEO12.OrdinaryLocalizedHeat
variable {M : Manifold}
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

-- A larger plateau supplies a single integrable majorant for all sufficiently small collars.
private lemma slab {X : Type} [MeasurableSpace X] (μ : Measure (ℝ × X))
    (F : ℝ × X → ℝ) {s r b : ℝ} (hs : 0 < s) (hr : s < r) (hb : r < b)
    (H : ∀ u : ℝ → ℝ, ContDiff ℝ 1 u → (∀ t, 0 ≤ u t) → HasCompactSupport u →
      tsupport u ⊆ Ioo 0 b →
      Integrable (fun z => u z.1 * F z) μ ∧ 0 ≤ ∫ z, u z.1 * F z ∂μ) :
    IntegrableOn F (Prod.fst ⁻¹' Icc s r) μ ∧ 0 ≤ ∫ z in Prod.fst ⁻¹' Icc s r, F z ∂μ := by
  let c := (s+r)/2
  let d := (r-s)/2
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hs (sub_pos.mpr hb))
  let P : ContDiffBump c := ⟨d+δ/2,d+δ,by linarith,by linarith⟩
  have sub (u : ContDiffBump c) (hu : u.rOut ≤ d+δ) : tsupport u ⊆ Ioo 0 b := by
    rw [u.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ'
    unfold c at ht
    unfold d at hu
    constructor <;> linarith
  have hi := (H P P.contDiff P.nonneg' P.hasCompactSupport (sub P le_rfl)).1
  let S : Set (ℝ × X) := Prod.fst ⁻¹' Icc s r
  have hm : MeasurableSet S := measurable_fst measurableSet_Icc
  have mem (z : ℝ × X) : z ∈ S ↔ dist z.1 c ≤ d := by
    rw [Real.dist_eq, abs_le]
    change s ≤ z.1 ∧ z.1 ≤ r ↔ _
    unfold c d
    constructor <;> intro h <;> constructor <;> linarith
  have hI : IntegrableOn F S μ := by
    refine hi.integrableOn.congr_fun (fun z hz => ?_) hm
    have hh := (mem z).mp hz
    dsimp only
    rw [P.one_of_mem_closedBall (show dist z.1 c ≤ d+δ/2 by linarith), one_mul]
  refine ⟨hI, ?_⟩
  rw [← integral_indicator hm]
  let u := fun ε : ℝ => if h : 0 < ε then
    (⟨d,d+ε,hd,by linarith⟩ : ContDiffBump c) else P
  let G := fun ε (z : ℝ × X) => u ε z.1 * F z
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), (u ε).rIn = d ∧ (u ε).rOut = d+ε ∧ ε < δ/2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (half_pos hδ))]
      with ε h h'
    simp [u,show 0 < ε from h,h']
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (G ε) μ ∧ 0 ≤ ∫ z, G ε z ∂μ := by
    filter_upwards [he] with ε h
    exact H _ (u ε).contDiff (u ε).nonneg' (u ε).hasCompactSupport (sub _ (by linarith))
  apply ge_of_tendsto _ (hh.mono fun _ h => h.2)
  refine tendsto_integral_filter_of_dominated_convergence (F := G)
    (fun z => ‖P z.1 * F z‖) (hh.mono fun _ h => h.1.aestronglyMeasurable) ?_ hi.norm ?_
  · filter_upwards [he] with ε h
    filter_upwards with z
    unfold G
    by_cases hz : (u ε).rOut ≤ dist z.1 c
    · rw [(u ε).zero_of_le_dist hz, zero_mul, norm_zero]; exact norm_nonneg _
    rw [P.one_of_mem_closedBall (show dist z.1 c ≤ d+δ/2 by linarith), one_mul,
      norm_mul,Real.norm_of_nonneg (u ε).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (u ε).le_one
  filter_upwards with z
  apply tendsto_const_nhds.congr'
  by_cases hz : z ∈ S
  · filter_upwards [he] with ε h
    have hmem : dist z.1 c ≤ (u ε).rIn := h.1.symm ▸ (mem z).mp hz
    simp [G,indicator_of_mem hz,(u ε).one_of_mem_closedBall hmem]
  have ht := sub_pos.mpr (lt_of_not_ge (mt (mem z).mpr hz))
  filter_upwards [he,nhdsWithin_le_nhds (gt_mem_nhds ht)] with ε h h'
  change ε < dist z.1 c - d at h'
  simp [G,indicator_of_notMem hz,(u ε).zero_of_le_dist (show (u ε).rOut ≤ dist z.1 c by linarith)]

-- The zero extension has support inside the product of two compact sets in the chart.
private lemma test_mul (h : Closed M) {p a : M} {b : ℝ} {χ : M → ℝ}
    (hc : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ χ) (hn : ∀ x, 0 ≤ χ x)
    (hk : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ (extChartAt M.model a).source ∩ connectedComponent p)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hp : ∀ t, 0 ≤ u t) (hku : HasCompactSupport u)
    (hs : tsupport u ⊆ Ioo 0 b) : Test b p a (fun t x => u t * χ x) := by
  let e := extChartAt M.model a
  let K := tsupport u ×ˢ (e '' tsupport χ)
  have hK : IsCompact K := IsCompact.prod hku
    (IsCompact.image_of_continuousOn hk ((continuousOn_extChartAt a).mono
      (fun _ hx => (hsub hx).1)))
  have H : Function.support ((region p a b).indicator
      (chartPull a (fun t x => u t * χ x))) ⊆ K := by
    intro z hz
    by_cases hm : z ∈ region p a b
    · rw [Function.mem_support,indicator_of_mem hm] at hz
      obtain ⟨ht,hx⟩ := mul_ne_zero_iff.mp hz
      exact ⟨subset_tsupport u ht,e.symm z.2,subset_tsupport χ hx,e.right_inv hm.2.1⟩
    exact (hz (indicator_of_notMem hm _)).elim
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK H,
    (closure_minimal H hK.isClosed).trans ?_,?_,fun z _ => mul_nonneg (hp _) (hn _)⟩
  · rintro z ⟨ht,x,hx,he⟩
    refine ⟨hs ht,?_,?_⟩
    · rw [← he]; exact e.map_source (hsub hx).1
    change e.symm z.2 ∈ connectedComponent p
    rw [← he,e.left_inv (hsub hx).1]
    exact (hsub hx).2
  intro z hz
  have hs' := e.map_target hz.2.1
  have hi : M.model.IsInteriorPoint (e.symm z.2) := by
    apply (M.model.isInteriorPoint_or_isBoundaryPoint _).resolve_right
    change e.symm z.2 ∉ M.model.boundary M
    simp [h.2]
  have ht : e (e.symm z.2) ∈ interior e.target :=
    (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) (by simpa only [e, extChartAt_source] using hs')).mp hi
  rw [e.right_inv hz.2.1] at ht
  have hx : ContDiffAt ℝ 1 (χ ∘ e.symm) z.2 :=
    (contMDiffAt_iff_contDiffAt.mp ((hc.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm a)).contMDiffAt
        (mem_interior_iff_mem_nhds.mp ht))).of_le (by simp)
  have H' : ContDiffAt ℝ 1 (chartPull a (fun t x => u t * χ x)) z :=
    (hu.contDiffAt.comp z contDiffAt_fst).mul (hx.comp z contDiffAt_snd)
  obtain ⟨L,U,hU,hL⟩ := H'.exists_lipschitzOnWith
  exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩

private lemma gramRoot_slice (k : RiemannianMetric M) (a : M) :
    ContinuousOn (gramRoot k a) (extChartAt M.model a).source := by
  have hf (i) : VectorFieldOn M (extChartAt M.model a).source (coordField a i) :=
    Transport.Native.extend_smooth a _
  unfold gramRoot
  apply ContinuousOn.sqrt
  simp only [Matrix.det_apply',Matrix.of_apply]
  exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun i _ =>
      (k.smooth _ (isOpen_extChartAt_source a) _ _ (hf _) (hf _)).continuousOn)

private lemma finite_base (h : Closed M) {k : RiemannianMetric M} (V : Volume k) (rho_chart : ∀ a x : M, x ∈ (extChartAt M.model a).source → Sobolev.rho V.density a x = gramRoot k a x) :
    IsFiniteMeasure V.measure.μ := by
  let : CompactSpace M := h.1
  have hloc : IsLocallyFiniteMeasure V.measure.μ := by
    constructor
    intro a
    let e := extChartAt M.model a
    have hs : IsOpen e.source := isOpen_extChartAt_source a
    obtain ⟨K,hK,hsub,hc⟩ := local_compact_nhds (hs.mem_nhds (mem_extChartAt_source a))
    have hk := hc.image_of_continuousOn ((continuousOn_extChartAt a).mono hsub)
    have he : e '' K ⊆ e.target := fun _ ⟨x,hx,hx'⟩ => hx' ▸ e.map_source (hsub hx)
    have hm := (continuousOn_extChartAt (I := M.model) a).aemeasurable
      (μ := V.measure.μ) hs.measurableSet
    have hi : IntegrableOn (fun y => gramRoot k a (e.symm y)) (e '' K) :=
      (((gramRoot_slice k a).comp (continuousOn_extChartAt_symm a)
        e.mapsTo_symm).mono he).integrableOn_compact hk
    have hn : (∫⁻ y in e '' K, ENNReal.ofReal (gramRoot k a (e.symm y))) < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
        (Eventually.of_forall fun _ => Real.sqrt_nonneg _)).mpr hi
    refine ⟨K,hK,?_⟩
    have hle : V.measure.μ K ≤ Measure.map e (V.measure.μ.restrict e.source) (e '' K) := by
      rw [Measure.map_apply_of_aemeasurable hm hk.measurableSet,
        Measure.restrict_apply' hs.measurableSet]
      exact measure_mono (subset_inter (subset_preimage_image _ _) hsub)
    apply hle.trans_lt
    rw [V.measure.formula a, withDensity_apply _ hk.measurableSet,
      Measure.restrict_restrict_of_subset he]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hn
    filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
    exact congrArg ENNReal.ofReal (rho_chart a _ (e.map_target (he hy)))
  exact CompactSpace.isFiniteMeasure

private def patch (p a : M) :=
  (extChartAt M.model a).target ∩ (extChartAt M.model a).symm ⁻¹' connectedComponent p

-- Restrict the chart formula to the base component before taking the product with time.
private lemma transfer {k : RiemannianMetric M} (V : Volume k) [IsFiniteMeasure V.measure.μ]
    (ρ : ∀ a x : M, x ∈ (extChartAt M.model a).source →
      Sobolev.rho V.density a x = gramRoot k a x)
    (a p : M) (s r : ℝ) (F : ℝ × M → ℝ) (G : ℝ × Model M → ℝ)
    (zero : ∀ z, z.2 ∉ (extChartAt M.model a).source → F z = 0)
    (eq : ∀ z : ℝ × Model M, z.2 ∈ (extChartAt M.model a).target →
      gramRoot k a ((extChartAt M.model a).symm z.2) *
        F (z.1,(extChartAt M.model a).symm z.2) = G z)
    (hi : IntegrableOn G (Icc s r ×ˢ patch p a))
    (hn : 0 ≤ ∫ z in Icc s r ×ˢ patch p a, G z) :
    IntegrableOn F (Icc s r ×ˢ connectedComponent p) (volume.prod V.measure.μ) ∧
      0 ≤ ∫ z in Icc s r ×ˢ connectedComponent p, F z ∂volume.prod V.measure.μ := by
  let e := extChartAt M.model a
  let U := e.source ∩ connectedComponent p
  let W := patch p a
  have hs : MeasurableSet e.source := (isOpen_extChartAt_source a).measurableSet
  have ht : MeasurableSet e.target := by
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have hw : MeasurableSet W := by
    obtain ⟨u,hu,he⟩ := continuousOn_iff_isClosed.mp
      (continuousOn_extChartAt_symm (I := M.model) a) (connectedComponent p)
      isClosed_connectedComponent
    unfold W patch
    rw [inter_comm,he]
    exact hu.measurableSet.inter ht
  have sub : W ⊆ e.target := inter_subset_left
  let ν := V.measure.μ
  let w := fun y => ENNReal.ofReal (gramRoot k a (e.symm y))
  have hm := (continuousOn_extChartAt (I := M.model) a).aemeasurable (μ := ν) hs
  have hw' : AEMeasurable w (volume.restrict W) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (((gramRoot_slice k a).comp (continuousOn_extChartAt_symm a) e.mapsTo_symm).mono sub)).aemeasurable hw
  have map : Measure.map e (ν.restrict U) = (volume.restrict W).withDensity w := by
    have he : e ⁻¹' W ∩ e.source = U := by
      ext x
      by_cases hx : x ∈ e.source
      · change ((e x ∈ e.target ∧ e.symm (e x) ∈ connectedComponent p) ∧ x ∈ e.source) ↔ _
        simp [e.left_inv hx,e.map_source hx,U,hx]
      simp [U,hx]
    have H := Measure.restrict_map_of_aemeasurable hm hw
    rw [Measure.restrict_restrict' hs,he] at H
    rw [← H,show Measure.map e (ν.restrict e.source) = _ from V.measure.formula a,
      restrict_withDensity hw,Measure.restrict_restrict_of_subset sub]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hw] with y hy
    exact congrArg ENNReal.ofReal (ρ a _ (e.map_target (sub hy)))
  let timeVol := (volume : Measure ℝ).restrict (Icc s r)
  let L := timeVol.prod (ν.restrict U)
  let N := timeVol.prod (volume.restrict W)
  let A := Prod.map (id : ℝ → ℝ) e
  let B := F ∘ Prod.map (id : ℝ → ℝ) e.symm
  have hu := hm.mono_measure (Measure.restrict_mono (show U ⊆ e.source from inter_subset_left) le_rfl)
  have ha : AEMeasurable A L := aemeasurable_id.prodMap hu
  have ma : Measure.map A L = N.withDensity (fun z => w z.2) := by
    unfold A L N
    rw [← Measure.map_prod_map_of_aemeasurable _ _ aemeasurable_id hu,
      Measure.map_id,map,prod_withDensity_right₀ hw']
  have heq : (fun z => (w z.2).toReal • B z) =ᵐ[N] G := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hw)] with z hz
    unfold w
    rw [ENNReal.toReal_ofReal (show 0 ≤ gramRoot k a (e.symm z.2) from Real.sqrt_nonneg _),smul_eq_mul]
    exact eq z (sub hz)
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi hn
  have hb : Integrable B (Measure.map A L) := by
    rw [ma,integrable_withDensity_iff_integrable_smul₀' hw'.comp_snd
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact hi.congr heq.symm
  have hcomp : B ∘ A =ᵐ[L] F := by
    have hU : MeasurableSet U := hs.inter isClosed_connectedComponent.measurableSet
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU)] with z hz
    change F (z.1,e.symm (e z.2)) = F z
    rw [e.left_inv hz.1]
  have hpos : 0 ≤ ∫ z, F z ∂L := by
    rw [← integral_congr_ae hcomp]
    simp only [Function.comp_apply]
    rw [← integral_map ha hb.aestronglyMeasurable,ma,
      integral_withDensity_eq_integral_toReal_smul₀ hw'.comp_snd
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),integral_congr_ae heq]
    exact hn
  let D : Set (ℝ × M) := Prod.snd ⁻¹' e.source
  have hL : ((volume.prod V.measure.μ).restrict (Icc s r ×ˢ connectedComponent p)).restrict D = L := by
    rw [Measure.restrict_restrict (measurable_snd hs)]
    have hd : D ∩ (Icc s r ×ˢ connectedComponent p) = Icc s r ×ˢ U := by
      ext z
      simp only [D,U,mem_preimage,mem_inter_iff,mem_prod]
      tauto
    rw [hd,← Measure.prod_restrict]
  unfold IntegrableOn
  constructor
  · apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := D) _ zero
    unfold IntegrableOn
    rw [hL]
    exact (hb.comp_aemeasurable ha).congr hcomp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) zero,hL]
  exact hpos

private lemma dzero {χ : M → ℝ} {x : M} (hx : x ∉ tsupport χ) (v : Tangent M x) :
    d χ x v = 0 := by
  have he : χ =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  unfold d
  rw [he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, ℝ)),mfderiv_const]
  simp
  rfl

theorem localized : Specs.IndexGeometry.GEO12.OrdinaryLocalizedHeat.localized := by
  intro M g T C h _ _ _ b p _ V hq hρ heat
  unfold LocalResidual
  intro v s r hs hr hb a χ hc hn hk hsub F
  let e := extChartAt M.model a
  let R := fun t x => (deriv (fun u => v u x) t - scalar (g t) x * v t x) * χ x -
    d χ x (gradient (g t) (v t) x)
  let G := fun z : ℝ × Model M => chartPull a R z * weight g a z
  have H := slab (volume.restrict (region p a b)) G hs hr hb (by
    intro u hu hp hku hus
    have H := heat a _ (test_mul h hc hn hk hsub hu hp hku hus)
    have hd (t : ℝ) (x : M) (w : Tangent M x) :
        d (fun y => u t * χ y) x w = u t * d χ x w := by
      change mfderiv M.model 𝓘(ℝ, ℝ) (u t • χ) x w = _
      rw [const_smul_mfderiv (hc.mdifferentiable (by simp) x)]
      rfl
    have he : (fun z => u z.1 * G z) =
        (fun z => chartPull a (fun t x =>
          (deriv (fun s => v s x) t - scalar (g t) x * v t x) * (u t * χ x) -
            d (fun y => u t * χ y) x (gradient (g t) (v t) x)) z * weight g a z) := by
      funext z
      unfold G chartPull R
      dsimp only
      rw [hd]
      ring
    rw [he]
    exact H)
  have he : Prod.fst ⁻¹' Icc s r ∩ region p a b = Icc s r ×ˢ patch p a := by
    ext z
    exact ⟨fun hz => ⟨hz.1,hz.2.2⟩,fun hz =>
      ⟨hz.1,⟨hs.trans_le hz.1.1,lt_of_le_of_lt hz.1.2 hb⟩,hz.2⟩⟩
  unfold IntegrableOn at H
  rw [Measure.restrict_restrict (measurable_fst measurableSet_Icc),he] at H
  letI := finite_base h (V b) hρ
  refine transfer (V b) hρ a p s r F G ?_ ?_ H.1 H.2
  · intro z hz
    have hx : z.2 ∉ tsupport χ := fun hm => hz (hsub hm).1
    simp only [F,image_eq_zero_of_notMem_tsupport hx,dzero hx,mul_zero,sub_zero,zero_mul]
  intro z hz
  have hx := e.map_target hz
  change gramRoot (g b) a (e.symm z.2) *
    (R z.1 (e.symm z.2) * ratio g b z.1 (e.symm z.2)) =
      R z.1 (e.symm z.2) * gramRoot (g z.1) a (e.symm z.2)
  rw [(hq z.1 a _ hx).2,mul_left_comm,mul_div_cancel₀ _ (hq b a _ hx).1.ne']

end IndexGeometry.GEO12.OrdinaryLocalizedHeat
