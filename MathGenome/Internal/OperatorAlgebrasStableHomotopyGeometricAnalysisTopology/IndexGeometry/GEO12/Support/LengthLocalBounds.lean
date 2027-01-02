import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthLocalBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthGrowth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum

noncomputable section
open scoped Manifold ContDiff Topology
open Set Metric Filter MeasureTheory
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthFirst
namespace IndexGeometry.GEO12.LengthLocalBounds

variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T : ℝ} {p a : M}

private theorem patch (h : Closed M) {u : Model M}
    (hu : u ∈ (extChartAt M.model a).target)
    (hp : (extChartAt M.model a).symm u ∈ connectedComponent p) :
    let e := extChartAt M.model a
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall u ρ ⊆ interior e.target ∧
      IsCompact (e.symm '' closedBall u ρ) ∧
      e.symm '' closedBall u ρ ⊆ e.source ∧
      e.symm u ∈ interior (e.symm '' closedBall u ρ) ∧
      ∀ w ∈ closedBall u ρ, e.symm w ∈ connectedComponent p := by
  let e := extChartAt M.model a
  have hs : e.symm u ∈ e.source := e.map_target hu
  have hi : M.model.IsInteriorPoint (e.symm u) := by
    apply (M.model.isInteriorPoint_or_isBoundaryPoint _).resolve_right
    change e.symm u ∉ M.model.boundary M
    simp [h.2]
  have ht : e (e.symm u) ∈ interior e.target :=
    (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) (by simpa only [e, extChartAt_source] using hs)).mp hi
  rw [e.right_inv hu] at ht
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp
    (isOpen_interior.mem_nhds ht)
  obtain ⟨ρ,hρ,hlt⟩ := exists_between hr
  have hB := (closedBall_subset_ball hlt (x := u)).trans hrB
  have hcont : ContinuousOn e.symm (closedBall u ρ) :=
    (continuousOn_extChartAt_symm a).mono (hB.trans interior_subset)
  refine ⟨ρ,hρ,hB,(isCompact_closedBall _ _).image_of_continuousOn hcont,
    image_subset_iff.mpr (fun _ hw => e.map_target (interior_subset (hB hw))),?_,?_⟩
  · apply mem_interior_iff_mem_nhds.mpr
    have he : ContinuousAt e (e.symm u) := continuousAt_extChartAt' hs
    have hb : closedBall u ρ ∈ 𝓝 (e (e.symm u)) := by
      rw [e.right_inv hu]
      exact closedBall_mem_nhds _ hρ
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hs, he hb] with x hx hx'
    exact ⟨e x,hx',e.left_inv hx⟩
  · rw [connectedComponent_eq hp]
    have hc := (convex_closedBall u ρ).isPreconnected.image e.symm hcont
    exact fun w hw => hc.subset_connectedComponent
      (mem_image_of_mem _ (mem_closedBall_self hρ.le)) (mem_image_of_mem _ hw)

open ActionMinimum LengthGrowth

/-- Integrate the speed of a line segment in coordinates, using only
interior parameters when computing the chart derivative. -/
private theorem segment_bound {u w : Model M} {ρ s A : ℝ}
    (hg : IsFlow g (Ico 0 T)) (hs : s ∈ Ico 0 T)
    (hρ : 0 < ρ) (hw : w ∈ closedBall u ρ)
    (ht : closedBall u ρ ⊆ (extChartAt M.model a).target)
    (hA : 0 < A)
    (H : ∀ y ∈ (extChartAt M.model a).symm '' closedBall u ρ, ∀ v : Model M,
      coordQuad (g s) a y v ≤ A * ‖v‖^2) :
    let e := extChartAt M.model a
    (distance (g s) (e.symm u) (e.symm w)).toReal ≤ Real.sqrt (A * ρ^2) := by
  let e := extChartAt M.model a
  let q := fun r : ℝ => u + r • (w-u)
  let γ := e.symm ∘ q
  let J := Icc (0:ℝ) 1
  have hq : MapsTo q J (closedBall u ρ) := by
    intro r hr
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hw
  have hsm : ContDiff ℝ ∞ q :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ γ J :=
    (contMDiffOn_extChartAt_symm a).comp hsm.contMDiff.contMDiffOn (fun _ hr => ht (hq hr))
  have hv : ContinuousOn (fun r => speedSq (g s) γ J r) J :=
    continuous_speedSq hg.1 (u := fun _ => s) continuousOn_const (fun _ _ => hs)
      hc (uniqueDiffOn_Icc zero_lt_one)
  have h0 : γ 0 = e.symm u := by simp [γ,q]
  have h1 : γ 1 = e.symm w := by simp [γ,q]
  change (distance (g s) (e.symm u) (e.symm w)).toReal ≤ _
  rw [← h0, ← h1]
  refine (subpath_bound (g s) hc zero_le_one subset_rfl hv).trans ?_
  calc
    _ ≤ ∫ _r in (0:ℝ)..1, Real.sqrt (A * ρ^2) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (hv.sqrt.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        intervalIntegrable_const ?_
      intro r hr
      have hn : J ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have hm := hq (Ioo_subset_Icc_self hr)
      have ha : γ r ∈ e.source := e.map_target (ht hm)
      have he : e ∘ γ =ᶠ[𝓝 r] q := by
        filter_upwards [hn] with t ht'
        exact e.right_inv (ht (hq ht'))
      have hd : deriv q r = w-u := by
        simpa only [one_smul] using
          (((hasDerivAt_id' r).smul_const (w-u)).const_add u).deriv
      apply Real.sqrt_le_sqrt
      unfold speedSq
      rw [← coordQuad_components _ ha, velocity_components hn hc.continuousOn ha,
        he.deriv_eq, hd]
      rw [mem_closedBall, dist_eq_norm] at hw
      exact (H _ (mem_image_of_mem e.symm hm) _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hA.le)
    _ = _ := by simp

private theorem from_quadratic {D δ r τ k L v : ℝ}
    (hδ : 0 < δ) (hτ : δ ≤ τ) (hr : 0 ≤ r) (hrD : r ≤ D)
    (hk : 0 < k) (hL : 0 < L)
    (hv : k * (r^2 / τ) - L ≤ v ∧ v ≤ L * (1 + r^2 / τ)) :
    |v| ≤ L * (1 + D^2 / δ) := by
  have ht := hδ.trans_le hτ
  have hq : r^2 / τ ≤ D^2 / δ :=
    div_le_div₀ (sq_nonneg D) (pow_le_pow_left₀ hr hrD 2) hδ hτ
  refine abs_le.mpr ⟨?_,hv.2.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hq _) hL.le)⟩
  have h₁ : 0 ≤ k * (r^2 / τ) := by positivity
  have h₂ : 0 ≤ L * (D^2 / δ) := by positivity
  linarith only [hv.1,h₁,h₂]

theorem localBounds : Specs.IndexGeometry.GEO12.LengthLocalBounds.localBounds := by
  intro M g T C h hT hg hC p a c hc z hz
  let e := extChartAt M.model a
  have hz₁ : z.1 ∈ Ioo 0 c := hz.1
  have hx : e.symm z.2 ∈ connectedComponent p := hz.2.2
  obtain ⟨d,hd,hdz⟩ := exists_between hz₁.1
  obtain ⟨f,hzf,hf⟩ := exists_between hz₁.2
  obtain ⟨ρ,hρ,hB,hK,hS,hint,hcomp⟩ := patch (a := a) h hz.2.1 hx
  have hsub : Icc d f ⊆ Ico 0 T :=
    fun _ hs => ⟨hd.le.trans hs.1,hs.2.trans_lt (hf.trans hc.2)⟩
  obtain ⟨A,hA,H⟩ := coordQuad_bounds hg.1 isCompact_Icc hsub hK hS
  obtain ⟨_,_,hdec⟩ := distanceDecrease M g T C h hT hg hC
  obtain ⟨_,hlip⟩ := (hdec p _ hx).2.1 f
    ⟨(hz₁.1.trans hzf).le,hf.trans hc.2⟩
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image hlip.continuousOn
  let D := R + Real.sqrt (A * ρ^2)
  obtain ⟨k,L,hk,hL,hq⟩ := quadraticBounds M g T C h hT hg hC
  have hδ := sub_pos.mpr hf
  refine ⟨d,f,ρ,L * (1 + D^2 / (c-f)),hd,hdz,hzf,hf,hρ,by positivity,
    hB,hK,hS,hint,hcomp,?_⟩
  rintro b hb ⟨s,w⟩ ⟨hs,hw⟩
  have hs' : s ∈ Icc d f := hs
  have ht := hsub hs'
  have hdom : RegularDomain T b p s (e.symm w) :=
    ⟨ht.1,(hs'.2.trans_lt hf).trans_le hb.1,hb.2,hcomp w hw⟩
  have hfin := distance_finite h hg ht hx
  have hfin' := distance_finite h hg ht (show e.symm w ∈ connectedComponent (e.symm z.2) by
    rw [← connectedComponent_eq hx]
    exact hcomp w hw)
  have hdist : (distance (g s) p (e.symm w)).toReal ≤ D := by
    have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,hfin'⟩)
      (distance_triangle (g s) p (e.symm z.2) (e.symm w))
    rw [ENNReal.toReal_add hfin hfin'] at htri
    exact htri.trans (add_le_add
      (hR (mem_image_of_mem _ (show s ∈ Icc 0 f from ⟨ht.1,hs'.2⟩)))
      (segment_bound (a := a) hg ht hρ hw (hB.trans interior_subset) hA
        (fun y hy v => (H s hs' y hy v).1)))
  exact from_quadratic hδ (sub_le_sub hb.1 hs'.2) ENNReal.toReal_nonneg hdist
    hk hL (hq b p s _ hdom)

end IndexGeometry.GEO12.LengthLocalBounds
