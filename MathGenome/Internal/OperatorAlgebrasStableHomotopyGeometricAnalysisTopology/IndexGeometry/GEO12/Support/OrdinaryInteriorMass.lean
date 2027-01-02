import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthFirst
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthLocalBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricVariation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryInteriorMass
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
noncomputable section
open scoped Manifold Topology ContDiff
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthFirst
open IndexGeometry.GEO12.OrdinaryLocalizedHeat IndexGeometry.GEO12.OrdinaryDensity

namespace IndexGeometry.GEO12.OrdinaryInteriorMass
variable {M : Manifold}
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

private lemma sum_d {ι : Type} (χ : ι → M → ℝ)
    (smooth : ∀ i, ContMDiff M.model 𝓘(ℝ, ℝ) ∞ (χ i))
    (S : Finset ι) (x : M) (w : Tangent M x) :
    MDifferentiableAt M.model 𝓘(ℝ, ℝ) (∑ i ∈ S, χ i) x ∧
    d (∑ i ∈ S, χ i) x w = ∑ i ∈ S, d (χ i) x w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    change MDifferentiableAt _ _ (fun _ => (0 : ℝ)) x ∧
      mfderiv M.model 𝓘(ℝ, ℝ) (fun _ => (0 : ℝ)) x w = 0
    exact ⟨mdifferentiableAt_const, by rw [mfderiv_const]; rfl⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih.2]
    have hi' := (smooth i).mdifferentiable (by simp) x
    refine ⟨hi'.add ih.1, ?_⟩
    unfold d
    rw [mfderiv_add hi' ih.1]
    rfl

/-- On the open component the partition identity holds in a neighborhood,
so its differential vanishes on every tangent vector. -/
private lemma partition (h : Closed M) (p : M) (ho : IsOpen (connectedComponent p)) :
    ∃ (S : Finset M) (χ : S → M → ℝ),
    (∀ i, ContMDiff M.model 𝓘(ℝ, ℝ) ∞ (χ i) ∧ (∀ x, 0 ≤ χ i x) ∧
      tsupport (χ i) ⊆ (extChartAt M.model i.val).source ∩ connectedComponent p) ∧
    ∀ x ∈ connectedComponent p, (∑ i, χ i x) = 1 ∧ ∀ w : Tangent M x,
      (∑ i, d (χ i) x w) = 0 := by
  classical
  let : CompactSpace M := h.1
  let U := fun a : M => (extChartAt M.model a).source ∩ connectedComponent p
  have hu : ∀ a, IsOpen (U a) := fun a => (isOpen_extChartAt_source a).inter ho
  have hc : connectedComponent p ⊆ ⋃ a, U a := fun x hx =>
    mem_iUnion.mpr ⟨x,mem_extChartAt_source x,hx⟩
  obtain ⟨S,hS⟩ := isClosed_connectedComponent.isCompact.elim_finite_subcover U hu hc
  have hc' : connectedComponent p ⊆ ⋃ i : S, U i.val := by
    intro x hx
    obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hx'⟩
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model
    isClosed_connectedComponent (fun i : S => U i.val) (fun i => hu i.val) hc'
  let χ : S → M → ℝ := fun i => f i
  have hone : ∀ x ∈ connectedComponent p, (∑ i, χ i x) = 1 := fun x hx =>
    (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one hx)
  refine ⟨S,χ,fun i => ⟨(f i).contMDiff, f.nonneg i, hf i⟩, fun x hx => ⟨hone x hx, ?_⟩⟩
  intro w
  have he : (∑ i, χ i) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [Finset.sum_apply]
    exact hone y hy
  rw [← (sum_d χ (fun i => (f i).contMDiff) Finset.univ x w).2]
  unfold d
  rw [he.mfderiv_eq, mfderiv_const]
  rw [ContinuousLinearMap.comp_apply, zero_apply, map_zero]
  rfl

variable {g : ℝ → RiemannianMetric M} {T C b s r : ℝ} {p : M} {V : ∀ t, Volume (g t)}

/-- Sum before applying Fubini. Each chart residual is integrable as a whole. -/
private lemma slab (h : Closed M) (ho : IsOpen (connectedComponent p))
    (hl : LocalResidual g V b p) (hs : 0 < s) (hsr : s < r) (hr : r < b) :
    let v := fun t => density (b-t) (ordinary g b p t)
    let G := fun z : ℝ × M =>
      (deriv (fun u => v u z.2) z.1 - scalar (g z.1) z.2 * v z.1 z.2) * ratio g b z.1 z.2
    let μ := (volume.prod (V b).measure.μ).restrict (Icc s r ×ˢ connectedComponent p)
    Integrable G μ ∧ 0 ≤ ∫ z, G z ∂μ := by
  classical
  intro v G μ
  let : CompactSpace M := h.1
  obtain ⟨S,χ,hχ,h1⟩ := partition h p ho
  let F := fun (i : S) (z : ℝ × M) =>
    ((deriv (fun u => v u z.2) z.1 - scalar (g z.1) z.2 * v z.1 z.2) * χ i z.2 -
      d (χ i) z.2 (gradient (g z.1) (v z.1) z.2)) * ratio g b z.1 z.2
  have hf : ∀ i, Integrable (F i) μ ∧ 0 ≤ ∫ z, F i z ∂μ := fun i =>
    hl s r hs hsr hr i.val (χ i) (hχ i).1 (hχ i).2.1
      (HasCompactSupport.of_compactSpace _) (hχ i).2.2
  have he : (fun z => ∑ i, F i z) =ᵐ[μ] G := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod
      isClosed_connectedComponent.measurableSet)] with z hz
    dsimp only [F,G]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (h1 z.2 hz.2).1, (h1 z.2 hz.2).2, mul_one, sub_zero]
  have hi : ∀ i ∈ Finset.univ, Integrable (F i) μ := fun i _ => (hf i).1
  refine ⟨(integrable_finsetSum _ hi).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_finsetSum _ hi]
  exact Finset.sum_nonneg fun i _ => (hf i).2

/-- Restrict the local chart estimates to the line through a fixed spatial point. -/
private lemma density_ac (lip : Specs.IndexGeometry.GEO12.LengthFirst.localUniform)
    (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T)) (hC : TypeIBound g T C)
    (hb : b ∈ Ioo 0 T) (hs : 0 < s) (hsr : s < r) (hr : r < b)
    {x : M} (hx : x ∈ connectedComponent p) :
    AbsolutelyContinuousOnInterval (fun t => density (b-t) (ordinary g b p t) x) s r := by
  let e := extChartAt M.model x
  have he := mem_extChartAt_source (I := M.model) x
  have hi : uIcc s r ⊆ Ioo 0 b := by
    rw [uIcc_of_le hsr.le]
    exact fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hr⟩
  have hl : LocallyLipschitzOn (uIcc s r) (fun t => ordinary g b p t x) := by
    intro t ht
    have hz : (t,e x) ∈ region p x b :=
      ⟨hi ht,e.map_source he,show e.symm (e x) ∈ connectedComponent p by rwa [e.left_inv he]⟩
    obtain ⟨U,hU,K,hK⟩ := lip M g T C h hT hg hC p x b hb (t,e x) hz
    have hj := (LipschitzWith.id (α := ℝ)).prodMk (LipschitzWith.const (e x))
    refine ⟨K * max 1 0,_,mem_nhdsWithin_of_mem_nhds (hj.continuous.continuousAt.preimage_mem_nhds hU),?_⟩
    have H := (hK b ⟨le_rfl,hb.2⟩).comp (hj.lipschitzOnWith (s := (fun y : ℝ => (id y,e x)) ⁻¹' U))
      (mapsTo_preimage _ _)
    simpa only [Function.comp_def, id_eq, pull, e, (extChartAt M.model x).left_inv he] using H
  have hA : ContDiffOn ℝ 1 (fun t => (4 * Real.pi * (b-t)) ^ (-(M.dim : ℝ)/2)) (uIcc s r) := by
    intro t ht
    have hn : 4 * Real.pi * (b-t) ≠ 0 := by
      have := sub_pos.mpr (hi ht).2
      positivity
    exact ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).rpow_const_of_ne hn).contDiffWithinAt
  have hex : ContDiff ℝ 1 (fun y : ℝ => Real.exp (-y)) := contDiff_id.neg.exp
  obtain ⟨K,hK⟩ := (locallyLipschitzOn_iff_restrict.mpr
    (hex.locallyLipschitz.comp hl.restrict) :
      LocallyLipschitzOn (uIcc s r) (fun t => Real.exp (-ordinary g b p t x))).exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hA.absolutelyContinuousOnInterval.fun_mul hK.absolutelyContinuousOnInterval

private lemma ratio_ac (flow : Specs.IndexGeometry.GEO12.MetricVariation.scalarFlow)
    (hg : IsFlow g (Ico 0 T)) (hb : b ∈ Ioo 0 T)
    (hd : ∀ t ∈ Ioo 0 b, ∀ x, HasDerivAt (fun u => ratio g b u x)
      (-scalar (g t) x * ratio g b t x) t)
    (hs : 0 < s) (hsr : s < r) (hr : r < b) (x : M) :
    AbsolutelyContinuousOnInterval (fun t => ratio g b t x) s r := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le hsr.le, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hsr)]
  have hi : Icc s r ⊆ Ioo 0 b := fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hr⟩
  have hi' : Icc s r ⊆ Ico 0 T := fun t ht => ⟨(hi ht).1.le, (hi ht).2.trans hb.2⟩
  have hc : ContinuousOn (fun t => scalar (g t) x) (Icc s r) :=
    fun t ht => (flow M g _ (convex_Ico _ _) hg t (hi' ht) x).continuousWithinAt.mono hi'
  have hf : DifferentiableOn ℝ (fun t => ratio g b t x) (Icc s r) :=
    fun t ht => (hd t (hi ht) x).differentiableAt.differentiableWithinAt
  refine ⟨hf, (hc.neg.mul hf.continuousOn).congr ?_⟩
  exact fun t ht => (hd t (hi ht) x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hsr t ht)

private lemma component_open (bounds : Specs.IndexGeometry.GEO12.LengthLocalBounds.localBounds)
    (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T)) (hC : TypeIBound g T C)
    (hb : b ∈ Ioo 0 T) (hs : s ∈ Ioo 0 b) (p : M) :
    IsOpen (connectedComponent p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let e := extChartAt M.model x
  have he := mem_extChartAt_source (I := M.model) x
  have hz : (s,e x) ∈ region p x b :=
    ⟨hs,e.map_source he,show e.symm (e x) ∈ connectedComponent p by rwa [e.left_inv he]⟩
  obtain ⟨_,_,ρ,_,_,_,_,_,_,_,_,_,_,hint,hcomp,_⟩ :=
    bounds M g T C h hT hg hC p x b hb (s,e x) hz
  have hi : e.symm (e x) ∈ interior (e.symm '' Metric.closedBall (e x) ρ) := hint
  rw [e.left_inv he] at hi
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hi)
    (image_subset_iff.mpr fun w hw => hcomp w hw)

private theorem assemble
    (lip : Specs.IndexGeometry.GEO12.LengthFirst.localUniform)
    (bounds : Specs.IndexGeometry.GEO12.LengthLocalBounds.localBounds)
    (flow : Specs.IndexGeometry.GEO12.MetricVariation.scalarFlow) :
    Specs.IndexGeometry.GEO12.OrdinaryInteriorMass.interior := by
  intro M g T C h hT hg hC b p hb V hl hfin hm hp hc hd hv s hs r hr hsr
  rcases hsr.eq_or_lt with he | hsr
  · exact he ▸ le_rfl
  let : CompactSpace M := h.1
  let : IsFiniteMeasure (V b).measure.μ := hfin b
  let v := fun t => density (b-t) (ordinary g b p t)
  let D := connectedComponent p
  let μ := (V b).measure.μ
  have hD : MeasurableSet D := isClosed_connectedComponent.measurableSet
  have hrho : ∀ t ∈ Ioo 0 b, Continuous (ratio g b t) := by
    intro t ht
    exact continuousOn_univ.mp (hc.comp (f := fun y : M => (t,y))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨ht.1.le,ht.2.trans hb.2⟩,mem_univ y⟩))
  let W := fun t x => v t x * ratio g b t x
  have hi : ∀ t ∈ Ioo 0 b, IntegrableOn (W t) D μ := fun t ht =>
    ((hv t ht).mul (hrho t ht).continuousOn).integrableOn_compact
      isClosed_connectedComponent.isCompact
  have mass_eq : ∀ t ∈ Ioo 0 b, mass g V b p t = ∫ x in D, W t x ∂μ := by
    intro t ht
    unfold mass
    rw [hm t, restrict_withDensity hD]
    refine (integral_withDensity_eq_integral_toReal_smul₀
      (hrho t ht).measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (v t)).trans ?_
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [W]
    rw [ENNReal.toReal_ofReal (hp t x).le, smul_eq_mul, mul_comm]
  let G := fun z : ℝ × M =>
    (deriv (fun u => v u z.2) z.1 - scalar (g z.1) z.2 * v z.1 z.2) * ratio g b z.1 z.2
  -- The derivative of the volume ratio supplies the scalar curvature term.
  have slice : ∀ x ∈ D, (∫ t in Icc s r, G (t,x)) = W r x - W s x := by
    intro x hx
    have ha := density_ac lip h hT hg hC hb hs.1 hsr hr.2 hx
    have hb' := ratio_ac flow hg hb hd hs.1 hsr hr.2 x
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsr.le]
    refine Eq.trans ?_ (ha.integral_deriv_mul_eq_sub hb')
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hsr.le] at ht
    have ht' : t ∈ Ioo 0 b := ⟨hs.1.trans_le ht.1,ht.2.trans_lt hr.2⟩
    dsimp only [G,v]
    rw [(hd t ht' x).deriv]
    ring
  have ho := component_open bounds h hT hg hC hb hs p
  obtain ⟨hint,hpos⟩ := slab h ho hl hs.1 hsr hr.2
  rw [← Measure.prod_restrict] at hint hpos
  rw [integral_prod_symm G hint] at hpos
  rw [mass_eq s hs,mass_eq r hr,← sub_nonneg,← integral_sub (hi r hr) (hi s hs)]
  refine hpos.trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem hD] with x hx
  exact slice x hx

end IndexGeometry.GEO12.OrdinaryInteriorMass

theorem IndexGeometry.GEO12.Support.OrdinaryInteriorMass.interior :
    Specs.IndexGeometry.GEO12.OrdinaryInteriorMass.interior :=
  IndexGeometry.GEO12.OrdinaryInteriorMass.assemble IndexGeometry.GEO12.LengthFirst.localUniform
    IndexGeometry.GEO12.LengthLocalBounds.localBounds
    IndexGeometry.GEO12.MetricVariation.scalarFlow
