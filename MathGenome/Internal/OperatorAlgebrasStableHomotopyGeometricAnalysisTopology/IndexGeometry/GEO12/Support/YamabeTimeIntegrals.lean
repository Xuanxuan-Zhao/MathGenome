import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeTimeIntegrals
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Conformal
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology CompactlySupported
namespace IndexGeometry.GEO12.Support.YamabeTimeIntegrals
open Geometry TensorCalculus Sobolev Transport.Native
open IndexGeometry.GEO12.Yamabe IndexGeometry.GEO12.Yamabe.SliceData.TimeIntegrals
variable {M : Manifold} {a b : ℝ}

variable {I : Set ℝ} {u v : ℝ → M → ℝ}

abbrev localPath (z : M) (u : ℝ → M → ℝ) (p : X M × ℝ) := u p.2 ((chart z).symm p.1)

lemma charts : Joint I u ↔ ∀ z : M,
    ContDiffOn ℝ ∞ (localPath z u) ((chart z).target ×ˢ I) := by
  constructor
  · intro h b
    have hm : ContMDiffOn 𝓘(ℝ, X M × ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun p : X M × ℝ => (p.2, (chart b).symm p.1)) ((chart b).target ×ˢ I) :=
      (contMDiffOn_prod_iff _).mpr ⟨contDiffOn_snd.contMDiffOn,
        (contMDiffOn_extChartAt_symm b).comp contDiffOn_fst.contMDiffOn (fun _ hp => hp.1)⟩
    exact (ContMDiffOn.comp h hm (fun _ hp => ⟨hp.2,trivial⟩)).contDiffOn
  · intro h z hz
    let b := z.2
    have he : ContMDiffOn M.model 𝓘(ℝ, X M) ∞ (chart b) (chart b).source := by
      rw [show (chart b).source = _ from extChartAt_source (I := M.model) b]
      exact contMDiffOn_extChartAt
    have hm : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M × ℝ) ∞
        (fun p : ℝ × M => (chart b p.2,p.1)) (I ×ˢ (chart b).source) :=
      (contMDiffOn_prod_module_iff _).mpr
        ⟨he.comp contMDiffOn_snd (fun _ hp => hp.2), contMDiffOn_fst⟩
    have hs := (h b).contMDiffOn.comp hm
      (fun p hp => ⟨(chart b).map_source hp.2,hp.1⟩)
    have hb : z.2 ∈ (chart b).source := mem_extChartAt_source _
    have hl : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => u p.1 p.2) (I ×ˢ (chart b).source) :=
      hs.congr (fun p hp => congrArg (u p.1) ((chart b).left_inv hp.2).symm)
    apply (hl z ⟨hz.1,hb⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds hb))]
      with p hp hpb using ⟨hp.1,hpb⟩

lemma timePartial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {f : E × ℝ → ℝ} {x : E} {t : ℝ}
    (hf : ContDiffOn ℝ ∞ f (D ×ˢ I)) (hx : x ∈ D) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => f (x,s)) (fderivWithin ℝ f (D ×ˢ I) (x,t) (0,1)) I t := by
  have h := (hf.differentiableOn (by simp) (x,t) ⟨hx,ht⟩).hasFDerivWithinAt
  exact (h.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).hasFDerivWithinAt
    (fun _ hs => ⟨hx,hs⟩)).hasDerivWithinAt

lemma dot_eq (hi : UniqueDiffOn ℝ I) (hu : Joint I u) (z : M)
    (p : X M × ℝ) (hp : p ∈ (chart z).target ×ˢ I) :
    localPath z (dot I u) p =
    fderivWithin ℝ (localPath z u) ((chart z).target ×ˢ I) p (0,1) :=
  (timePartial (charts.mp hu z) hp.1 hp.2).derivWithin (hi _ hp.2)

theorem paths : Specs.IndexGeometry.GEO12.Yamabe.SliceData.TimeIntegrals.paths := by
  intro M a b hab u hu
  constructor
  · apply charts.mpr
    intro z
    have hd := ((charts.mp hu z).fderivWithin
      ((uniqueDiffOn_extChartAt_target z).prod (uniqueDiffOn_Icc hab))
      (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := (0,1)))
    exact hd.congr (dot_eq (uniqueDiffOn_Icc hab) hu z)
  · intro t ht
    have hm : ContMDiffOn M.model (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun x : M => (t,x)) univ :=
      (contMDiffOn_prod_iff _).mpr ⟨contMDiffOn_const,contMDiffOn_id⟩
    have H := ContMDiffOn.comp hu hm (fun _ _ => ⟨ht,trivial⟩)
    exact H

section Euclidean
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {f : E × ℝ → ℝ} {x : E} {t : ℝ}

lemma spacePartial (hf : ContDiffOn ℝ ∞ f (D ×ˢ I)) (hx : D ∈ 𝓝 x) (ht : t ∈ I) :
    HasFDerivAt (fun y => f (y,t)) ((fderivWithin ℝ f (D ×ˢ I) (x,t)).comp
      (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  have h := (hf.differentiableOn (by simp) (x,t) ⟨mem_of_mem_nhds hx,ht⟩).hasFDerivWithinAt
  have e := (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).hasFDerivWithinAt (s := D)
  have hm : MapsTo (fun y : E => (y,t)) D (D ×ˢ I) := fun _ hs => ⟨hs,ht⟩
  have H := HasFDerivWithinAt.comp x h e hm
  exact H.hasFDerivAt hx

lemma partial_eval {f : E → ℝ} (hd : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ ∞ f D)
    (hx : x ∈ D) (w r : E) :
    fderivWithin ℝ (fun p => fderivWithin ℝ f D p w) D x r =
      fderivWithin ℝ (fderivWithin ℝ f D) D x r w := by
  have h := ((hf.fderivWithin hd (m := ∞) (by simp)).differentiableOn
    (by simp) x hx).hasFDerivWithinAt
  rw [(h.clm_apply (hasFDerivWithinAt_const w x D)).fderivWithin (hd x hx)]
  simp

/-- On the closed time slab the Hessian is symmetric by density of interior points. -/
lemma mixed (hab : a < b) (hd : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ ∞ f (D ×ˢ Icc a b)) (hx : D ∈ 𝓝 x) (ht : t ∈ Icc a b) (w : E) :
    HasDerivWithinAt (fun s => fderiv ℝ (fun y => f (y,s)) x w)
      (fderiv ℝ (fun y => derivWithin (fun s => f (y,s)) (Icc a b) t) x w) (Icc a b) t := by
  let S := D ×ˢ Icc a b
  have hs := hd.prod (uniqueDiffOn_Icc hab)
  have hx' := mem_of_mem_nhds hx
  have hp : (x,t) ∈ S := ⟨hx',ht⟩
  have hc : (x,t) ∈ closure (interior S) := by
    rw [show S = D ×ˢ Icc a b from rfl, interior_prod_eq, interior_Icc,
      closure_prod_eq, closure_Ioo hab.ne]
    exact ⟨subset_closure (mem_interior_iff_mem_nhds.mpr hx),ht⟩
  have sym := (hf _ hp).isSymmSndFDerivWithinAt (by simp) hs hc hp
  have hF := hf.fderivWithin hs (m := ∞) (by simp)
  have h := timePartial (hF.clm_apply (contDiffOn_const (c := (w, (0 : ℝ))))) hx' ht
  have he : (fun y => derivWithin (fun s => f (y,s)) (Icc a b) t) =ᶠ[𝓝 x]
      (fun y => fderivWithin ℝ f S (y,t) (0,1)) := by
    filter_upwards [hx] with y hy
    exact (timePartial hf hy ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [he.fderiv_eq, (spacePartial (hF.clm_apply (contDiffOn_const (c := ((0 : E), (1 : ℝ)))))
    hx ht).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    partial_eval hs hf hp, sym, ← partial_eval hs hf hp]
  apply h.congr
  · intro s hst
    rw [(spacePartial hf hx hst).fderiv]
    rfl
  · rw [(spacePartial hf hx ht).fderiv]
    rfl
end Euclidean
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma representation (g : RiemannianMetric M) (hc : Closed M) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧
      ∀ (P : ChartPartition M) (f : M → ℝ), Continuous f →
        Yamabe.integral P g f = ∫ x, f x ∂μ := by
  let : CompactSpace M := hc.1
  obtain ⟨G,hg,_⟩ := Transport.existence g
  obtain ⟨μ,⟨_,hfin,hμ⟩,_⟩ := P202.Geometry.RiemannianVolume.measure_representation_exists G
  refine ⟨μ,⟨hfin _ isCompact_univ⟩,?_⟩
  intro P f hf
  let F : C_c(M, ℝ) := ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
  exact (Support.Integration.volumeComparison M g G hg P F).symm.trans (hμ F).symm

abbrev CSlab (I : Set ℝ) (u : ℝ → M → ℝ) :=
  ContinuousOn (fun p : ℝ × M => u p.1 p.2) (I ×ˢ univ)

lemma slice (hu : CSlab I u) {t : ℝ} (ht : t ∈ I) : Continuous (u t) := by
  have h := hu.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x : M => (show (t,x) ∈ I ×ˢ (univ : Set M) from ⟨ht,trivial⟩))
  exact h

/-- Apply dominated convergence to slopes within the interval. Compactness gives
    one bound for all spatial points and all increments staying in the slab. -/
lemma integrate (hc : Closed M) (P : ChartPartition M) (g : RiemannianMetric M)
    (hu : CSlab (Icc a b) u) (hv : CSlab (Icc a b) v)
    (h : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (v t x) (Icc a b) t)
    (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => Yamabe.integral P g (u s)) (Yamabe.integral P g (v t))
      (Icc a b) t := by
  let : CompactSpace M := hc.1
  obtain ⟨μ,hfin,hμ⟩ := representation g hc
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hv
  let L := 𝓝[Icc a b \ {t}] t
  let F := fun s x => slope (fun r => u r x) t s
  have hL : ∀ᶠ s in L, s ∈ Icc a b ∧ s ≠ t := self_mem_nhdsWithin
  have hm : ∀ᶠ s in L, AEStronglyMeasurable (F s) μ := by
    filter_upwards [hL] with s hs
    simp only [F,slope_def_field]
    exact ((slice hu hs.1).sub (slice hu ht)).div_const _ |>.aestronglyMeasurable
  have hb : ∀ᶠ s in L, ∀ᵐ x ∂μ, ‖F s x‖ ≤ C := by
    filter_upwards [hL] with s hs
    apply Eventually.of_forall
    intro x
    rw [show F s x = _ from slope_def_field (fun r => u r x) t s, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))]
    exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun r => v r x) (fun r hr => h r hr x)
      (fun r hr => hC (r,x) ⟨hr,trivial⟩) ht hs.1
  rw [hasDerivWithinAt_iff_tendsto_slope, hμ P _ (slice hv ht)]
  have htend := tendsto_integral_filter_of_dominated_convergence (f := v t)
    (fun _ => C) hm hb (integrable_const _) (Eventually.of_forall fun x =>
      hasDerivWithinAt_iff_tendsto_slope.mp (h t ht x))
  apply htend.congr'
  filter_upwards [hL] with s hs
  simp only [F,slope_def_field,integral_div,hμ P _ (slice hu ht),hμ P _ (slice hu hs.1)]
  rw [integral_sub ((slice hu hs.1).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((slice hu ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]

lemma along (_hab : a < b) (hu : Joint (Icc a b) u) {t : ℝ} (ht : t ∈ Icc a b) (x : M) :
    HasDerivWithinAt (fun s => u s x) (dot (Icc a b) u t x) (Icc a b) t := by
  have hm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun s : ℝ => (s,x)) (Icc a b) :=
    (contMDiffOn_prod_iff _).mpr ⟨contMDiffOn_id,contMDiffOn_const⟩
  have H := ContMDiffOn.comp hu hm (fun _ hs => ⟨hs,trivial⟩)
  exact (H.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt

lemma chart_nhds (hc : Closed M) {z x : M} (hx : x ∈ (chart z).source) :
    (chart z).target ∈ 𝓝 (chart z x) := by
  let := ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
  exact mem_interior_iff_mem_nhds.mp
    ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ z) (by rw [← extChartAt_source M.model]; exact hx)).mp
        BoundarylessManifold.isInteriorPoint)

lemma direction {z x : M} (hx : x ∈ (chart z).source) (i : Fin M.dim) (f : M → ℝ)
    (hf : DifferentiableAt ℝ (f ∘ (chart z).symm) (chart z x)) :
    d f x (coordField z i x) = fderiv ℝ (f ∘ (chart z).symm) (chart z x) (Pi.single i 1) := by
  have hm : MDifferentiableAt M.model 𝓘(ℝ, Model M) (chart z) x :=
    mdifferentiableAt_extChartAt (by simpa [chart] using hx)
  have he : components z x (coordField z i x) = components z z (basis z i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  rw [coord_basis] at he
  have eq : f =ᶠ[𝓝 x] (f ∘ (chart z).symm) ∘ chart z := by
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hx] with y hy
    exact congrArg f ((chart z).left_inv hy).symm
  rw [d_congr eq]
  unfold d
  rw [mfderiv_comp_apply x hf.mdifferentiableAt hm, mfderiv_eq_fderiv]
  change fderiv ℝ _ _ (components z x (coordField z i x)) = _
  rw [he, Pi.basisFun_apply]
  rfl

abbrev dirPath (z : M) (i : Fin M.dim) (u : ℝ → M → ℝ) (t : ℝ) (x : M) :=
  d (u t) x (coordField z i x)

lemma dir_eq (hc : Closed M) (hu : Joint I u) {z x : M} (hx : x ∈ (chart z).source)
    (i : Fin M.dim) {t : ℝ} (ht : t ∈ I) :
    dirPath z i u t x = fderiv ℝ (u t ∘ (chart z).symm) (chart z x) (Pi.single i 1) :=
  direction hx i _ (spacePartial (charts.mp hu z) (chart_nhds hc hx) ht).differentiableAt

lemma dir_deriv (hc : Closed M) (hab : a < b) (hu : Joint (Icc a b) u)
    {z x : M} (hx : x ∈ (chart z).source) (i : Fin M.dim) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => dirPath z i u s x)
      (dirPath z i (dot (Icc a b) u) t x) (Icc a b) t := by
  rw [dir_eq hc (paths hab hu).1 hx i ht]
  have h := mixed hab (uniqueDiffOn_extChartAt_target z) (charts.mp hu z)
    (chart_nhds hc hx) ht (Pi.single i 1)
  exact h.congr (fun _ hs => dir_eq hc hu hx i hs) (dir_eq hc hu hx i ht)

lemma dir_cont (hc : Closed M) (hi : UniqueDiffOn ℝ I) (hu : Joint I u)
    (z : M) (i : Fin M.dim) :
    ContinuousOn (fun p : ℝ × M => dirPath z i u p.1 p.2) (I ×ˢ (chart z).source) := by
  have hd := ((charts.mp hu z).fderivWithin
    ((uniqueDiffOn_extChartAt_target z).prod hi) (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := ((Pi.single i 1 : X M), (0 : ℝ))))
  have hm : ContinuousOn (fun p : ℝ × M => (chart z p.2,p.1)) (I ×ˢ (chart z).source) :=
    ((continuousOn_extChartAt z).comp continuous_snd.continuousOn
      (fun _ hp => hp.2)).prodMk continuous_fst.continuousOn
  apply (hd.continuousOn.comp hm (fun _ hp => ⟨(chart z).map_source hp.2,hp.1⟩)).congr
  intro p hp
  dsimp only [Function.comp_apply]
  rw [dir_eq hc hu hp.2 i hp.1]
  have H := (spacePartial (charts.mp hu z) (chart_nhds hc hp.2) hp.1).fderiv
  change fderiv ℝ (fun y => localPath z u (y,p.1)) (chart z p.2) _ = _
  rw [H]
  rfl

variable (g : RiemannianMetric M)
lemma frameExpansion {b x : M} (hb : x ∈ (chart b).source) (u : M → ℝ) :
    gradient g u x = ∑ i, d u x (coordField b i x) • raised g (coframe b i) x := by
  apply metric_ext g
  intro i
  rw [Conformal.grad_pair]
  simp only [map_sum, map_smul, smul_eq_mul, raised, metricDual M]
  have e := congrArg (mvfderiv M.model u x) (coframe_span hb (basis x i))
  simp only [map_sum, map_smul, smul_eq_mul] at e
  simpa only [mul_comm] using! e.symm

abbrev density (u v : ℝ → M → ℝ) (t : ℝ) (x : M) :=
  Yamabe.a M.dim * g.g x (gradient g (u t) x) (gradient g (v t) x) +
    scalar g x * u t x * v t x

lemma frame_eq {z x : M} (hx : x ∈ (chart z).source) (u v : ℝ → M → ℝ) (t : ℝ) :
    density g u v t x =
      Yamabe.a M.dim * (∑ i, ∑ j, dirPath z i u t x * (dirPath z j v t x *
        g.g x (raised g (coframe z i) x) (raised g (coframe z j) x))) +
      scalar g x * u t x * v t x := by
  unfold density dirPath
  rw [frameExpansion g hx, frameExpansion g hx]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

lemma density_cont (hc : Closed M) (hi : UniqueDiffOn ℝ I) (hu : Joint I u)
    (hv : Joint I v) : CSlab I (density g u v) := by
  intro p hp
  let z := p.2
  have ho := isOpen_extChartAt_source (I := M.model) z
  have hx : p.2 ∈ (chart z).source := mem_extChartAt_source _
  have hR := (Conformal.smooth_cont (Conformal.scalar_smooth g)).comp (continuous_snd (X := ℝ))
  have hG (i j : Fin M.dim) := (g.smooth _ ho _ _
    (raised_smooth g ho (coframe_smooth (x := z) i))
    (raised_smooth g ho (coframe_smooth (x := z) j))).continuousOn
  have hl : ContinuousOn (fun q : ℝ × M => density g u v q.1 q.2) (I ×ˢ (chart z).source) := by
    have hu' := (ContMDiffOn.continuousOn hu).mono
      (prod_mono (Subset.refl I) (subset_univ (chart z).source))
    have hv' := (ContMDiffOn.continuousOn hv).mono
      (prod_mono (Subset.refl I) (subset_univ (chart z).source))
    have h := (continuousOn_const (c := Yamabe.a M.dim) |>.mul
      (continuousOn_finsetSum Finset.univ fun i _ =>
       continuousOn_finsetSum Finset.univ fun j _ =>
        (dir_cont hc hi hu z i).mul ((dir_cont hc hi hv z j).mul
          ((hG i j).comp continuous_snd.continuousOn (fun _ h => h.2))))).add
      ((hR.continuousOn.mul hu').mul hv')
    exact h.congr fun q hq => frame_eq g hq.2 u v q.1
  apply (hl p ⟨hp.1,hx⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hx))]
    with q hq hqz using ⟨hq.1,hqz⟩

lemma density_deriv (hc : Closed M) (hab : a < b) (hu : Joint (Icc a b) u)
    (hv : Joint (Icc a b) v) (t : ℝ) (ht : t ∈ Icc a b) (x : M) :
    HasDerivWithinAt (fun s => density g u v s x)
      (density g (dot (Icc a b) u) v t x + density g u (dot (Icc a b) v) t x) (Icc a b) t := by
  have hx : x ∈ (chart x).source := mem_extChartAt_source _
  let G := fun i j => g.g x (raised g (coframe x i) x) (raised g (coframe x j) x)
  have H := (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ =>
      (dir_deriv hc hab hu hx i ht).mul ((dir_deriv hc hab hv hx j ht).mul_const
        (G i j))))).const_mul (Yamabe.a M.dim)
  have K := H.add (((along hab hu ht x).const_mul (scalar g x)).mul (along hab hv ht x))
  simp only [frame_eq g hx]
  convert K using 1
  simp only [G, mul_add, Finset.sum_add_distrib]
  ring

lemma add_integrals (hc : Closed M) (P : ChartPartition M) {f k : M → ℝ}
    (hf : Continuous f) (hk : Continuous k) :
    Yamabe.integral P g (fun x => f x + k x) =
    Yamabe.integral P g f + Yamabe.integral P g k := by
  let : CompactSpace M := hc.1
  obtain ⟨μ,hfin,hμ⟩ := representation g hc
  rw [hμ P (fun x => f x + k x) (hf.add hk), hμ P _ hf, hμ P _ hk]
  exact integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma pair_deriv (hc : Closed M) (P : ChartPartition M) (hab : a < b)
    (hu : Joint (Icc a b) u) (hv : Joint (Icc a b) v) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (pairIntegral P g u v)
      (pairIntegral P g (dot (Icc a b) u) v t + pairIntegral P g u (dot (Icc a b) v) t)
      (Icc a b) t := by
  have H := density_cont g hc (uniqueDiffOn_Icc hab) (paths hab hu).1 hv
  have K := density_cont g hc (uniqueDiffOn_Icc hab) hu (paths hab hv).1
  have d := integrate hc P g (density_cont g hc (uniqueDiffOn_Icc hab) hu hv)
    (v := fun s x => density g (dot (Icc a b) u) v s x + density g u (dot (Icc a b) v) s x)
    (H.add K) (density_deriv g hc hab hu hv) t ht
  rw [add_integrals g hc P (slice H ht) (slice K ht)] at d
  exact d

/-- Bootstrap regularity by identifying the within derivative on the whole interval. -/
lemma step {f k : ℝ → ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (k t) (Icc a b) t)
    (n : ℕ) (hk : ContDiffOn ℝ n k (Icc a b)) : ContDiffOn ℝ (↑n + 1) f (Icc a b) :=
  (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
    ⟨fun t ht => (h t ht).differentiableWithinAt, by simp,
      hk.congr fun t ht => (h t ht).derivWithin (uniqueDiffOn_Icc hab t ht)⟩

theorem pair : Specs.IndexGeometry.GEO12.Yamabe.SliceData.TimeIntegrals.pair := by
  intro M _ hc _ P g a b hab u v hu hv
  refine ⟨contDiffOn_infty.mpr ?_,pair_deriv g hc P hab hu hv⟩
  intro n
  induction n generalizing u v with
  | zero =>
    have hd : DifferentiableOn ℝ (pairIntegral P g u v) (Icc a b) :=
      fun t ht => (pair_deriv g hc P hab hu hv t ht).differentiableWithinAt
    simpa using hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ]
    exact step hab (k := fun t => pairIntegral P g (dot (Icc a b) u) v t +
      pairIntegral P g u (dot (Icc a b) v) t) (pair_deriv g hc P hab hu hv) n
      ((ih (paths hab hu).1 hv).add (ih hu (paths hab hv).1))

abbrev factors (h : List (ℝ → M → ℝ)) (t : ℝ) (x : M) :=
  (h.map (fun f => f t x)).prod

abbrev replaceDot (I : Set ℝ) (h : List (ℝ → M → ℝ)) (i : Fin h.length) :=
  h.set i.val (dot I (h.get i))

/-- Differentiate one position at a time, retaining multiplicities for repeated paths. -/
lemma factors_deriv (hab : a < b) (h : List (ℝ → M → ℝ))
    (hh : ∀ f ∈ h, Joint (Icc a b) f) {t : ℝ} (ht : t ∈ Icc a b) (x : M) :
    HasDerivWithinAt (fun s => factors h s x)
      (∑ i : Fin h.length, factors (replaceDot (Icc a b) h i) t x) (Icc a b) t := by
  induction h with
  | nil => simp [factors, hasDerivWithinAt_const]
  | cons f h ih =>
    have H := (along hab (hh f (by simp)) ht x).mul
      (ih fun k hk => hh k (List.mem_cons_of_mem _ hk))
    simp only [List.length_cons, Fin.sum_univ_succ, factors, replaceDot, Fin.val_zero,
      List.set_cons_zero, List.map_cons, List.prod_cons, Fin.val_succ, List.set_cons_succ,
      List.get_cons_zero, ← Finset.mul_sum]
    exact H

lemma replaced_joint (hab : a < b) {h : List (ℝ → M → ℝ)}
    (hh : ∀ f ∈ h, Joint (Icc a b) f) (i : Fin h.length) :
    ∀ f ∈ replaceDot (Icc a b) h i, Joint (Icc a b) f := by
  intro f hf
  rcases List.mem_or_eq_of_mem_set hf with h' | rfl
  · exact hh _ h'
  · exact (paths hab (hh _ (List.get_mem _ _))).1

abbrev weight (β : ℝ) (u : ℝ → M → ℝ) (h : List (ℝ → M → ℝ)) (t : ℝ) (x : M) :=
  (u t x) ^ β * factors h t x

lemma weight_cont (β : ℝ) (hu : Joint I u) (hp : ∀ t ∈ I, ∀ x, 0 < u t x)
    {h : List (ℝ → M → ℝ)} (hh : ∀ f ∈ h, Joint I f) :
    CSlab I (weight β u h) := by
  have hf : CSlab I (factors h) := by
    induction h with
    | nil => simp only [CSlab,factors,List.map_nil,List.prod_nil]; exact continuousOn_const
    | cons f h ih =>
      simp only [CSlab,factors,List.map_cons,List.prod_cons]
      exact (ContMDiffOn.continuousOn (hh f (by simp))).mul
        (ih fun k hk => hh k (List.mem_cons_of_mem _ hk))
  exact ((ContMDiffOn.continuousOn hu).rpow_const (p := β)
    (fun p h => Or.inl (hp _ h.1 p.2).ne')).mul hf

lemma weight_deriv (hab : a < b) (β : ℝ) (hu : Joint (Icc a b) u)
    (hp : ∀ t ∈ Icc a b, ∀ x, 0 < u t x) {h : List (ℝ → M → ℝ)}
    (hh : ∀ f ∈ h, Joint (Icc a b) f) (t : ℝ) (ht : t ∈ Icc a b) (x : M) :
    HasDerivWithinAt (fun s => weight β u h s x)
      (β * weight (β-1) u (dot (Icc a b) u :: h) t x +
        ∑ i : Fin h.length, weight β u (replaceDot (Icc a b) h i) t x) (Icc a b) t := by
  have H := ((along hab hu ht x).rpow_const (p := β) (.inl (hp _ ht x).ne')).mul
    (factors_deriv hab h hh ht x)
  convert H using 1
  simp only [weight,factors,List.map_cons,List.prod_cons,← Finset.mul_sum]
  ring

lemma linear_combination_integral (hc : Closed M) (P : ChartPartition M)
    {ι : Type} [Fintype ι] {f : M → ℝ} {k : ι → M → ℝ} (β : ℝ)
    (hf : Continuous f) (hk : ∀ i, Continuous (k i)) :
    Yamabe.integral P g (fun x => β * f x + ∑ i, k i x) =
      β * Yamabe.integral P g f + ∑ i, Yamabe.integral P g (k i) := by
  let : CompactSpace M := hc.1
  obtain ⟨μ,hfin,hμ⟩ := representation g hc
  have hs := continuous_finsetSum Finset.univ (fun i _ => hk i)
  rw [add_integrals g hc P (f := fun x => β * f x) (continuous_const.mul hf) hs,
    hμ P (fun x => β * f x) (continuous_const.mul hf), hμ P _ hs, hμ P _ hf, integral_const_mul,
    integral_finsetSum _ (fun i _ => (hk i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (hμ P _ (hk i)).symm)

lemma moment_deriv (hc : Closed M) (P : ChartPartition M) (hab : a < b)
    (β : ℝ) (hu : Joint (Icc a b) u) (hp : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    {h : List (ℝ → M → ℝ)} (hh : ∀ f ∈ h, Joint (Icc a b) f) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (moment P g β u h)
      (β * moment P g (β-1) u (dot (Icc a b) u :: h) t +
        ∑ i : Fin h.length, moment P g β u (replaceDot (Icc a b) h i) t) (Icc a b) t := by
  have hd : ∀ f ∈ dot (Icc a b) u :: h, Joint (Icc a b) f :=
    List.forall_mem_cons.mpr ⟨(paths hab hu).1,hh⟩
  have hf := weight_cont (β-1) hu hp hd
  have hk := fun i => weight_cont β hu hp (replaced_joint hab hh i)
  have H := integrate hc P g (weight_cont β hu hp hh)
    (v := fun s x => β * weight (β-1) u (dot (Icc a b) u :: h) s x +
      ∑ i : Fin h.length, weight β u (replaceDot (Icc a b) h i) s x)
    ((continuousOn_const.mul hf).add (continuousOn_finsetSum Finset.univ (fun i _ => hk i)))
    (weight_deriv hab β hu hp hh) t ht
  rw [linear_combination_integral g hc P β (slice hf ht) (fun i => slice (hk i) ht)] at H
  exact H

theorem moments : Specs.IndexGeometry.GEO12.Yamabe.SliceData.TimeIntegrals.moments := by
  intro M _ hc _ P g a b hab β u h hu hp hh
  refine ⟨contDiffOn_infty.mpr ?_, moment_deriv g hc P hab β hu hp hh⟩
  intro n
  induction n generalizing β h with
  | zero =>
    have hd : DifferentiableOn ℝ (moment P g β u h) (Icc a b) :=
      fun t ht => (moment_deriv g hc P hab β hu hp hh t ht).differentiableWithinAt
    simpa using hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ]
    have hd : ∀ f ∈ dot (Icc a b) u :: h, Joint (Icc a b) f :=
      List.forall_mem_cons.mpr ⟨(paths hab hu).1,hh⟩
    exact step hab (k := fun t => β * moment P g (β-1) u (dot (Icc a b) u :: h) t +
      ∑ i : Fin h.length, moment P g β u (replaceDot (Icc a b) h i) t)
      (moment_deriv g hc P hab β hu hp hh) n
      ((contDiffOn_const.mul (ih (β-1) _ hd)).add
        (ContDiffOn.sum fun i _ => ih β _ (replaced_joint hab hh i)))

end IndexGeometry.GEO12.Support.YamabeTimeIntegrals
