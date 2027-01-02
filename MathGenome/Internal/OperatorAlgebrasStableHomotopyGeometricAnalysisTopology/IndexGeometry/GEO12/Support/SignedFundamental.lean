import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.OrientationPaths
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DeRhamCompare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GoodCover
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory P202Specs.SingularChains Convexity
open scoped Manifold
namespace IndexGeometry.GEO12.DeRhamCompare.SignedFundamental
variable {M : Manifold} {n : ℕ}

def Centered (x : M) (σ : Simplex (TopCat.of M) M.dim) (r : ℝ) : Prop :=
  ∀ t, let y := simplexEquiv (TopCat.of M) M.dim σ t
       y ∈ (extChartAt M.model x).source ∧
       ∀ i : Fin M.dim, extChartAt M.model x y i =
         extChartAt M.model x x i + r * (t.weights i.succ - ((M.dim : ℝ)+1)⁻¹)

def Safe (x : M) (σ : Simplex (TopCat.of M) M.dim) : Prop :=
  let e := extChartAt M.model x
  ∃ U : Set (Geometry.Model M), IsOpen U ∧ Convex ℝ U ∧ e x ∈ U ∧ U ⊆ e.target ∧
    ∀ t, e (simplexEquiv (TopCat.of M) M.dim σ t) ∈ U

theorem centered_exists (h : Closed M) (x : M) :
    ∃ (σ : Simplex (TopCat.of M) M.dim) (r : ℝ), 0 < r ∧ Centered x σ r ∧ Safe x σ := by
  let e := extChartAt M.model x
  have hi : e x ∈ interior e.target :=
    ModelWithCorners.isInteriorPoint_iff.mp
      ((M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
        (show x ∉ M.model.boundary M by simp [h.2]))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let c := ((M.dim : ℝ)+1)⁻¹
  have h₀ : 0 < c := by unfold c; positivity
  have h₁ : c ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  let f := fun (t : StdSimplex ℝ (Fin (M.dim+1))) (i : Fin M.dim) =>
    e x i + ε / 2 * (t.weights i.succ - c)
  have hf : Continuous f := continuous_pi fun i =>
    continuous_const.add (continuous_const.mul
      ((StdSimplex.continuous_weights_apply ℝ i.succ).sub continuous_const))
  have hm (t) : f t ∈ Metric.ball (e x) ε := by
    rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hε]
    intro i
    simp only [Pi.sub_apply, f, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_pos (half_pos hε)]
    have hle : |t.weights i.succ - c| ≤ 1 :=
      abs_le.mpr ⟨by linarith [t.weights_nonneg i.succ],by linarith [t.weights_apply_le_one i.succ]⟩
    exact (mul_le_of_le_one_right (half_pos hε).le hle).trans_lt (half_lt_self hε)
  have ht (t) : f t ∈ e.target := hsub (hm t)
  let g : C(StdSimplex ℝ (Fin (M.dim+1)),M) :=
    ⟨e.symm ∘ f,(continuousOn_extChartAt_symm x).comp_continuous hf ht⟩
  refine ⟨(simplexEquiv (TopCat.of M) M.dim).symm g, ε/2,half_pos hε,?_,?_⟩
  · intro t
    rw [Equiv.apply_symm_apply]
    exact ⟨e.map_target (ht t),fun i => congrFun (e.right_inv (ht t)) i⟩
  refine ⟨_,Metric.isOpen_ball,convex_ball _ _,Metric.mem_ball_self hε,hsub,?_⟩
  intro t
  rw [Equiv.apply_symm_apply]
  exact (e.right_inv (ht t)).symm ▸ hm t

theorem center_weights (t : StdSimplex ℝ (Fin (n+1)))
    (ht : ∀ i : Fin n, t.weights i.succ = ((n : ℝ)+1)⁻¹) :
    ∀ j, t.weights j = ((n : ℝ)+1)⁻¹ := by
  intro j
  cases j using Fin.cases with
  | succ i => exact ht i
  | zero =>
    have hs : ∑ j, t.weights j = 1 := by simp
    rw [Fin.sum_univ_succ] at hs
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at hs
    have h : ((n : ℝ)+1) * ((n : ℝ)+1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linarith

theorem centered_hits {x : M} {σ : Simplex (TopCat.of M) M.dim} {r : ℝ}
    (hr : 0 < r) (hc : Centered x σ r) (t)
    (ht : simplexEquiv (TopCat.of M) M.dim σ t = x) :
    ∀ j, t.weights j = ((M.dim : ℝ)+1)⁻¹ := by
  apply center_weights
  intro i
  have he := (hc t).2 i
  rw [ht] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    r * (t.weights i.succ - ((M.dim : ℝ)+1)⁻¹) = 0)).resolve_left hr.ne')

open HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation (localPair LocalGroup)
open P202.CapProducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

abbrev AC (M : Manifold) := ordinaryComplex ℤ ℤ (TopCat.of M)
abbrev LC (x : M) := ordinary ℤ ℤ (localPair M x)
abbrev toLocal (x : M) := projection (ordinaryFunctor ℤ ℤ) (localPair M x)
abbrev degree (M : Manifold) (n : ℕ) := ordinaryNonnegativeIso ℤ ℤ (TopCat.of M) n

def projectAt (x : M) (n : ℕ) : IC M n →ₗ[ℤ] (LC x).X (n : ℤ) :=
  ((toLocal x).f (n : ℤ)).hom.comp (degree M n).inv.hom

theorem project_surj (x : M) (n : ℕ) : Function.Surjective (projectAt x n) := by
  intro a
  obtain ⟨c,rfl⟩ := projection_surjective ℤ (localPair M x) n a
  refine ⟨(degree M n).hom c,?_⟩
  exact congrArg ((toLocal x).f (n : ℤ)) (Iso.hom_inv_id_apply (degree M n) c)

theorem project_kernel (x : M) (z : IC M n) :
    projectAt x n z = 0 ↔ ∀ τ ∈ z.support, ∀ t, simplexEquiv (TopCat.of M) n τ t ≠ x := by
  let P := localPair M x
  have e : projectAt x n z = 0 ↔ outsideProjection ℤ ℤ P n z = 0 := by
    change (projection (ordinaryFunctor ℤ ℤ) P).f (n : ℤ)
      ((degree M n).inv z) = 0 ↔ z ∈ (outsideProjection ℤ ℤ P n).ker
    rw [projection_kernel, P202.RelativeSingularChains.outsideProjection_ker]
    constructor
    · rintro ⟨u,hu⟩
      refine ⟨(ordinaryNonnegativeIso ℤ ℤ P.sub n).hom u,?_⟩
      exact (ordinary_chainMap_hom ℤ P.inclusion n u).symm.trans
        ((congrArg (degree M n).hom hu).trans (Iso.inv_hom_id_apply (degree M n) z))
    · rintro ⟨u,hu⟩
      refine ⟨(ordinaryNonnegativeIso ℤ ℤ P.sub n).inv u,?_⟩
      exact (ordinary_chainMap_inv ℤ P.inclusion n u).trans (congrArg (degree M n).inv hu)
  rw [e]
  constructor
  · intro h τ ht
    by_contra he
    have hz : z τ = 0 := DFunLike.congr_fun h (⟨τ,he⟩ : Outside P n)
    exact Finsupp.mem_support_iff.mp ht hz
  · intro h
    ext τ
    change z τ.val = 0
    by_contra he
    exact τ.property (h _ (Finsupp.mem_support_iff.mpr he))

theorem project_boundary (x : M) (z : IC M (n+1)) :
    (LC x).d ((n+1 : ℕ) : ℤ) n (projectAt x (n+1) z) =
      projectAt x n (boundary ℤ ℤ (TopCat.of M) n z) := by
  have e := congrArg (fun f => f ((degree M (n+1)).inv z))
    ((toLocal x).comm ((n+1 : ℕ) : ℤ) (n : ℤ))
  exact e.trans (congrArg ((toLocal x).f (n : ℤ))
    (ordinary_boundary_inv ℤ (TopCat.of M) n z))

theorem centered_relative {x : M} (σ : Simplex (TopCat.of M) n)
    (hits : ∀ t, simplexEquiv (TopCat.of M) n σ t = x →
      ∀ j, t.weights j = ((n : ℝ)+1)⁻¹) (s : ℤ) :
    (LC x).d (n : ℤ) ((n : ℤ)-1) (projectAt x n (Finsupp.single σ s)) = 0 := by
  cases n with
  | zero =>
    exact ModuleCat.subsingleton_of_isZero
      ((P202.RelativeSingularChains.ordinary_negative ℤ ℤ (localPair M x) _ (by norm_num :
        ((0 : ℕ) : ℤ) - 1 < 0)).1) |>.elim _ _
  | succ n =>
    rw [show ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, project_boundary,
      P202.SingularChains.boundary_single, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_zsmul]
    suffices projectAt x n (Finsupp.single (face i σ) s) = 0 by rw [this,zsmul_zero]
    apply (project_kernel _ _).mpr
    intro τ hτ t
    have et : τ = face i σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
    subst τ
    rw [P202.SingularChains.simplexEquiv_face]
    intro he
    have eq := hits (faceInclusion i t) he i
    rw [P202.SingularChains.faceInclusion_weights,Finsupp.mapDomain_of_notMem_range _ _
      (by rintro ⟨j,hj⟩; exact i.succAbove_ne j hj)] at eq
    exact (ne_of_gt (by positivity : 0 < (((n+1 : ℕ) : ℝ)+1)⁻¹)) eq.symm

def localCycle {x : M} {σ : Simplex (TopCat.of M) M.dim} {r : ℝ}
    (hr : 0 < r) (hc : Centered x σ r) (s : ℤ) :=
  chainCycle (LC x) (M.dim : ℤ) (projectAt x M.dim (Finsupp.single σ s))
    (centered_relative σ (centered_hits hr hc) s)

theorem local_difference (x : M) (a b : (LC x).cycles (n : ℤ)) (z t : IC M n)
    (ha : (LC x).iCycles (n : ℤ) a = projectAt x n z)
    (hb : (LC x).iCycles (n : ℤ) b = projectAt x n t) :
    (LC x).homologyπ (n : ℤ) a = (LC x).homologyπ (n : ℤ) b ↔
    ∃ (w : IC M (n+1)) (u : IC M n),
      (∀ τ ∈ u.support, ∀ y, simplexEquiv (TopCat.of M) n τ y ≠ x) ∧
      z = t + @id (IC M n) (boundary ℤ ℤ (TopCat.of M) n w) + u := by
  rw [← sub_eq_zero,← map_sub,chain_class_zero_iff,map_sub,ha,hb]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,hw⟩ := project_surj x (n+1) v
    have e := (project_boundary x w).symm.trans
      ((congrArg ((LC x).d ((n+1 : ℕ) : ℤ) n) hw).trans hv)
    let c : IC M n := boundary ℤ ℤ (TopCat.of M) n w
    refine ⟨w,z - (t+c),(project_kernel _ _).mp ?_,?_⟩
    · rw [map_sub,map_add,show projectAt x n c = _ from e]
      abel
    · change z = t+c+(z-(t+c))
      abel
  · rintro ⟨w,u,hu,rfl⟩
    refine ⟨projectAt x (n+1) w,?_⟩
    change (LC x).d ((n+1 : ℕ) : ℤ) n (projectAt x (n+1) w) = _
    rw [project_boundary,map_add,map_add,(project_kernel _ _).mpr hu]
    unfold _root_.id
    abel

theorem ordinary_cycle (c : (AC M).cycles (n : ℤ)) :
    Cycle n ((degree M n).hom ((AC M).iCycles (n : ℤ) c)) := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary ℤ ℤ (TopCat.of M) n _ = 0
    rw [← ordinary_boundary_hom]
    have hc : (AC M).d ((n+1 : ℕ) : ℤ) n ((AC M).iCycles ((n+1 : ℕ) : ℤ) c) = 0 :=
      congrArg (fun f => f c) ((AC M).iCycles_d ((n+1 : ℕ) : ℤ) (n : ℤ))
    rw [hc,map_zero]

open P202Specs.LocalOrientation (pointMap supportedPair restrictPoint)
open P202Specs.CompactOrientation (absoluteToSupported)
open P202Specs.LocalOrientation (LocalChoice SupportedGroup)
open P202Specs.CompactOrientation (HasLocalValues)
open P202.CompactOrientation
open scoped Topology
open private IndexGeometry.GEO12.Support.GoodCover.euclideanAtlas from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GoodCover

def Realized (v : LocalChoice ℤ M.dim M) (K : Set M) : Prop :=
  ∃ g : SupportedGroup ℤ M K M.dim, HasLocalValues ℤ v K g

/-- A chain closed relative to a point stays closed over a neighborhood, since
its boundary factors through a compact set avoiding the point. -/
theorem realize_near (v : LocalChoice ℤ M.dim M) (x : M) (z : IC M M.dim)
    (hz : (LC x).d (M.dim : ℤ) ((M.dim : ℤ)-1) (projectAt x M.dim z) = 0)
    (he : ∀ᶠ y in 𝓝 x, ∀ a : (LC y).cycles (M.dim : ℤ),
      (LC y).iCycles (M.dim : ℤ) a = projectAt y M.dim z →
      (LC y).homologyπ (M.dim : ℤ) a = v y) :
    ∃ K ∈ 𝓝 x, Realized v K := by
  let i : ℤ := M.dim
  let c := (degree M M.dim).inv z
  have hq : (toLocal x).f (i-1) ((AC M).d i (i-1) c) = 0 :=
    (congrArg (fun f => f c) ((toLocal x).comm i (i-1))).symm.trans hz
  obtain ⟨b,hb⟩ := (projection_kernel ℤ (localPair M x) _ _).mp hq
  obtain ⟨B,hB,hBx,hfactor⟩ := ordinary_chain_compact_factor ℤ
    (X := TopCat.of M) {y | y ≠ x} (i-1) b
  let K : Set M := Bᶜ ∩ {y | ∀ a : (LC y).cycles i,
      (LC y).iCycles i a = projectAt y M.dim z → (LC y).homologyπ i a = v y}
  have hk : K ∈ 𝓝 x :=
    Filter.inter_mem (hB.isClosed.isOpen_compl.mem_nhds (fun hx => hBx hx rfl)) he
  obtain ⟨u,hu⟩ := hfactor Kᶜ (fun _ hy hky => hky.1 hy)
  let P := supportedPair M K
  let Q := ordinary ℤ ℤ P
  let q := projection (ordinaryFunctor ℤ ℤ) P
  have hzero : q.f (i-1) ((AC M).d i (i-1) c) = 0 :=
    (projection_kernel ℤ P _ _).mpr ⟨u,hu.trans hb⟩
  have hd : Q.d i (i-1) (q.f i c) = 0 :=
    (congrArg (fun f => f c) (q.comm i (i-1))).trans hzero
  let w := chainCycle Q i (q.f i c) hd
  refine ⟨K,hk,Q.homologyπ i w,?_⟩
  intro y hy
  let t := relativeMap (ordinaryFunctor ℤ ℤ) (pointMap hy)
  change homologyMap t i (Q.homologyπ i w) = v y
  have hn := congrArg (fun f => f w) (homologyπ_naturality t i)
  simp only [ModuleCat.comp_apply] at hn
  rw [hn]
  apply hy.2
  have ht := congrArg (fun f => f w) (cyclesMap_i t i)
  simp only [ModuleCat.comp_apply] at ht
  refine ht.trans ?_
  have hw : Q.iCycles i w = q.f i c := chainCycle_i _ _ _ _
  rw [hw]
  have hp : q ≫ t = toLocal y := by
    have hp' := projection_map (ordinaryFunctor ℤ ℤ) (pointMap hy)
    have hid : (ordinaryFunctor ℤ ℤ).map (pointMap hy).map = 𝟙 _ :=
      (ordinaryFunctor ℤ ℤ).map_id _
    rw [hid,Category.id_comp] at hp'
    exact hp'
  exact congrArg (fun f => f.f i c) hp

theorem glue (h : Closed M) (v : LocalChoice ℤ M.dim M)
    (hv : ∀ x : M, ∃ K ∈ 𝓝 x, Realized v K) : Realized v Set.univ := by
  let : CompactSpace M := h.1
  obtain ⟨S,_,_⟩ := IndexGeometry.GEO12.Support.GoodCover.euclideanAtlas M h
  choose K hk hr using hv
  unfold Realized at hr
  choose g hg using hr
  choose C hn hs hc using fun x => local_compact_nhds (hk x)
  obtain ⟨s,_,he⟩ := isCompact_univ.elim_nhds_subcover C (fun x _ => hn x)
  rw [Set.eq_univ_of_univ_subset he |>.symm]
  apply finite_compact_union (Realized v) _ _ s C (fun x _ => hc x)
  · intro i _ L _ hL
    exact ⟨_,hasLocalValues_restrict ℤ (hL.trans (hs i)) (hg i)⟩
  · exact ⟨0,fun x hx => False.elim hx⟩
  · rintro A B ha hb ⟨a,ha'⟩ ⟨b,hb'⟩ _
    have hi : P202.LocalOrientation.supportLinear ℤ Set.inter_subset_left M.dim a =
        P202.LocalOrientation.supportLinear ℤ Set.inter_subset_right M.dim b :=
      hasLocalValues_unique ℤ (localDetection ℤ M.dim M S.topologicalManifold _
        (ha.inter_right hb.isClosed))
        (hasLocalValues_restrict ℤ Set.inter_subset_left ha')
        (hasLocalValues_restrict ℤ Set.inter_subset_right hb')
    obtain ⟨c, hca, hcb⟩ := (supportGluing ℤ A B ha hb).2 M.dim a b hi
    refine ⟨c, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · rw [← P202.LocalOrientation.restrictPoint_supportLinear ℤ
        Set.subset_union_left hx M.dim c, hca]
      exact ha' x hx
    · rw [← P202.LocalOrientation.restrictPoint_supportLinear ℤ
        Set.subset_union_right hx M.dim c, hcb]
      exact hb' x hx

theorem fundamental_of_local (h : Closed M) (o : Orientation M)
    (v : LocalChoice ℤ M.dim M)
    (hv : ∀ x : M, ∃ K ∈ 𝓝 x, Realized v K)
    (agree : ∀ x : M, ∃ σ r, ∃ (s : ℤ), ∃ (hr : 0 < r) (hc : Centered x σ r),
      (s : ℝ) = o.sign x (Geometry.basis x) ∧
      (LC x).homologyπ (M.dim : ℤ) (localCycle hr hc s) = v x) :
    ∃ z, Fundamental o z := by
  obtain ⟨b,hb⟩ := glue h v hv
  obtain ⟨g,hg'⟩ := (absoluteToSupported_bijective (M := M) ℤ M.dim).2 b
  have hg : HasLocalValues ℤ v Set.univ (absoluteToSupported ℤ M M.dim g) := hg'.symm ▸ hb
  obtain ⟨c,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((AC M).homologyπ (M.dim : ℤ))).mp inferInstance g
  refine ⟨_,ordinary_cycle c,?_⟩
  intro x
  obtain ⟨σ,r,s,hr,hc,hs,he⟩ := agree x
  have hv := hg x (Set.mem_univ x)
  have hp := congrArg (fun f => homologyMap f (M.dim : ℤ))
    (projection_map (ordinaryFunctor ℤ ℤ) (pointMap (Set.mem_univ x)))
  have hid : (ordinaryFunctor ℤ ℤ).map (pointMap (Set.mem_univ x)).map = 𝟙 _ :=
    (ordinaryFunctor ℤ ℤ).map_id _
  rw [hid, Category.id_comp, homologyMap_comp] at hp
  have hv' : (LC x).homologyπ (M.dim : ℤ) (cyclesMap (toLocal x) (M.dim : ℤ) c) =
      (LC x).homologyπ (M.dim : ℤ) (localCycle hr hc s) := by
    rw [he]
    exact (congrArg (fun f => f c) (homologyπ_naturality (toLocal x) (M.dim : ℤ)).symm).trans
      ((congrArg (fun f => f ((AC M).homologyπ (M.dim : ℤ) c)) hp.symm).trans hv)
  have ha : (LC x).iCycles (M.dim : ℤ) (cyclesMap (toLocal x) (M.dim : ℤ) c) =
      projectAt x M.dim ((degree M M.dim).hom ((AC M).iCycles (M.dim : ℤ) c)) := by
    exact (congrArg (fun f => f c) (cyclesMap_i (toLocal x) (M.dim : ℤ))).trans
      (congrArg ((toLocal x).f (M.dim : ℤ)) (Iso.hom_inv_id_apply (degree M M.dim) _).symm)
  obtain ⟨w,u,hu,eq⟩ := (local_difference x _ _ _ (Finsupp.single σ s)
    ha (chainCycle_i _ _ _ _)).mp hv'
  exact ⟨σ,r,s,w,u,hr,hs,hc,hu,eq⟩

structure SignedSimplex (o : Orientation M) (x : M) where
  σ : Simplex (TopCat.of M) M.dim
  r : ℝ
  s : ℤ
  hr : 0 < r
  hc : Centered x σ r
  safe : Safe x σ
  hs : (s : ℝ) = o.sign x (Geometry.basis x)

def signedSimplex (h : Closed M) (o : Orientation M) (x : M) : SignedSimplex o x := by
  apply Classical.choice
  obtain ⟨σ,r,hr,hc,hS⟩ := centered_exists h x
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (o.unit x (Geometry.basis x)) with e|e
  · exact ⟨⟨σ,r,1,hr,hc,hS,by simp [e]⟩⟩
  · exact ⟨⟨σ,r,-1,hr,hc,hS,by simp [e]⟩⟩

def localValues (h : Closed M) (o : Orientation M) :
    P202Specs.LocalOrientation.LocalChoice ℤ M.dim M :=
  fun x => let a := signedSimplex h o x
           (LC x).homologyπ (M.dim : ℤ) (localCycle a.hr a.hc a.s)

theorem fundamental_of_compatibility (h : Closed M) (o : Orientation M)
    (hv : ∀ x : M, ∃ K ∈ 𝓝 x, Realized (localValues h o) K) :
    ∃ z, Fundamental o z := by
  apply fundamental_of_local h o _ hv
  intro x
  let a := signedSimplex h o x
  exact ⟨a.σ,a.r,a.s,a.hr,a.hc,a.hs,rfl⟩

def signedChain (h : Closed M) (o : Orientation M) (x : M) : IC M M.dim :=
  Finsupp.single (signedSimplex h o x).σ (signedSimplex h o x).s

def CompatibleAt (h : Closed M) (o : Orientation M) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, ∃ (w : IC M (M.dim+1)) (u : IC M M.dim),
    (∀ τ ∈ u.support, ∀ t, simplexEquiv (TopCat.of M) M.dim τ t ≠ y) ∧
    signedChain h o x = signedChain h o y +
      @id (IC M M.dim) (boundary ℤ ℤ (TopCat.of M) M.dim w) + u

theorem fundamental_of_nearby (h : Closed M) (o : Orientation M)
    (hc : ∀ x : M, CompatibleAt h o x) : ∃ z, Fundamental o z := by
  apply fundamental_of_compatibility h o
  intro x
  let a := signedSimplex h o x
  apply realize_near _ x (signedChain h o x)
    (centered_relative a.σ (centered_hits a.hr a.hc) a.s)
  filter_upwards [hc x] with y hy
  intro c hc'
  let b := signedSimplex h o y
  exact (local_difference y c (localCycle b.hr b.hc b.s) _ (signedChain h o y)
    hc' (chainCycle_i _ _ _ _)).mpr hy

theorem existence_dim_zero (h : Closed M) (o : Orientation M) (hd : M.dim = 0) :
    ∃ z, Fundamental o z := by
  apply fundamental_of_nearby h o
  intro x
  have : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
  filter_upwards [((isOpen_extChartAt_source (I := M.model) x).mem_nhds
    (mem_extChartAt_source x))] with y hy
  have e : y = x := (extChartAt M.model x).injOn hy (mem_extChartAt_source x)
    (Subsingleton.elim _ _)
  subst y
  exact ⟨0,0,by simp,by simp⟩

theorem existence_empty (h : Closed M) (o : Orientation M) [IsEmpty M] :
    ∃ z, Fundamental o z :=
  fundamental_of_nearby h o isEmptyElim

/-- The ordered vertex list 1,0,1,2,... gives the transposition relation
modulo chains missing the center. -/
def repeated (hn : 0 < n) (j : Fin (n+2)) : Fin (n+1) :=
  ⟨if j.val = 0 then 1 else j.val - 1, by split <;> omega⟩

def reorder {m : ℕ} (σ : Simplex (TopCat.of M) n)
    (f : Fin (m+1) → Fin (n+1)) : Simplex (TopCat.of M) m :=
  (simplexEquiv (TopCat.of M) m).symm ((simplexEquiv (TopCat.of M) n σ).comp
    ⟨StdSimplex.map f,StdSimplex.continuous_map ℝ f⟩)

theorem reorder_face (hn : 0 < n) (σ : Simplex (TopCat.of M) n)
    (i : Fin (n+2)) :
    face i (reorder σ (repeated hn)) = reorder σ (repeated hn ∘ i.succAbove) := by
  apply (simplexEquiv _ _).injective
  rw [P202.SingularChains.simplexEquiv_face]
  unfold reorder
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  ext t
  exact congrArg (simplexEquiv (TopCat.of M) n σ)
    (StdSimplex.map_comp t i.succAbove (repeated hn)).symm

def exchange (hn : 0 < n) : Fin (n+1) → Fin (n+1) :=
  Equiv.swap 0 ⟨1,by omega⟩

theorem repeated_two (hn : 0 < n) :
    repeated hn ∘ (⟨2,by omega⟩ : Fin (n+2)).succAbove = exchange hn := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [exchange,Fin.succAbove,repeated]
  by_cases h' : i = (⟨1,by omega⟩ : Fin (n+1))
  · subst i
    unfold exchange
    rw [Equiv.swap_apply_right]
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, repeated]
    norm_num
  unfold exchange
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove,repeated]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.lt_def, Fin.val_castSucc] at h h' ⊢
  split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] at * <;> omega

theorem exchange_boundary (hn : 0 < n) (x : M) (σ : Simplex (TopCat.of M) n)
    (hits : ∀ t, simplexEquiv (TopCat.of M) n σ t = x → ∀ j, t.weights j ≠ 0)
    (s : ℤ) :
    projectAt x n (boundary ℤ ℤ (TopCat.of M) n
      (Finsupp.single (reorder σ (repeated hn)) s)) =
    projectAt x n (Finsupp.single σ s) +
      projectAt x n (Finsupp.single (reorder σ (exchange hn)) s) := by
  classical
  let k : Fin (n+2) := ⟨2,by omega⟩
  have hk : (0 : Fin (n+2)) ≠ k := by simp [k,Fin.ext_iff]
  rw [P202.SingularChains.boundary_single,map_sum]
  rw [← Finset.sum_subset (Finset.subset_univ ({0,k} : Finset (Fin (n+2))))]
  · have hid : repeated hn ∘ (0 : Fin (n+2)).succAbove = id := by
      funext j
      simp [repeated]
    have hr : reorder σ id = σ := by
      apply (simplexEquiv _ _).injective
      unfold reorder
      rw [Equiv.apply_symm_apply]
      ext t
      exact congrArg (simplexEquiv (TopCat.of M) n σ) (StdSimplex.map_id t)
    rw [Finset.sum_pair hk,reorder_face,reorder_face,hid,hr,show
      repeated hn ∘ k.succAbove = exchange hn from repeated_two hn]
    simp [k]
  · intro i _ hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [map_zsmul,reorder_face]
    suffices projectAt x n (Finsupp.single (reorder σ (repeated hn ∘ i.succAbove)) s) = 0
      by rw [this,zsmul_zero]
    apply (project_kernel _ _).mpr
    intro τ ht t
    have hτ := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
    subst τ
    unfold reorder
    rw [Equiv.apply_symm_apply]
    intro he
    let l : Fin (n+1) := ⟨i.val-1,by omega⟩
    apply hits (t.map (repeated hn ∘ i.succAbove)) he l
    change t.weights.mapDomain (repeated hn ∘ i.succAbove) l = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j,hj⟩
    have hne := i.succAbove_ne j
    have heq := congrArg Fin.val hj
    simp only [Function.comp_apply,repeated,l] at heq
    unfold k at hi
    simp only [Ne, Fin.ext_iff, Fin.val_zero] at hi hne
    change (if (i.succAbove j).val = 0 then 1 else (i.succAbove j).val - 1) = i.val-1 at heq
    split at heq <;> omega

open P202Specs.SpheresDisks (simplexPair affineChainZ affineChain affineSimplex relativeAffineChain)
open P202Specs.PrismHomotopy (PairHomotopy)
open scoped Simplicial
open Opposite

def DeformsAt (x : M) (σ τ : Simplex (TopCat.of M) n) : Prop :=
  ∃ f g : simplexPair n ⟶ localPair M x,
    f.map.hom = simplexEquiv (TopCat.of M) n σ ∧
    g.map.hom = simplexEquiv (TopCat.of M) n τ ∧ Nonempty (PairHomotopy f g)

def affineCycle (n : ℕ) (s : ℤ) :=
  chainCycle (ordinary ℤ ℤ (simplexPair n)) (n : ℤ) (relativeAffineChain ℤ ℤ n s)
    (P202.SpheresDisks.relativeAffineChain_cycle ℤ ℤ n s)

theorem affine_image (x : M) (σ : Simplex (TopCat.of M) n)
    (f : simplexPair n ⟶ localPair M x) (hf : f.map.hom = simplexEquiv (TopCat.of M) n σ)
    (s : ℤ) :
    (LC x).iCycles (n : ℤ)
      (cyclesMap (relativeMap (ordinaryFunctor ℤ ℤ) f) (n : ℤ) (affineCycle n s)) =
        projectAt x n (Finsupp.single σ s) := by
  have he : (TopCat.toSSet.map f.map).app (op ⦋n⦌) (affineSimplex n) = σ := by
    apply (simplexEquiv _ _).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    unfold affineSimplex
    erw [Equiv.apply_symm_apply,hf]
    rfl
  have ht := congrArg (fun a => a (affineCycle n s))
    (cyclesMap_i (relativeMap (ordinaryFunctor ℤ ℤ) f) (n : ℤ))
  simp only [ModuleCat.comp_apply] at ht
  refine ht.trans ?_
  have hw : (ordinary ℤ ℤ (simplexPair n)).iCycles (n : ℤ) (affineCycle n s) =
      relativeAffineChain ℤ ℤ n s := chainCycle_i _ _ _ _
  rw [hw]
  have hq := congrArg (fun a => a.f (n : ℤ) (affineChainZ ℤ ℤ n s))
    (projection_map (ordinaryFunctor ℤ ℤ) f)
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply] at hq
  refine hq.trans ?_
  unfold affineChainZ affineChain
  erw [ordinary_chainMap_inv,P202.SingularChains.chainMap_single,he]
  rfl

theorem deformation_difference (x : M) (σ τ : Simplex (TopCat.of M) n)
    (h : DeformsAt x σ τ) (s : ℤ) :
    ∃ (w : IC M (n+1)) (u : IC M n),
      (∀ ρ ∈ u.support, ∀ t, simplexEquiv (TopCat.of M) n ρ t ≠ x) ∧
      Finsupp.single σ s = Finsupp.single τ s +
        @id (IC M n) (boundary ℤ ℤ (TopCat.of M) n w) + u := by
  obtain ⟨f,g,hf,hg,⟨H⟩⟩ := h
  apply (local_difference x _ _ _ _ (affine_image x σ f hf s) (affine_image x τ g hg s)).mp
  have hn (a : simplexPair n ⟶ localPair M x) :=
    congrArg (fun b => b (affineCycle n s))
      (homologyπ_naturality (relativeMap (ordinaryFunctor ℤ ℤ) a) (n : ℤ))
  have h1 := hn f
  have h2 := hn g
  simp only [ModuleCat.comp_apply] at h1 h2
  exact h1.symm.trans ((congrArg (fun a => a
    ((ordinary ℤ ℤ (simplexPair n)).homologyπ (n : ℤ) (affineCycle n s)))
      (P202.PrismHomotopy.relativeHomology ℤ ℤ H (n : ℤ)).1).trans h2)

theorem compatible_of_deforms (h : Closed M) (o : Orientation M) (x : M) (hn : 0 < M.dim)
    (hd : ∀ᶠ y in 𝓝 x, let a := signedSimplex h o x
                       let b := signedSimplex h o y
                       (a.s = b.s ∧ DeformsAt y a.σ b.σ) ∨
                       (a.s = -b.s ∧ DeformsAt y a.σ (reorder b.σ (exchange hn)))) :
    CompatibleAt h o x := by
  filter_upwards [hd] with y hy
  let a := signedSimplex h o x
  let b := signedSimplex h o y
  unfold signedChain
  change ∃ (w : IC M (M.dim+1)) (u : IC M M.dim), (∀ τ ∈ u.support, ∀ t, simplexEquiv (TopCat.of M) M.dim τ t ≠ y) ∧ Finsupp.single a.σ a.s = Finsupp.single b.σ b.s + @id (IC M M.dim) (boundary ℤ ℤ (TopCat.of M) M.dim w) + u
  rcases hy with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · rw [show a.s = b.s from hs]
    exact deformation_difference y _ _ hd b.s
  obtain ⟨w,u,hu,he⟩ := deformation_difference y _ _ hd a.s
  let c : IC M (M.dim+1) := Finsupp.single (reorder b.σ (repeated hn)) a.s
  let d : IC M (M.dim+1) →ₗ[ℤ] IC M M.dim := boundary ℤ ℤ (TopCat.of M) M.dim
  let v : IC M M.dim := Finsupp.single a.σ a.s - (Finsupp.single b.σ b.s + d (w+c))
  refine ⟨w+c,v,(project_kernel _ _).mp ?_,?_⟩
  · have hx := exchange_boundary hn y b.σ (fun t ht j => by
      rw [centered_hits b.hr b.hc t ht j]
      positivity) a.s
    change projectAt y M.dim (d c) = _ at hx
    change Finsupp.single a.σ a.s = Finsupp.single (reorder b.σ (exchange hn)) a.s +
      d w + u at he
    unfold v
    rw [he,map_sub,map_add,map_add,map_add,map_add,map_add,hx,(project_kernel _ _).mpr hu]
    rw [show a.s = -b.s from hs,Finsupp.single_neg,Finsupp.single_neg,map_neg,map_neg]
    abel
  · unfold v
    unfold _root_.id
    change _ = Finsupp.single b.σ b.s + d (w+c) + _
    abel

open IndexGeometry.GEO12.Geometry
def chartLinear (x y : M) (hy : y ∈ (extChartAt M.model x).source) :
    Tangent M y ≃L[ℝ] Model M :=
  (isInvertible_mfderiv_extChartAt hy).choose

def movingFrame (x y : M) : Frame M y := by
  classical
  exact if hy : y ∈ (extChartAt M.model x).source then
    (Pi.basisFun ℝ (Fin M.dim)).map (chartLinear x y hy).symm.toLinearEquiv
  else basis y

theorem movingFrame_apply (x y : M) (hy : y ∈ (extChartAt M.model x).source)
    (i : Fin M.dim) : movingFrame x y i = coordField x i y := by
  let L := chartLinear x y hy
  have hl : L.toContinuousLinearMap =
      mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model x) y :=
    (isInvertible_mfderiv_extChartAt hy).choose_spec
  apply L.injective
  unfold movingFrame
  rw [dite_eq_left hy,Module.Basis.map_apply]
  refine (L.apply_symm_apply _).trans ?_
  change _ = L.toContinuousLinearMap _
  rw [hl]
  unfold coordField Geometry.extend components
  erw [(isInvertible_mfderiv_extChartAt hy).self_apply_inverse]
  rw [mfderiv_extChartAt_self]
  rfl

theorem movingFrame_smooth (x : M) :
    FrameOn M (extChartAt M.model x).source (movingFrame x) := by
  intro i
  apply (Transport.Native.extend_smooth x (basis x i)).congr
  intro y hy
  dsimp only
  rw [movingFrame_apply _ _ hy]
  rfl

theorem sign_near (o : Orientation M) (x : M) :
    ∀ᶠ y in 𝓝 x, o.sign y (movingFrame x y) = o.sign x (basis x) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hc := (o.continuous _ ho _ (movingFrame_smooth x)).continuousAt (ho.mem_nhds hx)
  have he : movingFrame x x = basis x := by
    ext i
    rw [movingFrame_apply _ _ hx]
    exact Transport.Native.extend_self x _
  have ht := hc.eventually (Metric.ball_mem_nhds _ (show (0:ℝ) < 1 by norm_num))
  filter_upwards [ht] with y hy
  change dist (o.sign y (movingFrame x y)) (o.sign x (movingFrame x x)) < 1 at hy
  rw [he,Real.dist_eq] at hy
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (o.unit y (movingFrame x y)) with e|e <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (o.unit x (basis x)) with f|f <;>
      rw [e,f] at hy ⊢ <;> norm_num at *


def transition (x y : M) (hy : y ∈ (extChartAt M.model x).source) :
    Model M ≃L[ℝ] Model M :=
  (tangentSpaceCastModel M.model y).symm.trans (chartLinear x y hy)

theorem transition_deriv (h : Closed M) (x y : M)
    (hy : y ∈ (extChartAt M.model x).source) :
    HasFDerivAt (extChartAt M.model x ∘ (extChartAt M.model y).symm)
      (transition x y hy).toContinuousLinearMap (extChartAt M.model y y) := by
  have hd : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model x) y :=
    mdifferentiableAt_extChartAt (by simpa using hy)
  have hi : extChartAt M.model y y ∈ interior (Set.range M.model) :=
    (M.model.isInteriorPoint_iff_not_isBoundaryPoint y).mpr
      (show y ∉ M.model.boundary M by simp [h.2])
  have hd' := hd.hasMFDerivAt.2.hasFDerivAt (mem_interior_iff_mem_nhds.mp hi)
  rw [← (isInvertible_mfderiv_extChartAt hy).choose_spec] at hd'
  exact hd'

theorem transition_matrix (x y : M) (hy : y ∈ (extChartAt M.model x).source) :
    (movingFrame x y).toMatrix (basis y) =
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin M.dim)) (Pi.basisFun ℝ (Fin M.dim))
      (transition x y hy).toLinearEquiv.toLinearMap := by
  unfold movingFrame
  rw [dite_eq_left hy]
  ext i j
  rw [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
  rfl

def transitionDet (x y : M) (hy : y ∈ (extChartAt M.model x).source) : ℝ :=
  LinearMap.det (transition x y hy).toLinearEquiv.toLinearMap

theorem nearby_sign (h : Closed M) (o : Orientation M) (x : M) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (extChartAt M.model x).source,
      (signedSimplex h o y).s = (if 0 < transitionDet x y hy then 1 else -1) *
        (signedSimplex h o x).s := by
  filter_upwards [sign_near o x] with y he
  intro hy
  have e := o.change y (movingFrame x y) (basis y)
  rw [transition_matrix x y hy,LinearMap.det_toMatrix,he] at e
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,Int.cast_ite,(signedSimplex h o y).hs,(signedSimplex h o x).hs]
  simpa only [Int.cast_neg,Int.cast_one,transitionDet] using e

def ChartDeformation (M : Manifold) (hn : 0 < M.dim) : Prop :=
  ∀ (x : M) (σ : Simplex (TopCat.of M) M.dim) (r : ℝ), 0 < r → Centered x σ r → Safe x σ →
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (extChartAt M.model x).source)
      (τ : Simplex (TopCat.of M) M.dim) (s : ℝ), 0 < s → Centered y τ s → Safe y τ →
        DeformsAt y σ (if 0 < transitionDet x y hy then τ else reorder τ (exchange hn))

theorem existence_of_chart_deformation (h : Closed M) (o : Orientation M)
    (hd : ∀ hn : 0 < M.dim, ChartDeformation M hn) : ∃ z, Fundamental o z := by
  rcases Nat.eq_zero_or_pos M.dim with he|hn
  · exact existence_dim_zero h o he
  apply fundamental_of_nearby h o
  intro x
  apply compatible_of_deforms h o x hn
  let a := signedSimplex h o x
  filter_upwards [nearby_sign h o x, hd hn x a.σ a.r a.hr a.hc a.safe,
    (isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x)]
    with y hs ht hy
  let b := signedSimplex h o y
  specialize ht hy b.σ b.r b.hr b.hc b.safe
  specialize hs hy
  by_cases hp : 0 < transitionDet x y hy
  · rw [ite_eq_left hp] at ht
    rw [ite_eq_left hp,one_mul] at hs
    exact Or.inl ⟨hs.symm,ht⟩
  · rw [ite_eq_right hp] at ht
    rw [ite_eq_right hp,neg_one_mul] at hs
    exact Or.inr ⟨by rw [hs,neg_neg],ht⟩

end IndexGeometry.GEO12.DeRhamCompare.SignedFundamental
end


noncomputable section
open CategoryTheory P202Specs.SingularChains Convexity Filter
open scoped Manifold Topology
namespace IndexGeometry.GEO12.DeRhamCompare.SignedFundamental
open IndexGeometry.GEO12.Geometry (Model)
variable {M : Manifold} {n : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n+1))
abbrev E (n : ℕ) := Fin n → ℝ
def Edge (t : Δ n) := ∃ i, t.weights i = 0
def q (t : Δ n) : E n := fun i => t.weights i.succ - ((n:ℝ)+1)⁻¹
@[fun_prop] lemma q_cont : Continuous (q (n := n)) :=
  continuous_pi fun i => (StdSimplex.continuous_weights_apply ℝ i.succ).sub continuous_const

lemma q_ne {t : Δ n} (ht : Edge t) : q t ≠ 0 := by
  intro he
  have h := center_weights t (fun i => sub_eq_zero.mp (congrFun he i))
  obtain ⟨j,hj⟩ := ht
  rw [h] at hj
  exact (by positivity : 0 < ((n:ℝ)+1)⁻¹).ne' hj

def Moves {X : Type} [TopologicalSpace X] (x : X) (f g : Δ n → X) :=
  ∃ H : unitInterval × Δ n → X, Continuous H ∧ (∀ t, H (0,t) = f t) ∧
    (∀ t, H (1,t) = g t) ∧ ∀ u t, Edge t → H (u,t) ≠ x

variable {X : Type} [TopologicalSpace X] {p : X} {f g k : Δ n → X}
lemma Moves.symm (h : Moves p f g) : Moves p g f := by
  obtain ⟨H,hc,h0,h1,he⟩ := h
  exact ⟨fun z => H (unitInterval.symm z.1,z.2),by fun_prop,
    by simpa using h1,by simpa using h0,fun _ _ => he _ _⟩

lemma Moves.trans (h : Moves p f g) (j : Moves p g k) : Moves p f k := by
  obtain ⟨H,hc,h0,h1,he⟩ := h
  obtain ⟨G,gc,g0,g1,ge⟩ := j
  let a : C(Δ n,X) := ⟨f, (show Continuous (fun t => H (0,t)) by fun_prop).congr h0⟩
  let b : C(Δ n,X) := ⟨g, (show Continuous (fun t => H (1,t)) by fun_prop).congr h1⟩
  let c : C(Δ n,X) := ⟨k, (show Continuous (fun t => G (1,t)) by fun_prop).congr g1⟩
  let P := fun d : C(Δ n,X) => ∀ t, Edge t → d t ≠ p
  let A : ContinuousMap.HomotopyWith a b P := ⟨⟨⟨H,hc⟩,h0,h1⟩,he⟩
  let B : ContinuousMap.HomotopyWith b c P := ⟨⟨⟨G,gc⟩,g0,g1⟩,ge⟩
  let C := A.trans B
  exact ⟨C,C.continuous,C.map_zero_left,C.map_one_left,C.prop'⟩

lemma Moves.deforms {x : M} {σ τ : Simplex (TopCat.of M) n}
    (h : Moves x (simplexEquiv (TopCat.of M) n σ) (simplexEquiv (TopCat.of M) n τ)) :
    DeformsAt x σ τ := by
  obtain ⟨H,hc,h0,h1,he⟩ := h
  refine ⟨⟨TopCat.ofHom (simplexEquiv (TopCat.of M) n σ),?_⟩,
    ⟨TopCat.ofHom (simplexEquiv (TopCat.of M) n τ),?_⟩,rfl,rfl,
    ⟨⟨⟨⟨H,hc⟩,h0,h1⟩, fun u t => he u t.val t.property⟩⟩⟩
  · intro t ht
    exact (h0 t) ▸ he 0 t ht
  · intro t ht
    exact (h1 t) ▸ he 1 t ht

def mix (u : unitInterval) (a b : E n) := (1-(u:ℝ)) • a + (u:ℝ) • b
@[simp] lemma mix_zero (a b : E n) : mix 0 a b = a := by simp [mix]
@[simp] lemma mix_one (a b : E n) : mix 1 a b = b := by simp [mix]
lemma mix_same (u : unitInterval) (a b : E n) (i : Fin n) (h : a i = b i) :
    mix u a b i = a i := by simp [mix,← h]; ring

def flipQ (hn : 0 < n) (t : Δ n) := q (t.map (exchange hn))
def reflMat (hn : 0 < n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i = ⟨0, hn⟩ then -1 else 1)

lemma flip_apply (hn : 0 < n) (t : Δ n) (i : Fin n) :
    (reflMat hn).mulVec (flipQ hn t) i =
      if i = ⟨0,hn⟩ then -(t.weights 0 - ((n:ℝ)+1)⁻¹) else q t i := by
  rw [reflMat,Matrix.mulVec_diagonal]
  have e : (t.map (exchange hn)).weights i.succ = t.weights (exchange hn i.succ) := by
    unfold exchange
    exact Finsupp.mapDomain_equiv_apply _ _
  unfold flipQ q
  rw [e]
  by_cases hi : i = ⟨0,hn⟩
  · subst i
    simp [exchange,show (⟨0,hn⟩ : Fin n).succ = ⟨1,by omega⟩ from rfl]
  · have h1 : i.succ ≠ (⟨1,by omega⟩ : Fin (n+1)) := by
      simp only [Ne,Fin.ext_iff,Fin.val_succ] at hi ⊢
      omega
    simp [hi,exchange,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) h1]

lemma flip_moves (hn : 0 < n) : Moves (0 : E n) q
    (fun t => (reflMat hn).mulVec (flipQ hn t)) := by
  refine ⟨fun z => mix z.1 (q z.2) ((reflMat hn).mulVec (flipQ hn z.2)),?_,
    by simp,by simp,?_⟩
  · have hc := StdSimplex.continuous_map ℝ (exchange hn)
    unfold mix flipQ
    fun_prop
  intro u t ht he
  let j : Fin n := ⟨0,hn⟩
  have hz (i : Fin n) (hi : i ≠ j) : q t i = 0 :=
    (mix_same u _ _ i (by rw [flip_apply,ite_eq_right hi])).symm.trans (congrFun he i)
  have hs : ∑ i, q t i = q t j := Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ hi => hz i hi)
  have hw : ∑ i, t.weights i = 1 := by simp
  rw [Fin.sum_univ_succ] at hw
  have hv : ((n:ℝ)+1) * ((n:ℝ)+1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hj : q t j = -(t.weights 0 - ((n:ℝ)+1)⁻¹) := by
    simp only [q,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hs ⊢
    linarith
  apply q_ne ht
  ext i
  by_cases hi : i = j
  · subst i
    exact (mix_same u _ _ j (by rw [flip_apply,ite_eq_left rfl,hj])).symm.trans (congrFun he j)
  exact hz i hi


lemma linear_moves (hn : 0 < n) (L : E n ≃L[ℝ] E n) :
    Moves (0 : E n) q (fun t =>
      L (if 0 < LinearMap.det L.toLinearEquiv.toLinearMap then q t else flipQ hn t)) := by
  let A := LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
    L.toLinearEquiv.toLinearMap
  have ha : A.det = LinearMap.det L.toLinearEquiv.toLinearMap := LinearMap.det_toMatrix _ _
  have hm (v : E n) : A.mulVec v = L v := by
    simp [A]
  have hnz : A.det ≠ 0 := ha.symm ▸ L.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨γ,hγ⟩ := (FourVolumeAnalysis.AN17.orientationPaths n hn A hnz).symm
  let v := if 0 < A.det then (q (n:=n)) else flipQ hn
  have hv : Continuous v := by
    unfold v flipQ
    split
    · exact q_cont
    exact q_cont.comp (StdSimplex.continuous_map ℝ _)
  have h0 : Moves (0 : E n) q (fun t => (γ 0).mulVec (v t)) := by
    rw [γ.source]
    unfold v
    split
    · simp only [Matrix.one_mulVec]
      exact ⟨fun z => q z.2,by fun_prop,fun _ => rfl,fun _ => rfl,fun _ _ => q_ne⟩
    exact flip_moves hn
  apply h0.trans
  refine ⟨fun z => (γ z.1).mulVec (v z.2), by fun_prop, fun _ => rfl,?_,?_⟩
  · intro t
    dsimp only
    rw [γ.target,hm,← ha]
    simp only [v,ite_apply]
  intro u t ht he
  have hi := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (show (γ u).det ≠ 0 from hγ u)))
  have hz : v t = 0 := hi (he.trans (Matrix.mulVec_zero _).symm)
  obtain ⟨H,_,_,h1,he'⟩ := h0
  exact he' 1 t ht ((h1 t).trans (by dsimp only; rw [hz,Matrix.mulVec_zero]))

lemma small_family {T : Type} [TopologicalSpace T] [CompactSpace T]
    (F : T → E n) (hf : Continuous F) {U : Set (E n)} (hu : U ∈ 𝓝 0) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ t, r • F t ∈ U := by
  have he := isCompact_univ (X := T) |>.eventually_forall_of_forall_eventually
    (x₀ := (0:ℝ)) (P := fun r t => r • F t ∈ U) (fun t _ =>
      (show Continuous (fun p : ℝ × T => p.1 • F p.2) by fun_prop).continuousAt
        (by simpa using hu))
  exact he.mono fun _ h t => h t (Set.mem_univ _)

lemma no_zero_mix {a b : E n} (h : ‖a-b‖ < ‖b‖) (u : unitInterval) :
    mix u a b ≠ 0 := by
  intro he
  have hv : (1-(u:ℝ)) • (a-b) = -b := by
    rw [smul_sub,sub_smul,one_smul]
    unfold mix at he
    rw [sub_smul,one_smul] at he
    rw [show a - (u:ℝ) • a = -((u:ℝ) • b) from eq_neg_of_add_eq_zero_left he]
    rw [sub_smul,one_smul]
    abel
  have hh := congrArg norm hv
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u.property.2),norm_neg] at hh
  nlinarith [u.property.1,norm_nonneg (a-b)]

lemma approx {F : E n → E n} {a : E n} {L : E n ≃L[ℝ] E n}
    (hf : HasFDerivAt F L.toContinuousLinearMap a) :
    ∀ᶠ v in 𝓝 (0:E n), v ≠ 0 → ‖F (a+v) - F a - L v‖ < ‖L v‖ := by
  let K : ℝ := ‖L.symm.toContinuousLinearMap‖₊
  have hk : 0 < K+1 := by unfold K; positivity
  filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).def
    (show 0 < (K+1)⁻¹ by positivity)] with v hv
  intro h
  refine lt_of_le_of_lt hv ?_
  apply (inv_mul_lt_iff₀ hk).mpr
  have hp : 0 < ‖L v‖ := norm_pos_iff.mpr ((map_ne_zero_iff L L.injective).mpr h)
  have hb : ‖v‖ ≤ K * ‖L v‖ := L.antilipschitzWith.le_mul_norm (map_zero L) v
  linarith

lemma mix_mem {U : Set (E n)} (h : Convex ℝ U) {a b : E n} (ha : a ∈ U) (hb : b ∈ U)
    (u : unitInterval) : mix u a b ∈ U :=
  h ha hb (sub_nonneg.mpr u.property.2) u.property.1 (by ring)

lemma tube {T : Type} [TopologicalSpace T] [CompactSpace T] (F : T → E n)
    (hf : Continuous F) {p : E n} {U : Set (E n)} (hu : U ∈ 𝓝 p) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ t, p + r • F t ∈ U :=
  small_family F hf (U := (fun v => p+v) ⁻¹' U)
    (by exact (continuous_const.add continuous_id).continuousAt (by simpa using hu))

abbrev e (x : M) := extChartAt M.model x

lemma lift_moves {x y : M} {f g : Δ M.dim → M} (H : unitInterval × Δ M.dim → Model M)
    (hc : Continuous H) (ht : ∀ z, H z ∈ (e x).target)
    (h0 : ∀ t, (e x).symm (H (0,t)) = f t) (h1 : ∀ t, (e x).symm (H (1,t)) = g t)
    (hne : ∀ u t, Edge t → H (u,t) ≠ e x y) : Moves y f g := by
  refine ⟨(e x).symm ∘ H,(continuousOn_extChartAt_symm x).comp_continuous hc ht,h0,h1,?_⟩
  intro u t h he
  exact hne u t h (((e x).right_inv (ht (u,t))).symm.trans (congrArg (e x) he))

lemma shrink {x y : M} {f : Δ M.dim → M} {v : Δ M.dim → Model M}
    (hv : Continuous v) (hn : ∀ t, Edge t → v t ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hf : ∀ t, f t ∈ (e x).source ∧ e x (f t) = e x x + r • v t)
    {U : Set (Model M)} (ho : IsOpen U) (hu : Convex ℝ U) (hs : U ⊆ (e x).target)
    (hm : ∀ t, e x (f t) ∈ U) (hy : e x y ∈ U)
    (hnear : ∀ t, Edge t → ‖e x y - e x x‖ < r * ‖v t‖) :
    ∀ᶠ d : ℝ in 𝓝 0, 0 < d →
      Moves y f (fun t => (e x).symm (e x y + d • v t)) := by
  filter_upwards [tube v hv (ho.mem_nhds hy)] with d hd
  intro hp
  apply lift_moves (x := x) (fun z => mix z.1 (e x x + r • v z.2) (e x y + d • v z.2))
  · unfold mix
    fun_prop
  · intro z
    apply hs
    exact mix_mem hu ((hf z.2).2 ▸ hm z.2) (hd z.2) _
  · intro t
    dsimp only
    rw [mix_zero,← (hf t).2,(e x).left_inv (hf t).1]
  · intro t
    simp
  intro u t ht he
  let a := (u:ℝ)
  have ha : 0 ≤ a := u.property.1
  have hb : 0 ≤ 1-a := sub_nonneg.mpr u.property.2
  have he' : ((1-a)*r + a*d) • v t = (1-a) • (e x y - e x x) := by
    change (1-a) • (e x x + r • v t) + a • (e x y + d • v t) = e x y at he
    rw [smul_add,smul_add] at he
    rw [add_smul,mul_smul,mul_smul,smul_sub,sub_smul,one_smul]
    linear_combination (norm := module) he
  have heq := congrArg norm he'
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hb,abs_of_nonneg (by positivity : 0 ≤ (1-a)*r + a*d)] at heq
  have hh := hnear t ht
  have hz := norm_pos_iff.mpr (hn t ht)
  rcases hb.eq_or_lt with hb|hb
  · rw [← hb,zero_mul,zero_add,zero_mul] at heq
    have : a = 1 := by linarith
    rw [this,one_mul] at heq
    exact (mul_pos hp hz).ne' heq
  nlinarith [mul_lt_mul_of_pos_left hh hb, mul_nonneg (mul_nonneg ha hp.le) hz.le]

lemma move_linear {x y : M} {v : Δ M.dim → Model M}
    (hm : Moves (0 : Model M) q v) (hu : (e x).target ∈ 𝓝 (e x y)) :
    ∀ᶠ d : ℝ in 𝓝 0, 0 < d →
      Moves y (fun t => (e x).symm (e x y + d • q t))
        (fun t => (e x).symm (e x y + d • v t)) := by
  obtain ⟨H,hc,h0,h1,he⟩ := hm
  filter_upwards [tube H hc hu] with d hd
  intro hp
  apply lift_moves (x := x) (fun z => e x y + d • H z)
  · fun_prop
  · exact hd
  · intro t
    simp only [h0]
  · intro t
    simp only [h1]
  intro u t ht
  exact fun h => (smul_ne_zero hp.ne' (he u t ht)) (add_left_cancel (h.trans (add_zero _).symm))

lemma move_transition (h : Closed M) {x y : M} (hy : y ∈ (e x).source)
    {v : Δ M.dim → Model M} (hv : Continuous v) (hn : ∀ t, Edge t → v t ≠ 0)
    {U : Set (Model M)} (ho : IsOpen U) (hu : Convex ℝ U) (hs : U ⊆ (e x).target)
    (hyU : e x y ∈ U) :
    ∀ᶠ d : ℝ in 𝓝 0, 0 < d →
      Moves y (fun t => (e y).symm (e y y + d • v t))
        (fun t => (e x).symm (e x y + d • transition x y hy (v t))) := by
  let a := e y y
  let F := e x ∘ (e y).symm
  let L := transition x y hy
  have ha : (e y).symm a = y := (e y).left_inv (mem_extChartAt_source y)
  have hF : F a = e x y := congrArg (e x) ha
  have hi : a ∈ interior (e y).target :=
    ModelWithCorners.isInteriorPoint_iff.mp
      ((M.model.isInteriorPoint_iff_not_isBoundaryPoint y).mpr
        (show y ∉ M.model.boundary M by simp [h.2]))
  have hsrc : (e y).symm ⁻¹' (e x).source ∈ 𝓝 a :=
    (continuousAt_extChartAt_symm (I := M.model) y).preimage_mem_nhds
      (by rw [ha]; exact extChartAt_source_mem_nhds' hy)
  have hd : HasFDerivAt F L.toContinuousLinearMap a := transition_deriv h x y hy
  have hU : F ⁻¹' U ∈ 𝓝 a := hd.continuousAt.preimage_mem_nhds
    (ho.mem_nhds (by rw [hF]; exact hyU))
  have he := approx (L := L) hd
  filter_upwards [tube v hv (mem_interior_iff_mem_nhds.mp hi), tube v hv hsrc,
    tube v hv hU,tube (fun t => L (v t)) (L.continuous.comp hv) (ho.mem_nhds hyU),
    small_family v hv (U := {w | w ≠ 0 → ‖F (a+w) - F a - L w‖ < ‖L w‖}) he]
    with d ht hX hA hB herr
  intro hp
  let A := fun t => F (a+d • v t)
  let B := fun t => e x y + d • L (v t)
  have ca : Continuous A :=
    (continuousOn_extChartAt x).comp_continuous
      ((continuousOn_extChartAt_symm y).comp_continuous
        (show Continuous (fun t => a+d • v t) by fun_prop) ht) hX
  have cb : Continuous B := by unfold B; fun_prop
  apply lift_moves (x := x) (fun z => mix z.1 (A z.2) (B z.2))
  · unfold mix
    fun_prop
  · intro z
    exact hs (mix_mem hu (hA z.2) (hB z.2) _)
  · intro t
    dsimp only
    rw [mix_zero]
    exact (e x).left_inv (hX t)
  · intro t
    dsimp only
    rw [mix_one]
  intro u t ht' heq
  have hb : ‖A t - e x y - L (d • v t)‖ < ‖L (d • v t)‖ := by
    rw [← hF]
    exact herr t (smul_ne_zero hp.ne' (hn t ht'))
  apply no_zero_mix hb u
  change mix u (A t) (e x y + d • L (v t)) = e x y at heq
  rw [map_smul]
  unfold mix at heq ⊢
  linear_combination (norm := module) heq

lemma near_edge (x : M) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, ∀ t : Δ M.dim, Edge t → ‖e x y - e x x‖ < r * ‖q t‖ := by
  have hk : IsCompact {t : Δ M.dim | Edge t} := by
    have he : {t : Δ M.dim | Edge t} =
        ⋃ i, {t : Δ M.dim | t.weights i = 0} := by ext; simp [Edge]
    rw [he]
    exact (isClosed_iUnion_of_finite (fun i => isClosed_eq
      (StdSimplex.continuous_weights_apply ℝ i) continuous_const)).isCompact
  apply hk.eventually_forall_of_forall_eventually
  intro t ht
  have hc : ContinuousAt (fun z : M × Δ M.dim => ‖e x z.1 - e x x‖) (x,t) :=
    ((continuousAt_extChartAt (I := M.model) x).comp
      continuousAt_fst |>.sub continuousAt_const).norm
  apply hc.eventually_lt (show ContinuousAt (fun z : M × Δ M.dim => r * ‖q z.2‖)
    (x,t) by fun_prop)
  simpa using mul_pos hr (norm_pos_iff.mpr (q_ne ht))

lemma centered_eq {x : M} {σ : Simplex (TopCat.of M) M.dim} {r : ℝ}
    (hc : Centered x σ r) (t : Δ M.dim) :
    let f := simplexEquiv (TopCat.of M) M.dim σ
    f t ∈ (e x).source ∧ e x (f t) = e x x + r • q t :=
  ⟨(hc t).1,funext (hc t).2⟩

theorem chart_deformation (h : Closed M) (hn : 0 < M.dim) : ChartDeformation M hn := by
  intro x σ r hr hc hsafe
  obtain ⟨U,ho,hu,hx,hs,hm⟩ := hsafe
  filter_upwards [near_edge x hr,(continuousAt_extChartAt (I := M.model) x).preimage_mem_nhds
    (ho.mem_nhds hx)] with y hnear hyU
  intro hy τ s hp ht hsafe'
  obtain ⟨V,vo,vu,vy,vs,vm⟩ := hsafe'
  let L := transition x y hy
  let D := transitionDet x y hy
  let p : Δ M.dim → Δ M.dim := if 0 < D then id else StdSimplex.map (exchange hn)
  let v : Δ M.dim → Model M := fun t => q (p t)
  have cv : Continuous v := by
    apply q_cont.comp
    unfold p
    split
    · exact continuous_id
    exact StdSimplex.continuous_map ℝ _
  have hmoves : Moves (0 : Model M) q (fun t => L (v t)) := by
    have hv (t : Δ M.dim) : v t =
        if 0 < LinearMap.det L.toLinearEquiv.toLinearMap then q t else flipQ hn t := by
      change q ((if 0 < D then id else StdSimplex.map (exchange hn)) t) =
        if 0 < D then q t else flipQ hn t
      split <;> rfl
    simp_rw [hv]
    exact linear_moves hn L
  have nz (t) (hEdge : Edge t) : v t ≠ 0 := by
    obtain ⟨H,_,_,h1,hE⟩ := hmoves
    intro hz
    exact hE 1 t hEdge ((h1 t).trans (by simp [hz]))
  let g := fun t => simplexEquiv (TopCat.of M) M.dim τ (p t)
  have hg (t) : g t ∈ (e y).source ∧ e y (g t) = e y y + s • v t :=
    centered_eq ht (p t)
  have ha := shrink q_cont (fun _ => q_ne) hr (centered_eq hc) ho hu hs hm hyU hnear
  have hb := shrink (y := y) cv nz hp hg vo vu vs (fun t => vm (p t)) vy
    (fun t he => by simpa using mul_pos hp (norm_pos_iff.mpr (nz t he)))
  have hl := move_linear (x := x) (y := y) hmoves
    (Filter.mem_of_superset (ho.mem_nhds hyU) hs)
  have hh := move_transition h hy cv nz ho hu hs hyU
  obtain ⟨d,⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,hd⟩ :=
    (((((ha.and hb).and hl).and hh).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d)).exists
  have hmove := (h1 hd).trans ((h3 hd).trans ((h4 hd).symm.trans (h2 hd).symm))
  apply Moves.deforms
  have he : ⇑(simplexEquiv (TopCat.of M) M.dim
      (if 0 < transitionDet x y hy then τ else reorder τ (exchange hn))) = g := by
    unfold g p D
    split
    · rfl
    unfold reorder
    rw [Equiv.apply_symm_apply]
    rfl
  rw [he]
  exact hmove

theorem existence (M : Manifold) (h : Closed M) (o : Orientation M) :
    ∃ z, Fundamental o z :=
  existence_of_chart_deformation h o (chart_deformation h)

end IndexGeometry.GEO12.DeRhamCompare.SignedFundamental
end
