import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFrameInterior
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WhitneyDisk
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LensExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Topology ContDiff
open Set Filter Metric
namespace IndexGeometry.TOP08.Whitney

/-- Exclude off-diagonal coincidences first on a neighborhood of K × K.
Local injectivity handles its diagonal. -/
theorem injectiveNearCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {K : Set X} {f : X → Y} (hc : IsCompact K) (hinj : InjOn f K)
    (hcont : ∀ x ∈ K, ContinuousAt f x)
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  let R : Set (X × X) := {z | f z.1 = f z.2 → z.1 = z.2}
  have hR : K ×ˢ K ⊆ interior R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases h : f x = f y
    · have hxy : x = y := hinj hx hy h
      subst y
      obtain ⟨U,hU,hu⟩ := hloc x hx
      exact mem_of_superset (prod_mem_nhds hU hU) (fun _ hz => hu hz.1 hz.2)
    · obtain ⟨U,V,hU,hV,hxU,hyV,hd⟩ := t2_separation h
      exact mem_of_superset (prod_mem_nhds (hcont x hx (hU.mem_nhds hxU))
        (hcont y hy (hV.mem_nhds hyV))) (fun z hz he =>
          False.elim (disjoint_left.mp hd hz.1 (show f z.1 ∈ V from he.symm ▸
            (show f z.2 ∈ V from hz.2))))
  obtain ⟨U,V,hU,hV,hu,hv,h⟩ := generalized_tube_lemma hc hc isOpen_interior hR
  exact ⟨U ∩ V,hU.inter hV,subset_inter hu hv,fun x hx y hy =>
    show (x,y) ∈ R from interior_subset (h ⟨hx.1,hy.2⟩)⟩

theorem uniformProduct {X E Y : Type*} [TopologicalSpace X] [MetricSpace E] [Zero E]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} {f : X × E → Y}
    (hc : IsCompact K) (hinj : InjOn (fun x => f (x,0)) K)
    (hcont : ∀ x ∈ K, ContinuousAt f (x,0))
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 (x,0), InjOn f U)
    {W : Set Y} (hw : IsOpen W) (hW : ∀ x ∈ K, f (x,0) ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∃ r : ℝ, 0 < r ∧
      InjOn f (V ×ˢ ball 0 r) ∧ MapsTo f (V ×ˢ ball 0 r) W := by
  have hi : InjOn f (K ×ˢ ({0} : Set E)) := by
    rintro ⟨x,a⟩ ⟨hx,ha⟩ ⟨y,b⟩ ⟨hy,hb⟩
    change a = 0 at ha
    change b = 0 at hb
    subst a b
    exact fun h => Prod.ext (hinj hx hy h) rfl
  obtain ⟨U,ho,hu,hf⟩ := injectiveNearCompact (hc.prod isCompact_singleton) hi
    (by rintro ⟨x,a⟩ ⟨hx,ha⟩; rw [show a = 0 from ha]; exact hcont x hx)
    (by rintro ⟨x,a⟩ ⟨hx,ha⟩; rw [show a = 0 from ha]; exact hloc x hx)
  have hsub : K ×ˢ ({0} : Set E) ⊆ U ∩ interior (f ⁻¹' W) := by
    rintro ⟨x,a⟩ ⟨hx,ha⟩
    rw [show a = 0 from ha]
    exact ⟨hu ⟨hx,rfl⟩,mem_interior_iff_mem_nhds.mpr (hcont x hx (hw.mem_nhds (hW x hx)))⟩
  obtain ⟨V,B,hV,hB,hv,hb,h⟩ := generalized_tube_lemma hc isCompact_singleton
    (ho.inter isOpen_interior) hsub
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hb rfl))
  have hs := (prod_mono (Subset.refl V) hrB).trans h
  exact ⟨V,hV,hv,r,hr,hf.mono (hs.trans inter_subset_left),
    fun x hz => show x ∈ f ⁻¹' W from interior_subset (hs hz).2⟩

/-- Small overshoot in the height coordinate, including at the corners. -/
theorem profile {δ : ℝ} (hd : 0 < δ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (∀ t, 0 ≤ h t ∧ 0 < height t + h t) ∧
      ∀ t, h t ≠ 0 → height t < δ ∧ h t ≤ δ - height t := by
  have hr : 1 < Real.sqrt (1 + δ) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  let b : ContDiffBump (0:ℝ) := ⟨1,Real.sqrt (1+δ),one_pos,hr⟩
  have hsmall (t : ℝ) (ht : b t ≠ 0) : height t < δ := by
    have ht' : |t| < Real.sqrt (1+δ) := by
      have hmem : t ∈ Function.support b := ht
      rw [b.support_eq,mem_ball,Real.dist_eq,sub_zero] at hmem
      exact hmem
    have ha := (Real.lt_sqrt (abs_nonneg t)).mp ht'
    rw [sq_abs] at ha
    unfold height
    nlinarith
  refine ⟨fun t => b t * (δ - height t), b.contDiff.mul
    (contDiff_const.sub ((contDiff_id.pow 2).sub contDiff_const)), ?_, ?_⟩
  · intro t
    have hnon : 0 ≤ b t * (δ - height t) := by
      by_cases h : b t = 0
      · rw [h,zero_mul]
      exact mul_nonneg b.nonneg (sub_nonneg.mpr (hsmall t h).le)
    refine ⟨hnon,?_⟩
    by_cases h : 0 < height t
    · exact add_pos_of_pos_of_nonneg h hnon
    have hb : b t = 1 := by
      apply b.one_of_mem_closedBall
      rw [mem_closedBall,Real.dist_eq,sub_zero]
      change |t| ≤ 1
      unfold height at h
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    dsimp only
    rw [hb]
    linarith
  · intro t h
    have hs := hsmall t (left_ne_zero_of_mul h)
    exact ⟨hs,mul_le_of_le_one_left (sub_nonneg.mpr hs.le) b.le_one⟩

variable {p q : ℕ}

def graph (h : ℝ → ℝ) (ρ : Block p → ℝ) (u : ℝ) (x : Strip p) : Box p q :=
  ((x.1,-u * h x.1 * ρ x.2),x.2,0)

theorem graph_embedding (h : ℝ → ℝ) (ρ : Block p → ℝ)
    (hh : ContDiff ℝ ∞ h) (hr : ContDiff ℝ ∞ ρ) (u : ℝ) :
    ContDiff ℝ ∞ (graph (q := q) h ρ u) ∧ Topology.IsEmbedding (graph (q := q) h ρ u) := by
  have hd : ContDiff ℝ ∞ (graph (q := q) h ρ u) := by
    unfold graph
    fun_prop
  exact ⟨hd, Function.LeftInverse.isEmbedding (f := fun y : Box p q => (y.1.1,y.2.1))
    (fun x => rfl) (by fun_prop) hd.continuous⟩

theorem graph_misses {h : ℝ → ℝ} {ρ : Block p → ℝ}
    (hh : ∀ t, 0 < height t + h t) (hr : ρ 0 = 1) (x : Strip p) :
    let y := graph (q := q) h ρ 1 x
    ¬(y.1.2 = height y.1.1 ∧ y.2.1 = 0) := by
  rcases x with ⟨t,z⟩
  change ¬(-1 * h t * ρ z = height t ∧ z = 0)
  rintro ⟨he,rfl⟩
  rw [hr] at he
  linarith [hh t]

theorem taper {r : ℝ} (hr : 0 < r) (p : ℕ) :
    ∃ ρ : Block p → ℝ, ContDiff ℝ ∞ ρ ∧ ρ 0 = 1 ∧
      ∀ z, ρ z ∈ Icc (0:ℝ) 1 ∧ (ρ z ≠ 0 → z ∈ ball 0 r) := by
  let b : ContDiffBump (0 : Block p) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨b,b.contDiff,b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),
    fun z => ⟨⟨b.nonneg,b.le_one⟩,fun hz => ?_⟩⟩
  exact (show Function.support b = ball 0 r from b.support_eq) ▸
    (show z ∈ Function.support b from hz)

theorem compact_lens : IsCompact lens := by
  have hc : IsClosed lens := by
    unfold lens height
    exact (isClosed_le (by fun_prop : Continuous (fun x : Plane => x.1 ^ 2 - 1))
      continuous_snd).inter (isClosed_le continuous_snd continuous_const)
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 0)).of_isClosed_subset hc
  rintro ⟨t,y⟩ ⟨hl,hu⟩
  change t^2 - 1 ≤ y at hl
  change y ≤ 0 at hu
  change t ∈ Icc (-1:ℝ) 1 ∧ y ∈ Icc (-1:ℝ) 0
  exact ⟨⟨by nlinarith, by nlinarith⟩,by nlinarith,hu⟩

theorem near_lens {δ t y : ℝ} (hd : 0 < δ)
    (hy : y ≤ 0) (hl : height t - δ ≤ y) :
    (t,y) ∈ cthickening δ lens := by
  unfold height at hl
  by_cases h : t^2 ≤ 1
  · apply mem_cthickening_of_dist_le _ (t,max y (t^2-1)) _ _
    · exact ⟨le_max_right _ _,max_le hy (sub_nonpos.mpr h)⟩
    rw [Prod.dist_eq,dist_self,Real.dist_eq]
    have hu : max y (t^2-1) ≤ y+δ := max_le (by linarith) (by linarith)
    exact max_le hd.le (abs_le.mpr ⟨by linarith, by linarith [le_max_left y (t^2-1)]⟩)
  have hb : |y - 0| ≤ δ := abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases ht : 0 ≤ t
  · apply mem_cthickening_of_dist_le _ ((1,0) : Plane) _ _
    · norm_num [lens,height]
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (abs_le.mpr ⟨by nlinarith,by nlinarith [sq_nonneg (t-1)]⟩) hb
  · apply mem_cthickening_of_dist_le _ ((-1,0) : Plane) _ _
    · norm_num [lens,height]
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (abs_le.mpr ⟨by nlinarith [sq_nonneg (t+1)],by nlinarith⟩) hb

theorem graph_in_chart (p q : ℕ) {V : Set Plane} (ho : IsOpen V) (hv : lens ⊆ V)
    {r : ℝ} (hr : 0 < r) :
    ∃ (h : ℝ → ℝ) (ρ : Block p → ℝ) (K : Set (Box p q)),
      ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ ρ ∧ ρ 0 = 1 ∧
      (∀ t, 0 < height t + h t) ∧ IsCompact K ∧
      K ⊆ V ×ˢ (ball 0 r ×ˢ ball 0 r) ∧
      ∀ t z, h t * ρ z ≠ 0 → ∀ u ∈ Icc (0:ℝ) 1, graph h ρ u (t,z) ∈ K := by
  obtain ⟨a,ha,hV⟩ := compact_lens.exists_cthickening_subset_open ho hv
  obtain ⟨b,hb,hbK⟩ := compact_lens.exists_isCompact_cthickening
  let δ := min a b
  have hd : 0 < δ := lt_min ha hb
  obtain ⟨h,hh,hpos,hbound⟩ := profile hd
  obtain ⟨ρ,hρ,hzero,hρ'⟩ := taper (half_pos hr) p
  have hc : IsCompact (cthickening δ lens) :=
    hbK.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
  refine ⟨h,ρ,cthickening δ lens ×ˢ (closedBall 0 (r/2) ×ˢ {0}),
    hh,hρ,hzero,fun t => (hpos t).2,
    hc.prod ((isCompact_closedBall _ _).prod isCompact_singleton),?_,?_⟩
  · exact prod_mono ((cthickening_mono (min_le_left _ _) _).trans hV)
      (prod_mono (closedBall_subset_ball (half_lt_self hr)) (singleton_subset_iff.mpr
        (mem_ball_self hr)))
  intro t z hne u hu
  obtain ⟨ht,hz⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨⟨hz0,hz1⟩,hzr⟩ := hρ' z
  refine ⟨near_lens hd ?_ ?_,ball_subset_closedBall (hzr hz),rfl⟩
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1) (hpos t).1) hz0
  · have h1 := mul_le_of_le_one_left (hpos t).1 hu.2
    have h2 := mul_le_of_le_one_right (mul_nonneg hu.1 (hpos t).1) hz1
    linarith [(hbound t ht).2]

open IndexGeometry.GEO12
open scoped Manifold
variable {M : Manifold} {D : Plane → M} {A : Sheet M p} {B : Sheet M q}
  {W : Set M} {e : OpenPartialHomeomorph (Box p q) M}

/-- The graph data with support control in an arbitrary straightening. -/
structure Sweep (e : OpenPartialHomeomorph (Box p q) M) where
  h : ℝ → ℝ
  ρ : Block p → ℝ
  hh : ContDiff ℝ ∞ h
  hr : ContDiff ℝ ∞ ρ
  center : ρ 0 = 1
  clears : ∀ t, 0 < height t + h t
  K : Set (Box p q)
  compact : IsCompact K
  inside : K ⊆ e.source
  trace : ∀ t z, h t * ρ z ≠ 0 → ∀ u ∈ Icc (0:ℝ) 1, graph h ρ u (t,z) ∈ K

theorem sweep_exists (he : Straight D A B W e) : Nonempty (Sweep e) := by
  obtain ⟨V,ho,hv,r,hr,hs⟩ := he.2.2.2.2.1
  obtain ⟨h,ρ,K,hh,hρ,hz,hp,hc,hk,ht⟩ := graph_in_chart p q ho hv hr
  exact ⟨⟨h,ρ,hh,hρ,hz,hp,K,hc,hk.trans hs,ht⟩⟩

theorem Sweep.stays (s : Sweep e) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (t : ℝ) (z : Block p) (hx : ((t,0),z,0) ∈ e.source) :
    graph s.h s.ρ u (t,z) ∈ e.source := by
  by_cases h : s.h t * s.ρ z = 0
  · simpa only [graph,mul_assoc,h,mul_zero] using hx
  exact s.inside (s.trace t z h u hu)

theorem Sweep.disjoint_end (s : Sweep e) (he : Straight D A B W e)
    (hc : Clean D A B W)
    (F : M → M) (hfix : ∀ x ∉ e.target, F x = x)
    (hf : ∀ t z, ((t,0),z,0) ∈ e.source →
      F (e ((t,0),z,0)) = e (graph s.h s.ρ 1 (t,z))) :
    Disjoint (F '' A.points) (W ∩ B.points) := by
  obtain ⟨_,_,_,hd,hprod,hs⟩ := he
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨hw,hb⟩
  by_cases ht : x ∈ e.target
  · obtain ⟨⟨⟨t,y⟩,z,w⟩,ha,rfl⟩ := e.surjOn ht
    obtain ⟨hy,hw'⟩ := (hs _ ha).1.mp hx
    change y = 0 at hy
    change w = 0 at hw'
    subst y w
    rw [hf _ _ ha] at hb
    exact graph_misses (q := q) s.clears s.center (t,z)
      ((hs _ (s.stays 1 (by simp) t z ha)).2.mp hb)
  · rw [hfix x ht] at hw hb
    have hmem : x ∈ W ∩ A.points ∩ B.points := ⟨⟨hw,hx⟩,hb⟩
    rw [hc.2.2.2.2.2.2.2] at hmem
    obtain ⟨t,ht',rfl⟩ := hmem
    have hl : arc 0 t ∈ lens := by
      rcases ht' with (h|h)
      · rw [show t = -1 from h]; norm_num [arc,lens,height]
      · rw [show t = 1 from h]; norm_num [arc,lens,height]
    obtain ⟨V,_,hv,r,hr,hsub⟩ := hprod
    apply ht
    rw [Function.comp_apply,← hd _ hl]
    exact e.map_source (hsub ⟨hv hl,mem_ball_self hr,mem_ball_self hr⟩)

theorem graph_immersion (h : ℝ → ℝ) (ρ : Block p → ℝ)
    (hh : ContDiff ℝ ∞ h) (hr : ContDiff ℝ ∞ ρ) (u : ℝ) (x : Strip p) :
    Function.Injective (fderiv ℝ (graph (q := q) h ρ u) x) := by
  let π : Box p q → Strip p := fun y => (y.1.1,y.2.1)
  have hp : Differentiable ℝ π := by unfold π; fun_prop
  have hg := (graph_embedding (q := q) h ρ hh hr u).1.differentiable (by simp)
  have hc := fderiv_comp x (hp (graph h ρ u x)) (hg x)
  have hid : π ∘ graph h ρ u = id := rfl
  rw [hid, fderiv_id] at hc
  intro a b hab
  have h' := congrArg (fderiv ℝ π (graph h ρ u x)) hab
  change ((fderiv ℝ π (graph h ρ u x)).comp (fderiv ℝ (graph h ρ u) x)) a =
    ((fderiv ℝ π (graph h ρ u x)).comp (fderiv ℝ (graph h ρ u) x)) b at h'
  rw [← hc] at h'
  exact h'

theorem Sweep.move_of_extension (s : Sweep e) (he : Straight D A B W e)
    (hc : Clean D A B W)
    (Φ Ψ : ℝ × M → M) (K : Set M) (hk : IsCompact K) (hsub : K ⊆ e.target)
    (hΦ : ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ Φ)
    (hΨ : ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ Ψ)
    (h0 : ∀ x, Φ (0,x) = x)
    (hinv : ∀ u ∈ Icc (0:ℝ) 1, ∀ x, Ψ (u,Φ (u,x)) = x ∧ Φ (u,Ψ (u,x)) = x)
    (hfix : ∀ u ∈ Icc (0:ℝ) 1, ∀ x ∉ K, Φ (u,x) = x)
    (hf : ∀ u ∈ Icc (0:ℝ) 1, ∀ t z, ((t,0),z,0) ∈ e.source →
      Φ (u,e ((t,0),z,0)) = e (graph s.h s.ρ u (t,z))) : Move A B W e := by
  refine ⟨Φ,Ψ,K,s.h,s.ρ,hk,hsub,hΦ,hΨ,s.hh,s.hr,s.center,h0,?_,?_⟩
  · exact s.disjoint_end he hc _ (fun x hx => hfix 1 (by simp) x (mt (@hsub x) hx))
      (hf 1 (by simp))
  · exact fun u hu => ⟨hinv u hu,hfix u hu,fun t z hx =>
      ⟨s.stays u hu t z hx,hf u hu t z hx⟩⟩

/-- Autonomous vertical velocity, cut off only outside the moving trace. -/
theorem Sweep.velocity (s : Sweep e) :
    ∃ (v : Box p q → ℝ) (L : Set (Box p q)), ContDiff ℝ ∞ v ∧ IsCompact L ∧
      L ⊆ e.source ∧ (∀ x ∉ L, v x = 0) ∧
      ∀ t z u, u ∈ Icc (0:ℝ) 1 → v (graph s.h s.ρ u (t,z)) = -(s.h t * s.ρ z) := by
  obtain ⟨L,hL,hk,hl⟩ := exists_compact_between s.compact e.open_source s.inside
  obtain ⟨χ,hχ,_,hs,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior s.compact.isClosed hk
  refine ⟨fun x => χ x * -(s.h x.1.1 * s.ρ x.2.1),L,?_,hL,hl,?_,?_⟩
  · have hh := s.hh
    have hr := s.hr
    change ContDiff ℝ ∞ χ at hχ
    fun_prop
  · intro x hx
    have hz : χ x = 0 := by
      by_contra h
      apply hx
      apply interior_subset
      rw [← hs]
      exact h
    simp [hz]
  · intro t z u hu
    change χ (graph s.h s.ρ u (t,z)) * -(s.h t * s.ρ z) = _
    by_cases h : s.h t * s.ρ z = 0
    · simp [h]
    rw [(hone _).mp (s.trace t z h u hu),one_mul]

open private globalFlow from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactFlow

theorem Sweep.flow (s : Sweep e) :
    ∃ (F : ℝ → Box p q → Box p q) (L : Set (Box p q)),
      ContDiff ℝ ∞ (Function.uncurry F) ∧ IsCompact L ∧ L ⊆ e.source ∧
      (∀ u x, x ∉ L → F u x = x) ∧ (∀ x, F 0 x = x) ∧
      (∀ u x, F (-u) (F u x) = x) ∧
      ∀ u ∈ Icc (0:ℝ) 1, ∀ t z, F u ((t,0),z,0) = graph s.h s.ρ u (t,z) := by
  obtain ⟨v,L,hv,hL,hsub,hfix,htrace⟩ := s.velocity
  let X : Box p q → Box p q := fun x => ((0,v x),0,0)
  have hX : ContDiff ℝ ∞ X := by unfold X; fun_prop
  have hz (x) (hx : x ∉ L) : X x = 0 := by rw [show X x = ((0,v x),0,0) from rfl,hfix x hx]; rfl
  have hk : HasCompactSupport X := by
    apply hL.of_isClosed_subset (isClosed_tsupport X)
    exact closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) hL.isClosed
  obtain ⟨F,hF,hzero,hder,hadd,hfixed⟩ := globalFlow X hX
    (hk.exists_bound_of_continuous hX.continuous)
  refine ⟨F,L,hF,hL,hsub,fun u x hx => hfixed u x (hz x hx),hzero,
    fun u x => by rw [← hadd,neg_add_cancel,hzero],?_⟩
  intro u hu t z
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hX (by simp)
  refine ODE_solution_unique (v := fun _ => X)
    (f := fun r => F r ((t,0),z,0)) (g := fun r => graph s.h s.ρ r (t,z))
    (a := 0) (b := 1) (fun _ => hC)
    (continuous_iff_continuousAt.mpr fun r => (hder _ r).continuousAt).continuousOn
    (fun r _ => (hder _ r).hasDerivWithinAt) ?_ ?_ ?_ hu
  · unfold graph
    fun_prop
  · intro r hr
    have dy : HasDerivAt (fun a : ℝ => -a * s.h t * s.ρ z) (-(s.h t * s.ρ z)) r := by
      simpa using (((hasDerivAt_id' r).neg.mul_const (s.h t)).mul_const (s.ρ z))
    have d := ((hasDerivAt_const r t).prodMk dy).prodMk
      (hasDerivAt_const r (z,(0 : Block q)))
    dsimp only [X]
    rw [htrace t z r ⟨hr.1,hr.2.le⟩]
    exact d.hasDerivWithinAt
  · simp [hzero,graph]

/-- A flow fixed off a compact part of the chart source preserves that
source. Its conjugate extends smoothly through the chart frontier. -/
theorem transportFlow (he : Straight D A B W e)
    (F : ℝ → Box p q → Box p q) (L : Set (Box p q))
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (hL : IsCompact L) (hs : L ⊆ e.source)
    (hfix : ∀ u x, x ∉ L → F u x = x) (h0 : ∀ x, F 0 x = x)
    (hi : ∀ u x, F (-u) (F u x) = x) :
    ∃ Φ : ℝ × M → M, ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ Φ ∧
      IsCompact (e '' L) ∧ e '' L ⊆ e.target ∧
      (∀ u x, x ∉ e '' L → Φ (u,x) = x) ∧
      (∀ x, Φ (0,x) = x) ∧ (∀ u x, Φ (-u,Φ (u,x)) = x) ∧
      ∀ u x, x ∈ e.source → Φ (u,e x) = e (F u x) := by
  classical
  have hm (u) (x) (hx : x ∈ e.source) : F u x ∈ e.source := by
    by_contra h
    have heq := hi u x
    rw [hfix (-u) _ (mt (@hs _) h)] at heq
    exact h (heq.symm ▸ hx)
  let Φ : ℝ × M → M := fun y =>
    if y.2 ∈ e.target then e (F y.1 (e.symm y.2)) else y.2
  have hc := hL.image_of_continuousOn (e.continuousOn.mono hs)
  have hΦ (u) (x) (hx : x ∈ e.source) : Φ (u,e x) = e (F u x) := by
    simp only [Φ,ite_eq_left (e.map_source hx),e.left_inv hx]
  have hrest (u) (x) (hx : x ∉ e '' L) : Φ (u,x) = x := by
    by_cases ht : x ∈ e.target
    · have h : e.symm x ∉ L := fun h => hx ⟨_,h,e.right_inv ht⟩
      simp only [Φ,ite_eq_left ht,hfix u _ h,e.right_inv ht]
    · exact ite_eq_right ht
  refine ⟨Φ,?_,hc,image_subset_iff.mpr (fun _ hx => e.map_source (hs hx)),hrest,?_,?_,hΦ⟩
  · intro y
    by_cases ht : y.2 ∈ e.target
    · let g : ℝ × M → ℝ × Box p q := fun z => (z.1,e.symm z.2)
      have hg : ContMDiffAt (𝓘(ℝ,ℝ).prod M.model) 𝓘(ℝ,ℝ × Box p q) ∞ g y := by
        rw [contMDiffAt_prod_module_iff]
        exact ⟨contMDiffAt_fst,(he.2.1.contMDiffAt
          (e.open_target.mem_nhds ht)).comp y contMDiffAt_snd⟩
      have hh := (contMDiff_iff_contDiff.mpr hF).contMDiffAt.comp y hg
      have h := he.1.contMDiffAt (e.open_source.mem_nhds (hm y.1 _ (e.map_target ht)))
      apply (h.comp y hh).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd (e.open_target.mem_nhds ht)] with z hz
      exact ite_eq_left hz
    · apply contMDiffAt_snd.congr_of_eventuallyEq
      have hn : y.2 ∈ (e '' L)ᶜ := fun ⟨_,hx,heq⟩ => ht (heq ▸ e.map_source (hs hx))
      filter_upwards [continuousAt_snd (hc.isClosed.isOpen_compl.mem_nhds hn)] with z hz
      exact hrest z.1 z.2 hz
  · intro x
    by_cases hx : x ∈ e.target
    · simp only [Φ,ite_eq_left hx,h0,e.right_inv hx]
    exact ite_eq_right hx
  · intro u x
    by_cases hx : x ∈ e.target
    · obtain ⟨a,ha,rfl⟩ := e.surjOn hx
      rw [hΦ u a ha,hΦ _ _ (hm u a ha),hi]
    simp [Φ,hx]

/-- The entire move in any product chart for the two branches. -/
theorem move_of_straight (hc : Clean D A B W) (he : Straight D A B W e) :
    Move A B W e := by
  obtain ⟨s⟩ := sweep_exists he
  obtain ⟨F,L,hF,hL,hsub,hfix,hzero,hinv,hgraph⟩ := s.flow
  obtain ⟨Φ,hΦ,hk,hk',hrest,h0,hi,hconj⟩ :=
    transportFlow he F L hF hL hsub hfix hzero hinv
  let Ψ : ℝ × M → M := fun y => Φ (-y.1,y.2)
  have hΨ : ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ Ψ := by
    have hn : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun x : ℝ => -x) :=
      contMDiff_iff_contDiff.mpr contDiff_neg
    exact hΦ.comp ((hn.comp contMDiff_fst).prodMk contMDiff_snd)
  refine s.move_of_extension he hc Φ Ψ _ hk hk' hΦ hΨ h0 ?_ (fun u _ => hrest u) ?_
  · intro u _ x
    exact ⟨hi u x,by simpa [Ψ] using hi (-u) x⟩
  · intro u hu t z hx
    rw [hconj _ _ hx,hgraph u hu]

theorem cancellation_iff_straight :
    Specs.IndexGeometry.TOP08.Whitney.cancellation ↔
    ∀ {p q : ℕ} {M : Manifold}, 1 ≤ p → 2 ≤ q → M.dim = p + q + 2 →
      ∀ (D : Plane → M) (A : Sheet M p) (B : Sheet M q) (W : Set M),
        Clean D A B W → ∃ e, Straight D A B W e := by
  constructor
  · intro h p q M hp hq hd D A B W hc
    obtain ⟨e,he,_⟩ := h hp hq hd D A B W hc
    exact ⟨e,he⟩
  · intro h p q M hp hq hd D A B W hc
    obtain ⟨e,he⟩ := h hp hq hd D A B W hc
    exact ⟨e,he,move_of_straight hc he⟩

/-- Shrinking the strip does not change the parametrizing map or
any derivative on the marked arc. -/
theorem shrink_edge {g : ℝ → ℝ} (h : ArcContact D A g) :
    ∃ A' : Sheet M p, A'.f = A.f ∧ A'.U ⊆ A.U ∧ Edge D A' g := by
  let C : Set (Strip p) := Icc (-1:ℝ) 1 ×ˢ {0}
  have hC : IsCompact C := isCompact_Icc.prod isCompact_singleton
  have hc : C ⊆ A.U := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    rw [show z = 0 from hz]
    exact A.contains t ht
  obtain ⟨L,hL,hCL,hLU⟩ := exists_compact_between hC A.opened hc
  have hu : interior L ⊆ A.U := interior_subset.trans hLU
  have hpatch : Patch M A.f (interior L) := by
    obtain ⟨hs,he,hi⟩ := A.embedded
    refine ⟨hs.mono hu,he.comp (Topology.IsEmbedding.inclusion hu),?_⟩
    intro x hx
    have hin := hi x (hu hx)
    rw [mfderivWithin_of_mem_nhds (A.opened.mem_nhds (hu hx))] at hin
    rw [mfderivWithin_of_mem_nhds (isOpen_interior.mem_nhds hx)]
    exact hin
  let A' : Sheet M p := ⟨interior L,isOpen_interior,fun t ht => hCL ⟨ht,rfl⟩,A.f,hpatch⟩
  have hinc : A'.points ⊆ A.points := image_mono hu
  have hcontains : (D ∘ arc g) '' Icc (-1) 1 ⊆ A'.points := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(t,0),A'.contains t ht,(h.2 t ht).1.symm⟩
  refine ⟨A',rfl,hu,⟨?_,h.2⟩,?_⟩
  · rw [← h.1] at hcontains ⊢
    exact Subset.antisymm (inter_subset_inter_right _ hinc)
      (subset_inter inter_subset_left hcontains)
  · have hclosed := (hL.image_of_continuousOn
      (A.embedded.1.continuousOn.mono hLU)).isClosed
    have hh : closure A'.points ⊆ A.points :=
      (closure_minimal (image_mono interior_subset) hclosed).trans (image_mono hLU)
    rw [← h.1] at hcontains
    exact (inter_subset_inter_right _ hh).trans hcontains


/-- Consolidate local inverse germs on an injectivity neighborhood of
a compact core. The additional set R may impose arbitrary local constraints. -/
theorem chart_near_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K R : Set E} {f : E → M} (hk : IsCompact K) (hi : InjOn f K)
    (hr : ∀ x ∈ K, R ∈ 𝓝 x)
    (hd : ∀ x ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ,E) M.model ∞ f x) :
    ∃ e : OpenPartialHomeomorph E M, (e : E → M) = f ∧ K ⊆ e.source ∧
      e.source ⊆ R ∧ ContMDiffOn 𝓘(ℝ,E) M.model ∞ e e.source ∧
      ContMDiffOn M.model 𝓘(ℝ,E) ∞ e.symm e.target := by
  obtain ⟨U,ho,hu,hfu⟩ := injectiveNearCompact hk hi
    (fun x hx => (hd x hx).contMDiffAt.continuousAt) (by
      intro x hx
      obtain ⟨φ,hx',he⟩ := hd x hx
      exact ⟨φ.source,φ.open_source.mem_nhds hx',fun a ha b hb h =>
        φ.toOpenPartialHomeomorph.injOn ha hb ((he ha).symm.trans (h.trans (he hb)))⟩)
  let V := U ∩ interior R ∩ interior {x | IsLocalDiffeomorphAt 𝓘(ℝ,E) M.model ∞ f x}
  have hv : K ⊆ V := by
    intro x hx
    refine ⟨⟨hu hx,mem_interior_iff_mem_nhds.mpr (hr x hx)⟩,
      mem_interior_iff_mem_nhds.mpr ?_⟩
    obtain ⟨φ,hx',he⟩ := hd x hx
    exact mem_of_superset (φ.open_source.mem_nhds hx') (fun y hy => ⟨φ,hy,he⟩)
  have hvO : IsOpen V := (ho.inter isOpen_interior).inter isOpen_interior
  have hvD : IsLocalDiffeomorphOn 𝓘(ℝ,E) M.model ∞ f V :=
    fun x => show x.val ∈ {y | IsLocalDiffeomorphAt 𝓘(ℝ,E) M.model ∞ f y} from interior_subset x.property.2
  have hvI : InjOn f V := hfu.mono (fun _ h => h.1.1)
  have hvM : IsOpenMap (V.domRestrict f) := by
    rw [isOpenMap_iff_nhds_le]
    intro x
    change 𝓝 (f x.val) ≤ map (f ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map,map_nhds_subtype_val,hvO.nhdsWithin_eq x.property,
      hvD.isLocalHomeomorphOn.map_nhds_eq x.property]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hvI.toPartialEquiv
    hvD.contMDiffOn.continuousOn hvM hvO
  refine ⟨e,rfl,hv,fun x hx => interior_subset (show x ∈ interior R from hx.1.2),
    hvD.contMDiffOn,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := e.surjOn hy
  have h := hvD ⟨x,hx⟩
  have hl := h.contMDiffOn_localInverse.contMDiffAt
    (h.localInverse_open_source.mem_nhds h.localInverse_mem_source)
  apply ContMDiffAt.contMDiffWithinAt
  apply hl.congr_of_eventuallyEq
  have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm hy
  have hn : e.symm (e x) ∈ h.localInverse.target := by
    rw [e.left_inv hx]
    exact h.localInverse_mem_target
  filter_upwards [e.open_target.mem_nhds hy,hc (h.localInverse.open_target.mem_nhds hn)]
    with z hz hz'
  have heq := h.localInverse_left_inv hz'
  change h.localInverse (e (e.symm z)) = e.symm z at heq
  rw [e.right_inv hz] at heq
  exact heq.symm

/-- In a local coordinate map, knowing its restriction to the
standard sheet near an arc point determines the full image germ.
The embedding controls all preimages in the marked patch. -/
theorem sheet_germ {E : Type} [TopologicalSpace E] {f : E → M}
    {j : Strip p → E} {π : E → Strip p} (hj : Continuous j) (hπ : Continuous π)
    (hl : Function.LeftInverse π j) {a : Strip p} (ha : a ∈ A.U)
    (hf : ContinuousAt f (j a)) (hi : ∃ U ∈ 𝓝 (j a), InjOn f U)
    (he : ∀ᶠ b in 𝓝 a, f (j b) = A.f b) :
    ∀ᶠ x in 𝓝 (j a), f x ∈ A.points ↔ j (π x) = x := by
  obtain ⟨U,hu,hi⟩ := hi
  let S := {b | f (j b) = A.f b} ∩ j ⁻¹' U ∩ A.U
  have hs : S ∈ 𝓝 a := inter_mem (inter_mem he (hj.continuousAt hu)) (A.opened.mem_nhds ha)
  have hpre : (Subtype.val : A.U → Strip p) ⁻¹' S ∈ 𝓝 (⟨a,ha⟩ : A.U) :=
    continuousAt_subtype_val hs
  rw [A.embedded.2.1.isInducing.nhds_eq_comap] at hpre
  obtain ⟨T,ht,hts⟩ := Filter.mem_comap.mp hpre
  change T ∈ 𝓝 (A.f a) at ht
  rw [← he.self_of_nhds] at ht
  have hp : π ⁻¹' S ∈ 𝓝 (j a) := hπ.continuousAt (by rwa [hl a])
  filter_upwards [hu,hp,hf ht] with x hx hx' hxt
  constructor
  · rintro ⟨b,hb,hbx⟩
    have hb' : b ∈ S := hts (show (⟨b,hb⟩ : A.U) ∈ A.U.domRestrict A.f ⁻¹' T from
      show A.f b ∈ T by rw [hbx]; exact hxt)
    have hjb : j b = x := hi hb'.1.2 hx (hb'.1.1.trans hbx)
    rw [← hjb,hl b]
  · intro h
    have hb : π x ∈ S := hx'
    exact ⟨π x,hb.2,hb.1.1.symm.trans (congrArg f h)⟩

def center (p q : ℕ) (x : Plane) : Box p q := (x,0,0)
def first (q : ℕ) (a : Strip p) : Box p q := ((a.1,0),a.2,0)
def second (p : ℕ) (a : Strip q) : Box p q := ((a.1,height a.1),0,a.2)

theorem Edge.germ {g : ℝ → ℝ} (ha : Edge D A g) (hd : Patch M D lens)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → M} {j : Strip p → E} {π : E → Strip p} {c : Plane → E}
    (hj : Continuous j) (hπ : Continuous π) (hl : Function.LeftInverse π j)
    (hcore : ∀ x ∈ lens, f (c x) = D x)
    (hc : ∀ x ∈ lens, j (π (c x)) = c x ↔ x.2 = g x.1)
    (hj0 : ∀ t, j (t,0) = c (arc g t))
    (harc : ∀ t ∈ Icc (-1:ℝ) 1, arc g t ∈ lens)
    (hjf : ∀ t ∈ Icc (-1:ℝ) 1, ∀ᶠ b in 𝓝 (t,0), f (j b) = A.f b)
    {x : Plane} (hx : x ∈ lens) (hf : IsLocalDiffeomorphAt 𝓘(ℝ,E) M.model ∞ f (c x)) :
    ∀ᶠ y in 𝓝 (c x), f y ∈ A.points ↔ j (π y) = y := by
  by_cases hm : D x ∈ closure A.points
  · have hh := ha.2 ⟨mem_image_of_mem D hx,hm⟩
    have ht : D x ∈ D '' lens ∩ A.points := ⟨mem_image_of_mem D hx,hh⟩
    rw [ha.1.1] at ht
    obtain ⟨t,ht,he⟩ := ht
    have hx' : arc g t = x := congrArg Subtype.val
      (hd.2.1.injective (a₁ := ⟨arc g t,harc t ht⟩) (a₂ := ⟨x,hx⟩) he)
    have he' : j (t,0) = c x := (hj0 t).trans (congrArg c hx')
    rw [← he'] at hf ⊢
    apply sheet_germ hj hπ hl (A.contains t ht) hf.contMDiffAt.continuousAt _ (hjf t ht)
    obtain ⟨φ,hφ,hfφ⟩ := hf
    exact ⟨φ.source,φ.open_source.mem_nhds hφ,fun a h b k h' =>
      φ.toOpenPartialHomeomorph.injOn h k ((hfφ h).symm.trans (h'.trans (hfφ k)))⟩
  · have hne : j (π (c x)) ≠ c x := by
      intro h
      have ht : x.1 ∈ Icc (-1:ℝ) 1 := by
        have hh : x.1^2 - 1 ≤ (0:ℝ) := hx.1.trans hx.2
        exact ⟨by nlinarith,by nlinarith⟩
      have hx' : x = arc g x.1 := Prod.ext rfl ((hc x hx).mp h)
      apply hm
      apply subset_closure
      exact ⟨(x.1,0),A.contains _ ht,((ha.1.2 _ ht).1.symm.trans (congrArg D hx'.symm))⟩
    have ho := isClosed_eq (hj.comp hπ) continuous_id
    have hh : f (c x) ∈ (closure A.points)ᶜ := by rw [hcore x hx]; exact hm
    filter_upwards [ho.isOpen_compl.mem_nhds hne,
      hf.contMDiffAt.continuousAt (isClosed_closure.isOpen_compl.mem_nhds hh)] with y hy hz
    exact iff_of_false (fun h => hz (subset_closure h)) hy

theorem in_lens (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    arc 0 t ∈ lens ∧ arc height t ∈ lens := by
  have h : height t ≤ 0 := by unfold height; nlinarith [ht.1,ht.2]
  exact ⟨⟨h,le_rfl⟩,le_rfl,h⟩

/-- Suffices to construct a map locally invertible along the disk
whose restrictions to the two coordinate sheets give the arc strips. -/
theorem straight_of_germs (h : Clean D A B W) {f : Box p q → M}
    (hc : ∀ x ∈ lens, f (center p q x) = D x)
    (hd : ∀ x ∈ lens, IsLocalDiffeomorphAt 𝓘(ℝ,Box p q) M.model ∞ f (center p q x))
    (hf : ∀ t ∈ Icc (-1:ℝ) 1, ∀ᶠ a in 𝓝 (t,0), f (first q a) = A.f a)
    (hs : ∀ t ∈ Icc (-1:ℝ) 1, ∀ᶠ b in 𝓝 (t,0), f (second p b) = B.f b) :
    ∃ e, Straight D A B W e := by
  let R : Set (Box p q) := {x | f x ∈ W ∧
    (f x ∈ A.points ↔ x.1.2 = 0 ∧ x.2.2 = 0) ∧
    (f x ∈ B.points ↔ x.1.2 = height x.1.1 ∧ x.2.1 = 0)}
  let K := center p q '' lens
  have hk : IsCompact K := compact_lens.image (by unfold center; fun_prop)
  have hi : InjOn f K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [hc x hx,hc y hy] at he
    exact congrArg (center p q) (congrArg Subtype.val
      (h.1.2.1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he))
  have hr : ∀ z ∈ K, R ∈ 𝓝 z := by
    rintro _ ⟨x,hx,rfl⟩
    have ha := h.2.1.germ h.1 (j := first q) (π := fun z => (z.1.1,z.2.1))
      (by unfold first; fun_prop) (by fun_prop) (fun _ => rfl) hc
      (by intro y _; rcases y with ⟨t,w⟩; simp [first,center,eq_comm]) (fun _ => rfl)
      (fun t ht => (in_lens t ht).1) hf hx (hd x hx)
    have hb := h.2.2.1.germ h.1 (j := second p) (π := fun z => (z.1.1,z.2.2))
      (by unfold second height; fun_prop) (by fun_prop) (fun _ => rfl) hc
      (by intro y _; rcases y with ⟨t,w⟩; simp [second,center,eq_comm]) (fun _ => rfl)
      (fun t ht => (in_lens t ht).2) hs hx (hd x hx)
    have hw : f (center p q x) ∈ W := by
      rw [hc x hx]
      exact h.2.2.2.2.2.1 (mem_image_of_mem D hx)
    filter_upwards [ha,hb,(hd x hx).contMDiffAt.continuousAt
      (h.2.2.2.2.1.mem_nhds hw)] with y hya hyb hy
    refine ⟨hy,hya.trans ?_,hyb.trans ?_⟩
    · rcases y with ⟨⟨t,w⟩,z,b⟩; simp [first,eq_comm]
    · rcases y with ⟨⟨t,w⟩,z,b⟩; simp [second,eq_comm]
  obtain ⟨e,he,hk',hr',h1,h2⟩ := chart_near_compact hk hi hr
    (by rintro _ ⟨x,hx,rfl⟩; exact hd x hx)
  refine ⟨e,h1,h2,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := e.surjOn hy
    rw [he]
    exact (hr' hz).1
  · intro x hx
    rw [he]
    exact hc x hx
  · have hsub : lens ×ˢ ({0} : Set (Block p × Block q)) ⊆ e.source := by
      rintro ⟨x,a⟩ ⟨hx,ha⟩
      rw [show a = 0 from ha]
      exact hk' ⟨x,hx,rfl⟩
    obtain ⟨U,V,ho,hv,hu,h0,hh⟩ :=
      generalized_tube_lemma compact_lens isCompact_singleton e.open_source hsub
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h0 rfl))
    refine ⟨U,ho,hu,r,hr,fun z hz => hh ⟨hz.1,hr' ?_⟩⟩
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hz.2.1 hz.2.2
  · intro x hx
    rw [he]
    exact (hr' hx).2

theorem localDiffeomorph_of_equiv_derivative {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {x : E} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    {i : E ≃L[ℝ] E} (hdi : HasFDerivAt f (i : E →L[ℝ] E) x) :
    IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x := by
  have hx := h.self_of_nhds
  let φ := hx.toOpenPartialHomeomorph f hdi (by simp)
  have hv : ∀ᶠ y in 𝓝 x, fderiv ℝ f y ∈
      range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) := by
    apply hx.continuousAt_fderiv (by simp)
    rw [hdi.fderiv]
    exact i.nhds
  obtain ⟨U,hU,ho,hxu⟩ := _root_.mem_nhds_iff.mp (h.and hv)
  let ψ := φ.restrOpen U ho
  have hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ ψ.source := by
    intro y hy
    exact (contMDiffAt_iff_contDiffAt.mpr (hU hy.2).1).contMDiffWithinAt
  have hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ.symm ψ.target := by
    intro y hy
    obtain ⟨hfy,k,hk⟩ := hU (show ψ.symm y ∈ U from (ψ.map_target hy).2)
    have hder := (hfy.differentiableAt (by simp)).hasFDerivAt
    rw [← hk] at hder
    exact (contMDiffAt_iff_contDiffAt.mpr
      (ψ.contDiffAt_symm hy hder hfy)).contMDiffWithinAt
  exact ⟨⟨ψ.toPartialEquiv,ψ.open_source,ψ.open_target,hf,hg⟩,
    ⟨hx.mem_toOpenPartialHomeomorph_source hdi (by simp),hxu⟩,fun _ _ => rfl⟩


/-- A retraction parameter for the curved arc. On the whole horizontal
line (even past the corners) its values stay in the closed arc. -/
def lowerTime (x : Plane) := x.1 * (2 + x.2) / (1 + x.1 ^ 2)

theorem lowerTime_smooth : ContDiff ℝ ∞ lowerTime := by
  unfold lowerTime
  exact (contDiff_fst.mul (contDiff_const.add contDiff_snd)).div
    (contDiff_const.add (contDiff_fst.pow 2)) (fun x => by nlinarith [sq_nonneg x.1])

theorem lowerTime_arc (t : ℝ) : lowerTime (arc height t) = t := by
  have h : (1 + t^2) ≠ 0 := by nlinarith
  simp only [arc,lowerTime,height]
  rw [div_eq_iff h]
  ring

theorem lowerTime_range {x : Plane} (hy : x.2 ∈ Icc (-2:ℝ) 0) :
    lowerTime x ∈ Icc (-1:ℝ) 1 := by
  have hd : 0 < 1 + x.1 ^ 2 := by nlinarith
  unfold lowerTime
  apply abs_le.mp
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_mul,abs_of_nonneg (by linarith [hy.1] : 0 ≤ 2+x.2)]
  nlinarith [sq_abs x.1,sq_nonneg (|x.1|-1),mul_nonpos_of_nonneg_of_nonpos (abs_nonneg x.1) hy.2]

def FlatError {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Strip p → E) : Prop :=
  ∀ t ∈ Icc (-1:ℝ) 1, a (t,0) = 0 ∧ HasFDerivAt a (0 : Strip p →L[ℝ] E) (t,0) ∧
    ∀ᶠ y in 𝓝 (t,0), ContDiffAt ℝ ∞ a y

/-- Extend a first order vanishing error along any smooth retraction. -/
theorem FlatError.pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Strip p → E} (ha : FlatError a) {π : E → Strip p} (hp : ContDiff ℝ ∞ π)
    {x : E} {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (he : π x = (t,0)) :
    (a ∘ π) x = 0 ∧ HasFDerivAt (a ∘ π) (0 : E →L[ℝ] E) x ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (a ∘ π) y := by
  obtain ⟨h0,hd,hs⟩ := ha t ht
  rw [← he] at h0 hd hs
  refine ⟨h0,?_,?_⟩
  · simpa using hd.comp x ((hp.differentiable (by simp)) x).hasFDerivAt
  · filter_upwards [hp.continuous.continuousAt hs] with y hy
    exact ContDiffAt.comp y hy hp.contDiffAt

def correction (a : Strip p → Box p q) (b : Strip q → Box p q) (x : Box p q) :=
  x + a (x.1.1,x.2.1) + b (lowerTime x.1,x.2.2) - a (lowerTime x.1,0)

theorem correction_core {a : Strip p → Box p q} {b : Strip q → Box p q}
    (ha : FlatError a) (hb : FlatError b) {x : Plane} (hx : x ∈ lens) :
    correction a b (center p q x) = center p q x ∧
    IsLocalDiffeomorphAt 𝓘(ℝ,Box p q) 𝓘(ℝ,Box p q) ∞ (correction a b) (center p q x) := by
  have h : x.1 ^ 2 - 1 ≤ x.2 := hx.1
  have h' : x.2 ≤ 0 := hx.2
  have ht : x.1 ∈ Icc (-1:ℝ) 1 := ⟨by nlinarith,by nlinarith⟩
  have hl : lowerTime x ∈ Icc (-1:ℝ) 1 := lowerTime_range ⟨by nlinarith,h'⟩
  let P : Box p q → Strip p := fun z => (z.1.1,z.2.1)
  let Q : Box p q → Strip q := fun z => (lowerTime z.1,z.2.2)
  let R : Box p q → Strip p := fun z => (lowerTime z.1,0)
  obtain ⟨_,dP,sP⟩ := ha.pull (π := P) (x := center p q x) (by unfold P; fun_prop) ht rfl
  obtain ⟨_,dQ,sQ⟩ := hb.pull (π := Q) (x := center p q x)
    ((lowerTime_smooth.comp contDiff_fst).prodMk (by fun_prop)) hl rfl
  obtain ⟨_,dR,sR⟩ := ha.pull (π := R) (x := center p q x)
    ((lowerTime_smooth.comp contDiff_fst).prodMk contDiff_const) hl rfl
  constructor
  · simp [correction,center,(ha _ ht).1,(hb _ hl).1,(ha _ hl).1]
  · apply localDiffeomorph_of_equiv_derivative (i := ContinuousLinearEquiv.refl ℝ _)
    · filter_upwards [sP,sQ,sR] with y hy₁ hy₂ hy₃
      exact ((contDiffAt_id.add hy₁).add hy₂).sub hy₃
    · have hd := (((hasFDerivAt_id (𝕜 := ℝ) (center p q x)).add dP).add dQ).sub dR
      rw [add_zero,add_zero,sub_zero] at hd
      exact hd

theorem correction_first {a : Strip p → Box p q} {b : Strip q → Box p q}
    (ha : FlatError a) (hb : FlatError b) (z : Strip p) :
    correction a b (first q z) = first q z + a z := by
  have ht : lowerTime (z.1,0) ∈ Icc (-1:ℝ) 1 := lowerTime_range (by norm_num)
  simp [correction,first,(ha _ ht).1,(hb _ ht).1]

theorem correction_second (a : Strip p → Box p q) (b : Strip q → Box p q) (z : Strip q) :
    correction a b (second p z) = second p z + b z := by
  have he : lowerTime (z.1,height z.1) = z.1 := lowerTime_arc z.1
  simp only [correction,second,he,Prod.mk.eta]
  abel

/-- The unstraightened chart only needs first-order contact on the
two arcs. No constraints on the sheets off their arcs are imposed. -/
structure TangentTube (D : Plane → M) (A : Sheet M p) (B : Sheet M q) where
  e : OpenPartialHomeomorph (Box p q) M
  forward : ContMDiffOn 𝓘(ℝ,Box p q) M.model ∞ e e.source
  backward : ContMDiffOn M.model 𝓘(ℝ,Box p q) ∞ e.symm e.target
  inside : ∀ x ∈ lens, center p q x ∈ e.source
  disk : ∀ x ∈ lens, e (center p q x) = D x
  left : ∀ t ∈ Icc (-1:ℝ) 1,
    fderiv ℝ (e.symm ∘ A.f) (t,0) = fderiv ℝ (first (p := p) q) (t,0)
  right : ∀ t ∈ Icc (-1:ℝ) 1,
    fderiv ℝ (e.symm ∘ B.f) (t,0) = fderiv ℝ (second (q := q) p) (t,0)

theorem flat_chart_error {r : ℕ} {S : Sheet M r} {j : Strip r → Box p q}
    (hi : ContMDiffOn M.model 𝓘(ℝ,Box p q) ∞ e.symm e.target)
    (hj : ContDiff ℝ ∞ j)
    (he : ∀ t ∈ Icc (-1:ℝ) 1, j (t,0) ∈ e.source ∧ e (j (t,0)) = S.f (t,0))
    (hd : ∀ t ∈ Icc (-1:ℝ) 1, fderiv ℝ (e.symm ∘ S.f) (t,0) = fderiv ℝ j (t,0)) :
    FlatError (e.symm ∘ S.f - j) ∧
    ∀ t ∈ Icc (-1:ℝ) 1, ∀ᶠ z in 𝓝 (t,0), S.f z ∈ e.target := by
  have ht (t) (h : t ∈ Icc (-1:ℝ) 1) : ∀ᶠ z in 𝓝 (t,0), S.f z ∈ e.target := by
    apply (S.embedded.1.contMDiffAt (S.opened.mem_nhds (S.contains t h))).continuousAt
    apply e.open_target.mem_nhds
    rw [← (he t h).2]
    exact e.map_source (he t h).1
  refine ⟨?_,ht⟩
  intro t h
  have hs : ∀ᶠ z in 𝓝 (t,0), ContDiffAt ℝ ∞ (e.symm ∘ S.f) z := by
    filter_upwards [ht t h,S.opened.mem_nhds (S.contains t h)] with z hz hu
    exact contMDiffAt_iff_contDiffAt.mp ((hi.contMDiffAt
      (e.open_target.mem_nhds hz)).comp z (S.embedded.1.contMDiffAt (S.opened.mem_nhds hu)))
  refine ⟨?_,?_,hs.mono fun z hz => hz.sub hj.contDiffAt⟩
  · simp only [Pi.sub_apply,Function.comp_apply,← (he t h).2,e.left_inv (he t h).1,sub_self]
  · have hder := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.sub
      ((hj.differentiable (by simp)) (t,0)).hasFDerivAt
    rw [hd t h,sub_self] at hder
    exact hder

theorem TangentTube.straight (T : TangentTube D A B) (h : Clean D A B W) :
    ∃ e, Straight D A B W e := by
  let a := T.e.symm ∘ A.f - first (p := p) q
  let b := T.e.symm ∘ B.f - second (q := q) p
  obtain ⟨ha,ha'⟩ := flat_chart_error (S := A) (j := first q) T.backward
    (by unfold first; fun_prop)
    (fun t ht => ⟨T.inside _ (in_lens t ht).1,
      (T.disk _ (in_lens t ht).1).trans (h.2.1.1.2 t ht).1⟩) T.left
  obtain ⟨hb,hb'⟩ := flat_chart_error (S := B) (j := second p) T.backward
    (by unfold second height; fun_prop)
    (fun t ht => ⟨T.inside _ (in_lens t ht).2,
      (T.disk _ (in_lens t ht).2).trans (h.2.2.1.1.2 t ht).1⟩) T.right
  apply straight_of_germs h (f := T.e ∘ correction a b)
  · intro x hx
    rw [Function.comp_apply,(correction_core ha hb hx).1,T.disk x hx]
  · intro x hx
    apply (correction_core ha hb hx).2.comp M.model M
    rw [(correction_core ha hb hx).1]
    exact ⟨⟨T.e.toPartialEquiv,T.e.open_source,T.e.open_target,T.forward,T.backward⟩,
      T.inside x hx,fun _ _ => rfl⟩
  · intro t ht
    filter_upwards [ha' t ht] with z hz
    rw [Function.comp_apply,correction_first ha hb]
    simp only [Pi.sub_apply,Function.comp_apply,add_sub_cancel,T.e.right_inv hz]
  · intro t ht
    filter_upwards [hb' t ht] with z hz
    rw [Function.comp_apply,correction_second]
    simp only [b,Pi.sub_apply,Function.comp_apply,add_sub_cancel,T.e.right_inv hz]

theorem cancellation_of_tangentTube (h : Clean D A B W) (T : TangentTube D A B) :
    ∃ e, Straight D A B W e ∧ Move A B W e := by
  obtain ⟨e,he⟩ := T.straight h
  exact ⟨e,he,move_of_straight h he⟩

section Frames
open JointTopology.DJetTest MeasureTheory Module
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a trivialized normal bundle, avoid a varying k-plane by a
single vector multiplied by a scalar cutoff. Bad translations are
parametrized by the disk point and k coefficients. -/
theorem avoid_span {k : ℕ} (hk : k + 2 < finrank ℝ E)
    {X : Plane → Fin k → E} (hx : ContDiff ℝ ∞ X)
    {a : Plane → E} (ha : ContDiff ℝ ∞ a)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ∃ v : E, ∀ x : Plane, ρ x ≠ 0 →
      a x + ρ x • v ∉ Submodule.span ℝ (range (X x)) := by
  let U := {z : Plane × (Fin k → ℝ) | ρ z.1 ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (hρ.continuous.comp continuous_fst) continuous_const
  let H : Plane × (Fin k → ℝ) → E := fun z =>
    (ρ z.1)⁻¹ • ((∑ i, z.2 i • X z.1 i) - a z.1)
  have hh : ContDiffOn ℝ ∞ H U := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    refine ((hρ.comp contDiff_fst).contDiffAt.inv hz).smul
      ((ContDiffAt.sum (fun i _ => ?_)).sub (ha.comp contDiff_fst).contDiffAt)
    exact (contDiffAt_pi.mp contDiffAt_snd i).smul
      (contDiffAt_pi.mp (hx.comp contDiff_fst).contDiffAt i)
  have hnull := critical_null ho hh
  obtain ⟨y,hy⟩ : ∃ y, y ∉ (coord E ∘ H) ''
      {z ∈ U | ¬ Function.Surjective (fderiv ℝ H z)} := by
    by_contra! h
    exact (volume.measure_pos_of_mem_nhds (x := coord E 0) (Eventually.of_forall h)).ne' hnull
  refine ⟨(coord E).symm y,fun x hρx hmem => ?_⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  apply hy
  refine ⟨(x,c),⟨hρx,fun h => ?_⟩,?_⟩
  · have hr := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ H (x,c)).toLinearMap) h
    simp [Plane,finrank_prod] at hr
    omega
  · change coord E ((ρ x)⁻¹ • ((∑ i, c i • X x i) - a x)) = y
    rw [hc,add_sub_cancel_left,inv_smul_smul₀ hρx,ContinuousLinearEquiv.apply_symm_apply]


/-- Relative extension for a smooth k-frame prescribed on a closed
part of the plane. The last excluded span has dimension k-1. -/
theorem extend_columns {K : Set Plane} (hc : IsClosed K)
    {k : ℕ} (hk : k + 2 ≤ finrank ℝ E)
    (A : Plane → Fin k → E) (ha : ContDiff ℝ ∞ A)
    (hi : ∀ x ∈ K, LinearIndependent ℝ (A x)) :
    ∃ X : Plane → Fin k → E, ContDiff ℝ ∞ X ∧ EqOn X A K ∧
      ∀ x, LinearIndependent ℝ (X x) := by
  induction k with
  | zero => exact ⟨A,ha,fun _ _ => rfl,fun _ => linearIndependent_empty_type⟩
  | succ k ih =>
    let T : Plane → Fin k → E := fun x i => A x i.succ
    have ht : ContDiff ℝ ∞ T := contDiff_pi.mpr (fun i => contDiff_pi.mp ha i.succ)
    have ht' (x) (hx : x ∈ K) := (hi x hx).comp Fin.succ (Fin.succ_injective k)
    obtain ⟨Y,hY,hYA,hli⟩ := ih (by omega) T ht ht'
    obtain ⟨ρ,hρ,_,hs,_⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      hc.isOpen_compl isClosed_empty (empty_subset _)
    have hρ' : ContDiff ℝ ∞ ρ := hρ
    obtain ⟨v,hv⟩ := avoid_span (by omega) hY (contDiff_pi.mp ha 0) hρ'
    let X : Plane → Fin (k+1) → E := fun x => Fin.cons (A x 0 + ρ x • v) (Y x)
    have he : EqOn X A K := by
      intro x hx
      have hz : ρ x = 0 := by
        by_contra h
        exact (show x ∈ Kᶜ from hs ▸ (show x ∈ Function.support ρ from h)) hx
      funext i
      cases i using Fin.cases with
      | zero => simp [X,hz]
      | succ i => simp [X,hYA hx,T]
    refine ⟨X,contDiff_pi.mpr ?_,he,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [X,Fin.cons_zero]
        exact (contDiff_pi.mp ha 0).add (hρ'.fun_smul (contDiff_const (c := v)))
      | succ i => simpa only [X,Fin.cons_succ] using contDiff_pi.mp hY i
    · intro x
      by_cases h : x ∈ K
      · rw [he h]
        exact hi x h
      have hn : x ∈ Function.support ρ := by rw [hs]; exact h
      exact (hli x).finCons (hv x hn)

/-- Carry prescribed complementary columns from the lower edge to
the entire disk. Convert the two parabolic lens conventions explicitly. -/
theorem complete_columns {X : Plane → Fin p → E} (hx : ContDiff ℝ ∞ X)
    (hi : ∀ x, LinearIndependent ℝ (X x))
    {B : Plane → Fin q → E} (hb : ContDiff ℝ ∞ B)
    (hc : ∀ t ∈ Icc (-1:ℝ) 1,
      LinearIndependent ℝ (Sum.elim (X (arc height t)) (B (arc height t)))) :
    ∃ G : Plane → Fin q → E, ContDiff ℝ ∞ G ∧
      (∀ t ∈ Icc (-1:ℝ) 1, G (arc height t) = B (arc height t)) ∧
      ∀ x ∈ lens, LinearIndependent ℝ (Sum.elim (X x) (G x)) := by
  let F : Plane → Plane := fun x => (2*x.1-1,4*x.2)
  let R : Plane → Plane := fun x => ((x.1+1)/2,x.2/4)
  have hf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hr : ContDiff ℝ ∞ R := by unfold R; fun_prop
  have hinv (x) : F (R x) = x := by ext <;> simp [F,R] <;> ring
  have hgraph (t : ℝ) : F (JointTopology.DiskCollar.beta t) = arc height (2*t-1) := by
    simp [F,JointTopology.DiskCollar.beta,JointTopology.DiskCollar.height,arc,height]
    ring
  obtain ⟨Y,hy,hyb,hyx⟩ := JointTopology.DFrameInterior.vertical
    (X ∘ F) isOpen_univ (subset_univ _) (hx.comp hf).contDiffOn
    (fun _ _ => hi _) (B ∘ F) (hb.comp hf) (by
      rintro _ ⟨t,ht,rfl⟩
      simp only [Function.comp_apply,hgraph]
      exact hc _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  refine ⟨Y ∘ R,hy.comp hr,?_,?_⟩
  · intro t ht
    have h : R (arc height t) ∈ JointTopology.DFrameInterior.graph := by
      refine ⟨(t+1)/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
      simp [R,arc,height,JointTopology.DiskCollar.beta,JointTopology.DiskCollar.height]
      ring
    simp only [Function.comp_apply,hyb h,hinv]
  · intro x hx
    have h : R x ∈ JointTopology.DiskFill.lens := by
      change x.1^2-1 ≤ x.2 ∧ x.2 ≤ 0 at hx
      simp only [R,JointTopology.DiskFill.lens,mem_ofPred_eq,JointTopology.DiskCollar.height]
      constructor <;> nlinarith [hx.1,hx.2]
    simpa only [Function.comp_apply,hinv] using hyx _ h

def rim : Set Plane := arc 0 '' Icc (-1) 1 ∪ arc height '' Icc (-1) 1

theorem rim_compact : IsCompact rim := by
  unfold rim
  exact (isCompact_Icc.image (by unfold arc; fun_prop)).union
    (isCompact_Icc.image (by unfold arc height; fun_prop))

/-- The interior extension step for unequal block sizes. The input
columns along the lower arc need only be complementary there. -/
theorem extend_complementary_frames (hd : finrank ℝ E = p + q) (hq : 2 ≤ q)
    {U : Set Plane} (ho : IsOpen U) (hu : rim ⊆ U)
    (A : Plane → Fin p → E) (B : Plane → Fin q → E)
    (ha : ContDiffOn ℝ ∞ A U) (hb : ContDiffOn ℝ ∞ B U)
    (hi : ∀ x ∈ rim, LinearIndependent ℝ (A x))
    (hc : ∀ t ∈ Icc (-1:ℝ) 1,
      LinearIndependent ℝ (Sum.elim (A (arc height t)) (B (arc height t)))) :
    ∃ (F : Plane → Fin p → E) (G : Plane → Fin q → E),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ EqOn F A rim ∧
      (∀ t ∈ Icc (-1:ℝ) 1, G (arc height t) = B (arc height t)) ∧
      ∀ x ∈ lens, LinearIndependent ℝ (Sum.elim (F x) (G x)) := by
  obtain ⟨X,hX,hXA⟩ := JointTopology.DDiskFill.cutoff ho rim_compact hu ha
  obtain ⟨Y,hY,hYB⟩ := JointTopology.DDiskFill.cutoff ho rim_compact hu hb
  obtain ⟨F,hF,hFX,hli⟩ := extend_columns rim_compact.isClosed (by omega) X hX
    (fun x hx => by rw [hXA hx]; exact hi x hx)
  have hf := hFX.trans hXA
  have hr (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : arc height t ∈ rim :=
    Or.inr (mem_image_of_mem _ ht)
  obtain ⟨G,hG,hGY,hFG⟩ := complete_columns hF hli hY (by
    intro t ht
    rw [hf (hr t ht),hYB (hr t ht)]
    exact hc t ht)
  exact ⟨F,G,hF,hG,hf,fun t ht => (hGY t ht).trans (hYB (hr t ht)),hFG⟩

open JointTopology.DFrameBoundary

/-- In particular this includes a one-column block (moving sheet
dimension two), where the structure group reduces to positive scalars. -/
theorem accessible_positive (hp : 1 ≤ p) (P : Matrix (Fin p) (Fin p) ℝ)
    (hd : 0 < P.det) : AccessibleMatrix P := by
  rcases subsingleton_or_nontrivial (Fin p) with h | h
  · let i : Fin p := ⟨0,hp⟩
    have he : scaleEntry i (P i i) = P := by
      ext j k
      rw [Subsingleton.elim j i,Subsingleton.elim k i]
      simp [scaleEntry]
    rw [← he,det_scaleEntry] at hd
    exact he ▸ scale_path i hd
  · exact positive_path P hd

theorem join_complements (hp : 1 ≤ p) (e : Basis (Fin q ⊕ Fin p) ℝ E)
    {Y : ℝ → Fin q → E} {A : ℝ → Fin p → E}
    (h0 : valid (fun _ => ⊤) Y A 0) (h1 : valid (fun _ => ⊤) Y A 1)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∃ C : ℝ → Fin p → E, valid (fun _ => ⊤) Y C t)
    (hs : Real.sign (e.det (Sum.elim (Y 0) (A 0))) =
      Real.sign (e.det (Sum.elim (Y 1) (A 1)))) :
    ∃ C : ℝ → Fin p → E, (∀ t ∈ Icc (0:ℝ) 1, valid (fun _ => ⊤) Y C t) ∧
      C =ᶠ[𝓝 0] A ∧ C =ᶠ[𝓝 1] A := by
  obtain ⟨D,hD,hd⟩ := extend_from h0 hl
  let f := fun t => e.det (Sum.elim (Y t) (D t))
  have hne (t) (ht : t ∈ Icc (0:ℝ) 1) : f t ≠ 0 :=
    isUnit_iff_ne_zero.mp (e.is_basis_iff_det.mp (hD t ht).self_of_nhds.2.2)
  have hc : ContinuousOn f (Icc 0 1) := by
    intro t ht
    have ht' := (hD t ht).self_of_nhds
    apply ContinuousAt.continuousWithinAt
    apply (det_continuous e).continuousAt.comp (f := fun t => Sum.elim (Y t) (D t))
    apply continuousAt_pi.mpr
    rintro (i|j)
    · exact continuousAt_pi.mp ht'.1.continuousAt i
    · exact continuousAt_pi.mp ht'.2.1.continuousAt j
  have ht : (1:ℝ) ∈ Icc 0 1 := by simp
  obtain ⟨R,P,hn,he⟩ := transition (hD 1 ht).self_of_nhds.2.2 h1.self_of_nhds.2.2
  have hpos : 0 < P.det := by
    rw [← hd.eq_of_nhds,← he,move_det] at hs
    have heq : Real.sign (f 1) = Real.sign (f 1 * P.det) := (sign_const hc hne).symm.trans hs
    have hmul := Real.sign_mul_pos_of_ne_zero _ (mul_ne_zero (hne 1 ht) hn)
    rw [← heq,← mul_assoc] at hmul
    exact pos_of_mul_pos_right hmul (Real.sign_mul_nonneg _)
  obtain ⟨Q,hQ,hdet,q0,q1⟩ := accessible_positive hp P hpos
  let C := fun t => move (Y t) (D t) (step t • R) (Q t)
  have hv (t) (ht : t ∈ Icc (0:ℝ) 1) : valid (fun _ => ⊤) Y C t := by
    filter_upwards [hD t ht] with x hx
    exact hx.moveBy (R := fun u => step u • R) (P := Q)
      (fun i j => smooth_step.contDiffAt.smul contDiffAt_const)
      (fun i j => (hQ i j).contDiffAt) (hdet x).ne'
  have ha : C =ᶠ[𝓝 0] A := by
    filter_upwards [hd,q0,step_zero] with x hx hq hz
    simp [C,hq,hz,move_id,hx]
  have hb : C 1 = A 1 := by simpa [C,q1.eq_of_nhds,step_one.eq_of_nhds] using he
  obtain ⟨G,hg,g0,g1⟩ := splice zero_lt_one ht hv (B := A) (by simpa using h1) hb
  exact ⟨G,hg,g0.trans ha,g1⟩

theorem complementary_path (hp : 1 ≤ p) (hd : finrank ℝ E = p + q)
    (e : Basis (Fin q ⊕ Fin p) ℝ E) (A : ℝ → Fin p → E) (Y : ℝ → Fin q → E)
    (ha : ContDiff ℝ ∞ A) (hy : ContDiff ℝ ∞ Y)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, LinearIndependent ℝ (Y t))
    (h0 : LinearIndependent ℝ (Sum.elim (Y 0) (A 0)))
    (h1 : LinearIndependent ℝ (Sum.elim (Y 1) (A 1)))
    (hs : Real.sign (e.det (Sum.elim (Y 0) (A 0))) =
      Real.sign (e.det (Sum.elim (Y 1) (A 1)))) :
    ∃ C : ℝ → Fin p → E, (∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ C t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, LinearIndependent ℝ (Sum.elim (Y t) (C t))) ∧
      C =ᶠ[𝓝 0] A ∧ C =ᶠ[𝓝 1] A := by
  have hvalid (r) (hr : LinearIndependent ℝ (Sum.elim (Y r) (A r))) :
      valid (fun _ => ⊤) Y A r := by
    have hc : ContinuousAt (fun t => Sum.elim (Y t) (A t)) r := by
      apply continuousAt_pi.mpr
      rintro (i|j)
      · exact continuousAt_pi.mp hy.continuous.continuousAt i
      · exact continuousAt_pi.mp ha.continuous.continuousAt j
    filter_upwards [hc.eventually hr.eventually] with t ht
    exact ⟨hy.contDiffAt,ha.contDiffAt,ht,Submodule.eq_of_le_of_finrank_eq le_top
      (by rw [finrank_span_eq_card ht,finrank_top,hd]; simp [add_comm])⟩
  have hl (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ C : ℝ → Fin p → E, valid (fun _ => ⊤) Y C t := by
    apply local_complete (hi t ht)
    · exact Eventually.of_forall fun _ => ⟨hy.contDiffAt,fun _ => trivial,by simp [hd,add_comm]⟩
    exact fun z _ => ⟨fun _ => z,rfl,Eventually.of_forall fun _ => ⟨contDiffAt_const,trivial⟩⟩
  obtain ⟨C,hC,hC0,hC1⟩ := join_complements hp e (hvalid 0 h0) (hvalid 1 h1) hl hs
  refine ⟨C,mem_nhdsSet_iff_forall.mpr ?_,fun t ht => (hC t ht).self_of_nhds.2.2.1,hC0,hC1⟩
  exact fun t ht => (hC t ht).mono fun _ h => h.2.1


/-- Both boundary extension and interior completion in a fixed
trivialization of the rank p+q normal quotient. Order the second
block first for the determinant comparison at both corners. -/
theorem frames_on_lens (hp : 1 ≤ p) (hq : 2 ≤ q) (hd : finrank ℝ E = p + q)
    (e : Basis (Fin q ⊕ Fin p) ℝ E) (A : ℝ → Fin p → E) (B : ℝ → Fin q → E)
    (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (hi : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (A t))
    (hj : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (B t))
    (h0 : LinearIndependent ℝ (Sum.elim (B (-1)) (A (-1))))
    (h1 : LinearIndependent ℝ (Sum.elim (B 1) (A 1)))
    (hs : Real.sign (e.det (Sum.elim (B (-1)) (A (-1)))) =
      Real.sign (e.det (Sum.elim (B 1) (A 1)))) :
    ∃ (F : Plane → Fin p → E) (G : Plane → Fin q → E),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      (∀ t ∈ Icc (-1:ℝ) 1, F (arc 0 t) = A t ∧ G (arc height t) = B t) ∧
      ∀ x ∈ lens, LinearIndependent ℝ (Sum.elim (F x) (G x)) := by
  let l : ℝ → ℝ := fun t => 2*t-1
  let r : ℝ → ℝ := fun t => (t+1)/2
  let R : Plane → Plane := fun x => (r x.1,x.2/4)
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  have hr : ContDiff ℝ ∞ R := by unfold R r; fun_prop
  have hlr (t) : l (r t) = t := by unfold l r; ring
  have hr' (t) (ht : t ∈ Icc (-1:ℝ) 1) : r t ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold r; linarith [ht.1],by unfold r; linarith [ht.2]⟩
  have hR (t) : R (arc height t) = JointTopology.DiskCollar.beta (r t) := by
    simp [R,arc,r,height,JointTopology.DiskCollar.beta,JointTopology.DiskCollar.height]
    ring
  obtain ⟨C,hC,hBC,hC0,hC1⟩ := complementary_path hp hd e (A ∘ l) (B ∘ l)
    (ha.comp hl) (hb.comp hl) (fun t ht => hj _ ⟨by unfold l; linarith [ht.1],
      by unfold l; linarith [ht.2]⟩)
    (by simpa [l] using h0) (by norm_num [l]; exact h1) (by norm_num [l]; exact hs)
  let a := A ∘ l
  let H : Plane → Fin p → E := a ∘ Prod.fst
  have hH : ContDiff ℝ ∞ H := (ha.comp hl).comp contDiff_fst
  have he (s : ℝ) (h : s = 0 ∨ s = 1) :
      ∀ᶠ t in 𝓝 s, a t = H (JointTopology.DiskCollar.alpha t) ∧
        C t = H (JointTopology.DiskCollar.beta t) := by
    rcases h with rfl|rfl
    · exact hC0.mono fun _ h => ⟨rfl,h⟩
    · exact hC1.mono fun _ h => ⟨rfl,h⟩
  let Z := interpolate H a C
  obtain ⟨hZa,hZb,_⟩ := interpolate_arcs H a C he
  have hz := interpolate_smooth H a C he
    (fun _ _ => Eventually.of_forall fun _ => hH.contDiffAt)
    (Eventually.of_forall fun _ => (ha.comp hl).contDiffAt) hC
  let U := interior {x | ContDiffAt ℝ ∞ (Z ∘ R) x}
  have hu : rim ⊆ U := by
    intro x hx
    have hmem : R x ∈ JointTopology.DiskCollar.rim := by
      rcases hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · exact Or.inl ⟨r t,hr' t ht,by simp [R,arc,JointTopology.DiskCollar.alpha]⟩
      · exact Or.inr ⟨r t,hr' t ht,(hR t).symm⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hr.continuous.continuousAt (hz _ hmem)] with y hy
    exact ContDiffAt.comp y hy hr.contDiffAt
  have hzu : ContDiffOn ℝ ∞ (Z ∘ R) U := by
    intro x hx
    exact (show ContDiffAt ℝ ∞ (Z ∘ R) x from
      show x ∈ {x | ContDiffAt ℝ ∞ (Z ∘ R) x} from interior_subset hx).contDiffWithinAt
  have hza (t) : (Z ∘ R) (arc 0 t) = A t := by
    have h : R (arc 0 t) = JointTopology.DiskCollar.alpha (r t) := by
      simp [R,arc,JointTopology.DiskCollar.alpha]
    rw [Function.comp_apply,h]
    exact (congrFun hZa (r t)).trans (congrArg A (hlr t))
  have hzb (t) : (Z ∘ R) (arc height t) = C (r t) := by
    rw [Function.comp_apply,hR]
    exact congrFun hZb _
  have hboth (t) (ht : t ∈ Icc (-1:ℝ) 1) :
      LinearIndependent ℝ (Sum.elim ((Z ∘ R) (arc height t)) (B t)) := by
    have h := hBC _ (hr' t ht)
    simp only [Function.comp_apply,hlr] at h
    rw [hzb]
    obtain ⟨h₁,h₂,h₃⟩ := linearIndependent_sum.mp h
    exact h₂.sum_type h₁ h₃.symm
  obtain ⟨F,G,hF,hG,hFA,hGB,hFG⟩ := extend_complementary_frames hd hq
    isOpen_interior hu (Z ∘ R) (B ∘ Prod.fst) hzu (hb.comp contDiff_fst).contDiffOn
    (by
      rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
      · rw [hza]; exact hi t ht
      · exact (linearIndependent_sum.mp (hboth t ht)).1) hboth
  exact ⟨F,G,hF,hG,fun t ht => ⟨(hFA (Or.inl (mem_image_of_mem _ ht))).trans (hza t),
    hGB t ht⟩,hFG⟩


/-- A block triangular determinant, retaining arbitrary tangential
components of the normal representatives. -/
theorem det_blocks {V L ι κ : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup L] [Module ℝ L] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : Basis ι ℝ V) (w : Basis κ ℝ L) (Z : ι ⊕ κ → V × L)
    (hz : ∀ i, (Z (.inl i)).2 = 0) :
    (v.prod w).det Z =
      v.det (fun i => (Z (.inl i)).1) * w.det (fun i => (Z (.inr i)).2) := by
  let U := v.toMatrix (fun i => (Z (.inl i)).1)
  let R := v.toMatrix (fun i => (Z (.inr i)).1)
  let T := w.toMatrix (fun i => (Z (.inr i)).2)
  have h : (v.prod w).toMatrix Z = Matrix.fromBlocks U R 0 T := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [U,R,T,Basis.toMatrix_apply,Basis.prod_repr_inl,Basis.prod_repr_inr,hz]
  rw [Basis.det_apply,h,Matrix.det_fromBlocks_zero₂₁]
  rfl

abbrev CrossingIdx (p q : ℕ) := (Unit ⊕ Unit) ⊕ (Fin q ⊕ Fin p)
def planeBasis := (Basis.singleton Unit ℝ).prod (Basis.singleton Unit ℝ)

omit [FiniteDimensional ℝ E] in
/-- At each endpoint the A tangent is multiplied by -t as in Opposite.
The B tangent is (1,2t), hence their ordered determinant is -2. -/
theorem det_corner (e : Basis (Fin q ⊕ Fin p) ℝ E) (Z : CrossingIdx p q → Plane × E)
    (t : ℝ) (ht : t = -1 ∨ t = 1)
    (hA : Z (.inl (.inl ())) = ((-t,0),0))
    (hB : Z (.inl (.inr ())) = ((1,2*t),0)) :
    (planeBasis.prod e).det Z =
      -2 * e.det (fun i => (Z (.inr i)).2) := by
  rw [det_blocks planeBasis e Z (by rintro (⟨⟩|⟨⟩) <;> simp [hA,hB])]
  congr 1
  unfold planeBasis
  rw [det_blocks _ _ _ (by rintro ⟨⟩; simp [hA])]
  rcases ht with rfl|rfl <;>
    norm_num [Basis.det_apply,Matrix.det_unique,Basis.toMatrix_apply,hA,hB]


omit [FiniteDimensional ℝ E] in
/-- Smooth columns along a compact interval can be cut off before
the boundary of their open domain. -/
theorem extend_interval {A : ℝ → E}
    (ha : ∀ t ∈ Icc (-1:ℝ) 1, ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ A u) :
    ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧ EqOn F A (Icc (-1:ℝ) 1) := by
  let U := interior {z : Plane | ContDiffAt ℝ ∞ A z.1}
  let K : Set Plane := Icc (-1:ℝ) 1 ×ˢ {0}
  have h : K ⊆ U := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr (continuousAt_fst (ha _ hz.1))
  have hd : ContDiffOn ℝ ∞ (A ∘ Prod.fst) U := by
    intro z hz
    have hh : z ∈ {z : Plane | ContDiffAt ℝ ∞ A z.1} := interior_subset hz
    change ContDiffAt ℝ ∞ A (Prod.fst z) at hh
    exact (ContDiffAt.comp z hh contDiffAt_fst).contDiffWithinAt
  obtain ⟨F,hF,he⟩ := JointTopology.DDiskFill.cutoff isOpen_interior
    (isCompact_Icc.prod isCompact_singleton) h hd
  exact ⟨fun t => F (t,0),hF.comp (contDiff_id.prodMk contDiff_const),
    fun t ht => he (show (t,0) ∈ K from ⟨ht,rfl⟩)⟩

/-- Normal frame construction from the crossing comparison path
written in a planar tube. Only smooth germs of the columns are used. -/
theorem frames_of_crossing_path (hp : 1 ≤ p) (hq : 2 ≤ q) (hd : finrank ℝ E = p + q)
    (A : ℝ → Fin p → E) (B : ℝ → Fin q → E)
    (ha : ∀ t ∈ Icc (-1:ℝ) 1, ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ A u)
    (hb : ∀ t ∈ Icc (-1:ℝ) 1, ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ B u)
    (hi : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (A t))
    (hj : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (B t))
    (Z : ℝ → CrossingIdx p q → Plane × E)
    (hc : ContinuousOn Z (Icc (-1) 1))
    (hz : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (Z t))
    (he : ∀ t : ℝ, t = -1 ∨ t = 1 →
      Z t (.inl (.inl ())) = ((-t,0),0) ∧
      Z t (.inl (.inr ())) = ((1,2*t),0) ∧
      (fun i => (Z t (.inr i)).2) = Sum.elim (B t) (A t)) :
    ∃ (F : Plane → Fin p → E) (G : Plane → Fin q → E),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      (∀ t ∈ Icc (-1:ℝ) 1, F (arc 0 t) = A t ∧ G (arc height t) = B t) ∧
      ∀ x ∈ lens, LinearIndependent ℝ (Sum.elim (F x) (G x)) := by
  let e := (Module.finBasisOfFinrankEq ℝ E
    (show finrank ℝ E = Fintype.card (Fin q ⊕ Fin p) by simp [hd,add_comm])).reindex
    (Fintype.equivFin (Fin q ⊕ Fin p)).symm
  let d := planeBasis.prod e
  let f : ℝ → ℝ := fun t => (-2:ℝ)⁻¹ * d.det (Z t)
  have hn (t) (ht : t ∈ Icc (-1:ℝ) 1) : f t ≠ 0 := by
    refine mul_ne_zero (by norm_num) (isUnit_iff_ne_zero.mp (d.is_basis_iff_det.mp
      ⟨hz t ht,Submodule.eq_of_le_of_finrank_eq le_top ?_⟩))
    rw [finrank_span_eq_card (hz t ht),finrank_top]
    exact (Module.finrank_eq_card_basis d).symm
  obtain ⟨X,hX,hXA⟩ := extend_interval ha
  obtain ⟨Y,hY,hYB⟩ := extend_interval hb
  have hend (t) (ht : t = -1 ∨ t = 1) :
      f t = e.det (Sum.elim (Y t) (X t)) := by
    have hm : t ∈ Icc (-1:ℝ) 1 := by rcases ht with rfl|rfl <;> norm_num
    obtain ⟨hu,hv,hw⟩ := he t ht
    unfold f d
    rw [det_corner e _ t ht hu hv,hw,hXA hm,hYB hm,inv_mul_cancel_left₀ (by norm_num : (-2:ℝ) ≠ 0)]
  have hind (t) (ht : t = -1 ∨ t = 1) : LinearIndependent ℝ (Sum.elim (Y t) (X t)) := by
    have hm : t ∈ Icc (-1:ℝ) 1 := by rcases ht with rfl|rfl <;> norm_num
    exact (e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (by rw [← hend t ht]; exact hn t hm))).1
  have hf : ContinuousOn f (Icc (-1) 1) :=
    continuousOn_const.mul ((det_continuous d).comp_continuousOn hc)
  have hl : MapsTo (fun t : ℝ => 2*t-1) (Icc 0 1) (Icc (-1) 1) :=
    fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hs := sign_const (hf.comp (by fun_prop) hl) (fun t ht => hn _ (hl ht))
  norm_num [Function.comp_apply] at hs
  rw [hend (-1) (.inl rfl),hend 1 (.inr rfl)] at hs
  obtain ⟨F,G,hF,hG,hFG,hlin⟩ := frames_on_lens hp hq hd e X Y hX hY
    (fun t ht => by rw [hXA ht]; exact hi t ht)
    (fun t ht => by rw [hYB ht]; exact hj t ht)
    (hind _ (.inl rfl)) (hind _ (.inr rfl)) hs
  exact ⟨F,G,hF,hG,fun t ht => ⟨(hFG t ht).1.trans (hXA ht),(hFG t ht).2.trans (hYB ht)⟩,hlin⟩

end Frames

abbrev Fiber (p q : ℕ) := Block p × Block q

structure PlaneTube (D : Plane → M) (p q : ℕ) where
  e : OpenPartialHomeomorph (Box p q) M
  forward : ContMDiffOn 𝓘(ℝ,Box p q) M.model ∞ e e.source
  backward : ContMDiffOn M.model 𝓘(ℝ,Box p q) ∞ e.symm e.target
  inside : ∀ x ∈ lens, center p q x ∈ e.source
  disk : ∀ x ∈ lens, e (center p q x) = D x

def shear (L : Plane → Fiber p q →L[ℝ] Box p q) (y : Box p q) : Box p q :=
  center p q y.1 + L y.1 y.2

theorem shear_smooth {L : Plane → Fiber p q →L[ℝ] Box p q} (hl : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (shear L) := by
  unfold shear center
  exact (contDiff_fst.prodMk contDiff_const).add ((hl.comp contDiff_fst).clm_apply contDiff_snd)

theorem shear_core (L : Plane → Fiber p q →L[ℝ] Box p q) (x : Plane) :
    shear L (center p q x) = center p q x := by
  change center p q x + L x 0 = _
  rw [map_zero,add_zero]


def shearLinear (C : Fiber p q →L[ℝ] Box p q) :=
  (ContinuousLinearMap.inl ℝ Plane (Fiber p q)).comp
    (ContinuousLinearMap.fst ℝ Plane (Fiber p q)) +
    C.comp (ContinuousLinearMap.snd ℝ Plane (Fiber p q))

theorem shear_derivative {L : Plane → Fiber p q →L[ℝ] Box p q} (hl : ContDiff ℝ ∞ L)
    (x : Plane) : HasFDerivAt (shear L) (shearLinear (L x)) (center p q x) := by
  have dh := (((hl.comp (show ContDiff ℝ ∞ (Prod.fst : Box p q → Plane) from contDiff_fst)).differentiable (by simp)) (center p q x)).hasFDerivAt
  have h := dh.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := center p q x))
  rw [show (center p q x).2 = (0 : Fiber p q) from rfl,map_zero,add_zero] at h
  exact ((ContinuousLinearMap.inl ℝ Plane (Fiber p q)).hasFDerivAt.comp
    (center p q x) hasFDerivAt_fst).add h

theorem shear_local {L : Plane → Fiber p q →L[ℝ] Box p q} (hl : ContDiff ℝ ∞ L)
    {x : Plane} (hi : Function.Injective (fun v => (L x v).2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ,Box p q) 𝓘(ℝ,Box p q) ∞ (shear L) (center p q x) := by
  let D := shearLinear (L x)
  have hin : Function.Injective D.toLinearMap := by
    rintro ⟨a,v⟩ ⟨b,w⟩ h
    change (a,(0 : Fiber p q)) + L x v = (b,0) + L x w at h
    have hw : v = w := hi (by simpa using congrArg Prod.snd h)
    subst w
    exact congrArg (fun z => (z,v)) (congrArg Prod.fst (add_right_cancel h))
  let i := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hin)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hin))
  exact localDiffeomorph_of_equiv_derivative (i := i)
    (Eventually.of_forall fun _ => (shear_smooth hl).contDiffAt) (shear_derivative hl x)

/-- Transfer first jets through a change of chart. -/
theorem same_chart_derivative {r : ℕ} {S : Sheet M r} {j : Strip r → Box p q}
    (hj : ContDiff ℝ ∞ j) (T : PlaneTube D p q)
    (hback : ContMDiffOn M.model 𝓘(ℝ,Box p q) ∞ e.symm e.target)
    {L : Plane → Fiber p q →L[ℝ] Box p q} (hl : ContDiff ℝ ∞ L)
    (he : (e : Box p q → M) = T.e ∘ shear L)
    {a : Strip r} (ha : a ∈ S.U) (hja : j a ∈ e.source)
    (hjt : shear L (j a) ∈ T.e.source) (hS : e (j a) = S.f a)
    (hd : fderiv ℝ (T.e.symm ∘ S.f) a = fderiv ℝ (shear L ∘ j) a) :
    fderiv ℝ (e.symm ∘ S.f) a = fderiv ℝ j a := by
  let g := e.symm ∘ T.e
  let b := shear L (j a)
  have hb : T.e b ∈ e.target := by
    change (T.e ∘ shear L) (j a) ∈ e.target
    rw [← he]
    exact e.map_source hja
  have hg : ContDiffAt ℝ ∞ g b := contMDiffAt_iff_contDiffAt.mp
    ((hback.contMDiffAt (e.open_target.mem_nhds hb)).comp b
      (T.forward.contMDiffAt (T.e.open_source.mem_nhds hjt)))
  have hs := S.embedded.1.contMDiffAt (S.opened.mem_nhds ha)
  have hsa : S.f a ∈ T.e.target := by
    rw [← hS,he]
    exact T.e.map_source hjt
  have hsa' : (T.e.symm ∘ S.f) a = b := by
    rw [Function.comp_apply,← hS,he,Function.comp_apply,T.e.left_inv hjt]
  have h₁ : g ∘ (T.e.symm ∘ S.f) =ᶠ[𝓝 a] e.symm ∘ S.f := by
    filter_upwards [hs.continuousAt (T.e.open_target.mem_nhds hsa)] with z hz
    exact congrArg e.symm (T.e.right_inv hz)
  have h₂ : g ∘ (shear L ∘ j) =ᶠ[𝓝 a] j := by
    filter_upwards [hj.continuous.continuousAt (e.open_source.mem_nhds hja)] with z hz
    change e.symm ((T.e ∘ shear L) (j z)) = j z
    rw [← he,e.left_inv hz]
  have hcont := contMDiffAt_iff_contDiffAt.mp
    ((T.backward.contMDiffAt (T.e.open_target.mem_nhds hsa)).comp a hs)
  rw [← h₁.fderiv_eq,← h₂.fderiv_eq,
    fderiv_comp a (hsa'.symm ▸ hg.differentiableAt (by simp)) (hcont.differentiableAt (by simp)),
    fderiv_comp a (hg.differentiableAt (by simp)) (((shear_smooth hl).comp hj).differentiable (by simp) a),
    hsa',hd]
  rfl

theorem cancellation_of_lift (h : Clean D A B W) (T : PlaneTube D p q)
    {L : Plane → Fiber p q →L[ℝ] Box p q} (hl : ContDiff ℝ ∞ L)
    (hi : ∀ x ∈ lens, Function.Injective (fun v => (L x v).2))
    (hA : ∀ t ∈ Icc (-1:ℝ) 1,
      fderiv ℝ (T.e.symm ∘ A.f) (t,0) = fderiv ℝ (shear L ∘ first q) (t,0))
    (hB : ∀ t ∈ Icc (-1:ℝ) 1,
      fderiv ℝ (T.e.symm ∘ B.f) (t,0) = fderiv ℝ (shear L ∘ second p) (t,0)) :
    ∃ e, Straight D A B W e ∧ Move A B W e := by
  let K := center p q '' lens
  have hk : IsCompact K := compact_lens.image (by unfold center; fun_prop)
  have he : ∀ x ∈ lens, (T.e ∘ shear L) (center p q x) = D x := by
    intro x hx
    rw [Function.comp_apply,shear_core,T.disk x hx]
  have hin : InjOn (T.e ∘ shear L) K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    rw [he x hx,he y hy] at hxy
    exact congrArg (center p q) (congrArg Subtype.val
      (h.1.2.1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy))
  have hd : ∀ z ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ,Box p q) M.model ∞ (T.e ∘ shear L) z := by
    rintro _ ⟨x,hx,rfl⟩
    apply (shear_local hl (hi x hx)).comp M.model M
    rw [shear_core]
    exact ⟨⟨T.e.toPartialEquiv,T.e.open_source,T.e.open_target,T.forward,T.backward⟩,
      T.inside x hx,fun _ _ => rfl⟩
  obtain ⟨e,heq,hk',_,hf,hb⟩ := chart_near_compact hk hin (R := univ)
    (fun _ _ => univ_mem) hd
  have hc (x) (hx : x ∈ lens) : e (center p q x) = D x := by rw [heq,he x hx]
  apply cancellation_of_tangentTube h
  refine ⟨e,hf,hb,fun x hx => hk' ⟨x,hx,rfl⟩,hc,?_,?_⟩
  · intro t ht
    have hu := (in_lens t ht).1
    exact same_chart_derivative (j := first q) (S := A) (by unfold first; fun_prop)
      T hb hl heq (A.contains t ht) (hk' ⟨_,hu,rfl⟩)
      (by change shear L (center p q (arc 0 t)) ∈ T.e.source
          rw [shear_core]; exact T.inside _ hu)
      ((hc _ hu).trans (h.2.1.1.2 t ht).1) (hA t ht)
  · intro t ht
    have hu := (in_lens t ht).2
    exact same_chart_derivative (j := second p) (S := B) (by unfold second height; fun_prop)
      T hb hl heq (B.contains t ht) (hk' ⟨_,hu,rfl⟩)
      (by change shear L (center p q (arc height t)) ∈ T.e.source
          rw [shear_core]; exact T.inside _ hu)
      ((hc _ hu).trans (h.2.2.1.1.2 t ht).1) (hB t ht)


open Module

abbrev blockBasis (p : ℕ) : Basis (Fin p) ℝ (Block p) :=
  (EuclideanSpace.basisFun (Fin p) ℝ).toBasis

def normalPart {k : ℕ} (X : ℝ → Fin k → Box p q) (t : ℝ) (i : Fin k) :=
  (X t i).2

/-- Lift the two normal frames with the actual tangential components
of the original strip derivatives on their respective arcs. -/
theorem lift_columns (hp : 1 ≤ p) (hq : 2 ≤ q)
    (X : ℝ → Fin p → Box p q) (Y : ℝ → Fin q → Box p q)
    (hx : ∀ t ∈ Icc (-1:ℝ) 1, ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ X u)
    (hy : ∀ t ∈ Icc (-1:ℝ) 1, ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ Y u)
    (hi : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (normalPart X t))
    (hj : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (normalPart Y t))
    (Z : ℝ → CrossingIdx p q → Box p q)
    (hc : ContinuousOn Z (Icc (-1) 1))
    (hz : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (Z t))
    (he : ∀ t : ℝ, t = -1 ∨ t = 1 →
      Z t (.inl (.inl ())) = ((-t,0),0) ∧
      Z t (.inl (.inr ())) = ((1,2*t),0) ∧
      (fun i => (Z t (.inr i)).2) = Sum.elim (normalPart Y t) (normalPart X t)) :
    ∃ L : Plane → Fiber p q →L[ℝ] Box p q, ContDiff ℝ ∞ L ∧
      (∀ x ∈ lens, Function.Injective (fun v => (L x v).2)) ∧
      ∀ t ∈ Icc (-1:ℝ) 1,
        (∀ i, L (arc 0 t) (blockBasis p i,0) = X t i) ∧
        (∀ i, L (arc height t) (0,blockBasis q i) = Y t i) := by
  have hd : finrank ℝ (Fiber p q) = p + q := by simp [Fiber,Block,finrank_prod]
  obtain ⟨F,G,hF,hG,heq,hFG⟩ := frames_of_crossing_path hp hq hd
    (normalPart X) (normalPart Y)
    (fun t ht => (hx t ht).mono fun u hu =>
      contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp hu i).snd)
    (fun t ht => (hy t ht).mono fun u hu =>
      contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp hu i).snd)
    hi hj Z hc hz he
  obtain ⟨U,hU,hUX⟩ := extend_interval hx
  obtain ⟨V,hV,hVY⟩ := extend_interval hy
  let b := (blockBasis p).prod (blockBasis q)
  let col : Plane → Fin p ⊕ Fin q → Box p q := fun x =>
    Sum.elim (fun i => ((U x.1 i).1,F x i)) (fun i => ((V x.1 i).1,G x i))
  have hcol : ContDiff ℝ ∞ col := by
    apply contDiff_pi.mpr
    rintro (i|i)
    · exact ((contDiff_pi.mp hU i).fst.comp contDiff_fst).prodMk (contDiff_pi.mp hF i)
    · exact ((contDiff_pi.mp hV i).fst.comp contDiff_fst).prodMk (contDiff_pi.mp hG i)
  let C : ((Fin p ⊕ Fin q) → Box p q) →L[ℝ] (Fiber p q →L[ℝ] Box p q) :=
    ((b.constr ℝ).trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  let L := C ∘ col
  have hL (x i) : L x (b i) = col x i := b.constr_basis ℝ (col x) i
  refine ⟨L,C.contDiff.comp hcol,?_,?_⟩
  · intro x hx
    let P := (ContinuousLinearMap.snd ℝ Plane (Fiber p q)).comp (L x)
    have hm : P.toLinearMap = b.constr ℝ (Sum.elim (F x) (G x)) := by
      apply b.ext
      intro i
      rw [b.constr_basis]
      change (L x (b i)).2 = _
      rw [hL]
      cases i <;> rfl
    change Function.Injective P.toLinearMap
    rw [hm]
    exact b.injective_constr_of_linearIndependent (hFG x hx)
  · intro t ht
    constructor
    · intro i
      have h := hL (arc 0 t) (.inl i)
      simp only [col,Sum.elim_inl,(heq t ht).1] at h
      simpa [b,Basis.prod_apply,arc,hUX ht,normalPart] using h
    · intro i
      have h := hL (arc height t) (.inr i)
      simp only [col,Sum.elim_inr,(heq t ht).2] at h
      simpa [b,Basis.prod_apply,arc,hVY ht,normalPart] using h

def stripColumns {r : ℕ} (f : Strip r → Box p q) (t : ℝ) (i : Fin r) :=
  fderiv ℝ f (t,0) (0,blockBasis r i)

theorem linear_on_strip {r : ℕ} (f g : Strip r →L[ℝ] Box p q)
    (h : f (1,0) = g (1,0))
    (hb : ∀ i, f (0,blockBasis r i) = g (0,blockBasis r i)) : f = g := by
  have h' : f.toLinearMap = g.toLinearMap := by
    apply ((Basis.singleton Unit ℝ).prod (blockBasis r)).ext
    rintro (⟨⟩|i)
    · simpa [Basis.prod_apply] using h
    · simpa [Basis.prod_apply] using hb i
  exact ContinuousLinearMap.coe_injective h'

theorem strip_derivative {r : ℕ} {f j : Strip r → Box p q}
    {t : ℝ} {x : Plane} (hj : ContDiff ℝ ∞ j)
    (h0 : j (t,0) = center p q x)
    (hu : (fderiv ℝ j (t,0) (1,0)).2 = 0)
    (hv : ∀ i, (fderiv ℝ j (t,0) (0,blockBasis r i)).1 = 0)
    (h : fderiv ℝ f (t,0) (1,0) = fderiv ℝ j (t,0) (1,0))
    {L : Plane → Fiber p q →L[ℝ] Box p q} (hl : ContDiff ℝ ∞ L)
    (hb : ∀ i, L x (fderiv ℝ j (t,0) (0,blockBasis r i)).2 = stripColumns f t i) :
    fderiv ℝ f (t,0) = fderiv ℝ (shear L ∘ j) (t,0) := by
  rw [fderiv_comp _ ((shear_smooth hl).differentiable (by simp) _)
    (hj.differentiable (by simp) _),h0,(shear_derivative hl x).fderiv]
  apply linear_on_strip
  · rw [h]
    let z := fderiv ℝ j (t,0) (1,0)
    change z = (z.1,(0 : Fiber p q)) + L x z.2
    rw [show z.2 = 0 from hu,map_zero,add_zero]
    exact Prod.ext rfl hu
  · intro i
    let z := fderiv ℝ j (t,0) (0,blockBasis r i)
    change stripColumns f t i = (z.1,(0 : Fiber p q)) + L x z.2
    rw [show z.1 = 0 from hv i,show ((0 : Plane),(0 : Fiber p q)) = 0 from rfl,zero_add]
    exact (hb i).symm

theorem first_derivative (t : ℝ) (z : Strip p) :
    fderiv ℝ (first (p := p) q) (t,0) z = ((z.1,0),z.2,0) := by
  let J : Strip p →L[ℝ] Box p q :=
    ((ContinuousLinearMap.fst ℝ ℝ (Block p)).prod 0).prod
      ((ContinuousLinearMap.snd ℝ ℝ (Block p)).prod 0)
  exact congrArg (fun T : Strip p →L[ℝ] Box p q => T z) (J.hasFDerivAt (x := (t,0))).fderiv

theorem second_derivative (t : ℝ) (z : Strip q) :
    fderiv ℝ (second (q := q) p) (t,0) z = ((z.1,(2*t)*z.1),0,z.2) := by
  have hh : HasDerivAt height (2*t) t := by
    unfold height; simpa using ((hasDerivAt_id' t).pow 2).sub_const 1
  have ht := HasFDerivAt.comp (f := Prod.fst) (g := height) (t,(0 : Block q)) hh.hasFDerivAt hasFDerivAt_fst
  have hd := (hasFDerivAt_fst.prodMk ht).prodMk
    ((hasFDerivAt_const (0 : Block p) (t,(0 : Block q)) (𝕜 := ℝ)).prodMk hasFDerivAt_snd)
  change fderiv ℝ (fun x : Strip q => ((x.1,(height ∘ Prod.fst) x),(0 : Block p),x.2)) (t,0) z = _
  rw [hd.fderiv]
  simp [mul_comm]

theorem longitudinal {r : ℕ} {f j : Strip r → Box p q}
    (hj : ContDiff ℝ ∞ j) (he : ∀ s ∈ Icc (-1:ℝ) 1, f (s,0) = j (s,0))
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (hf : ContDiffAt ℝ ∞ f (t,0)) :
    fderiv ℝ f (t,0) (1,0) = fderiv ℝ j (t,0) (1,0) := by
  have hd := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : Block r))
  have h₁ := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
  have h₂ := ((hj.differentiable (by simp)) (t,0)).hasFDerivAt.comp_hasDerivAt t hd
  have hu := uniqueDiffOn_Icc (show (-1:ℝ) < 1 by norm_num) t ht
  rw [← h₁.hasDerivWithinAt.derivWithin hu,← h₂.hasDerivWithinAt.derivWithin hu]
  exact derivWithin_congr (fun _ hx => he _ hx) (he t ht)

theorem PlaneTube.strip_smooth (T : PlaneTube D p q) {r : ℕ} (S : Sheet M r)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (hm : S.f (t,0) ∈ T.e.target) :
    (∀ᶠ z in 𝓝 (t,(0 : Block r)), ContDiffAt ℝ ∞ (T.e.symm ∘ S.f) z) ∧
    ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ (stripColumns (T.e.symm ∘ S.f)) u := by
  have hs := S.embedded.1.contMDiffAt (S.opened.mem_nhds (S.contains t ht))
  have h : ∀ᶠ z in 𝓝 (t,(0 : Block r)), ContDiffAt ℝ ∞ (T.e.symm ∘ S.f) z := by
    filter_upwards [S.opened.mem_nhds (S.contains t ht),
      hs.continuousAt (T.e.open_target.mem_nhds hm)] with z hz hy
    exact contMDiffAt_iff_contDiffAt.mp ((T.backward.contMDiffAt
      (T.e.open_target.mem_nhds hy)).comp z (S.embedded.1.contMDiffAt (S.opened.mem_nhds hz)))
  refine ⟨h,?_⟩
  have hg : ContDiff ℝ ∞ (fun s : ℝ => (s,(0 : Block r))) := by fun_prop
  filter_upwards [hg.continuous.continuousAt (x := t) h] with u hu
  exact contDiffAt_pi.mpr fun i =>
    (((show ContDiffAt ℝ ∞ (T.e.symm ∘ S.f) (u,0) from hu).fderiv_right
      (m := ∞) (by simp)).comp u hg.contDiffAt).clm_apply contDiffAt_const

def PlaneTube.columns (T : PlaneTube D p q) {r : ℕ} (S : Sheet M r) :=
  stripColumns (T.e.symm ∘ S.f)

/-- Cancellation from an unframed planar chart, independence of the
transverse columns in that chart, and the crossing path in coordinates. -/
theorem cancellation_in_coordinates (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Clean D A B W) (T : PlaneTube D p q)
    (hi : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (normalPart (T.columns A) t))
    (hj : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (normalPart (T.columns B) t))
    (Z : ℝ → CrossingIdx p q → Box p q)
    (hc : ContinuousOn Z (Icc (-1) 1))
    (hz : ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (Z t))
    (he : ∀ t : ℝ, t = -1 ∨ t = 1 →
      Z t (.inl (.inl ())) = ((-t,0),0) ∧
      Z t (.inl (.inr ())) = ((1,2*t),0) ∧
      (fun i => (Z t (.inr i)).2) =
        Sum.elim (normalPart (T.columns B) t) (normalPart (T.columns A) t)) :
    ∃ e, Straight D A B W e ∧ Move A B W e := by
  have ha (t) (ht : t ∈ Icc (-1:ℝ) 1) :
      A.f (t,0) ∈ T.e.target ∧ (T.e.symm ∘ A.f) (t,0) = first q (t,0) := by
    rw [Function.comp_apply,← (h.2.1.1.2 t ht).1,← T.disk _ (in_lens t ht).1]
    exact ⟨T.e.map_source (T.inside _ (in_lens t ht).1),T.e.left_inv (T.inside _ (in_lens t ht).1)⟩
  have hb (t) (ht : t ∈ Icc (-1:ℝ) 1) :
      B.f (t,0) ∈ T.e.target ∧ (T.e.symm ∘ B.f) (t,0) = second p (t,0) := by
    rw [Function.comp_apply,← (h.2.2.1.1.2 t ht).1,← T.disk _ (in_lens t ht).2]
    exact ⟨T.e.map_source (T.inside _ (in_lens t ht).2),T.e.left_inv (T.inside _ (in_lens t ht).2)⟩
  obtain ⟨L,hl,hin,hlift⟩ := lift_columns hp hq (T.columns A) (T.columns B)
    (fun t ht => (T.strip_smooth A ht (ha t ht).1).2)
    (fun t ht => (T.strip_smooth B ht (hb t ht).1).2) hi hj Z hc hz he
  apply cancellation_of_lift h T hl hin
  · intro t ht
    have hf : ContDiff ℝ ∞ (first (p := p) q) := by unfold first; fun_prop
    refine strip_derivative (x := arc 0 t) hf rfl ?_ ?_
      (longitudinal hf (fun s hs => (ha s hs).2) ht
        (T.strip_smooth A ht (ha t ht).1).1.self_of_nhds) hl ?_
    · rw [first_derivative]; rfl
    · intro i; rw [first_derivative]; rfl
    · intro i; rw [first_derivative]; exact (hlift t ht).1 i
  · intro t ht
    have hf : ContDiff ℝ ∞ (second (q := q) p) := by unfold second height; fun_prop
    refine strip_derivative (x := arc height t) hf rfl ?_ ?_
      (longitudinal hf (fun s hs => (hb s hs).2) ht
        (T.strip_smooth B ht (hb t ht).1).1.self_of_nhds) hl ?_
    · rw [second_derivative]; rfl
    · intro i; rw [second_derivative]; simp
    · intro i; rw [second_derivative]; exact (hlift t ht).2 i

end IndexGeometry.TOP08.Whitney
noncomputable section
open scoped Manifold Topology ContDiff
open Set Filter Module IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Whitney
variable {M : Manifold} {p q r : ℕ} {D : Plane → M} {A : Sheet M p} {B : Sheet M q} {W : Set M}

theorem lens_unique : UniqueDiffOn ℝ lens := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    change (a*x.1+b*y.1)^2 - 1 ≤ a*x.2+b*y.2 ∧ a*x.2+b*y.2 ≤ 0
    have h1 : x.1^2-1 ≤ x.2 := hx.1
    have h2 : y.1^2-1 ≤ y.2 := hy.1
    have h3 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1-y.1))
    have h4 := congrArg (fun c : ℝ => c*(a*x.1^2+b*y.1^2)) hab
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb],
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2) (mul_nonpos_of_nonneg_of_nonpos hb hy.2)⟩
  · let U : Set Plane := {x | height x.1 < x.2} ∩ {x | x.2 < 0}
    have ho : IsOpen U := (isOpen_lt (show Continuous (fun x : Plane => height x.1)
      by unfold height; fun_prop) continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    exact ⟨(0,-1/2),interior_maximal (show U ⊆ lens from fun _ h => ⟨h.1.le,h.2.le⟩) ho
      (by norm_num [U,height])⟩

namespace PlaneTube

variable (T : PlaneTube D p q)

def read (x : M) : Tangent M x →ₗ[ℝ] Box p q :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (T.e.symm x)).toLinearMap.comp
    (mfderiv M.model 𝓘(ℝ,Box p q) T.e.symm x).toLinearMap

theorem read_inj {x : M} (hx : x ∈ T.e.target) : Function.Injective (T.read x) := by
  have h : IsLocalDiffeomorphAt M.model 𝓘(ℝ,Box p q) ∞ T.e.symm x :=
    ⟨⟨T.e.symm.toPartialEquiv,T.e.open_target,T.e.open_source,T.backward,T.forward⟩,
      hx,fun _ _ => rfl⟩
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (T.e.symm x)).injective.comp
    (h.mfderivToContinuousLinearEquiv (by simp)).injective

theorem read_strip (S : Sheet M r) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1)
    (hx : S.f (t,0) ∈ T.e.target) (v : Strip r) :
    T.read (S.f (t,0)) (mfderiv 𝓘(ℝ,Strip r) M.model S.f (t,0) v) =
      fderiv ℝ (T.e.symm ∘ S.f) (t,0) v := by
  have h := mfderiv_comp_apply (g := T.e.symm) (f := S.f) (t,0)
    ((T.backward.contMDiffAt (T.e.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
    ((S.embedded.1.contMDiffAt (S.opened.mem_nhds (S.contains t ht))).mdifferentiableAt
      (by simp)) v
  rw [mfderiv_eq_fderiv] at h
  exact h.symm

theorem read_disk (h : Patch M D lens) {x : Plane} (hx : x ∈ lens) (v : Plane) :
    T.read (D x) (mfderivWithin 𝓘(ℝ,Plane) M.model D lens x v) = center p q v := by
  have hm : D x ∈ T.e.target := by rw [← T.disk x hx]; exact T.e.map_source (T.inside x hx)
  have hh := mfderiv_comp_mfderivWithin (g := T.e.symm) (f := D) x
    ((T.backward.contMDiffAt (T.e.open_target.mem_nhds hm)).mdifferentiableAt (by simp))
    ((h.1 x hx).mdifferentiableWithinAt (by simp)) (lens_unique.uniqueMDiffOn x hx)
  let c := ContinuousLinearMap.inl ℝ Plane (Fiber p q)
  have he : EqOn (T.e.symm ∘ D) c lens := by
    intro y hy
    rw [Function.comp_apply,← T.disk y hy,T.e.left_inv (T.inside y hy)]
    rfl
  rw [mfderivWithin_eq_fderivWithin] at hh
  have hd : fderivWithin ℝ (T.e.symm ∘ D) lens x = c :=
    (fderivWithin_congr he (he hx)).trans
      (c.hasFDerivAt.hasFDerivWithinAt.fderivWithin (lens_unique x hx))
  rw [hd] at hh
  exact (DFunLike.congr_fun hh v).symm

theorem read_eq_iff {x y : M} (hx : x ∈ T.e.target) (he : x = y)
    {v : Tangent M x} {w : Tangent M y} :
    T.read x v = T.read y w ↔ HEq v w := by
  subst y
  rw [heq_iff_eq,(T.read_inj hx).eq_iff]

theorem independent (hd : Patch M D lens) {S : Sheet M r} {g : ℝ → ℝ}
    (hs : ArcContact D S g) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (hx : arc g t ∈ lens) :
    LinearIndependent ℝ (normalPart (T.columns S) t) := by
  have h := (hs.2 t ht).1
  have hm : D (arc g t) ∈ T.e.target := by
    rw [← T.disk _ hx]; exact T.e.map_source (T.inside _ hx)
  let f := fderiv ℝ (T.e.symm ∘ S.f) (t,0)
  let L := (LinearMap.snd ℝ Plane (Fiber p q)).comp
    (f.toLinearMap.comp (LinearMap.inr ℝ ℝ (Block r)))
  apply (blockBasis r).linearIndependent.map' L
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  apply (hs.2 t ht).2 (f (0,w)).1 w
  apply (T.read_eq_iff hm h).mp
  rw [T.read_disk hd hx,T.read_strip S ht (h ▸ hm)]
  exact Prod.ext rfl (show (0 : Fiber p q) = (f (0,w)).2 from Eq.symm hw)

theorem read_continuous {x : ℝ → M} {v : ∀ t, Tangent M (x t)} {s : Set ℝ}
    (hm : MapsTo x s T.e.target)
    (hv : ContinuousOn (fun t => (⟨x t,v t⟩ : TangentBundle M.model M)) s) :
    ContinuousOn (fun t => T.read (x t) (v t)) s := by
  let g : ℝ → TangentBundle M.model M := fun t => ⟨x t,v t⟩
  let j := tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Box p q)
  intro t ht
  have h := (T.backward.contMDiffAt (T.e.open_target.mem_nhds (hm ht))).continuousAt_tangentMap
    (x₀ := g t) (by simp)
  exact (j.continuous.continuousAt.comp_continuousWithinAt
    (h.comp_continuousWithinAt (hv t ht))).snd
end PlaneTube

def crossingBasis (p q : ℕ) : Basis (CrossingIdx p q) ℝ (Strip p × Strip q) :=
  let a := (Basis.singleton Unit ℝ).prod (blockBasis p)
  let b := (Basis.singleton Unit ℝ).prod (blockBasis q)
  (a.prod b).reindex ((Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)))

theorem crossingBasis_A : crossingBasis p q (.inl (.inl ())) = ((1,0),0) := by
  simp [crossingBasis,Basis.prod_apply]
theorem crossingBasis_B : crossingBasis p q (.inl (.inr ())) = (0,(1,0)) := by
  simp [crossingBasis,Basis.prod_apply]
theorem crossingBasis_left (i : Fin q) :
    crossingBasis p q (.inr (.inl i)) = (0,(0,blockBasis q i)) := by
  simp [crossingBasis,Basis.prod_apply]
theorem crossingBasis_right (i : Fin p) :
    crossingBasis p q (.inr (.inr i)) = ((0,blockBasis p i),0) := by
  simp [crossingBasis,Basis.prod_apply]

theorem cancellation_of_planeTube (hp : 1 ≤ p) (hq : 2 ≤ q) (h : Clean D A B W)
    (T : PlaneTube D p q) : ∃ e, Straight D A B W e ∧ Move A B W e := by
  have ha (t) (ht : t ∈ Icc (-1:ℝ) 1) :
      A.f (t,0) ∈ T.e.target ∧ (T.e.symm ∘ A.f) (t,0) = first q (t,0) := by
    rw [Function.comp_apply,← (h.2.1.1.2 t ht).1,← T.disk _ (in_lens t ht).1]
    exact ⟨T.e.map_source (T.inside _ (in_lens t ht).1),T.e.left_inv (T.inside _ (in_lens t ht).1)⟩
  have hb (t) (ht : t ∈ Icc (-1:ℝ) 1) :
      B.f (t,0) ∈ T.e.target ∧ (T.e.symm ∘ B.f) (t,0) = second p (t,0) := by
    rw [Function.comp_apply,← (h.2.2.1.1.2 t ht).1,← T.disk _ (in_lens t ht).2]
    exact ⟨T.e.map_source (T.inside _ (in_lens t ht).2),T.e.left_inv (T.inside _ (in_lens t ht).2)⟩
  obtain ⟨F,hF,hc,he⟩ := h.2.2.2.1
  let Z := fun t i => T.read (A.f (t,0)) (F t (crossingBasis p q i))
  apply cancellation_in_coordinates hp hq h T
    (fun t ht => T.independent h.1 h.2.1.1 ht (in_lens t ht).1)
    (fun t ht => T.independent h.1 h.2.2.1.1 ht (in_lens t ht).2) Z
  · apply continuousOn_pi.mpr
    exact fun i => T.read_continuous (x := fun t => A.f (t,0))
      (v := fun t => F t (crossingBasis p q i)) (fun t ht => (ha t ht).1) (hc _)
  · intro t ht
    exact ((crossingBasis p q).linearIndependent.map' (F t)
      (LinearMap.ker_eq_bot.mpr (hF t ht).1)).map' (T.read (A.f (t,0)))
        (LinearMap.ker_eq_bot.mpr (T.read_inj (ha t ht).1))
  intro t ht
  have hu : t ∈ Icc (-1:ℝ) 1 := by rcases ht with rfl|rfl <;> norm_num
  have hx : A.f (t,0) = B.f (t,0) := by
    rw [← (h.2.1.1.2 t hu).1,← (h.2.2.1.1.2 t hu).1]
    rcases ht with rfl|rfl <;> norm_num [arc,height]
  obtain ⟨huA,huB⟩ := he t ht
  have hA (v : Strip p) :
      T.read (A.f (t,0)) (F t (v,0)) = fderiv ℝ (T.e.symm ∘ A.f) (t,0) (-t*v.1,v.2) := by
    rw [huA,T.read_strip A hu (ha t hu).1]
  have hB (w : Strip q) :
      T.read (A.f (t,0)) (F t (0,w)) = fderiv ℝ (T.e.symm ∘ B.f) (t,0) w := by
    rw [← T.read_strip B hu (hb t hu).1]
    exact (T.read_eq_iff (ha t hu).1 hx).mpr (huB w)
  refine ⟨?_,?_,?_⟩
  · have hd := longitudinal (j := first q) (by unfold first; fun_prop)
      (fun s hs => (ha s hs).2) hu (T.strip_smooth A hu (ha t hu).1).1.self_of_nhds
    unfold Z
    rw [crossingBasis_A,hA]
    change fderiv ℝ (T.e.symm ∘ A.f) (t,0) (-t*1,0) = _
    rw [show (-t*1,(0 : Block p)) = (-t) • ((1,0) : Strip p) by simp,
      map_smul,hd,first_derivative]
    simp
  · have hd := longitudinal (j := second p) (by unfold second height; fun_prop)
      (fun s hs => (hb s hs).2) hu (T.strip_smooth B hu (hb t hu).1).1.self_of_nhds
    unfold Z
    rw [crossingBasis_B,hB,hd,second_derivative]
    simp
  · funext i
    unfold Z
    cases i with
    | inl i => rw [crossingBasis_left,hB]; rfl
    | inr i => simp only [crossingBasis_right,hA,mul_zero]; rfl
end IndexGeometry.TOP08.Whitney
noncomputable section
open scoped Manifold Topology ContDiff
open Set Filter Metric IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Whitney

def RadialTime (a : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ x, a x ∈ Icc (0 : ℝ) 1

theorem radial_mem {x : Plane} (hx : x ∈ lens) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    s • x ∈ lens := by
  change (s*x.1)^2-1 ≤ s*x.2 ∧ s*x.2 ≤ 0
  have h : x.1^2 - 1 ≤ x.2 := hx.1
  refine ⟨?_,mul_nonpos_of_nonneg_of_nonpos hs.1 hx.2⟩
  nlinarith [hs.2,mul_le_mul_of_nonneg_left h hs.1,
    mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg x.1)]

private def mixTime (s t : unitInterval) (a : Plane → ℝ) (x : Plane) :=
  (1 - a x) * s.val + a x * t.val

private theorem mixTime_valid (s t : unitInterval) {a : Plane → ℝ} (ha : RadialTime a) :
    RadialTime (mixTime s t a) := by
  refine ⟨by have h := ha.1; unfold mixTime; fun_prop,fun x => ?_⟩
  exact convex_Icc (𝕜 := ℝ) (0:ℝ) 1 s.property t.property
    (sub_nonneg.mpr (ha.2 x).2) (ha.2 x).1 (by ring)

theorem radial_induction (Q : (Plane → ℝ) → Prop) (h0 : Q (fun _ => 0))
    (he : ∀ {a b}, EqOn a b lens → Q a → Q b)
    (step : ∀ y ∈ lens, ∃ V ∈ 𝓝 y, ∀ a b, RadialTime a → RadialTime b →
      (∀ x ∈ lens, (a =ᶠ[𝓝 x] b) ∨ (a x • x ∈ V ∧ b x • x ∈ V)) → Q a → Q b) :
    Q (fun _ => 1) := by
  let P (U : Set Plane) (z : unitInterval × unitInterval) :=
    ∀ a, RadialTime a → Q (mixTime z.1 z.2 a) →
    ∃ b, RadialTime b ∧ a ≤ b ∧ (∀ x ∈ U, b x = 1) ∧ Q (mixTime z.1 z.2 b)
  have diag (r : unitInterval) : ∀ᶠ z in 𝓝 (r,r), P lens z := by
    refine compact_lens.induction_on (p := fun U => ∀ᶠ z in 𝓝 (r,r), P U z)
      (Eventually.of_forall fun _ a ha h => ⟨a,ha,le_rfl,by simp,h⟩) ?_ ?_ ?_
    · intro U V huv h
      filter_upwards [h] with z hz a ha hq
      obtain ⟨b,hb,hl,ho,hbq⟩ := hz a ha hq
      exact ⟨b,hb,hl,fun x hx => ho x (huv hx),hbq⟩
    · intro U V hU hV
      filter_upwards [hU,hV] with z hu hv a ha hq
      obtain ⟨b,hb,hl,ho,hbq⟩ := hu a ha hq
      obtain ⟨c,hc,hm,hp,hcq⟩ := hv b hb hbq
      refine ⟨c,hc,hl.trans hm,fun x hx => ?_,hcq⟩
      exact hx.elim (fun h => le_antisymm (hc.2 x).2 ((ho x h) ▸ hm x)) (hp x)
    · intro x hx
      obtain ⟨V,hV,hstep⟩ := step _ (radial_mem hx r.property)
      obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
      have hc : Continuous (fun w : unitInterval × Plane => w.1.val • w.2) := by fun_prop
      obtain ⟨J,hJ,U,hU,hs⟩ := mem_nhds_prod_iff.mp
        (hc.continuousAt (x := (r,x)) (ball_mem_nhds _ hε))
      obtain ⟨K,hK,hcl,hku⟩ := exists_mem_nhds_isClosed_subset hU
      obtain ⟨L,hL,hl,hlk⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hK)
      obtain ⟨χ,hχ,hr,hχs,hχo⟩ := exists_contDiff_support_eq_eq_one_iff
        (n := ⊤) isOpen_interior hl hlk
      refine ⟨L,mem_nhdsWithin_of_mem_nhds hL,?_⟩
      filter_upwards [prod_mem_nhds hJ hJ] with z hz a ha hq
      let b := fun u => a u + (1 - a u) * χ u
      have hr' (u) := hr (mem_range_self u)
      have hab : a ≤ b := fun u => le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr (ha.2 u).2) (hr' u).1)
      have hb : RadialTime b := by
        refine ⟨by have h := ha.1; unfold b; fun_prop,fun u => ⟨(ha.2 u).1.trans (hab u),?_⟩⟩
        unfold b
        nlinarith [mul_le_mul_of_nonneg_left (hr' u).2 (sub_nonneg.mpr (ha.2 u).2)]
      refine ⟨b,hb,hab,fun u hu => by unfold b; rw [(hχo u).mp hu]; ring,
        hstep _ _ (mixTime_valid _ _ ha) (mixTime_valid _ _ hb) ?_ hq⟩
      intro u hu
      by_cases hk : u ∈ K
      · right
        have hm (c) (h : RadialTime c) : mixTime z.1 z.2 c u • u ∈ V := by
          apply hsub
          unfold mixTime
          rw [add_smul,mul_smul,mul_smul]
          exact convex_ball _ _ (hs (show (z.1,u) ∈ J ×ˢ U from ⟨hz.1,hku hk⟩))
            (hs (show (z.2,u) ∈ J ×ˢ U from ⟨hz.2,hku hk⟩))
            (sub_nonneg.mpr (h.2 u).2) (h.2 u).1 (by ring)
        exact ⟨hm a ha,hm b hb⟩
      · left
        filter_upwards [hcl.isOpen_compl.mem_nhds hk] with v hv
        have heq : χ v = 0 := by
          by_contra hn
          exact hv (interior_subset (hχs ▸ (show v ∈ Function.support χ from hn)))
        simp [mixTime,b,heq]
  refine JointTopology.DFrameInterior.subdivision diag (fun r => Q (fun _ => r.val)) h0 ?_
  intro s t h hs
  obtain ⟨b,_,_,hb,hq⟩ := h (fun _ => 0) ⟨contDiff_const,by simp⟩ (he (by intro x hx; simp [mixTime]) hs)
  exact he (fun x hx => by simp [mixTime,hb x hx]) hq

variable {M : Manifold} {p q : ℕ} {D : Plane → M}
structure DiskChart (D : Plane → M) (p q : ℕ) where
  e : OpenPartialHomeomorph (Box p q) M
  forward : ContMDiffOn 𝓘(ℝ,Box p q) M.model ∞ e e.source
  backward : ContMDiffOn M.model 𝓘(ℝ,Box p q) ∞ e.symm e.target

namespace DiskChart
variable (C : DiskChart D p q)
def adapted (y : Plane) : Prop :=
  ∀ᶠ u in 𝓝 y, center p q u ∈ C.e.source ∧ (u ∈ lens → C.e (center p q u) = D u)

theorem target {y : Plane} (h : C.adapted y) (hy : y ∈ lens) : D y ∈ C.e.target := by
  rw [← h.self_of_nhds.2 hy]
  exact C.e.map_source h.self_of_nhds.1

def transverse (H : Box p q → M) (x : Plane) : Prop :=
  ∀ w : Fiber p q, ∀ v : Plane,
    fderiv ℝ (C.e.symm ∘ H) (center p q x) (0,w) = center p q v → w = 0

theorem horizontal {y : Plane} {f : Box p q → Box p q}
    (hy : y ∈ lens) (hd : DifferentiableAt ℝ f (center p q y))
    (he : ∀ᶠ u in 𝓝[lens] y, f (center p q u) = center p q u) (v : Plane) :
    fderiv ℝ f (center p q y) (center p q v) = center p q v := by
  let c := ContinuousLinearMap.inl ℝ Plane (Fiber p q)
  have h : f ∘ c =ᶠ[𝓝[lens] y] c := he
  have eq := h.fderivWithin_eq (𝕜 := ℝ) (h.eq_of_nhdsWithin hy)
  change DifferentiableAt ℝ f (c y) at hd
  rw [fderivWithin_eq_fderiv (lens_unique y hy) (hd.comp y c.differentiableAt),
    fderivWithin_eq_fderiv (lens_unique y hy) c.differentiableAt,
    fderiv_comp y hd c.differentiableAt,c.fderiv] at eq
  exact DFunLike.congr_fun eq v

theorem transfer {H : Box p q → M} {x y : Plane} (hy : y ∈ lens)
    (he : H (center p q x) = D y)
    (hs : ContMDiffAt 𝓘(ℝ,Box p q) M.model ∞ H (center p q x))
    (hc : C.adapted y) (ht : C.transverse H x) (B : DiskChart D p q)
    (hb : B.adapted y) : B.transverse H x := by
  let g := C.e.symm ∘ B.e
  let f := B.e.symm ∘ H
  have hm : H (center p q x) ∈ B.e.target := he.symm ▸ B.target hb hy
  have hf : DifferentiableAt ℝ f (center p q x) :=
    (contMDiffAt_iff_contDiffAt.mp ((B.backward.contMDiffAt
      (B.e.open_target.mem_nhds hm)).comp _ hs)).differentiableAt (by simp)
  have hfy : f (center p q x) = center p q y := by
    unfold f
    rw [Function.comp_apply,he,← hb.self_of_nhds.2 hy,B.e.left_inv hb.self_of_nhds.1]
  have hg : DifferentiableAt ℝ g (center p q y) := by
    have hcy : B.e (center p q y) ∈ C.e.target := by
      rw [hb.self_of_nhds.2 hy]; exact C.target hc hy
    exact (contMDiffAt_iff_contDiffAt.mp ((C.backward.contMDiffAt
      (C.e.open_target.mem_nhds hcy)).comp _ (B.forward.contMDiffAt
        (B.e.open_source.mem_nhds hb.self_of_nhds.1)))).differentiableAt (by simp)
  have hge : ∀ᶠ u in 𝓝[lens] y, g (center p q u) = center p q u := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hc,mem_nhdsWithin_of_mem_nhds hb,
      self_mem_nhdsWithin] with u hu hv hl
    exact (congrArg C.e.symm ((hv.2 hl).trans (hu.2 hl).symm)).trans (C.e.left_inv hu.1)
  have hgf : C.e.symm ∘ H =ᶠ[𝓝 (center p q x)] g ∘ f := by
    filter_upwards [hs.continuousAt (B.e.open_target.mem_nhds hm)] with z hz
    exact congrArg C.e.symm (B.e.right_inv hz).symm
  intro w v hw
  apply ht w v
  rw [hgf.fderiv_eq, fderiv_comp _ (show DifferentiableAt ℝ g (f (center p q x)) by rw [hfy]; exact hg) hf,
    ContinuousLinearMap.comp_apply,hfy]
  change fderiv ℝ f _ _ = _ at hw
  rw [hw,horizontal hy hg hge]

def Thick (D : Plane → M) (p q : ℕ) (a : Plane → ℝ) : Prop :=
  ∃ H : Box p q → M, ∀ x ∈ lens,
    (∀ᶠ z in 𝓝 (center p q x), ContMDiffAt 𝓘(ℝ,Box p q) M.model ∞ H z) ∧
    H (center p q x) = D (a x • x) ∧
    ∃ B : DiskChart D p q, B.adapted (a x • x) ∧ B.transverse H x

theorem vertical {f g : Box p q → Box p q} {x : Plane}
    (hf : DifferentiableAt ℝ f (center p q x))
    (hg : DifferentiableAt ℝ g (center p q x))
    (k : Box p q) (he : ∀ᶠ z in 𝓝 (center p q x), z.1 = x → f z = g z + k)
    (w : Fiber p q) :
    fderiv ℝ f (center p q x) (0,w) = fderiv ℝ g (center p q x) (0,w) := by
  let j : Fiber p q → Box p q := fun v => (x,v)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ Plane (Fiber p q)) 0 :=
    (hasFDerivAt_const x (0 : Fiber p q)).prodMk (hasFDerivAt_id _)
  have heq : f ∘ j =ᶠ[𝓝 0] fun v => g (j v) + k := by
    filter_upwards [hj.continuousAt.eventually he] with v hv
    exact hv rfl
  have hd := (hf.hasFDerivAt.comp 0 hj).unique
    (((hg.hasFDerivAt.comp 0 hj).add_const k).congr_of_eventuallyEq heq)
  exact DFunLike.congr_fun hd w

theorem start (hc : C.adapted 0) : Thick D p q (fun _ => 0) := by
  let j := ContinuousLinearMap.inr ℝ Plane (Fiber p q) |>.comp
    (ContinuousLinearMap.snd ℝ Plane (Fiber p q))
  refine ⟨C.e ∘ j, fun x hx => ?_⟩
  have hj : j (center p q x) = center p q 0 := rfl
  have hm := j.continuous.continuousAt (x := center p q x)
    (C.e.open_source.mem_nhds (hj.symm ▸ hc.self_of_nhds.1))
  refine ⟨?_,?_,C,by simpa using hc,?_⟩
  · filter_upwards [hm] with z hz
    exact (C.forward.contMDiffAt (C.e.open_source.mem_nhds hz)).comp _
      (contMDiffAt_iff_contDiffAt.mpr j.contDiff.contDiffAt)
  · rw [Function.comp_apply,hj,zero_smul]
    exact hc.self_of_nhds.2 (by norm_num [lens,height])
  · have h : C.e.symm ∘ C.e ∘ j =ᶠ[𝓝 (center p q x)] j := by
      filter_upwards [hm] with z hz
      exact C.e.left_inv hz
    intro w v hw
    rw [h.fderiv_eq,j.fderiv] at hw
    exact congrArg Prod.snd hw

theorem advance (a b : Plane → ℝ) (ha : RadialTime a) (hb : RadialTime b)
    (h : ∀ x ∈ lens, (a =ᶠ[𝓝 x] b) ∨ (C.adapted (a x • x) ∧ C.adapted (b x • x))) :
    Thick D p q a → Thick D p q b := by
  classical
  rintro ⟨H,hH⟩
  let δ : Box p q → Box p q := fun z => center p q (b z.1 • z.1 - a z.1 • z.1)
  have hd : ContDiff ℝ ∞ δ := by
    have ha' := ha.1
    have hb' := hb.1
    unfold δ center
    fun_prop
  let f := C.e.symm ∘ H
  let G := fun z : Box p q => if a z.1 = b z.1 then H z else C.e (f z + δ z)
  refine ⟨G,fun x hx => ?_⟩
  obtain ⟨hs,he,B,hB,hT⟩ := hH x hx
  rcases h x hx with hab|⟨hc,hc'⟩
  · have hh : G =ᶠ[𝓝 (center p q x)] H := by
      filter_upwards [(continuous_fst.continuousAt (x := center p q x)).eventually hab] with z hz
      exact ite_eq_left hz
    rw [← hab.self_of_nhds]
    refine ⟨?_,hh.self_of_nhds.trans he,B,hB,?_⟩
    · filter_upwards [hs,hh.eventuallyEq_nhds] with z hz hz'
      exact hz.congr_of_eventuallyEq hz'
    · unfold transverse
      rw [(hh.fun_comp B.e.symm).fderiv_eq]
      exact hT
  have hlt := radial_mem hx (ha.2 x)
  have ht := B.transfer hlt he hs.self_of_nhds hB hT C hc
  have hm : H (center p q x) ∈ C.e.target := by rw [he]; exact C.target hc hlt
  have hn := hs.self_of_nhds.continuousAt (C.e.open_target.mem_nhds hm)
  have hf : ∀ᶠ z in 𝓝 (center p q x), ContDiffAt ℝ ∞ f z := by
    filter_upwards [hs,hn] with z hz hz'
    exact contMDiffAt_iff_contDiffAt.mp
      ((C.backward.contMDiffAt (C.e.open_target.mem_nhds hz')).comp _ hz)
  have heq : G =ᶠ[𝓝 (center p q x)] C.e ∘ (f + δ) := by
    filter_upwards [hn] with z hz
    unfold G
    split
    · rename_i hab
      have hδ : δ z = 0 := by simp [δ,hab,center]
      rw [Function.comp_apply,Pi.add_apply,hδ,add_zero]
      exact (C.e.right_inv hz).symm
    · rfl
  have hv : (f + δ) (center p q x) = center p q (b x • x) := by
    rw [Pi.add_apply,show f (center p q x) = center p q (a x • x) by
      unfold f
      rw [Function.comp_apply,he,← hc.self_of_nhds.2 hlt,C.e.left_inv hc.self_of_nhds.1]]
    simp [δ,center]
  have hl : (f + δ) (center p q x) ∈ C.e.source := hv.symm ▸ hc'.self_of_nhds.1
  have hfd := hf.self_of_nhds.add (hd.contDiffAt (x := center p q x))
  have hu := hfd.continuousAt (C.e.open_source.mem_nhds hl)
  refine ⟨?_,?_,C,hc',?_⟩
  · filter_upwards [hf,hu,heq.eventuallyEq_nhds] with z hz hz' hz''
    exact ((C.forward.contMDiffAt (C.e.open_source.mem_nhds hz')).comp (f := f + δ) z
      (show ContMDiffAt 𝓘(ℝ,Box p q) 𝓘(ℝ,Box p q) ∞ (f + δ) z from contMDiffAt_iff_contDiffAt.mpr (hz.add hd.contDiffAt))).congr_of_eventuallyEq hz''
  · rw [heq.self_of_nhds,Function.comp_apply,hv]
    exact hc'.self_of_nhds.2 (radial_mem hx (hb.2 x))
  · have hinv : C.e.symm ∘ G =ᶠ[𝓝 (center p q x)] f + δ := by
      filter_upwards [hu,heq] with z hz hz'
      rw [Function.comp_apply,hz']
      exact C.e.left_inv hz
    intro w v hw
    rw [hinv.fderiv_eq,vertical (f := f + δ) (g := f) (hfd.differentiableAt (by simp))
      (hf.self_of_nhds.differentiableAt (by simp)) (δ (center p q x)) (by
        filter_upwards with z hz
        simp [δ,hz,center])] at hw
    exact ht w v hw

theorem local_of_transverse {H : Box p q → M} {x : Plane} (hx : x ∈ lens)
    (hs : ∀ᶠ z in 𝓝 (center p q x), ContMDiffAt 𝓘(ℝ,Box p q) M.model ∞ H z)
    (he : ∀ y ∈ lens, H (center p q y) = D y)
    (hc : C.adapted x) (ht : C.transverse H x) :
    IsLocalDiffeomorphAt 𝓘(ℝ,Box p q) M.model ∞ H (center p q x) := by
  let f := C.e.symm ∘ H
  have hm : H (center p q x) ∈ C.e.target := by rw [he x hx]; exact C.target hc hx
  have hn := hs.self_of_nhds.continuousAt (C.e.open_target.mem_nhds hm)
  have hf : ∀ᶠ z in 𝓝 (center p q x), ContDiffAt ℝ ∞ f z := by
    filter_upwards [hs,hn] with z hz hz'
    exact contMDiffAt_iff_contDiffAt.mp
      ((C.backward.contMDiffAt (C.e.open_target.mem_nhds hz')).comp _ hz)
  have hd := hf.self_of_nhds.differentiableAt (by simp)
  have hfix : ∀ᶠ u in 𝓝[lens] x, f (center p q u) = center p q u := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hc,self_mem_nhdsWithin] with u hu hl
    unfold f
    rw [Function.comp_apply,he u hl,← hu.2 hl,C.e.left_inv hu.1]
  let L := fderiv ℝ f (center p q x)
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,w⟩ h
    change L (v,w) = 0 at h
    have hv : L (center p q v) = center p q v := horizontal hx hd hfix v
    rw [show (v,w) = center p q v + (0,w) by simp [center],map_add,hv] at h
    have hw := ht w (-v) (by
      change L (0,w) = _
      rw [eq_neg_of_add_eq_zero_right h]
      simp [center])
    subst w
    change center p q v + L 0 = 0 at h
    rw [map_zero,add_zero] at h
    exact h
  let i := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hloc := localDiffeomorph_of_equiv_derivative (i := i) hf hd.hasFDerivAt
  have hce : IsLocalDiffeomorphAt 𝓘(ℝ,Box p q) M.model ∞ C.e (f (center p q x)) :=
    ⟨⟨C.e.toPartialEquiv,C.e.open_source,C.e.open_target,C.forward,C.backward⟩,
      C.e.map_target hm,fun _ _ => rfl⟩
  obtain ⟨φ,hφ,hagree⟩ := hloc.comp M.model M hce
  obtain ⟨U,hu,ho,hxu⟩ := _root_.mem_nhds_iff.mp hn
  let ψ := φ.toOpenPartialHomeomorph.restrOpen U ho
  refine ⟨⟨ψ.toPartialEquiv,ψ.open_source,ψ.open_target,
    φ.contMDiffOn_toFun.mono (fun _ hz => hz.1),
    φ.contMDiffOn_invFun.mono (fun _ hz => hz.1)⟩,⟨hφ,hxu⟩,?_⟩
  intro z hz
  exact (C.e.right_inv (hu hz.2)).symm.trans (hagree hz.1)

theorem tube_of_charts (h : Patch M D lens)
    (hl : ∀ x ∈ lens, ∃ C : DiskChart D p q, C.adapted x) :
    Nonempty (PlaneTube D p q) := by
  obtain ⟨B,hB⟩ := hl 0 (by norm_num [lens,height])
  have ht : Thick D p q (fun _ => 1) := by
    apply radial_induction _ (B.start hB)
    · rintro a b he ⟨H,hH⟩
      exact ⟨H,fun x hx => by rw [← he hx]; exact hH x hx⟩
    · intro x hx
      obtain ⟨C,hC⟩ := hl x hx
      exact ⟨{y | C.adapted y},eventually_eventually_nhds.mpr hC,C.advance⟩
  obtain ⟨H,hH⟩ := ht
  simp only [one_smul] at hH
  have he := fun x hx => (hH x hx).2.1
  let K := center p q '' lens
  have hk : IsCompact K := compact_lens.image (by unfold center; fun_prop)
  have hi : InjOn H K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hh
    rw [he x hx,he y hy] at hh
    exact congrArg (center p q) (congrArg Subtype.val
      (h.2.1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hh))
  have hd : ∀ z ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ,Box p q) M.model ∞ H z := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hs,_,C,hc,ht'⟩ := hH x hx
    exact C.local_of_transverse hx hs he hc ht'
  obtain ⟨e,he',hk',_,hf,hb⟩ := chart_near_compact hk hi (fun _ _ => univ_mem) hd
  exact ⟨⟨e,hf,hb,fun x hx => hk' (mem_image_of_mem _ hx),
    fun x hx => by rw [he']; exact he x hx⟩⟩
end DiskChart

theorem cancellation_of_diskCharts {A : Sheet M p} {B : Sheet M q} {W : Set M}
    (hp : 1 ≤ p) (hq : 2 ≤ q) (h : Clean D A B W)
    (hl : ∀ x ∈ lens, ∃ C : DiskChart D p q, C.adapted x) :
    ∃ e, Straight D A B W e ∧ Move A B W e := by
  obtain ⟨T⟩ := DiskChart.tube_of_charts h.1 hl
  exact cancellation_of_planeTube hp hq h T
end IndexGeometry.TOP08.Whitney
noncomputable section
open scoped Manifold Topology ContDiff
open Set Filter Module IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Whitney
variable {M : Manifold} {p q : ℕ} {D : Plane → M}

abbrev Ambient (M : Manifold) := SmoothManifolds.ModelData.Euclidean M.dim
theorem ambient_chart {x : M} (hx : x ∈ M.model.interior M) :
    IsLocalDiffeomorphAt M.model 𝓘(ℝ,Ambient M) ∞ (extChartAt M.model x) x := by
  let e := extChartAt M.model x
  let U := interior e.target
  let φ := e.symm.restr U
  have h1 : IsOpen φ.source := by
    change IsOpen (e.target ∩ interior e.target)
    rw [inter_eq_self_of_subset_right interior_subset]
    exact isOpen_interior
  have h2 : IsOpen φ.target := by
    change IsOpen (e.source ∩ e ⁻¹' U)
    unfold e; rw [extChartAt_source]
    exact (contMDiffOn_extChartAt (I := M.model) (x := x) (n := ∞)).continuousOn.isOpen_inter_preimage
      (chartAt _ x).open_source isOpen_interior
  have h3 : ContMDiffOn M.model 𝓘(ℝ,Ambient M) ∞ φ.symm φ.target :=
    contMDiffOn_extChartAt.mono (fun _ h => by rw [← extChartAt_source M.model]; exact h.1)
  have h4 : ContMDiffOn 𝓘(ℝ,Ambient M) M.model ∞ φ φ.source :=
    (contMDiffOn_extChartAt_symm x).mono (fun _ h => h.1)
  exact ⟨⟨φ.symm,h2,h1,h3,h4⟩,⟨mem_extChartAt_source x,M.model.isInteriorPoint_iff.mp hx⟩,
    fun _ _ => rfl⟩

theorem localDiffeomorph_between_spaces {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → F} {x : E} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    {i : E ≃L[ℝ] F} (hdi : HasFDerivAt f (i : E →L[ℝ] F) x) :
    IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x := by
  have hx := h.self_of_nhds
  let φ := hx.toOpenPartialHomeomorph f hdi (by simp)
  have hv : ∀ᶠ y in 𝓝 x, fderiv ℝ f y ∈
      range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    apply hx.continuousAt_fderiv (by simp)
    rw [hdi.fderiv]
    exact i.nhds
  obtain ⟨U,hU,ho,hxu⟩ := _root_.mem_nhds_iff.mp (h.and hv)
  let ψ := φ.restrOpen U ho
  have hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ ψ ψ.source := by
    intro y hy
    exact (contMDiffAt_iff_contDiffAt.mpr (hU hy.2).1).contMDiffWithinAt
  have hg : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ ψ.symm ψ.target := by
    intro y hy
    obtain ⟨hfy,k,hk⟩ := hU (show ψ.symm y ∈ U from (ψ.map_target hy).2)
    have hder := (hfy.differentiableAt (by simp)).hasFDerivAt
    rw [← hk] at hder
    exact (contMDiffAt_iff_contDiffAt.mpr
      (ψ.contDiffAt_symm hy hder hfy)).contMDiffWithinAt
  exact ⟨⟨ψ.toPartialEquiv,ψ.open_source,ψ.open_target,hf,hg⟩,
    ⟨hx.mem_toOpenPartialHomeomorph_source hdi (by simp),hxu⟩,fun _ _ => rfl⟩

theorem complete_derivative (hd : M.dim = p + q + 2) {L : Plane →L[ℝ] Ambient M}
    (hl : Function.Injective L) :
    ∃ i : Box p q ≃L[ℝ] Ambient M, ∀ v, i (center p q v) = L v := by
  let R := L.toLinearMap.range
  obtain ⟨S,hs⟩ := R.exists_isCompl
  have hr : finrank ℝ R = 2 := by
    rw [show R = L.toLinearMap.range from rfl,LinearMap.finrank_range_of_inj hl]
    simp [Plane]
  have hf : finrank ℝ (Fiber p q) = finrank ℝ S := by
    have h := Submodule.finrank_add_eq_of_isCompl hs
    rw [hr] at h
    rw [show finrank ℝ (Ambient M) = p+q+2 by simp [Ambient,SmoothManifolds.ModelData.Euclidean,hd]] at h
    simp [Fiber,Block]
    omega
  let a := LinearEquiv.ofInjective L.toLinearMap hl
  let b := LinearEquiv.ofFinrankEq _ _ hf
  let i := (a.prodCongr b).trans (R.prodEquivOfIsCompl S hs)
  refine ⟨i.toContinuousLinearEquiv,fun v => ?_⟩
  change L v + (b 0 : S).val = L v
  simp

theorem coord_tube (hd : M.dim = p + q + 2) {x : Plane} {g : Plane → Ambient M}
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (hi : Function.Injective (fderiv ℝ g x)) :
    ∃ f : Box p q → Ambient M,
      IsLocalDiffeomorphAt 𝓘(ℝ,Box p q) 𝓘(ℝ,Ambient M) ∞ f (center p q x) ∧
      ∀ y, f (center p q y) = g y := by
  obtain ⟨i,he⟩ := complete_derivative hd hi
  let v := (ContinuousLinearMap.inr ℝ Plane (Fiber p q)).comp (ContinuousLinearMap.snd ℝ Plane (Fiber p q))
  let j := i.toContinuousLinearMap.comp v
  refine ⟨fun z => g z.1 + j z,localDiffeomorph_between_spaces (i := i) ?_ ?_,fun y => ?_⟩
  · filter_upwards [(continuous_fst.continuousAt (x := center p q x)).eventually hg] with z hz
    exact (hz.comp z contDiffAt_fst).add j.contDiff.contDiffAt
  · have h := (((hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
      (center p q x) hasFDerivAt_fst)).add (j.hasFDerivAt (x := center p q x))
    convert h using 1 <;> try rfl
    apply ContinuousLinearMap.ext; intro z
    change i z = fderiv ℝ g x z.1 + i (0,z.2)
    rw [← he,← map_add]
    rcases z with ⟨a,b,c⟩; simp [center]
  · simp [j,v,center]

/-- Extend in interior coordinates, then complete the derivative of the disk to
an invertible linear map. This applies at the two corners as well. -/
theorem diskChart_of_extension (hd : M.dim = p + q + 2) (h : Patch M D lens)
    {x : Plane} (hx : x ∈ lens)
    (hi : D x ∈ M.model.interior M) : ∃ C : DiskChart D p q, C.adapted x := by
  obtain ⟨φ,hφ,_⟩ := ambient_chart hi
  have hc : IsLocalDiffeomorphAt M.model 𝓘(ℝ,Ambient M) ∞ φ (D x) :=
    ⟨φ,hφ,fun _ _ => rfl⟩
  have hn := (h.1 x hx).continuousWithinAt (φ.open_source.mem_nhds hφ)
  have hs : ∀ᶠ y in 𝓝[lens] x, ContDiffWithinAt ℝ ∞ (φ ∘ D) lens y := by
    filter_upwards [hn,self_mem_nhdsWithin] with y hy hyl
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hy)).comp_contMDiffWithinAt
        y (h.1 y hyl))
  obtain ⟨g,hg,he⟩ := lens_extension M.dim x hx _ hs
  have hgi : Function.Injective (fderiv ℝ g x) := by
    rw [← fderivWithin_eq_fderiv (lens_unique x hx) (hg.self_of_nhds.differentiableAt (by simp)),
      he.fderivWithin_eq (he.eq_of_nhdsWithin hx)]
    have hh := mfderiv_comp_mfderivWithin (g := φ) (f := D) x
      (hc.mdifferentiableAt (by simp)) ((h.1 x hx).mdifferentiableWithinAt (by simp))
      (lens_unique.uniqueMDiffOn x hx)
    have hin : Function.Injective (mfderivWithin 𝓘(ℝ,Plane) 𝓘(ℝ,Ambient M) (φ ∘ D) lens x) := by
      rw [hh]
      exact (hc.mfderivToContinuousLinearEquiv (by simp)).injective.comp (h.2.2 x hx)
    rw [mfderivWithin_eq_fderivWithin] at hin
    exact hin
  obtain ⟨f,hf,hf'⟩ := coord_tube hd hg hgi
  have hb : IsLocalDiffeomorphAt 𝓘(ℝ,Ambient M) M.model ∞ φ.symm (f (center p q x)) := by
    rw [hf',he.eq_of_nhdsWithin hx]
    exact ⟨φ.symm,φ.toPartialEquiv.map_source hφ,fun _ _ => rfl⟩
  obtain ⟨ψ,hψ,heψ⟩ := hf.comp M.model M hb
  refine ⟨⟨ψ.toOpenPartialHomeomorph,ψ.contMDiffOn_toFun,ψ.contMDiffOn_invFun⟩,?_⟩
  have hm := (show Continuous (center p q) by unfold center; fun_prop).continuousAt
    (x := x) (ψ.open_source.mem_nhds hψ)
  filter_upwards [hm,eventually_nhdsWithin_iff.mp (he.and hn)] with y hy hy'
  refine ⟨hy,fun hyl => ?_⟩
  change ψ (center p q y) = D y
  rw [← heψ hy,Function.comp_apply,hf',(hy' hyl).1]
  exact φ.toPartialEquiv.left_inv (hy' hyl).2

/-- Straighten both sheets near the Whitney disk and move the first across
the second by an isotopy supported in the prescribed open set. -/
theorem cancellation : Specs.IndexGeometry.TOP08.Whitney.cancellation := by
  intro p q M hp hq hd D A B W h
  apply cancellation_of_diskCharts hp hq h
  intro x hx
  exact diskChart_of_extension hd h.1 hx
    (h.2.2.2.2.2.2.1 (h.2.2.2.2.2.1 (mem_image_of_mem D hx)))
end IndexGeometry.TOP08.Whitney
