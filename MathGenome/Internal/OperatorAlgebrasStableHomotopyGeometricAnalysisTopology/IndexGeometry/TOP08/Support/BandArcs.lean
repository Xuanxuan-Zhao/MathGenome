import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_1
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandArcs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Normed.Module.Connected
noncomputable section
open scoped Manifold ContDiff Topology Function
open Set Filter JointTopology.HandleData
namespace IndexGeometry.TOP08.BandArcs
open Geometry Surgery BandArcSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
variable {M : Space} {q r n : ℕ} {T : Datum M q r}
private theorem compactDisk (k : ℕ) : CompactSpace (D k) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (k+1)) 1

theorem neighborhoods {X I : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    [Finite I] (K : I → Set X) (hc : ∀ i, IsCompact (K i))
    (hd : Pairwise (Disjoint on K)) :
    ∃ U : I → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧
      Pairwise (Disjoint on fun i => closure (U i)) := by
  have h : Pairwise (Disjoint on fun i => 𝓝ˢ (K i)) := by
    intro i j hij
    apply (hc i).disjoint_nhdsSet_left.mpr
    intro x hx
    rw [disjoint_nhds_nhdsSet,(hc j).isClosed.closure_eq]
    exact fun hy => Set.disjoint_left.mp (hd hij) hx hy
  obtain ⟨U,hU,dU⟩ := h.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (K i))
  choose W ho hw hsub using fun i => (hc i).exists_isOpen_closure_subset
    ((hU i).1.mem_nhdsSet.mpr (hU i).2)
  exact ⟨W,fun i => ⟨ho i, hw i⟩,fun i j hij => (dU hij).mono (hsub i) (hsub j)⟩

theorem sphereInfinite (hq : 1 ≤ q) : Infinite (S q) := by
  let : NeZero q := ⟨by omega⟩
  let : Fact (Module.finrank ℝ (V (q+1)) = q+1) := ⟨by simp [V]⟩
  let e : S q := Classical.choice
    ((NormedSpace.sphere_nonempty (x := (0 : V (q+1))) (r := 1)).mpr zero_le_one).coe_sort
  exact Infinite.of_surjective (stereographic' q e)
    ((stereographic' q e).surjective_of_target_eq_univ (by simp))

/-- Choose separate patches even for multiple bands at a single footprint. -/
theorem patches (hq : 1 ≤ q) (n : ℕ) (K : Set (S q)) (hk : K.Finite) :
    ∃ (u : Fin n → S q) (U : Fin n → Set (S q)),
      (∀ i, IsOpen (U i) ∧ u i ∈ U i ∧ Disjoint K (closure (U i))) ∧
      Pairwise (Disjoint on fun i => closure (U i)) := by
  let := sphereInfinite hq
  let : Infinite ↥(Kᶜ : Set (S q)) := infinite_coe_iff.mpr hk.infinite_compl
  let f := Infinite.natEmbedding ↥(Kᶜ : Set (S q))
  let u : Fin n → S q := fun i => (f i.val).val
  have inj : Function.Injective u := fun _ _ e => Fin.ext (f.injective (Subtype.ext e))
  obtain ⟨U,hu,hd⟩ := neighborhoods (fun i => {u i}) (fun i => isCompact_singleton)
    (fun i j hij => disjoint_singleton.mpr (inj.ne hij))
  choose W ho hw hs using fun i => isCompact_singleton.exists_isOpen_closure_subset
    (((hu i).1.inter hk.isClosed.isOpen_compl).mem_nhdsSet.mpr
      (singleton_subset_iff.mpr (show u i ∈ U i ∩ Kᶜ from
        ⟨(hu i).2 (mem_singleton _),(f i.val).property⟩)))
  exact ⟨u,W,fun i => ⟨ho i,hw i (mem_singleton _),
    Set.disjoint_left.mpr fun _ hx hy => (hs i hy).2 hx⟩,
    fun i j hij => (hd hij).mono (fun _ h => subset_closure (hs i h).1)
      (fun _ h => subset_closure (hs j h).1)⟩
theorem corridorClass {X : Type} [TopologicalSpace X] {a b c d : X}
    (p : Path a b) (w : Path c d) (γ : Path a d) (η : Path b c)
    (h : η.Homotopic (p.symm.trans (γ.trans w.symm))) :
    ((p.trans η).trans w).Homotopic γ := by
  open Path.Homotopic in
    exact (((Path.Homotopic.refl p).hcomp h).hcomp (Path.Homotopic.refl w)).trans
      ((((trans_assoc p p.symm _).symm.trans
        (((trans_symm p).hcomp (Path.Homotopic.refl _)).trans (refl_trans _))).hcomp (Path.Homotopic.refl w)).trans
        ((trans_assoc γ w.symm w).trans
          (((Path.Homotopic.refl γ).hcomp (symm_trans w)).trans (trans_refl γ))))

lemma sphereJoined (hq : 1 ≤ q) (a b : S q) : Joined a b := by
  have h : 1 < Module.rank ℝ (V (q+1)) := by
    rw [← Module.finrank_eq_rank]
    simp [V,hq]
  exact ((isPathConnected_sphere h 0 zero_le_one).joinedIn _ a.property _ b.property).joined_subtype

variable (L : BandArcSpec.Collar T)

def coord (a : ℝ) (ha : a ∈ Icc 0 L.depth) : Ioo (-L.germ.width) L.germ.width :=
  ⟨a, lt_of_lt_of_le (neg_lt_zero.mpr L.germ.small.1) ha.1, ha.2.trans_lt L.small⟩

def point (u : S q) (z : S r) (a : ℝ) (ha : a ∈ Icc 0 L.depth) :=
  slice L z (coord L a ha) u

lemma zeroPoint (u : S q) (z : S r) (h : (0:ℝ) ∈ Icc 0 L.depth) :
    point L u z 0 h = T.a (u,edge z) :=
  L.germ.agrees _ _ (by simp [coord,edge])

lemma inRegion (u : S q) (z : S r) (a : ℝ) (ha : a ∈ Icc 0 L.depth) :
    point L u z a ha ∈ L.region := by
  rcases ha.1.eq_or_lt with e|e
  · subst a
    rw [zeroPoint]
    exact L.inside (mem_range_self _)
  exact (L.strip (u,z) (coord L a ha) e ha.2).1

lemma pointInj {u v : S q} {z w : S r} {a b : ℝ}
    {ha : a ∈ Icc 0 L.depth} {hb : b ∈ Icc 0 L.depth}
    (e : point L u z a ha = point L v w b hb) : u = v ∧ z = w ∧ a = b := by
  have h := L.germ.patch.1.injective e
  exact ⟨congrArg (fun t => t.1.1) h,congrArg (fun t => t.1.2) h,congrArg (fun t => t.2.val) h⟩

lemma compactAnnulus (z : S r) (a : ℝ) (ha : a ∈ Icc 0 L.depth) :
    IsCompact (annulus L z a) := by
  let f : S q × Icc 0 a → M := fun p =>
    point L p.1 z p.2.val ⟨p.2.property.1,p.2.property.2.trans ha.2⟩
  have e : annulus L z a = range f := by
    ext p
    constructor
    · rintro ⟨v,s,hs,rfl⟩
      exact ⟨(v,⟨s.val,hs⟩),rfl⟩
    · rintro ⟨⟨v,s⟩,rfl⟩
      exact ⟨v,_,s.property,rfl⟩
  rw [e]
  exact isCompact_range (L.germ.patch.1.continuous.comp
    ((continuous_fst.prodMk continuous_const).prodMk (continuous_snd.subtype_val.subtype_mk _)))

/-- After the middle paths have been chosen, all the copies at a given
target may be placed at a common depth clear of those paths. -/
lemma shallow (K : Set M) (hk : IsClosed K) (hd : Disjoint K (range T.a)) :
    ∃ b ∈ Ioo (0:ℝ) (L.depth/2), ∀ z, Disjoint K (annulus L z b) := by
  let zero := coord L 0 ⟨le_rfl,L.pos.le⟩
  have hp : univ ×ˢ {zero} ⊆ L.germ.radial ⁻¹' Kᶜ := by
    rintro ⟨u,t⟩ ⟨_,ht⟩
    change t = zero at ht
    subst t
    change point L u.1 u.2 0 _ ∉ K
    rw [zeroPoint]
    exact fun h => Set.disjoint_left.mp hd h (mem_range_self _)
  obtain ⟨U,W,_,ho,hu,hz,huw⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (hk.isOpen_compl.preimage L.germ.patch.1.continuous) hp
  obtain ⟨δ,hδ,hW⟩ := Metric.isOpen_iff.mp ho zero (hz (mem_singleton _))
  obtain ⟨b,hb,h⟩ := exists_between (lt_min hδ (half_pos L.pos))
  refine ⟨b,⟨hb,h.trans_le (min_le_right _ _)⟩,fun z => Set.disjoint_left.mpr ?_⟩
  rintro _ hK ⟨v,s,hs,rfl⟩
  apply huw (a := ((v,z),s)) ⟨hu (mem_univ _),hW ?_⟩ hK
  change dist s.val (0:ℝ) < δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
  exact hs.2.trans_lt (h.trans_le (min_le_left _ _))

open SmoothManifolds.ModelData SmoothManifolds.TransverseHomotopyData
local instance : ChartedSpace Half unitInterval := chartsI

/-- Recognize a smooth scalar (or vector) coordinate from the subset plots
used by the surgery interface. -/
lemma smoothVector {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : M → E) (x : M)
    (h : ∀ (d : ℕ) (s : Set (Euclidean d)) (g : s → M) (z : s), g z = x →
      charts M.presentation s g z → Atlas.Plot (f ∘ g) z) :
    ContMDiffAt M.model 𝓘(ℝ,E) ∞ f x := by
  let e := extChartAt M.model x
  let s := range M.model
  let z : s := ⟨e x,mem_range_self _⟩
  let g : s → M := e.symm ∘ Subtype.val
  have hx : g z = x := e.left_inv (mem_extChartAt_source _)
  have hc : ContinuousAt g z :=
    (continuousAt_extChartAt_symm (I := M.model) x).comp (x := z) continuous_subtype_val.continuousAt
  have hg : charts M.presentation s g z := by
    apply Atlas.chartPlot hc
    rw [hx]
    refine ⟨univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,?_⟩
    have ht : ∀ᶠ y in 𝓝 z, y.val ∈ e.target :=
      (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun y : s => y.property⟩ : Tendsto Subtype.val (𝓝 z) (𝓝[s] z.val))
        (extChartAt_target_mem_nhdsWithin x)
    filter_upwards [ht] with y hy using (e.right_inv hy).symm
  have hf := h _ s g z hx hg
  rw [contMDiffAt_iff]
  constructor
  · have hh : ContinuousAt (fun y => (⟨e y,mem_range_self _⟩ : s)) x :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_extChartAt x)
    apply (hf.cont.comp hh).congr
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy using
      congrArg f (e.left_inv hy)
  · obtain ⟨U,ho,hu,F,hF,eq⟩ := hf
    apply (hF.contDiffAt (ho.mem_nhds hu)).contDiffWithinAt.congr_of_eventuallyEq
    · rw [nhds_subtype] at eq
      obtain ⟨V,hV,hsub⟩ := eq
      filter_upwards [mem_nhdsWithin_of_mem_nhds hV,self_mem_nhdsWithin] with y hy hys
      exact (hsub (a := (⟨y,hys⟩ : s)) hy).symm
    · exact eq.eq_of_nhds.symm

variable (c : BandArcSpec.Interval)

def RegularAt (f : unitInterval → M) (x : unitInterval) :=
  ContMDiffAt (segment c).model M.model ∞ f x ∧
    Function.Injective (mfderiv (segment c).model M.model f x)

lemma rankOfLeft {f : unitInterval → M} {x : unitInterval}
    (hf : ContMDiffAt (segment c).model M.model ∞ f x)
    (g : M → Fin 1 → ℝ) (hg : ContMDiffAt M.model 𝓘(ℝ, Fin 1 → ℝ) ∞ g (f x))
    (e : g ∘ f =ᶠ[𝓝 x] extChartAt (segment c).model x) : RegularAt (M := M) c f x := by
  refine ⟨hf,?_⟩
  let : IsManifold (segment c).model ∞ unitInterval := c.regular
  have eq := e.mfderiv_eq (I := (segment c).model) (I' := 𝓘(ℝ, Fin 1 → ℝ))
  rw [mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    mfderiv_extChartAt_self] at eq
  intro a b h
  have h' := congrArg (mfderiv M.model 𝓘(ℝ, Fin 1 → ℝ) g (f x)) h
  exact (congrArg (fun l => DFunLike.coe l a) eq).symm.trans
    (h'.trans (congrArg (fun l => DFunLike.coe l b) eq))

lemma radialRegular {f : unitInterval → M} {x : unitInterval} {a b : ℝ} (hb : b ≠ 0)
    (u : S q) (z : S r) (hf : Continuous f)
    (h : ∀ᶠ t in 𝓝 x, Radial L u z (a + b*t.val) (f t)) :
    RegularAt (M := M) c f x := by
  let e := extChartAt (segment c).model x
  have he : ∃ (p m : ℝ), m ≠ 0 ∧ ∀ t : unitInterval, ∀ i, e t i = p + m*t.val := by
    have hc : chartAt Half x = intervalLeftChart ∨ chartAt Half x = intervalRightChart :=
      chart_mem_atlas Half x
    rcases hc with hc|hc
    · refine ⟨0,1,one_ne_zero,fun t i => ?_⟩
      change c.model (chartAt Half x t) i = _
      rw [hc,c.inclusion,zero_add,one_mul]
      rfl
    · refine ⟨1,-1,by norm_num,fun t i => ?_⟩
      change c.model (chartAt Half x t) i = _
      rw [hc,c.inclusion,neg_one_mul,← sub_eq_add_neg]
      rfl
  obtain ⟨p,m,hm,he⟩ := he
  let X := RingFace q r × Ioo (-L.germ.width) L.germ.width
  have : Nonempty X := ⟨((u,z),coord L 0 ⟨le_rfl,L.pos.le⟩)⟩
  let inv := Function.invFun L.germ.radial
  have left : Function.LeftInverse inv L.germ.radial :=
    Function.leftInverse_invFun L.germ.patch.1.injective
  have ev : ∀ᶠ t in 𝓝 x, L.germ.radial (inv (f t)) = f t ∧
      (inv (f t)).1 = (u,z) ∧ (inv (f t)).2.val = a+b*t.val := by
    filter_upwards [h] with t ht
    obtain ⟨s,hs,eq⟩ := ht
    rw [eq,slice,left _]
    exact ⟨rfl,rfl,hs⟩
  have sm : ContMDiffAt (segment c).model M.model ∞ f x := by
    refine contMDiffAt_iff_target.mpr ⟨hf.continuousAt,?_⟩
    apply smoothVector (M := segment c)
    intro d s g y hy hg
    have H := Atlas.plotChart (M := segment c) hg
    rw [hy] at H
    have heq : L.germ.radial ∘ (inv ∘ f ∘ g) =ᶠ[𝓝 y] f ∘ g := by
      filter_upwards [hg.1.eventually (hy.symm ▸ ev : ∀ᶠ t in 𝓝 (g y), _)] with t ht using ht.1
    have test := (L.germ.patch.2 _ d s (inv ∘ f ∘ g) y rfl).mp
    have hp : charts M.presentation s (L.germ.radial ∘ (inv ∘ f ∘ g)) y := by
      apply test
      let R : (Fin 1 → ℝ) → V (q+1) × V (r+1) × ℝ :=
        fun w => (u.val,z.val,a+b*((w 0-p)/m))
      apply Atlas.Plot.comp H isOpen_univ (mem_univ _) (H := R)
        (by unfold R; fun_prop)
      have ht : Tendsto g (𝓝 y) (𝓝 (g y)) := hg.1
      rw [hy] at ht
      filter_upwards [ht.eventually ev] with t ht'
      change (u.val,z.val,a+b*((e (g t) 0-p)/m)) =
        (((inv (f (g t))).1.1.val), (inv (f (g t))).1.2.val, (inv (f (g t))).2.val)
      rw [ht'.2.1,ht'.2.2,he,add_sub_cancel_left,mul_div_cancel_left₀ _ hm]
    have H' := Atlas.plotChart (M := M) hp
    rw [heq.eq_of_nhds,Function.comp_apply,hy] at H'
    exact H'.comp isOpen_univ (mem_univ _) contDiff_id.contDiffOn
      (heq.fun_comp (extChartAt M.model (f x)))
  let G : M → Fin 1 → ℝ := fun w _ => p+m*(((inv w).2.val-a)/b)
  apply rankOfLeft c sm G
  · apply smoothVector
    intro d s g y hy hg
    have hr : f x ∈ range L.germ.radial := ⟨_,ev.self_of_nhds.1⟩
    have eq : L.germ.radial ∘ (inv ∘ g) =ᶠ[𝓝 y] g := by
      filter_upwards [hg.1.eventually (L.germ.patch.1.isOpen_range.eventually_mem
        (show g y ∈ range L.germ.radial from hy.symm ▸ hr))] with t ht
      exact Function.invFun_eq ht
    have hh : charts M.presentation s (L.germ.radial ∘ (inv ∘ g)) y := by
      refine ⟨hg.1.congr eq.symm,?_⟩
      intro l hl hy'
      rw [eq.eq_of_nhds] at hy'
      obtain ⟨U,oU,hU,F,hF,eF⟩ := hg.2 l hl hy'
      exact ⟨U,oU,hU,F,hF,eF.trans (eq.symm.fun_comp (fun w => (l w).val))⟩
    have H := (L.germ.patch.2 _ d s (inv ∘ g) y rfl).mpr hh
    let R : V (q+1) × V (r+1) × ℝ → Fin 1 → ℝ := fun w _ => p+m*((w.2.2-a)/b)
    exact Atlas.Plot.comp H isOpen_univ (mem_univ _) (H := R)
      (by unfold R; fun_prop) EventuallyEq.rfl
  · filter_upwards [ev] with t ht
    funext i
    change p+m*(((inv (f t)).2.val-a)/b) = e t i
    rw [he,ht.2.2,add_sub_cancel_left,mul_div_cancel_left₀ _ hb]

/-- An outward radial end, with affine speed in the collar coordinate. -/
structure Ray (M : Space) (q r : ℕ) where
  A : Datum M q r
  chart : BandArcSpec.Collar A
  u : S q
  z : S r
  lo : ℝ
  hi : ℝ
  nonneg : 0 ≤ lo
  lt : lo < hi
  bound : hi ≤ chart.depth

namespace Ray
variable (R : Ray M q r)

def base := point R.chart R.u R.z R.lo ⟨R.nonneg,R.lt.le.trans R.bound⟩
def tip := point R.chart R.u R.z R.hi ⟨R.nonneg.trans R.lt.le,R.bound⟩
def height (t : unitInterval) := R.lo + (R.hi-R.lo)*t.val

lemma bounds (t : unitInterval) : R.height t ∈ Icc 0 R.chart.depth := by
  unfold height
  constructor
  · exact add_nonneg R.nonneg (mul_nonneg (sub_nonneg.mpr R.lt.le) t.property.1)
  · linarith [mul_le_of_le_one_right (sub_nonneg.mpr R.lt.le) t.property.2,R.bound]

def path : Path R.base R.tip where
  toFun t := point R.chart R.u R.z (R.height t) (R.bounds t)
  continuous_toFun := R.chart.germ.patch.1.continuous.comp
    (continuous_const.prodMk (Continuous.subtype_mk (by unfold height; fun_prop) _))
  source' := congrArg (fun s => slice R.chart R.z s R.u) (Subtype.ext (by simp [coord,height]))
  target' := congrArg (fun s => slice R.chart R.z s R.u) (Subtype.ext (by simp [coord,height]))

lemma inj : Function.Injective R.path := by
  intro t s e
  have eq : R.height t = R.height s := (pointInj R.chart e).2.2
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr R.lt.ne') (add_left_cancel eq))

lemma above {t : unitInterval} (ht : t ≠ 0) : R.lo < R.height t :=
  lt_add_of_pos_right _ (mul_pos (sub_pos.mpr R.lt)
    (lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))))

lemma region (t : unitInterval) : R.path t ∈ R.chart.region :=
  inRegion _ _ _ _ (R.bounds t)
end Ray

variable {P Q : Ray M q r}

def splice (δ : Path P.tip Q.tip) : Path P.base Q.base :=
  P.path.trans (δ.trans Q.path.symm)

lemma spliceLeft (δ : Path P.tip Q.tip) (t : unitInterval) (ht : t.val < 1/2) :
    ∃ s : unitInterval, s.val = 2*t.val ∧ splice δ t = P.path s := by
  rw [splice,Path.trans_apply,dite_eq_left ht.le]
  exact ⟨_,rfl,rfl⟩

lemma spliceRight (δ : Path P.tip Q.tip) (t : unitInterval) (ht : 3/4 < t.val) :
    ∃ s : unitInterval, s.val = 4*(1-t.val) ∧ splice δ t = Q.path s := by
  rw [splice,Path.trans_apply,dite_eq_right (by linarith : ¬t.val ≤ 1/2),Path.trans_apply,
    dite_eq_right (by dsimp; linarith),Path.symm_apply,Function.comp_apply]
  refine ⟨_,?_,rfl⟩
  change 1-(2*(2*t.val-1)-1) = _
  ring

def ends : Set unitInterval := {t | t.val ≤ 1/4 ∨ 7/8 ≤ t.val}

lemma closedEnds : IsClosed ends :=
  (isClosed_le continuous_subtype_val continuous_const).union
    (isClosed_le continuous_const continuous_subtype_val)

lemma endpoints : ({0,1} : Set unitInterval) ⊆ ends := by
  rintro t (rfl|ht)
  · left; norm_num
  rw [mem_singleton_iff.mp ht]
  right; norm_num

lemma spliceRegular (δ : Path P.tip Q.tip) (x : unitInterval)
    (hx : x.val < 1/2 ∨ 3/4 < x.val) : RegularAt (M := M) c (splice δ) x := by
  rcases hx with hx|hx
  · apply radialRegular P.chart c (a := P.lo) (b := (P.hi-P.lo)*2)
      (mul_ne_zero (sub_ne_zero.mpr P.lt.ne') (by norm_num)) P.u P.z (splice δ).continuous
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds hx] with t ht
    obtain ⟨s,e,h⟩ := spliceLeft δ t ht
    exact ⟨coord P.chart _ (P.bounds s),by simp [coord,Ray.height,e,mul_assoc],h⟩
  · apply radialRegular Q.chart c (a := Q.lo+(Q.hi-Q.lo)*4) (b := -(Q.hi-Q.lo)*4)
      (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr Q.lt.ne')) (by norm_num)) Q.u Q.z (splice δ).continuous
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hx] with t ht
    obtain ⟨s,e,h⟩ := spliceRight δ t ht
    refine ⟨coord Q.chart _ (Q.bounds s),?_,h⟩
    simp only [coord,Ray.height,e]
    ring

lemma endInterior {t : unitInterval} (ht : t ∈ ends) : t.val < 1/2 ∨ 3/4 < t.val := by
  rcases ht with h|h
  · left; linarith
  · right; linarith

lemma spliceSmooth (δ : Path P.tip Q.tip) :
    ∃ U, IsOpen U ∧ ends ⊆ U ∧
      ContMDiffOn (segment c).model M.model ∞ (splice δ : segment c → M) U :=
  ⟨{x | x.val < 1/2 ∨ 3/4 < x.val},
   (isOpen_lt continuous_subtype_val continuous_const).union
     (isOpen_lt continuous_const continuous_subtype_val),
   fun _ => endInterior,fun x hx => (spliceRegular c δ x hx).1.contMDiffWithinAt⟩

def Separate (P Q : Fin n → Ray M q r) :=
  (∀ k l t s, (P k).path t = (P l).path s → k = l) ∧
  (∀ k l t s, (Q k).path t = (Q l).path s → k = l) ∧
  (∀ k l t s, (P k).path t ≠ (Q l).path s)

lemma spliceInj {P Q : Fin n → Ray M q r} (h : Separate P Q)
    (δ : ∀ k, Path (P k).tip (Q k).tip) :
    InjOn (fun z : Σ _ : Fin n, unitInterval => splice (δ z.1) z.2) {z | z.2 ∈ ends} := by
  rintro ⟨k,t⟩ ht ⟨l,s⟩ hs e
  change splice (δ k) t = splice (δ l) s at e
  rcases endInterior ht with ht|ht <;> rcases endInterior hs with hs|hs
  · obtain ⟨a,ha,ea⟩ := spliceLeft (δ k) t ht
    obtain ⟨b,hb,eb⟩ := spliceLeft (δ l) s hs
    rw [ea,eb] at e
    obtain rfl := h.1 k l a b e
    have := (P k).inj e
    subst b
    rw [show t = s from Subtype.ext (by linarith)]
  · obtain ⟨a,_,ea⟩ := spliceLeft (δ k) t ht
    obtain ⟨b,_,eb⟩ := spliceRight (δ l) s hs
    exact False.elim (h.2.2 k l a b (ea.symm.trans (e.trans eb)))
  · obtain ⟨a,_,ea⟩ := spliceRight (δ k) t ht
    obtain ⟨b,_,eb⟩ := spliceLeft (δ l) s hs
    exact False.elim (h.2.2 l k b a (eb.symm.trans (e.symm.trans ea)))
  · obtain ⟨a,ha,ea⟩ := spliceRight (δ k) t ht
    obtain ⟨b,hb,eb⟩ := spliceRight (δ l) s hs
    rw [ea,eb] at e
    obtain rfl := h.2.1 k l a b e
    have := (Q k).inj e
    subst b
    rw [show t = s from Subtype.ext (by linarith)]

def diskPoint (z : S r) (t : unitInterval) : D r :=
  ⟨t.val • z.val,by
    rw [norm_smul,Real.norm_of_nonneg t.property.1,mem_sphere_zero_iff_norm.mp z.property,mul_one]
    exact t.property.2⟩

def radius (A : Datum M q r) (u : S q) (z : S r) : Path (core A u) (A.a (u,edge z)) :=
  ⟨⟨fun t => A.a (u,diskPoint z t),A.embedding.continuous.comp
    (continuous_const.prodMk (by unfold diskPoint; fun_prop))⟩,
    congrArg (fun s => A.a (u,s)) (show diskPoint z 0 = center r from Subtype.ext (zero_smul _ _)),
    congrArg (fun s => A.a (u,s)) (show diskPoint z 1 = edge z from Subtype.ext (one_smul _ _))⟩

abbrev Depth := Icc (0:ℝ) L.depth

def outward (y : S q) (z : S r) (a : Depth L) :
    Path (T.a (y,edge z)) (point L y z a.val a.property) where
  toFun t := point L y z (a.val*t.val)
    ⟨mul_nonneg a.property.1 t.property.1,(mul_le_of_le_one_right a.property.1 t.property.2).trans a.property.2⟩
  continuous_toFun := L.germ.patch.1.continuous.comp
    (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))
  source' := L.germ.agrees _ _ (by simp [coord,edge])
  target' := congrArg (fun s => slice L z s y) (Subtype.ext (by simp [coord]))

def inward (y : S q) (z : S r) (a : Depth L) :
    Path (point L y z a.val a.property) (core T y) :=
  ((radius T y z).trans (outward L y z a)).symm

lemma inwardSpec (y : S q) (z : S r) (a : Depth L) (t : unitInterval) :
    (∃ s ∈ Icc (0 : ℝ) a.val, Radial L y z s (inward L y z a t)) ∨
      ∃ b : unitInterval, ∃ w : D r, w.val = b.val • z.val ∧ inward L y z a t = T.a (y,w) := by
  have h : inward L y z a t ∈ range ((radius T y z).trans (outward L y z a)) := ⟨_,rfl⟩
  rw [Path.trans_range] at h
  rcases h with ⟨s,hs⟩|⟨s,hs⟩
  · exact .inr ⟨s,diskPoint z s,rfl,hs.symm⟩
  · exact .inl ⟨a.val*s.val,⟨mul_nonneg a.property.1 s.property.1,
      mul_le_of_le_one_right a.property.1 s.property.2⟩,_,rfl,hs.symm⟩

variable {v y : S q}
def back (β : Path v y) (z : S r) (a : Depth L) :
    Path (point L v z a.val a.property) (core T y) :=
  (β.map (show Continuous (slice L z (coord L a.val a.property)) from
    L.germ.patch.1.continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const))).trans (inward L y z a)

lemma backCont (β : Path v y) (z : S r) :
    Continuous (fun t : Depth L × unitInterval => back L β z t.1 t.2) := by
  let p := fun a : Depth L => β.map (show Continuous (slice L z (coord L a.val a.property)) from
    L.germ.patch.1.continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  refine Path.trans_continuous_family p ?_ (inward L y z) ?_
  · exact L.germ.patch.1.continuous.comp
      (((β.continuous.comp continuous_snd).prodMk continuous_const).prodMk
        (continuous_fst.subtype_val.subtype_mk _))
  refine Path.symm_continuous_family (fun a : Depth L => (radius T y z).trans (outward L y z a)) ?_
  refine Path.trans_continuous_family (fun _ : Depth L => radius T y z) ?_ (outward L y z) ?_
  · exact (radius T y z).continuous.comp continuous_snd
  exact L.germ.patch.1.continuous.comp
    (continuous_const.prodMk ((continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _))

lemma square {X : Type} [TopologicalSpace X] {a b d : X} (p : Path a b)
    (l : Path a d) (r : Path b d) (H : unitInterval × unitInterval → X) (hc : Continuous H)
    (hl : ∀ t, H (0,t) = l t) (hr : ∀ t, H (1,t) = r t)
    (hp : ∀ t, H (t,0) = p t) (hd : ∀ t, H (t,1) = d) :
    (p.symm.trans l).Homotopic r := by
  let F : l.toContinuousMap.Homotopy r.toContinuousMap := ⟨⟨H,hc⟩,hl,hr⟩
  have h := (Path.Homotopic.map_trans_evalAt F Path.id).pathCast l.source.symm r.target.symm
  have h' : (l.trans (Path.refl d)).Homotopic (p.trans r) := by
    convert h using 1
    · ext t
      simp only [Path.cast_coe,Path.trans_apply]
      split
      · rfl
      · exact (hd _).symm
    · ext t
      simp only [Path.cast_coe,Path.trans_apply]
      split
      · exact (hp _).symm
      · rfl
  open Path.Homotopic in
    exact ((Path.Homotopic.refl _).hcomp ((trans_refl l).symm.trans h')).trans
      ((trans_assoc _ _ _).symm.trans (((symm_trans _).hcomp (Path.Homotopic.refl r)).trans
        (refl_trans r)))

lemma along {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : X} {d : Y} {f : X → Y} (hf : Continuous f)
    (g : ∀ x : X, Path (f x) d)
    (hg : Continuous (fun t : X × unitInterval => g t.1 t.2)) (p : Path a b) :
    ((p.map hf).symm.trans (g a)).Homotopic (g b) := by
  refine square (p.map hf) (g a) (g b) (fun t => g (p t.1) t.2) ?_ ?_ ?_ ?_ ?_
  · exact hg.comp (p.continuous.prodMap (continuous_id (X := unitInterval)))
  · intro t; exact congrArg (fun x => g x t) p.source
  · intro t; exact congrArg (fun x => g x t) p.target
  · exact fun t => (g (p t)).source
  · exact fun t => (g (p t)).target

lemma backAlong (β : Path v y) (z : S r) {a b : Depth L} (p : Path a b) :
    let f : Depth L → M := fun h => point L v z h.val h.property
    let hf : Continuous f := L.germ.patch.1.continuous.comp
      (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))
    ((p.map hf).symm.trans (back L β z a)).Homotopic (back L β z b) := by
  intro f hf
  exact along hf (back L β z) (backCont L β z) p

def depthPath (R : Ray M q r) : Path (⟨R.lo,R.nonneg,R.lt.le.trans R.bound⟩ : Depth R.chart)
    ⟨R.hi,R.nonneg.trans R.lt.le,R.bound⟩ where
  toFun t := ⟨R.height t,R.bounds t⟩
  continuous_toFun := (show Continuous R.height by unfold Ray.height; fun_prop).subtype_mk _
  source' := Subtype.ext (by simp [Ray.height])
  target' := Subtype.ext (by simp [Ray.height])

lemma backSlide (R : Ray M q r) (β : Path R.u y) :
    (R.path.symm.trans (back R.chart β R.z ⟨R.lo,R.nonneg,R.lt.le.trans R.bound⟩)).Homotopic
      (back R.chart β R.z ⟨R.hi,R.nonneg.trans R.lt.le,R.bound⟩) := by
  exact backAlong R.chart β R.z (depthPath R)

open JetSpec PositionSpec Filter
open scoped Manifold ContDiff

private theorem stillTime : cube false = univ := by
  ext t
  exact iff_true_intro (show t ∈ cube false from
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)

private theorem smallVariation {n : ℕ} {P : Fin n → Space} [∀ i, CompactSpace (P i)]
    (H : ℝ → MapsAt P M false) (O : ∀ i, Set (P i × M)) (ho : ∀ i, IsOpen (O i))
    (hc : ∀ i, Continuous (fun p : ℝ × P i => H p.1 i (0,p.2)))
    (h0 : ∀ i x, (x,H 0 i (0,x)) ∈ O i) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ i (t : unitInterval) x, (x,H (a*t.val) i (0,x)) ∈ O i := by
  apply eventually_all.mpr
  intro i
  let F : ℝ × P i → P i × M := fun z => (z.2,H z.1 i (0,z.2))
  have op := (ho i).preimage (show Continuous F from continuous_snd.prodMk (hc i))
  have sub : {0} ×ˢ univ ⊆ F ⁻¹' O i := by
    rintro ⟨a,x⟩ ⟨ha,_⟩
    change a = 0 at ha
    subst a
    exact h0 i x
  obtain ⟨U,V,ou,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ op sub
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp ou 0 (hu (mem_singleton 0))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with a ha t x
  apply h (a := (a*t.val,x))
  refine ⟨hδ ?_,hv (mem_univ x)⟩
  rw [Metric.mem_ball,dist_zero_right,norm_mul,Real.norm_of_nonneg t.property.1]
  rw [Metric.mem_ball,dist_zero_right] at ha
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a) t.property.2) ha

/-- Relative simultaneous embedding with open graph control throughout the homotopy. -/
theorem embedFamily {n : ℕ} (P : Fin n → Space) [∀ i, CompactSpace (P i)]
    (f : ∀ i, P i → M) (C : ∀ i, Set (P i)) (O : ∀ i, Set (P i × M))
    (hf : ∀ i, GEO12.Smooth (P i) M (f i))
    (inside : ∀ i x, f i x ∈ M.model.interior M)
    (cl : ∀ i, IsClosed (C i)) (bd : ∀ i, (P i).model.boundary (P i) ⊆ C i)
    (ho : ∀ i, IsOpen (O i)) (graph : ∀ i x, (x,f i x) ∈ O i)
    (dim : ∀ i, 2 * (P i).dim < M.dim)
    (rank : ∀ i x, x ∈ C i → Function.Injective (mfderiv (P i).model M.model (f i) x))
    (inj : InjOn (fun z : Σ i, P i => f z.1 z.2) {z | z.2 ∈ C z.1}) :
    ∃ H : ∀ i, unitInterval × P i → M,
      (∀ i, Deformation (P i) M (f i) (C i) (O i) (H i)) ∧
      (∀ i, GEO12.Embedding (P i) M (fun x => H i (1,x))) ∧
      Function.Injective (fun z : Σ i, P i => H z.1 (1,z.2)) := by
  let F : MapsAt P M false := fun i z => f i z.2
  let K : Fixed P false := fun i => Prod.snd ⁻¹' C i
  have af : Admissible F := by
    intro i
    exact ⟨((hf i).comp contMDiff_snd).contMDiffOn,fun _ _ => ⟨hf i,inside i⟩⟩
  have rel : Relative K := by
    intro i
    refine ⟨(cl i).preimage continuous_snd,?_⟩
    intro t _ x h
    rcases h with h|h
    · exact bd i h
    · simp [stillTime] at h
  obtain ⟨H,h0,sm,hstat,freq⟩ := MultiJet.perturbation n P M false F K af rel 2 0 Fin.elim0
  have cont (i) : Continuous (fun p : ℝ × P i => H p.1 i (0,p.2)) := by
    have h := (sm i).continuousOn
    rw [stillTime,univ_prod_univ,univ_prod_univ,continuousOn_univ] at h
    exact h.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have ev := smallVariation H O ho cont (by rw [h0]; exact graph)
  obtain ⟨a,⟨hg,hs⟩,ha⟩ := (freq.and_eventually (ev.filter_mono nhdsWithin_le_nhds)).exists
  have tm : (0 : Time false) ∈ cube false := stillTime.symm ▸ mem_univ _
  obtain ⟨ad,fix⟩ := hstat a
  obtain ⟨emb,one⟩ := MultiJet.embedding n P M (H a) K ad hg dim (by
    intro i x hx
    rw [show spatial (H a) 0 i x = spatial F 0 i x from ((fix i).2 0 tm x hx).1]
    exact rank i x hx) (by
      intro u hu v hv h
      exact inj hu hv (((fix u.1).1 hu).symm.trans (h.trans ((fix v.1).1 hv))))
  let J := fun i (z : unitInterval × P i) => H (a*z.1.val) i (0,z.2)
  have j1 (i) (x : P i) : J i (1,x) = H a i (0,x) := by simp [J]
  refine ⟨J,?_,?_,?_⟩
  · intro i
    refine ⟨(cont i).comp ((continuous_const.mul continuous_fst.subtype_val).prodMk
      continuous_snd),?_,?_,ha i⟩
    · intro x
      simp [J,h0,F]
    · intro t x hx
      exact ((hstat (a*t.val)).2 i).1 (show (0,x) ∈ K i from hx)
  · intro i
    simp_rw [j1]
    exact emb i
  · simp_rw [j1]
    exact one
open private append from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
open private segmentSpace intervalCharts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_1

abbrev standard : BandArcSpec.Interval where
  model := segmentSpace.model
  inclusion := segmentSpace.inclusion
  regular := segmentSpace.regular

theorem standard_segment : (segment standard) = segmentSpace := rfl
theorem segmentBoundary : (BandArcSpec.segment c).model.boundary (BandArcSpec.segment c) ⊆ ({0,1} : Set unitInterval) := by
  intro t ht
  by_contra h
  have h0 : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => h (.inl (Subtype.ext e.symm)))
  have h1 : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => h (.inr (Subtype.ext e)))
  apply ((BandArcSpec.segment c).model.isInteriorPoint_iff_not_isBoundaryPoint t).mp _ ht
  let e := chartAt (SmoothManifolds.ModelData.ModelSpace 1 .halfSpace) t
  have he : e = intervalLeftChart ∨ e = intervalRightChart := chart_mem_atlas (SmoothManifolds.ModelData.ModelSpace 1 .halfSpace) t
  have hp : 0 < ((BandArcSpec.segment c).model (e t)) 0 := by
    rcases he with h|h
    · rw [h]; change 0 < c.model _ 0; rw [c.inclusion]; exact h0
    · rw [h]; change 0 < c.model _ 0; rw [c.inclusion]; exact sub_pos.mpr h1
  have op : IsOpen {x : Fin 1 → ℝ | 0 < x 0} := isOpen_lt continuous_const (continuous_apply _)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (op.mem_nhds hp)
    (fun y hy => ⟨⟨y,show 0 ≤ y 0 from le_of_lt hy⟩,c.inclusion _⟩))
theorem controlled {n : ℕ} {a b : Fin n → M} (closed : ClosedSpace M)
    (dim : 5 ≤ M.dim) (γ : ∀ i, Path (a i) (b i))
    (V : Set M) (op : IsOpen V) (inV : ∀ i x, x ∉ interior ends → γ i x ∈ V)
    (sm : ∀ i, ∃ U, IsOpen U ∧ ends ⊆ U ∧
      ContMDiffOn (BandArcSpec.segment c).model M.model ∞ (γ i : (BandArcSpec.segment c) → M) U)
    (rank : ∀ i x, x ∈ ends → Function.Injective
      (mfderiv (BandArcSpec.segment c).model M.model (γ i : (BandArcSpec.segment c) → M) x))
    (inj : InjOn (fun z : Σ _ : Fin n, (BandArcSpec.segment c) => γ z.1 z.2) {z | z.2 ∈ ends}) :
    ∃ δ : ∀ i, Path (a i) (b i),
      (∀ i, (δ i).Homotopic (γ i) ∧ EqOn (δ i) (γ i) ends ∧
        (∀ x, x ∉ ends → δ i x ∈ V) ∧ GEO12.Embedding (BandArcSpec.segment c) M (δ i)) ∧
      Function.Injective (fun z : Σ _ : Fin n, (BandArcSpec.segment c) => δ z.1 z.2) := by
  let _ : CompactSpace (BandArcSpec.segment c) := inferInstanceAs (CompactSpace unitInterval)
  let C := fun _ : Fin n => ends
  have cl : ∀ i, IsClosed (C i) := fun _ => closedEnds
  let O (_i : Fin n) : Set ((BandArcSpec.segment c) × M) := Prod.snd ⁻¹' V ∪ Prod.fst ⁻¹' interior ends
  have ho (i) : IsOpen (O i) := (op.preimage continuous_snd).union (isOpen_interior.preimage continuous_fst)
  have graph (i x) : (x,γ i x) ∈ O i := by
    by_cases hx : x ∈ V.preimage (γ i)
    · exact .inl hx
    exact .inr (by by_contra hn; exact hx (inV i x hn))
  have smooth (i) : ∃ H, Deformation (BandArcSpec.segment c) M (γ i) (C i) (O i) H ∧
      GEO12.Smooth (BandArcSpec.segment c) M (fun x => H (1,x)) ∧
      ∀ x ∈ C i, (fun y => H (1,y)) =ᶠ[𝓝 x] (γ i : (BandArcSpec.segment c) → M) := by
    obtain ⟨U,ou,cu,du⟩ := sm i
    obtain ⟨W,ow,cw,wu⟩ := normal_exists_closure_subset (cl i) ou cu
    obtain ⟨H,h,dh⟩ := Position.smoothing (BandArcSpec.segment c) M (γ i) (closure W) (O i)
      (γ i).continuous isClosed_closure ⟨U,ou,wu,du⟩ (ho i) (graph i)
    exact ⟨H,⟨h.1,h.2.1,fun t x hx => h.2.2.1 t x (subset_closure (cw hx)),h.2.2.2⟩,
      dh,fun x hx => eventuallyEq_of_mem (ow.mem_nhds (cw hx))
        (fun y hy => h.2.2.1 1 y (subset_closure hy))⟩
  choose H h dh eq using smooth
  let f := fun i (x : (BandArcSpec.segment c)) => H i (1,x)
  have agree (i x) (hx : x ∈ C i) : f i x = γ i x := (eq i x hx).eq_of_nhds
  obtain ⟨J,j,emb,one⟩ := embedFamily (fun _ : Fin n => (BandArcSpec.segment c)) f C O dh
    (fun i x => (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
      (by change f i x ∉ M.model.boundary M; rw [closed.2]; simp)) cl (fun i => (segmentBoundary c).trans endpoints) ho
    (fun i => (h i).2.2.2 1) (fun _ => by change 2 * 1 < M.dim; omega)
    (by
      intro i x hx
      have e : f i =ᶠ[𝓝 x] (γ i : (BandArcSpec.segment c) → M) := eq i x hx
      rw [e.mfderiv_eq]
      exact rank i x hx)
    (fun u hu v hv e => inj hu hv ((agree u.1 u.2 hu).symm.trans
      (e.trans (agree v.1 v.2 hv))))
  choose G g last _ using fun i => append (h i) (j i)
  have fixed (i) (x : unitInterval) (hx : x ∈ C i) :
      J i (1,x) = γ i x := (last i x).symm.trans ((g i).2.2.1 1 x hx)
  let δ : ∀ i, Path (a i) (b i) := fun i =>
    ⟨⟨fun x => J i (1,x),(j i).1.comp (continuous_const.prodMk continuous_id)⟩,
      (fixed i 0 (endpoints (.inl rfl))).trans (γ i).source,
      (fixed i 1 (endpoints (.inr rfl))).trans (γ i).target⟩
  refine ⟨δ,fun i => ⟨?_,fun _ hx => fixed i _ hx,?_,emb i⟩,one⟩
  · exact Path.Homotopic.symm ⟨⟨⟨⟨G i,(g i).1⟩,(g i).2.1,last i⟩,
      fun t x hx => (g i).2.2.1 t x (endpoints hx)⟩⟩
  · exact fun x hx => ((j i).2.2.2 1 x).resolve_right (fun h => hx (interior_subset h))

/-- The first application of general position produces the free middle.
Its auxiliary radial ends are discarded after choosing the copy depths. -/
lemma middle (gp : Exterior c) (closed : ClosedSpace M) (dim : 5 ≤ M.dim)
    {ι : Type} [Finite ι] (D : ι → Datum M q r) (hr : 1 ≤ r)
    (sep : Pairwise fun i j => Disjoint (range (D i).a) (range (D j).a))
    (P Q : Fin n → Ray M q r) (h : Separate P Q)
    (hp : ∀ k t a, (P k).path t ∉ range (D a).a)
    (hq : ∀ k t a, (Q k).path t ∉ range (D a).a)
    (γ : ∀ k, Path (P k).base (Q k).base) :
    ∃ δ : ∀ k, Path (P k).base (Q k).base,
      ∀ k, (δ k).Homotopic (γ k) ∧ ∀ t a, δ k t ∉ range (D a).a := by
  let η := fun k => (P k).path.symm.trans ((γ k).trans (Q k).path)
  have clear (k t) (ht : t ∈ ends) (a) : splice (η k) t ∉ range (D a).a := by
    rcases endInterior ht with ht|ht
    · obtain ⟨s,_,e⟩ := spliceLeft (η k) t ht
      rw [e]
      exact hp k s a
    obtain ⟨s,_,e⟩ := spliceRight (η k) t ht
    rw [e]
    exact hq k s a
  obtain ⟨δ,hδ,_⟩ := gp closed dim D hr sep (fun k => splice (η k)) (fun _ => ends)
    (fun _ => closedEnds) (fun _ => endpoints) clear (fun k => spliceSmooth c (η k))
    (fun k x hx => (spliceRegular c (η k) x (endInterior hx)).2) (spliceInj h η)
  refine ⟨δ,fun k => ⟨(hδ k).1.trans ?_,(hδ k).2.2.1⟩⟩
  apply (Path.Homotopic.trans_assoc _ _ _).symm.trans
  apply corridorClass
  simp [η]
  exact Path.Homotopic.refl _

lemma collars [CompactSpace M] {ι : Type} [Finite ι] (A : ι → Datum M q r)
    (hd : Pairwise fun i j => Disjoint (range (A i).a) (range (A j).a)) :
    ∃ C : ∀ i, BandArcSpec.Collar (A i), Pairwise (Disjoint on fun i => closure (C i).region) := by
  let := compactDisk r
  obtain ⟨U,hu,du⟩ := neighborhoods (fun i => range (A i).a)
    (fun i => isCompact_range (A i).embedding.continuous) hd
  choose G _ free using fun i => Rounding.germs (A i)
  have chooseDepth (i : ι) : ∃ b ∈ Ioo 0 (G i).width, ∀ u (s : Ioo (-(G i).width) (G i).width),
      0 < s.val → s.val ≤ b → (G i).radial (u,s) ∈ U i := by
    let zero : Ioo (-(G i).width) (G i).width :=
      ⟨0,neg_lt_zero.mpr (G i).small.1,(G i).small.1⟩
    have hp : univ ×ˢ {zero} ⊆ (G i).radial ⁻¹' U i := by
      rintro ⟨u,t⟩ ⟨_,ht⟩
      change t = zero at ht
      subst t
      change (G i).radial (u,zero) ∈ U i
      rw [(G i).agrees (u,zero) (edge u.2) (by simp [edge,zero])]
      exact (hu i).2 (mem_range_self _)
    obtain ⟨V,W,_,ho,hv,hz,hvw⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton ((hu i).1.preimage (G i).patch.1.continuous) hp
    obtain ⟨δ,hδ,hW⟩ := Metric.isOpen_iff.mp ho zero (hz (mem_singleton _))
    obtain ⟨b,hb,h⟩ := exists_between (lt_min hδ (G i).small.1)
    refine ⟨b,⟨hb,h.trans_le (min_le_right _ _)⟩,fun u s hs h' => hvw ⟨hv (mem_univ _),hW ?_⟩⟩
    change dist s.val (0:ℝ) < δ
    rw [Real.dist_eq,sub_zero,abs_of_pos hs]
    exact h'.trans_lt (h.trans_le (min_le_left _ _))
  choose b hb h using chooseDepth
  exact ⟨fun i => ⟨G i,U i,(hu i).1,(hu i).2,b i,(hb i).1,(hb i).2,
    fun u s a d => ⟨h i u s a d,free i _ a⟩⟩,du⟩

variable {ι : Type} {D : ι → Datum M q r}
structure Regions (D : ι → Datum M q r) where
  C : ∀ i, BandArcSpec.Collar (D i)
  sep : Pairwise fun i j => Disjoint (closure (C i).region) (closure (C j).region)

namespace Regions
variable (B : Regions D)

lemma index {a b : ι} {p q' : M} (hp : p ∈ (B.C a).region)
    (hq : q' ∈ (B.C b).region) (e : p = q') : a = b := by
  by_contra hn
  exact Set.disjoint_left.mp (B.sep hn) (subset_closure hp) (e.symm ▸ subset_closure hq)

def ray (a : ι) (u : S q) (z : S r) (l h : ℝ) (hl : 0 ≤ l) (e : l < h)
    (hh : h ≤ (B.C a).depth) : Ray M q r := ⟨D a,B.C a,u,z,l,h,hl,e,hh⟩

lemma rayClear {a : ι} {u : S q} {z : S r} {l h : ℝ} {hl : 0 ≤ l} {e : l < h}
    {hh : h ≤ (B.C a).depth} (t : unitInterval)
    (pos : 0 < (B.ray a u z l h hl e hh).height t) (b : ι) :
    (B.ray a u z l h hl e hh).path t ∉ range (D b).a := by
  intro hm
  let R := B.ray a u z l h hl e hh
  have he : a = b := B.index (a := a) (b := b) (R.region t) ((B.C b).inside hm) rfl
  subst b
  exact ((B.C a).strip (u,z) (coord _ _ (R.bounds t)) pos (R.bounds t).2).2 hm

lemma raySep {a b : ι} {u v : S q} {z w : S r}
    {l h l' h' : ℝ} {hl : 0 ≤ l} {e : l < h} {hh : h ≤ (B.C a).depth}
    {hl' : 0 ≤ l'} {e' : l' < h'} {hh' : h' ≤ (B.C b).depth}
    {t s : unitInterval}
    (eq : (B.ray a u z l h hl e hh).path t = (B.ray b v w l' h' hl' e' hh').path s) :
    a = b ∧ z = w := by
  have he : a = b := B.index (a := a) (b := b)
    ((B.ray a u z l h hl e hh).region t) ((B.ray b v w l' h' hl' e' hh').region s) eq
  subst b
  exact ⟨rfl,(pointInj (B.C a) eq).2.1⟩

lemma rayCap {a b : ι} {u : S q} {z w : S r}
    {l h d : ℝ} {hl : 0 ≤ l} {e : l < h} {hh : h ≤ (B.C a).depth}
    {t : unitInterval} (hd : d ≤ (B.C b).depth)
    (hm : (B.ray a u z l h hl e hh).path t ∈ annulus (B.C b) w d) :
    a = b ∧ z = w ∧ (B.ray a u z l h hl e hh).height t ≤ d := by
  obtain ⟨v,s,hs,eq⟩ := hm
  have hs' : s.val ∈ Icc 0 (B.C b).depth := ⟨hs.1,hs.2.trans hd⟩
  have he : a = b := B.index (a := a) (b := b)
    ((B.ray a u z l h hl e hh).region t) (inRegion (B.C b) v w _ hs') eq
  subst b
  have h' := pointInj (B.C a) (show (B.ray a u z l h hl e hh).path t =
    point (B.C a) v w s.val hs' from eq)
  exact ⟨rfl,h'.2.1,h'.2.2.trans_le hs.2⟩
end Regions

lemma spliceInside (δ : Path P.tip Q.tip) (V : Set M)
    (hp : ∀ t, t ≠ 0 → P.path t ∈ V) (hq : ∀ t, t ≠ 0 → Q.path t ∈ V)
    (hd : ∀ t, δ t ∈ V) (x : unitInterval) (hx : x ≠ 0) (hy : x ≠ 1) :
    splice δ x ∈ V := by
  have x0 := lt_of_le_of_ne x.property.1 (fun e => hx (Subtype.ext e.symm))
  have x1 := lt_of_le_of_ne x.property.2 (fun e => hy (Subtype.ext e))
  by_cases h : x.val < 1/2
  · obtain ⟨s,hs,e⟩ := spliceLeft δ x h
    rw [e]
    exact hp s (by rintro rfl; norm_num at hs; exact hx hs)
  by_cases k : 3/4 < x.val
  · obtain ⟨s,hs,e⟩ := spliceRight δ x k
    rw [e]
    exact hq s (by rintro rfl; norm_num at hs; linarith)
  rw [splice,Path.trans_apply]
  split
  · apply hp
    intro he
    have := congrArg Subtype.val he
    dsimp at this
    linarith
  · rw [Path.trans_apply,dite_eq_left (by dsimp; linarith)]
    exact hd _

lemma endsOpen : (0 : unitInterval) ∈ interior ends ∧ (1 : unitInterval) ∈ interior ends := by
  constructor
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
      (show (0 : unitInterval).val < 1/4 by norm_num)] with t ht using Or.inl (le_of_lt ht)
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds
      (show 7/8 < (1 : unitInterval).val by norm_num)] with t ht using Or.inr (le_of_lt ht)

structure JoinedArcs (c : BandArcSpec.Interval) (P Q : Fin n → Ray M q r)
    (δ : ∀ k, Path (P k).tip (Q k).tip) (V : Set M) where
  path : ∀ k, Path (P k).base (Q k).base
  sm : ∀ k, GEO12.Embedding (segment c) M (path k)
  inj : Function.Injective (fun t : Σ _ : Fin n, unitInterval => path t.1 t.2)
  agree : ∀ k, EqOn (path k) (splice (δ k)) ends
  hom : ∀ k, (path k).Homotopic (splice (δ k))
  inside : ∀ k x, x ≠ 0 → x ≠ 1 → path k x ∈ V

lemma join (closed : ClosedSpace M) (dim : 5 ≤ M.dim)
    {P Q : Fin n → Ray M q r} (h : Separate P Q)
    (δ : ∀ k, Path (P k).tip (Q k).tip) (V : Set M) (op : IsOpen V)
    (hp : ∀ k t, t ≠ 0 → (P k).path t ∈ V) (hq : ∀ k t, t ≠ 0 → (Q k).path t ∈ V)
    (hd : ∀ k t, δ k t ∈ V) : Nonempty (JoinedArcs c P Q δ V) := by
  have good k := spliceInside (δ k) V (hp k) (hq k) (hd k)
  obtain ⟨η,hη,inj⟩ := controlled c closed dim (fun k => splice (δ k)) V op
    (fun k x hx => good k x (by rintro rfl; exact hx endsOpen.1)
      (by rintro rfl; exact hx endsOpen.2))
    (fun k => spliceSmooth c (δ k))
    (fun k x hx => (spliceRegular c (δ k) x (endInterior hx)).2) (spliceInj h δ)
  refine ⟨η,fun k => (hη k).2.2.2,inj,fun k => (hη k).2.1,fun k => (hη k).1,?_⟩
  intro k x h0 h1
  by_cases hx : x ∈ ends
  · rw [(hη k).2.1 hx]
    exact good k x h0 h1
  exact (hη k).2.2.1 x hx

lemma startCoord (δ : Path P.tip Q.tip) (f : unitInterval → M)
    (hf : EqOn f (splice δ) ends) (h0 : P.lo = 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝 (0 : unitInterval),
      Radial P.chart P.u P.z (a*t.val) (f t) := by
  refine ⟨(P.hi-P.lo)*2,mul_pos (sub_pos.mpr P.lt) (by norm_num),?_⟩
  filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
    (show (0 : unitInterval).val < 1/4 by norm_num)] with t ht
  obtain ⟨s,e,h⟩ := spliceLeft δ t (by change t.val < 1/4 at ht; linarith)
  exact ⟨coord P.chart _ (P.bounds s),by simp [coord,Ray.height,e,h0,mul_assoc],
    (hf (.inl (le_of_lt ht))).trans h⟩

lemma endCoord (δ : Path P.tip Q.tip) (f : unitInterval → M)
    (hf : EqOn f (splice δ) ends) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in 𝓝 (1 : unitInterval),
      Radial Q.chart Q.u Q.z (Q.lo+b*(1-t.val)) (f t) := by
  refine ⟨(Q.hi-Q.lo)*4,mul_pos (sub_pos.mpr Q.lt) (by norm_num),?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds
    (show 7/8 < (1 : unitInterval).val by norm_num)] with t ht
  obtain ⟨s,e,h⟩ := spliceRight δ t (by change 7/8 < t.val at ht; linarith)
  exact ⟨coord Q.chart _ (Q.bounds s),by simp [coord,Ray.height,e,mul_assoc],
    (hf (.inr (le_of_lt ht))).trans h⟩

namespace Regions
variable (B : Regions D)

def outer (a : ι) (u : S q) (z : S r) :=
  B.ray a u z ((B.C a).depth/2) (B.C a).depth (half_pos (B.C a).pos).le
    (half_lt_self (B.C a).pos) le_rfl

def inner (a : ι) (u : S q) (z : S r) (d : ℝ) (hd : d ∈ Ico 0 ((B.C a).depth/2)) :=
  B.ray a u z d ((B.C a).depth/2) hd.1 hd.2 (half_lt_self (B.C a).pos).le

def src (a : ι) (u : S q) (z : S r) :=
  B.inner a u z 0 ⟨le_rfl,half_pos (B.C a).pos⟩

lemma srcBase (a : ι) (u : S q) (z : S r) :
    (B.src a u z).base = (D a).a (u,edge z) := zeroPoint _ _ _ _

lemma clearOuter (a : ι) (u : S q) (z : S r) (t : unitInterval) (b : ι) :
    (B.outer a u z).path t ∉ range (D b).a := by
  apply B.rayClear
  let R := B.outer a u z
  exact lt_add_of_pos_of_le (half_pos (B.C a).pos)
    (mul_nonneg (sub_nonneg.mpr R.lt.le) t.property.1)

variable (a b : Fin n → ι) (u v : Fin n → S q) (z : Fin n → S r)

def first := fun k => B.outer (a k) (u k) (z k)
def leftRay := fun k => B.src (a k) (u k) (z k)
abbrev Short (b : Fin n → ι) := ∀ k, Ioo (0:ℝ) ((B.C (b k)).depth/2)
def rightRay (d : B.Short b) := fun k => B.inner (b k) (v k) (z k) (d k).val
  ⟨(d k).property.1.le,(d k).property.2⟩

lemma firstSeparate (ab : ∀ k l, a k ≠ b l) (hz : Function.Injective z) :
    Separate (B.first a u z) (B.first b v z) :=
  ⟨fun _ _ _ _ e => hz (B.raySep e).2,fun _ _ _ _ e => hz (B.raySep e).2,
    fun k l _ _ e => ab k l (B.raySep e).1⟩

lemma finalSeparate (ab : ∀ k l, a k ≠ b l) (hz : Function.Injective z) (d : B.Short b) :
    Separate (B.leftRay a u z) (B.rightRay b v z d) :=
  ⟨fun _ _ _ _ e => hz (B.raySep e).2,fun _ _ _ _ e => hz (B.raySep e).2,
    fun k l _ _ e => ab k l (B.raySep e).1⟩

def free (d : B.Short b) : Set M :=
  (⋃ i,range (D i).a)ᶜ ∩ (⋃ k,annulus (B.C (b k)) (z k) (d k).val)ᶜ

lemma shortBound (d : B.Short b) (k) : (d k).val < (B.C (b k)).depth :=
  (d k).property.2.trans (half_lt_self (B.C (b k)).pos)

lemma freeOpen [Finite ι] (d : B.Short b) : IsOpen (B.free b z d) := by
  let := compactDisk r
  exact (isClosed_iUnion_of_finite (fun i =>
    (isCompact_range (D i).embedding.continuous).isClosed)).isOpen_compl.inter
      (isClosed_iUnion_of_finite fun k => (compactAnnulus (B.C (b k)) (z k) _
        ⟨(d k).property.1.le,(B.shortBound b d k).le⟩).isClosed).isOpen_compl

lemma freeLeft (ab : ∀ k l, a k ≠ b l) (d : B.Short b) (k t) (ht : t ≠ 0) :
    (B.leftRay a u z k).path t ∈ B.free b z d := by
  constructor
  · intro he
    obtain ⟨l,hl⟩ := mem_iUnion.mp he
    exact B.rayClear t ((B.leftRay a u z k).above ht) l hl
  · intro he
    obtain ⟨l,hl⟩ := mem_iUnion.mp he
    exact ab k l (B.rayCap (B.shortBound b d l).le hl).1

lemma freeRight (hz : Function.Injective z) (d : B.Short b) (k t) (ht : t ≠ 0) :
    (B.rightRay b v z d k).path t ∈ B.free b z d := by
  have ha := (B.rightRay b v z d k).above ht
  constructor
  · intro he
    obtain ⟨l,hl⟩ := mem_iUnion.mp he
    exact B.rayClear t ((d k).property.1.trans ha) l hl
  · intro he
    obtain ⟨l,hl⟩ := mem_iUnion.mp he
    obtain ⟨_,ez,eh⟩ := B.rayCap (B.shortBound b d l).le hl
    obtain rfl := hz ez
    exact ha.not_ge eh

abbrev Mid := ∀ k, Path (B.first a u z k).base (B.first b v z k).base

abbrev Final (δ : B.Mid a b u v z) (d : B.Short b) :=
  JoinedArcs c (B.leftRay a u z) (B.rightRay b v z d) δ (B.free b z d)

lemma corridors [Finite ι] (gp : Exterior c) (closed : ClosedSpace M) (dim : 5 ≤ M.dim)
    (hr : 1 ≤ r) (sep : Pairwise fun i j => Disjoint (range (D i).a) (range (D j).a))
    (ab : ∀ k l, a k ≠ b l) (hz : Function.Injective z)
    (γ : B.Mid a b u v z) :
    ∃ (δ : B.Mid a b u v z) (d : B.Short b),
      (∀ k, (δ k).Homotopic (γ k)) ∧ Nonempty (B.Final c a b u v z δ d) := by
  obtain ⟨δ,hδ⟩ := middle c gp closed dim D hr sep _ _
    (B.firstSeparate a b u v z ab hz)
    (fun k => B.clearOuter (a k) (u k) (z k))
    (fun k => B.clearOuter (b k) (v k) (z k)) γ
  let K := ⋃ k,range (δ k)
  have ck : IsClosed K := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (δ k).continuous).isClosed
  have dk (i) : Disjoint K (range (D i).a) := by
    apply Set.disjoint_left.mpr
    intro p hp
    obtain ⟨k,t,rfl⟩ := mem_iUnion.mp hp
    exact (hδ k).2 t i
  choose f hf gap using fun k => shallow (B.C (b k)) K ck (dk (b k))
  let d : B.Short b := fun k => ⟨f k,hf k⟩
  refine ⟨δ,d,fun k => (hδ k).1,join c closed dim (B.finalSeparate a b u v z ab hz d)
    δ _ (B.freeOpen b z d) (B.freeLeft a b u z ab d) (B.freeRight b v z hz d) ?_⟩
  intro k t
  constructor
  · intro he
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact (hδ k).2 t i hi
  · intro he
    obtain ⟨l,hl⟩ := mem_iUnion.mp he
    exact Set.disjoint_left.mp (gap l (z l)) (mem_iUnion.mpr ⟨k,t,rfl⟩) hl

variable {a b u v z} {δ : B.Mid a b u v z} {d : B.Short b}

lemma clear (H : B.Final c a b u v z δ d) (k t) (ht : t ≠ 0) (i) :
    H.path k t ∉ range (D i).a := by
  by_cases he : t = 1
  · subst t
    rw [Path.target,← Path.source (B.rightRay b v z d k).path]
    refine B.rayClear _ ?_ i
    exact lt_add_of_pos_of_le (d k).property.1
      (mul_nonneg (sub_nonneg.mpr (B.rightRay b v z d k).lt.le) (0:unitInterval).property.1)
  exact fun h => (H.inside k t ht he).1 (mem_iUnion.mpr ⟨i,h⟩)

lemma caps (ab : ∀ k l, a k ≠ b l) (hz : Function.Injective z)
    (H : B.Final c a b u v z δ d) (k t l)
    (h : H.path k t ∈ annulus (B.C (b l)) (z l) (d l).val) : k = l ∧ t = 1 := by
  by_cases ht : t = 0
  · subst t
    rw [Path.source,← Path.source (B.leftRay a u z k).path] at h
    exact False.elim (ab k l (B.rayCap (B.shortBound b d l).le h).1)
  by_cases he : t = 1
  · subst t
    rw [Path.target,← Path.source (B.rightRay b v z d k).path] at h
    exact ⟨hz (B.rayCap (B.shortBound b d l).le h).2.1,rfl⟩
  exact False.elim ((H.inside k t ht he).2 (mem_iUnion.mpr ⟨l,h⟩))
end Regions

lemma through {x y : M} (p : Path x P.base) (w : Path Q.base y) (W : Path Q.tip y)
    (γ : Path x y) (δ : Path P.tip Q.tip) (η : Path P.base Q.base)
    (hη : η.Homotopic (splice δ))
    (hδ : δ.Homotopic ((p.trans P.path).symm.trans (γ.trans W.symm)))
    (hw : (Q.path.symm.trans w).Homotopic W) :
    ((p.trans η).trans w).Homotopic γ := by
  open Path.Homotopic in
    exact (((Path.Homotopic.refl p).hcomp hη).hcomp (Path.Homotopic.refl w)).trans
      ((((trans_assoc p P.path _).symm.hcomp (Path.Homotopic.refl w))).trans
        (((trans_assoc _ δ _).symm.hcomp (Path.Homotopic.refl w)).trans
          ((trans_assoc _ Q.path.symm w).trans
            (((Path.Homotopic.refl _).hcomp hw).trans
              (corridorClass _ _ _ δ hδ)))))

def toRim {A : Datum M q r} {x u : S q} (α : Path x u) (w : S r) :
    Path (core A x) (A.a (u,edge w)) :=
  (α.map (show Continuous (core A) from
    A.embedding.continuous.comp (continuous_id.prodMk continuous_const))).trans (radius A u w)

lemma changeStart {X : Type} [TopologicalSpace X] {x a b t y : X} (e : a = b)
    (p : Path x b) (η : Path a t) (w : Path t y) (γ : Path x y)
    (h : (((p.cast rfl e).trans η).trans w).Homotopic γ) :
    ((p.trans (η.cast e.symm rfl)).trans w).Homotopic γ := by
  subst b
  exact h

set_option maxHeartbeats 700000 in
theorem result : BandArcSpec.result := by
  intro c gp M q r closed _ dim hq hr I J K _ _ _ T A F D sep n i j x y γ
  let := closed.1
  obtain ⟨C,hC⟩ := collars D sep
  let B : Regions D := ⟨C,hC⟩
  let a : Fin n → I ⊕ J ⊕ K := fun k => .inr (.inl (j k))
  let b : Fin n → I ⊕ J ⊕ K := fun k => .inl (i k)
  have ab : ∀ k l, a k ≠ b l := fun k l => by simp [a,b]
  obtain ⟨u,U,hu,hU⟩ := patches hq n (range x) (finite_range x)
  obtain ⟨v,_,hv,_⟩ := patches hq n (range y) (finite_range y)
  have away (k) : v k ≠ y (i k) := fun e =>
    Set.disjoint_left.mp (hv k).2.2 ⟨i k,e.symm⟩ (subset_closure (hv k).2.1)
  let := sphereInfinite hr
  let z := fun k : Fin n => Infinite.natEmbedding (S r) k.val
  have hz : Function.Injective z := fun _ _ e => Fin.ext ((Infinite.natEmbedding (S r)).injective e)
  let α := fun k => (sphereJoined hq (x (j k)) (u k)).somePath
  let β := fun k => (sphereJoined hq (v k) (y (i k))).somePath
  let P := B.leftRay a u z
  have e (k) : (P k).base = (A (j k)).a (u k,edge (z k)) := B.srcBase _ _ _
  let p := fun k => (toRim (A := A (j k)) (α k) (z k)).cast rfl (e k)
  let high := fun k => back (B.C (b k)) (β k) (z k)
    ⟨(B.C (b k)).depth/2,(half_pos (B.C (b k)).pos).le,(half_lt_self (B.C (b k)).pos).le⟩
  let γ' : B.Mid a b u v z := fun k =>
    ((p k).trans (P k).path).symm.trans ((γ k).trans (high k).symm)
  obtain ⟨δ,d,hδ,⟨H⟩⟩ := B.corridors c a b u v z gp closed dim hr sep ab hz γ'
  let Q := B.rightRay b v z d
  let low := fun k => (⟨(d k).val,(d k).property.1.le,(B.shortBound b d k).le⟩ :
    Depth (B.C (b k)))
  refine ⟨B.C,B.sep,u,U,fun k => ⟨(hu k).1,(hu k).2.1,
    fun h => Set.disjoint_left.mp (hu k).2.2 (mem_range_self _) h⟩,hU,v,away,z,hz,z,
    fun k => coord (B.C (b k)) _ (low k).property,
    fun k => ⟨(d k).property.1,B.shortBound b d k⟩,
    fun k => (H.path k).cast (e k).symm rfl,H.sm,H.inj,B.clear c H,B.caps c ab hz H,
    fun k => startCoord (P := P k) (Q := Q k) (δ k) _ (H.agree k) rfl,
    fun k => endCoord (P := P k) (Q := Q k) (δ k) _ (H.agree k),?_⟩
  intro k
  refine ⟨α k,β k,radius (A (j k)) (u k) (z k),inward (B.C (b k)) (y (i k)) (z k) (low k),
    fun _ => rfl,inwardSpec (B.C (b k)) (y (i k)) (z k) (low k),?_⟩
  exact changeStart (e k) (toRim (A := A (j k)) (α k) (z k)) (H.path k)
    (back (B.C (b k)) (β k) (z k) (low k)) (γ k)
    (through (P := P k) (Q := Q k) (p k) _ (high k) (γ k) (δ k) (H.path k)
      (H.hom k) (hδ k) (backSlide (Q k) (β k)))

end IndexGeometry.TOP08.BandArcs
