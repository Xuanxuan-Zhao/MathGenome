import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_5
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.TorusHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DLinearSign

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.CohomologyPairs
open P202Specs.PrismHomotopy
open P202Specs.SingularChains (ordinaryFunctor)
namespace JointTopology.Indices
open DiskDegree DiskSpec LinearSignSpec

variable {n : ℕ}

lemma estimate (g : E n → E n) (hg : g 0 = 0) (T : E n ≃L[ℝ] E n)
    (h : HasFDerivAt g T.toContinuousLinearMap 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : E n, x ≠ 0 → ‖x‖ ≤ r → ‖g x - T x‖ < ‖T x‖ := by
  obtain ⟨C,hC,hb⟩ := T.symm.toContinuousLinearMap.bound
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h).bound
    (show 0 < (2*C)⁻¹ by positivity)
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ho
  refine ⟨r,hr,fun x hx hxr => ?_⟩
  have e : ‖g x - T x‖ ≤ (2*C)⁻¹ * ‖x‖ := by
    simpa [hg] using he (show x ∈ Metric.closedBall (0 : E n) r by simpa using hxr)
  refine lt_of_le_of_lt e ?_
  rw [inv_mul_lt_iff₀ (by positivity : 0 < 2*C)]
  have b : ‖x‖ ≤ C * ‖T x‖ := by simpa using hb (T x)
  linarith [norm_pos_iff.mpr hx]

def scale (t : unitInterval) (x : D n) : D n :=
  ⟨(t : ℝ) • x.val, by
    have h : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
    simpa [norm_smul, abs_of_nonneg t.property.1] using
      (mul_le_of_le_one_left (norm_nonneg x.val) t.property.2).trans h⟩

lemma scale_cont : Continuous (fun p : unitInterval × D n => scale p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] lemma scale_one (x : D n) : scale 1 x = x :=
  Subtype.ext (one_smul ℝ x.val)
@[simp] lemma scale_zero (x : D n) : scale 0 x = center n :=
  Subtype.ext (zero_smul ℝ x.val)

section
variable {X : Type} [TopologicalSpace X] {V : VBundle ℝ X} {s : ∀ x, V.E x}
  (hs : Continuous (fun x => (⟨x,s x⟩ : V.Total)))
  {z : zeros V s}

def sectionPair (hs : Continuous (fun x => (⟨x,s x⟩ : V.Total))) :
    supportedPair X (zeros V s) ⟶ ThomSpec.punctured V :=
  ⟨TopCat.ofHom ⟨_,hs⟩,fun _ h => h⟩

def collapseDisk (L : LocalDisk V s z) :
    PairHomotopy (L.f ≫ inclusion L) (L.i ≫ sectionPair hs) where
  homotopy := {
    toFun := fun p => ⟨_, L.frame (scale p.1 p.2) (L.f.map p.2)⟩
    continuous_toFun := L.cont.comp (scale_cont.prodMk (L.f.map.hom.continuous.comp continuous_snd))
    map_zero_left := by
      intro x
      exact congrArg (fun y : D V.rank => (⟨_,L.frame y (L.f.map x)⟩ : V.Total)) (scale_zero x)
    map_one_left := by
      intro x
      exact (congrArg (fun y : D V.rank => (⟨_,L.frame y (L.f.map x)⟩ : V.Total)) (scale_one x)).trans
        (congrArg (fun v : V.E (L.i.map x) => (⟨_,v⟩ : V.Total)) (L.coords x)) }
  preserves := by
    intro t x e
    exact L.f.mapsTo x.property ((L.frame (scale t x.val)).injective (e.trans (map_zero _).symm))

variable (A : Manifold V.rank X) (o : Orientation ℤ A)
  [Fintype (zeros V s)] (U : Class V)
  (L : ∀ z : zeros V s, OrientedDisk o.val U z)

lemma splitClass (g : SupportedGroup ℤ X Set.univ V.rank)
    (hg : HasLocalValues ℤ o.val Set.univ g) :
    (H V.rank).map (supportMap (Set.subset_univ (zeros V s))) g =
    ∑ z, (H V.rank).map (L z).i (L z).a := by
  classical
  apply P202.CompactOrientation.localDetection ℤ V.rank X A _ (Set.toFinite _).isCompact
  funext x
  change (H V.rank).map (pointMap x.property) _ = (H V.rank).map (pointMap x.property) _
  rw [map_sum, Finset.sum_eq_single x]
  · rw [← ModuleCat.comp_apply, ← Functor.map_comp, ← ModuleCat.comp_apply, ← Functor.map_comp,
      (L x).source]
    exact hg x.val (Set.mem_univ _)
  · intro y _ hy
    rw [← ModuleCat.comp_apply, ← Functor.map_comp,
      P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset ℤ ℤ _ ?_]
    · rfl
    intro w e
    change (L y).i.map w = x.val at e
    have h := (L y).isolated w (e.symm ▸ x.property)
    subst w
    exact hy (Subtype.ext ((L y).atCenter.symm.trans e))
  · simp

omit [Fintype (zeros V s)] in
lemma localEval (L : LocalDisk V s z) (a : (H V.rank).obj (diskPair V.rank)) :
    Chains.relativePairing_value ℤ ℤ _ _ U
      ((H V.rank).map (sectionPair hs) ((H V.rank).map L.i a)) =
      value L.f (fiberClass U L) a := by
  have h : (H V.rank).map (L.f ≫ inclusion L) = (H V.rank).map (L.i ≫ sectionPair hs) :=
    (P202.PrismHomotopy.relativeHomology ℤ ℤ (collapseDisk hs L) _).1
  rw [← ModuleCat.comp_apply, ← Functor.map_comp, ← h]
  unfold value fiberClass
  rw [← ModuleCat.comp_apply, ← Functor.map_comp]
  exact (P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℤ ℤ
    (relativeMap (ordinaryFunctor ℤ ℤ) (L.f ≫ inclusion L)) LinearMap.id (V.rank : ℤ) U a).symm

omit [Fintype (zeros V s)] in
include hs in
open FiberBundle in
lemma continuousSectionScale :
    Continuous (fun p : unitInterval × X => (⟨p.2,(p.1 : ℝ) • s p.2⟩ : V.Total)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_snd.continuousAt, ?_⟩
  have h := (FiberBundle.continuousAt_section V.F (s := s) p.2).mp hs.continuousAt
  apply ((continuous_subtype_val.comp continuous_fst).continuousAt.smul
    (h.comp (continuous_snd.continuousAt (x := p)))).congr
  let e := trivializationAt V.F V.E p.2
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V.F V.E p.2))] with q hq
  exact ((e.linear ℝ hq).map_smul (q.1 : ℝ) (s q.2)).symm

def sectionHomotopy : PairHomotopy (zeroMap V)
    (supportMap (Set.subset_univ (zeros V s)) ≫ sectionPair hs) where
  homotopy := {
    toFun := fun p => ⟨p.2, (p.1 : ℝ) • s p.2⟩
    continuous_toFun := continuousSectionScale hs
    map_zero_left := by
      intro x
      change (⟨x,(0:ℝ) • s x⟩ : V.Total) = ⟨x,0⟩
      rw [zero_smul]
    map_one_left := by
      intro x
      change (⟨x,(1:ℝ) • s x⟩ : V.Total) = ⟨x,s x⟩
      rw [one_smul] }
  preserves := fun _ x => (x.property (Set.mem_univ _)).elim
end

theorem sumTheorem : sumType := by
  intro X _ V A o hX s hs _ U L
  obtain ⟨μ,hμ,huniq⟩ :=
    (P202.CompactOrientation.ordinaryFundamentalClass ℤ V.rank X A o hX).2
  refine ⟨μ,⟨hμ,?_⟩,fun y hy => huniq y hy.1⟩
  have h : (H V.rank).map (zeroMap V) =
      (H V.rank).map (supportMap (Set.subset_univ (zeros V s)) ≫ sectionPair hs) :=
    (P202.PrismHomotopy.relativeHomology ℤ ℤ (sectionHomotopy hs) _).1
  unfold eulerNumber
  rw [h, Functor.map_comp, ModuleCat.comp_apply, splitClass A o U L _ hμ, map_sum, map_sum]
  exact Finset.sum_congr rfl fun z _ => localEval hs U (L z).toLocalDisk (L z).a

theorem degreeTheorem : degreeType := by
  intro n
  obtain ⟨δ,hδ,h⟩ := diskDegree n
  exact ⟨δ,hδ,fun f a b U ha hb hu => (h f a b U ha hb hu).2⟩

def pathScale (r t : unitInterval) : unitInterval :=
  ⟨(r : ℝ) + (t : ℝ) * (1-r), by
    have a := r.property.1
    have b := r.property.2
    have c := t.property.1
    have d := t.property.2
    constructor <;> nlinarith⟩

def shrink (f : SectionMap n) (hf : ∀ x : D n, x.val ≠ 0 → f.map x ≠ (0 : E n))
    (r : unitInterval) (hr : 0 < (r : ℝ)) :
    SectionMap n where
  map := TopCat.ofHom ⟨fun x => f.map (scale r x),
    f.map.hom.continuous.comp (scale_cont.comp (continuous_const.prodMk continuous_id))⟩
  mapsTo := fun _ hx => hf _ (smul_ne_zero hr.ne' ((intoLocal n).mapsTo hx))

def expandHomotopy (f : SectionMap n) (hf : ∀ x : D n, x.val ≠ 0 → f.map x ≠ (0 : E n))
    (r : unitInterval) (hr : 0 < (r : ℝ)) :
    PairHomotopy (shrink f hf r hr) f where
  homotopy := {
    toFun := fun p => f.map (scale (pathScale r p.1) p.2)
    continuous_toFun := f.map.hom.continuous.comp (scale_cont.comp
      (((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
        continuous_const)).subtype_mk _).prodMk continuous_snd))
    map_zero_left := by
      intro x
      have e : pathScale r 0 = r := Subtype.ext (by simp [pathScale])
      rw [e]
      rfl
    map_one_left := by
      intro x
      have e : pathScale r 1 = 1 := Subtype.ext (by simp [pathScale])
      rw [e, scale_one] }
  preserves := by
    intro t x
    have h : 0 < (pathScale r t : ℝ) :=
      add_pos_of_pos_of_nonneg hr (mul_nonneg t.property.1 (sub_nonneg.mpr r.property.2))
    exact hf _ (smul_ne_zero h.ne' ((intoLocal n).mapsTo x.property))

def atDisk (f : SectionMap n) (x : D n) : E n := f.map x

def closeHomotopy (f : SectionMap n) (T : E n ≃L[ℝ] E n)
    (h : ∀ x : (diskPair n).subspace, ‖atDisk f x.val - T x.val.val‖ < ‖T x.val.val‖) :
    PairHomotopy (intoLocal n ≫ induced T) f where
  homotopy := {
    toFun := fun p => T p.2.val + (p.1 : ℝ) • (atDisk f p.2 - T p.2.val)
    continuous_toFun := by
      have a : Continuous (fun p : unitInterval × D n => T p.2.val) :=
        T.continuous.comp (continuous_subtype_val.comp continuous_snd)
      have b : Continuous (fun p : unitInterval × D n => atDisk f p.2) :=
        f.map.hom.continuous.comp continuous_snd
      exact a.add ((continuous_subtype_val.comp continuous_fst).smul (b.sub a))
    map_zero_left := by intro x; simp; rfl
    map_one_left := by intro x; simp [atDisk]; rfl }
  preserves := by
    intro t x e
    let y := T x.val.val
    let d := atDisk f x.val - y
    change y + (t : ℝ) • d = 0 at e
    have he : ‖(t : ℝ) • d‖ = ‖y‖ := by rw [eq_neg_of_add_eq_zero_right e, norm_neg]
    have hb : ‖(t : ℝ) • d‖ ≤ ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
    exact (h x).not_ge (he ▸ hb : ‖y‖ ≤ ‖d‖)

theorem transverseTheorem : transverseType := by
  intro n f a b U ha hb hu g hg h0 hn T hT
  obtain ⟨R,hR,he⟩ := estimate g h0 T hT
  refine ⟨⟨R,hR,he⟩,?_⟩
  intro σ τ hσ hτ
  let r : unitInterval := ⟨min R 1, (lt_min hR zero_lt_one).le, min_le_right _ _⟩
  have hr : 0 < (r : ℝ) := lt_min hR zero_lt_one
  have hf : ∀ x : D n, x.val ≠ 0 → f.map x ≠ (0 : E n) := by
    intro x hx
    rw [← hg]
    exact hn x hx
  have close : ∀ x : (diskPair n).subspace,
      ‖atDisk (shrink f hf r hr) x.val - T x.val.val‖ < ‖T x.val.val‖ := by
    intro x
    let y := x.val.val
    have hy : ‖y‖ = 1 := x.property
    have hnz : y ≠ 0 := (intoLocal n).mapsTo x.property
    have e := he ((r : ℝ) • y) (smul_ne_zero hr.ne' hnz) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hy, mul_one]
      exact min_le_left _ _)
    change ‖atDisk f (scale r x.val) - T y‖ < ‖T y‖
    unfold atDisk
    rw [← hg]
    change ‖g ((r : ℝ) • y) - T y‖ < ‖T y‖
    refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (T ((r : ℝ) • y)) _) ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at e
    rw [map_smul, show (r : ℝ) • T y - T y = ((r : ℝ)-1) • T y by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr r.property.2)]
    linarith
  have e : (H n).map f = (H n).map (intoLocal n ≫ induced T) :=
    ((P202.PrismHomotopy.relativeHomology ℤ ℤ (expandHomotopy f hf r hr) _).1).symm.trans
      ((P202.PrismHomotopy.relativeHomology ℤ ℤ (closeHomotopy _ T close) _).1).symm
  obtain ⟨_,_,hd⟩ := diskDegree n
  apply ((hd f a b U ha hb hu).1 _).mpr
  rw [e, Functor.map_comp, ModuleCat.comp_apply]
  exact DLinearSign.action ℤ n _ _ _ _ T σ τ _ _ hσ hτ


open private localIso signs from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree

lemma orientationSign (a : (H n).obj (diskPair n)) (ha : Gen a) :
    ∃ σ : ℤˣ, Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E n)) σ
      ((H n).map (intoLocal n) a) := by
  let b := ContinuousLinearEquiv.refl ℝ (E n)
  obtain ⟨y,⟨hy,hy'⟩,_⟩ := DLinearSign.generators ℤ n (E n) b 1
  let := localIso n
  have h : Gen ((H n).map (intoLocal n) a) := by
    have h := (asIso ((H n).map (intoLocal n))).toLinearEquiv.bijective.comp ha
    change Function.Bijective (fun k : ℤ => (H n).map (intoLocal n) (k • a)) at h
    simpa only [map_zsmul] using h
  have gy : Gen y := by
    unfold IsGenerator at hy'
    unfold Gen
    convert hy' using 1
    funext k
    exact (int_smul_eq_zsmul _ k y).symm
  obtain ⟨k,hk⟩ := gy.2 ((H n).map (intoLocal n) a)
  rcases signs h gy hk.symm with ⟨_,e⟩ | ⟨_,e⟩
  · exact ⟨1,e.symm ▸ hy⟩
  · refine ⟨-1,?_⟩
    rw [e,DLinearSign.oriented_eq ℤ b 1 hy]
    simpa only [Units.val_neg,Units.val_one,one_smul,neg_one_zsmul] using
      DLinearSign.oriented ℤ b (-1)

theorem transverseDisk {X : Type} [TopologicalSpace X] {V : VBundle ℝ X}
    {s : ∀ x, V.E x} {o : LocalChoice ℤ V.rank X} {U : Class V} {z : zeros V s}
    (L : OrientedDisk o U z) (g : E V.rank → E V.rank)
    (hg : ∀ y : D V.rank, g y.val = L.f.map y) (T : E V.rank ≃L[ℝ] E V.rank)
    (hT : HasFDerivAt g T.toContinuousLinearMap 0) :
    ∃ σ τ : ℤˣ,
      Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E V.rank)) σ ((H V.rank).map (intoLocal V.rank) L.a) ∧
      Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E V.rank)) τ ((H V.rank).map (intoLocal V.rank) L.b) ∧
      value L.f (fiberClass U L.toLocalDisk) L.a = σ.val * τ.val * sign T := by
  have he (y : D V.rank) : g y.val = 0 ↔ L.i.map y ∈ zeros V s := by
    rw [hg, ← (L.frame y).injective.eq_iff, L.coords, map_zero]
    rfl
  have h0 : g 0 = 0 := (he (center _)).mpr (by rw [L.atCenter]; exact z.property)
  have hn (y : D V.rank) (hy : y.val ≠ 0) : g y.val ≠ 0 :=
    fun e => hy (congrArg Subtype.val (L.isolated y ((he y).mp e)))
  obtain ⟨σ,hσ⟩ := orientationSign _ L.ha
  obtain ⟨τ,hτ⟩ := orientationSign _ L.hb
  exact ⟨σ,τ,hσ,hτ,(transverseTheorem _ _ _ _ _ L.ha L.hb L.target g hg h0 hn T hT).2 σ τ hσ hτ⟩


section
variable {X : Type} [TopologicalSpace X] {V : VBundle ℝ X} {s : ∀ x, V.E x}
  {z : zeros V s} (L : LocalDisk V s z)

/-- The central trivialization, with the universe lift used by the Thom interface. -/
def centerFrame : punctured V.rank ⟶ ThomSpec.fiberPair V (L.i.map (center _)) where
  map := TopCat.ofHom ⟨fun v => ULift.up (L.frame (center _) v),
    continuous_uliftUp.comp (L.frame (center _)).continuous⟩
  mapsTo := fun _ h e => h ((L.frame (center _)).injective (e.trans (map_zero _).symm))

lemma target_of_oriented {U : Class V} {u : ∀ x, ThomSpec.orientationFiber V x}
    (hU : ThomSpec.oriented V ℤ u U) (b : (H V.rank).obj (diskPair V.rank))
    (hb : (H V.rank).map (centerFrame L) ((H V.rank).map (intoLocal V.rank) b) =
      u (L.i.map (center _))) :
    Chains.relativePairing_value ℤ ℤ _ _ (fiberClass U L)
      ((H V.rank).map (intoLocal V.rank) b) = 1 := by
  let x := L.i.map (center _)
  have e : inclusion L = centerFrame L ≫ ThomSpec.fiberIn V x := by
    apply PairMap.ext
    rfl
  unfold fiberClass
  rw [e,op_comp,Functor.map_comp,ModuleCat.comp_apply]
  have ht := (hU x).2
  rw [← hb] at ht
  exact (P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℤ ℤ
    (relativeMap (ordinaryFunctor ℤ ℤ) (centerFrame L)) LinearMap.id (V.rank : ℤ)
    ((relativeCohomologyFunctor ℤ ℤ V.rank).map (ThomSpec.fiberIn V x).op U)
    ((H V.rank).map (intoLocal V.rank) b)).trans ht

end

section Geometry
open Topology P202.LocalOrientation
variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Compress Euclidean space into a chart inside the prescribed neighborhood. -/
lemma patch (A : Manifold n X) (x : X) (W : Set X) (ho : IsOpen W) (hx : x ∈ W) :
    ∃ f : C(E n,X), IsOpenEmbedding f ∧ f 0 = x ∧ ∀ y, f y ∈ W := by
  obtain ⟨c,_,hc⟩ := A.covers x
  let e := c.trans (coordinateEuclideanHomeomorph n).toOpenPartialHomeomorph
  have he : x ∈ e.source := ⟨hc,Set.mem_univ _⟩
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.symm.isOpen_inter_preimage ho
  have h : e x ∈ e.target ∩ e.symm ⁻¹' W :=
    ⟨e.map_source he,by simpa only [Set.mem_preimage,e.left_inv he] using hx⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hV _ h
  let b : OpenPartialHomeomorph (E n) (E n) := OpenPartialHomeomorph.univBall (e x) r
  have hb (y : E n) : y ∈ b.source := by simp [b]
  have hh (y : E n) : b y ∈ e.target ∩ e.symm ⁻¹' W := by
    apply hs
    rw [← OpenPartialHomeomorph.univBall_target (e x) hr]
    exact b.map_source (hb y)
  have hf := (b.trans e.symm).isOpenEmbedding
    (Set.eq_univ_of_forall (fun y => ⟨hb y,(hh y).1⟩))
  refine ⟨⟨_,hf.continuous⟩,hf,?_,fun y => (hh y).2⟩
  change e.symm (b 0) = x
  simp [b,e.left_inv he]

lemma diskIso [T2Space X] (f : C(E n,X)) (hf : IsOpenEmbedding f)
    (x : X) (h : f 0 = x) (i : diskPair n ⟶ localPair X x)
    (hi : ∀ y : D n, i.map y = f y.val) : IsIso ((H n).map i) := by
  subst x
  have := P202.RelativeFundamentalClass.EmbeddingLocal.localMap_openEmbedding_isIso
    ℤ f hf 0 (n : ℤ)
  have := localIso n
  have he : i = intoLocal n ≫ P202Specs.RelativeFundamentalClass.EmbeddingLocal.localMap
      f hf.injective 0 := by
    apply PairMap.ext
    ext y
    exact hi y
  rw [he,Functor.map_comp]
  infer_instance

variable {V : VBundle ℝ X} {s : ∀ x, V.E x} {z : zeros V s}
/-- Restrict a chart to a closed disk inside one bundle chart, avoiding all other zeros. -/
lemma makeDisk (A : Manifold V.rank X) (hs : Continuous (fun x => (⟨x,s x⟩ : V.Total)))
    [Fintype (zeros V s)] (z : zeros V s) (W : Set X) (ho : IsOpen W) (hz : z.val ∈ W) :
    ∃ L : LocalDisk V s z, Function.Injective L.i.map ∧
      (∀ y : D V.rank, L.i.map y ∈ W) ∧ IsIso ((H V.rank).map (L.i ≫ pointMap z.property)) := by
  let := A.hausdorff
  let e := BOrientation.center V z.val
  let := e.property
  let S := zeros V s \ {z.val}
  have hS : IsOpen Sᶜ := ((Set.toFinite (zeros V s)).sdiff).isClosed.isOpen_compl
  obtain ⟨f,hf,h0,h⟩ := patch A z.val (W ∩ e.val.baseSet ∩ Sᶜ)
    ((ho.inter e.val.open_baseSet).inter hS)
    ⟨⟨hz,BOrientation.mem V _⟩,fun he => he.2 rfl⟩
  have isolated (y : D V.rank) (hy : f y.val ∈ zeros V s) : y = center _ := by
    apply Subtype.ext
    apply hf.injective
    exact (show f y.val = z.val from by by_contra hn; exact (h y.val).2 ⟨hy,hn⟩).trans h0.symm
  let i : diskPair V.rank ⟶ supportedPair X (zeros V s) :=
    ⟨TopCat.ofHom ⟨fun y => f y.val,f.continuous.comp continuous_subtype_val⟩,by
      intro y hy he
      exact (intoLocal V.rank).mapsTo hy (congrArg Subtype.val (isolated y he))⟩
  let a := fun y : D V.rank => BOrientationSpec.frame V e (f y.val) (h y.val).1.2
  have hc : Continuous (fun p : D V.rank × E V.rank =>
      (⟨f p.1.val,a p.1 p.2⟩ : V.Total)) := by
    have g := e.val.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((i.map.hom.continuous.comp continuous_fst).prodMk
        ((BOrientationSpec.model V).continuous.comp continuous_snd))
      (fun p => e.val.mem_target.mpr (h p.1.val).1.2)
    exact g.congr fun p => e.val.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ (h p.1.val).1.2 _
  let v := fun y : D V.rank => (a y).symm (s (f y.val))
  have hv : Continuous v :=
    (BOrientationSpec.model V).symm.continuous.comp
      (e.val.continuousOn.comp_continuous (hs.comp i.map.hom.continuous)
        (fun y => e.val.mem_source.mpr (h y.val).1.2)).snd
  let l : SectionMap V.rank := ⟨TopCat.ofHom ⟨v,hv⟩,by
    intro y hy he
    have hy' : f y.val ∈ zeros V s := by
      change s (f y.val) = 0
      exact (a y).symm.injective (he.trans (map_zero _).symm)
    exact (intoLocal V.rank).mapsTo hy (congrArg Subtype.val (isolated y hy'))⟩
  exact ⟨⟨i,h0,isolated,a,hc,l,fun y => (a y).apply_symm_apply _⟩,
    fun _ _ eq => Subtype.ext (hf.injective eq),fun y => (h y.val).1.1,
    diskIso f hf _ h0 _ (fun _ => rfl)⟩
end Geometry

section Dispatch
variable {X : Type} [TopologicalSpace X] {V : VBundle ℝ X} {s : ∀ x, V.E x}
  {z : zeros V s}

def frameIso (L : LocalDisk V s z) : punctured V.rank ≅ ThomSpec.fiberPair V (L.i.map (center _)) where
  hom := centerFrame L
  inv := {
    map := TopCat.ofHom ⟨fun v => (L.frame (center _)).symm v.down,
      (L.frame (center _)).symm.continuous.comp continuous_uliftDown⟩
    mapsTo := fun _ h eq => h ((L.frame (center _)).symm.injective (eq.trans (map_zero _).symm)) }
  hom_inv_id := by
    apply PairMap.ext
    ext y
    exact (L.frame (center _)).symm_apply_apply y
  inv_hom_id := by
    apply PairMap.ext
    ext y
    exact congrArg ULift.up ((L.frame (center _)).apply_symm_apply y.down)

def UnitFibers (V : VBundle ℝ X) (U : Class V) : Prop :=
  ∀ x, ∃ y : ThomSpec.orientationFiber V x,
    Chains.relativePairing_value ℤ ℤ _ _
      ((relativeCohomologyFunctor ℤ ℤ V.rank).map (ThomSpec.fiberIn V x).op U) y = 1

/-- A functional attaining one on a cyclic group takes a generator to a unit. -/
lemma getTarget (U : Class V) (hU : UnitFibers V U) (L : LocalDisk V s z)
    (a : (H V.rank).obj (diskPair V.rank)) (ha : Gen a) :
    ∃ b : (H V.rank).obj (diskPair V.rank), Gen b ∧
      Chains.relativePairing_value ℤ ℤ _ _ (fiberClass U L)
        ((H V.rank).map (intoLocal V.rank) b) = 1 := by
  have := localIso V.rank
  let x := L.i.map (center _)
  let e := (asIso ((H V.rank).map (intoLocal V.rank)) ≪≫ (H V.rank).mapIso (frameIso L)).toLinearEquiv
  obtain ⟨y,hy⟩ := hU x
  obtain ⟨k,hk⟩ := ha.2 (e.symm y)
  have eq : inclusion L = centerFrame L ≫ ThomSpec.fiberIn V x := PairMap.ext _ _ rfl
  let p := (Chains.relativePairing_value ℤ ℤ _ _ (fiberClass U L)).comp
    ((H V.rank).map (intoLocal V.rank)).hom
  have hp : p (k • a) = 1 := by
    change Chains.relativePairing_value ℤ ℤ _ _ (fiberClass U L)
      ((H V.rank).map (intoLocal V.rank) (k • a)) = 1
    unfold fiberClass
    rw [eq,op_comp,Functor.map_comp,ModuleCat.comp_apply]
    refine (P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℤ ℤ
      (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (centerFrame L)) LinearMap.id
      (V.rank : ℤ) ((relativeCohomologyFunctor ℤ ℤ V.rank).map (ThomSpec.fiberIn V x).op U)
      ((H V.rank).map (intoLocal V.rank) (k • a))).trans ?_
    change Chains.relativePairing_value ℤ ℤ _ _
      ((relativeCohomologyFunctor ℤ ℤ V.rank).map (ThomSpec.fiberIn V x).op U) (e (k • a)) = 1
    change k • a = e.symm y at hk
    rw [hk,e.apply_symm_apply,hy]
  refine ⟨_,?_,hp⟩
  rw [map_zsmul,smul_eq_mul] at hp
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hp with rfl | rfl
  · simpa using ha
  · rw [neg_one_zsmul]
    unfold Gen
    convert (Equiv.neg _).bijective.comp ha using 1
    funext k
    exact zsmul_neg a k

lemma finishFormula (U : Class V) (hU : UnitFibers V U) (c : EulerSpec.ordinary ℤ X V.rank)
    (C : relativeCohomology ℤ ℤ (supportedPair X Set.univ) V.rank) (hc : Realizes c C)
    (hp : ∀ g : SupportedGroup ℤ X Set.univ V.rank,
      Chains.relativePairing_value ℤ ℤ _ _ C g = eulerNumber V U g) : Formula V U c := by
  refine ⟨C,hc,hp,?_⟩
  intro A o hX s hs _
  constructor
  · intro z W ho hz
    obtain ⟨L,hi,hw,he⟩ := makeDisk A hs z W ho hz
    let e := (asIso ((H V.rank).map (L.i ≫ pointMap z.property))).toLinearEquiv
    let a := e.symm (o.val z.val)
    have ha : Gen a := by
      have gy : Gen (o.val z.val) := by
        unfold Gen
        have gy := o.property.1 z.val
        unfold IsGenerator at gy
        convert gy using 1
        funext k
        exact (int_smul_eq_zsmul _ k (o.val z.val)).symm
      have h := e.symm.bijective.comp gy
      change Function.Bijective (fun k : ℤ => e.symm (k • o.val z.val)) at h
      simpa only [map_zsmul] using h
    obtain ⟨b,hb,ht⟩ := getTarget U hU L a ha
    exact ⟨⟨L,a,b,ha,hb,e.apply_symm_apply _,ht⟩,hi,hw⟩
  · intro L
    simp only [hp]
    exact sumTheorem V A o hX s hs U L
end Dispatch

section Ordinary
open LocalSystems ThomClass
open BundleOrientationSpec (constLine cycleValue coords)
open Top03Specs.LocalSingular (postcompose vertex)
open BundleOrientation (project coords_project)
open P202Specs.SingularChains (Simplex)
attribute [-instance] AddCommGroup.toIntModule
abbrev ZC (P : Pair.{0}) (n : ℕ) := ThomSpec.cycles ℤ P (constLine ℤ P.space) n
abbrev ZZ := ModuleCat.of ℤ ℤ
variable {P Q : Pair.{0}} {n : ℕ}

def pullCycle (f : P ⟶ Q) {K : System.{0,0,0} ℤ Q.space}
    (t : pullback f.map K ⟶ constLine ℤ P.space) (a : ThomSpec.cycles ℤ Q K n) : ZC P n :=
  ⟨relativePull f (K := K) (L := constLine ℤ P.space) t n a.val, by
    apply LinearMap.mem_ker.mpr
    rw [(((Compare.pairs P (constLine ℤ P.space) n).2 (B := K) f).2 t).1,
      LinearMap.mem_ker.mp a.property,map_zero]⟩

/-- Read a constant-system cocycle as a functional on ordinary relative chains. -/
def coc (a : ZC P n) : ((relativeCochains ℤ ℤ P).sc (n : ℤ)).g.hom.ker :=
  ⟨functional P ZZ n a.val, by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    change functional P ZZ n a.val ((ordinary ℤ ℤ P).d _ n z) = 0
    have eq : (ComplexShape.down ℤ).prev (n : ℤ) = ((n+1 : ℕ) : ℤ) :=
      (ComplexShape.down ℤ).prev_eq' (by simp)
    revert z
    change ∀ z : (ordinary ℤ ℤ P).X ((ComplexShape.down ℤ).prev (n : ℤ)),
      functional P ZZ n a.val ((ordinary ℤ ℤ P).d _ n z) = 0
    rw [eq]
    intro z
    rw [← functional_d,LinearMap.mem_ker.mp a.property]
    exact congrArg (fun b : (relativeCochains ℤ ZZ P).X (n+1 : ℕ) => (show chainAt P (n+1) →ₗ[ℤ] ZZ from b) z) (map_zero
      ((((Compare.constants ZZ (n+1)).2.1 P).2.choose).trans
        (quotientCochainsEquiv ℤ ZZ P (n+1)).symm))⟩

def ordinaryClass (a : ZC P n) : relativeCohomology ℤ ℤ P n :=
  (cohomologyQuotientEquiv ℤ (relativeCochains ℤ ℤ P) n).symm (Submodule.Quotient.mk (coc a))

lemma readCoc (a : ZC P n) (s : Simplex P.space n) :
    quotientCochainsEquiv ℤ ℤ P n (coc a).val
      (Submodule.Quotient.mk (Finsupp.single s 1)) = a.val.val s := by
  change functional P ZZ n a.val ((coords P n).symm _) = _
  rw [← coords_project,LinearEquiv.symm_apply_apply,functional_single]

lemma evalPush (f : P ⟶ Q) (a : ZC Q n) (z : kerAt P n) :
    Chains.relativePairing_value ℤ ℤ _ _ (ordinaryClass a)
      ((H n).map f (cycleValue (ordinary ℤ ℤ P) n z)) =
      functional Q ZZ n a.val ((chainPush f).f n z.val) := by
  change Chains.relativePairing_value ℤ ℤ _ _ (ordinaryClass a)
    (HomologicalComplex.homologyMap (chainPush f) _ _) = _
  rw [kerMap_class]
  exact value_formula Q ZZ n (coc a) (kerMap (chainPush f) _ z)

lemma changeValue (f : P ⟶ Q) (a : ZC Q n) (M : ModuleCat.{0} ℤ)
    (b : constC P M n) (l : M →ₗ[ℤ] ZZ)
    (h : ∀ s : Simplex P.space n, a.val.val (postcompose f.map s) = l (b.val s))
    (z : chainAt P n) :
    functional Q ZZ n a.val ((chainPush f).f n z) = l (functional P M n b z) := by
  suffices (functional Q ZZ n a.val).comp ((chainPush f).f n).hom =
      l.comp (functional P M n b) from DFunLike.congr_fun this z
  apply functional_ext
  intro s
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  change functional Q ZZ n a.val ((chainPush f).f n _) = _
  rw [push_single,functional_single,functional_single,h]

variable {X : Type} [TopologicalSpace X] {V : VBundle ℝ X}
def baseId (X : Type) [TopologicalSpace X] : supportedPair X Set.univ ⟶ EulerSpec.base X :=
  ⟨𝟙 _,fun _ h => (h (Set.mem_univ _)).elim⟩

/-- Agreement on simplices along the zero section gives agreement on every homology class. -/
lemma realizeEuler (a : ZC (ThomSpec.punctured V) V.rank)
    (b : ZC (EulerSpec.base X) V.rank)
    (h : ∀ s, a.val.val (postcompose (zeroMap V).map s) = b.val.val s) :
    ∃ C, Realizes (Submodule.Quotient.mk b) C ∧
      ∀ g : SupportedGroup ℤ X Set.univ V.rank,
        Chains.relativePairing_value ℤ ℤ _ _ C g = eulerNumber V (ordinaryClass a) g := by
  let d := pullCycle (baseId X) (K := constLine ℤ X) (𝟙 _) b
  refine ⟨ordinaryClass d,⟨b,coc d,rfl,rfl,readCoc d⟩,?_⟩
  intro g
  obtain ⟨z,rfl⟩ := cycleValue_surj (ordinary ℤ ℤ (supportedPair X Set.univ)) V.rank g
  unfold eulerNumber
  rw [evalPush,changeValue (zeroMap V) a ZZ d.val LinearMap.id h]
  exact value_formula _ ZZ _ (coc d) z
end Ordinary

section ZeroRank
open ThomClass
open BundleOrientationSpec (constLine cycleValue)
open P202Specs.SingularChains (Simplex simplexEquiv)
open Top03Specs.LocalSingular (postcompose vertex)
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type} [TopologicalSpace X]

lemma pointCycle {P : Pair.{0}} {n : ℕ} (h : n = 0) (s : Simplex P.space n) :
    BundleOrientation.project P (Finsupp.single s 1) ∈ kerAt P n := by
  subst n
  apply LinearMap.mem_ker.mpr
  have := ModuleCat.subsingleton_of_isZero
    (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P (0-1) (by decide)).1
  change (ordinary ℤ ℤ P).d 0 ((ComplexShape.down ℤ).next 0) _ = 0
  rw [show (ComplexShape.down ℤ).next 0 = 0 - 1 from (ComplexShape.down ℤ).next_eq' (by simp)]
  exact Subsingleton.elim _ _

lemma signedRep (t : constLine ℤ X ≅ constLine ℤ X) (c : EulerSpec.ordinary ℤ X 0)
    (hc : ∃ b : ZC (EulerSpec.base X) 0, Submodule.Quotient.mk b = c ∧
      ∀ s, b.val.val s = t.hom.app ⟨vertex s 0⟩ (1 : ℤ))
    {n : ℕ} (h : n = 0) :
    ∃ b : ZC (EulerSpec.base X) n, Submodule.Quotient.mk b = (h.symm ▸ c : EulerSpec.ordinary ℤ X n) ∧
      ∀ s, b.val.val s = t.hom.app ⟨vertex s 0⟩ (1 : ℤ) := by
  subst n
  exact hc

/-- The point cycle scaled by the inverse orientation evaluates to one. -/
lemma zeroFibers (V : VBundle ℝ X) (h : V.rank = 0)
    (t : constLine ℤ X ≅ constLine ℤ X) (a : ZC (ThomSpec.punctured V) V.rank)
    (ha : ∀ s, a.val.val s = t.hom.app ⟨(vertex s 0).1⟩ (1 : ℤ)) :
    UnitFibers V (ordinaryClass a) := by
  intro x
  let P := ThomSpec.fiberPair V x
  let f := ThomSpec.fiberIn V x
  let s := (simplexEquiv P.space V.rank).symm (ContinuousMap.const _ (ULift.up (0 : V.E x)))
  let z : kerAt P V.rank := ⟨_,pointCycle (P := P) h s⟩
  let y := cycleValue (ordinary ℤ ℤ P) V.rank z
  let e : ℤ ≃ₗ[ℤ] ℤ := (t.app ⟨x⟩).toLinearEquiv
  let L := Chains.relativePairing_value ℤ ℤ _ _
    ((relativeCohomologyFunctor ℤ ℤ V.rank).map f.op (ordinaryClass a))
  have hy : L y = e 1 := by
    refine (P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℤ ℤ
      (chainPush f) LinearMap.id (V.rank : ℤ) (ordinaryClass a) y).trans ?_
    change Chains.relativePairing_value ℤ ℤ _ _ (ordinaryClass a)
      ((H V.rank).map f (cycleValue (ordinary ℤ ℤ P) V.rank z)) = _
    rw [evalPush]
    change functional _ ZZ _ a.val ((chainPush f).f V.rank (BundleOrientation.project P
      (Finsupp.single s 1))) = _
    rw [push_single,functional_single,ha]
    rfl
  refine ⟨e.symm 1 • y,?_⟩
  change L (e.symm 1 • y) = 1
  rw [map_zsmul,hy,← map_zsmul]
  simp

theorem zeroTheorem : zeroType := by
  intro X _ V h t
  obtain ⟨b,hb,hs⟩ := signedRep t (EulerSpec.signedEuler V ℤ h t)
    (((Euler.zero V h ℤ).2 t).2) h
  let p : ThomSpec.punctured V ⟶ EulerSpec.base X :=
    ⟨ThomSpec.projection V,fun _ hy => by
      rw [(ThomClass.zero V h).1] at hy
      exact hy.elim⟩
  let a := pullCycle p (K := constLine ℤ X) (𝟙 _) b
  have ha (s) : a.val.val s = t.hom.app ⟨(vertex s 0).1⟩ (1 : ℤ) :=
    hs (postcompose p.map s)
  refine ⟨ordinaryClass a,coc a,rfl,fun s => (readCoc a s).trans (ha s),?_⟩
  obtain ⟨C,hC,hp⟩ := realizeEuler (V := V) a b
    (fun s => (ha _).trans (hs s).symm)
  rw [← hb]
  exact finishFormula _ (zeroFibers V h t a ha) _ C hC hp
end ZeroRank

section PositiveRank
open ThomClass ThomClassSpec LocalSystems
open BundleOrientationSpec (constLine cycleValue image)
open EulerSpec (collapse scalarMap)
open Top03Specs.LocalSingular (postcompose vertex)
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type} [TopologicalSpace X] (V : VBundle ℝ X)
  (O : BOrientationSpec.Orientation V) (t : constLine ℤ X ≅ O.system)

/-- Collapse scalar extension and use the inverse of the chosen orientation on each fiber. -/
def toIntegers : coeff V O ⟶ constLine ℤ (ThomSpec.punctured V).space :=
  Functor.whiskerLeft (FundamentalGroupoid.map (ThomSpec.projection V).hom)
    (Functor.whiskerLeft O.system collapse.hom ≫ t.inv)

def untwist (a : ThomSumSpec.Z V O) : ZC (ThomSpec.punctured V) V.rank :=
  pullCycle (𝟙 _) (K := coeff V O)
    ((Compare.unitIso (X := (ThomSpec.punctured V).space) (coeff V O)).inv ≫ toIntegers V O t) a

def chosen (e : ThomClassSpec.Lift V) (x : X) : ThomSpec.orientationFiber V x :=
  e x ((O.fiber x).symm (t.hom.app ⟨x⟩ (1 : ℤ)))

/-- The twisted identity functional becomes the dual of the chosen integral generator. -/
lemma normalizedOrdinary (e : ThomClassSpec.Lift V) (a : ThomSumSpec.Z V O)
    (ha : ThomClassSpec.normalized V O e (Submodule.Quotient.mk a)) :
    ThomSpec.oriented V ℤ (chosen V O t e) (ordinaryClass (untwist V O t a)) := by
  intro x
  constructor
  · let g : ℤ ≃ₗ[ℤ] ThomSpec.orientationFiber V x :=
      ((t.app ⟨x⟩).toLinearEquiv.trans (O.fiber x).symm).trans (e x)
    exact BundleOrientation.generates g
  let P := ThomSpec.fiberPair V x
  let f := ThomSpec.fiberIn V x
  let m := O.system.obj ⟨x⟩
  let l : Mx V O x →ₗ[ℤ] ZZ := (t.inv.app ⟨x⟩).hom.comp (collapse.hom.app m).hom
  have he := (fiberTest_iff V O e x a.val).mp ((normalized_iff V O e a).mp ha x)
  refine (P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℤ ℤ
    (chainPush f) LinearMap.id (V.rank : ℤ) (ordinaryClass (untwist V O t a))
    (chosen V O t e x)).trans ?_
  change Chains.relativePairing_value ℤ ℤ _ _ (ordinaryClass (untwist V O t a))
    ((H V.rank).map f (chosen V O t e x)) = 1
  obtain ⟨z,hz⟩ := cycleValue_surj (ordinary ℤ ℤ P) V.rank (chosen V O t e x)
  rw [← hz,evalPush,changeValue f _ (Mx V O x) (readFiber V O x V.rank a.val) l
    (fun _ => rfl),he,hz]
  unfold chosen
  rw [LinearEquiv.symm_apply_apply]
  change t.inv.app ⟨x⟩ (collapse.hom.app m (scalarMap ℤ m
    (O.fiber x ((O.fiber x).symm (t.hom.app ⟨x⟩ (1 : ℤ)))))) = (1 : ℤ)
  rw [LinearEquiv.apply_symm_apply,EulerLaws.scalarInv]
  have h : ∀ y : m, collapse.hom.app m (collapse.inv.app m y) = y :=
    Iso.inv_hom_id_apply (collapse.app m)
  rw [h]
  exact Iso.hom_inv_id_apply (t.app ⟨x⟩) (1 : ℤ)

theorem positiveTheorem : positiveType := by
  intro X _ V O h t
  obtain ⟨a,ha⟩ := EulerLaws.thomRep V O h
  have hn := EulerLaws.canon V O ha
  have hu := normalizedOrdinary V O t _ a hn
  refine ⟨canonicalLift V,ordinaryClass (untwist V O t a),
    fun x => (BundleOrientation.bridge V x).1.choose_spec,hu,?_⟩
  obtain ⟨b,hb,eb⟩ := EulerLaws.restrictRep Euler.restriction V O h a hn
  obtain ⟨d,hd,ed⟩ := (Euler.images V O ℤ h).2 t b hb
  have he (s) : (untwist V O t a).val.val (postcompose (zeroMap V).map s) = d.val.val s := by
    rw [ed,eb]
    rfl
  obtain ⟨C,hC,hp⟩ := realizeEuler (V := V) (untwist V O t a) d he
  rw [← hd]
  exact finishFormula _ (fun x => ⟨_,(hu x).2⟩) _ C hC hp
end PositiveRank
end JointTopology.Indices
