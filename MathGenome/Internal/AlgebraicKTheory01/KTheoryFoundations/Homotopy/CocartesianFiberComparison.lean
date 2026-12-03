import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedIntervalProjection
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenB
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CocartesianFiberComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Batteries.Tactic.OpenPrivate

/-! Classifying spaces of strict fibers of cocartesian projections. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial Topology

universe u

namespace KTheoryFoundations.CocartesianFiberComparison

set_option backward.isDefEq.respectTransparency false

section HomotopyInverses

open P202Specs.Topology (HasHomotopyInverse)
open P202.Topology (homotopyInverse_comp homotopyInverse_of_homotopic)

theorem homotopyInverse_cancel_after {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (hg : HasHomotopyInverse g)
    (hgf : HasHomotopyInverse (g.comp f)) : HasHomotopyInverse f := by
  obtain ⟨r, hl, hr⟩ := hg
  have hh : (r.comp (g.comp f)).Homotopic f := by
    simpa only [← ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hl.comp (ContinuousMap.Homotopic.refl f)
  exact homotopyInverse_of_homotopic hh.symm (homotopyInverse_comp _ _ hgf ⟨g, hr, hl⟩)

theorem homotopyInverse_cancel_before {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (hf : HasHomotopyInverse f)
    (hgf : HasHomotopyInverse (g.comp f)) : HasHomotopyInverse g := by
  obtain ⟨r, hl, hr⟩ := hf
  have hh : ((g.comp f).comp r).Homotopic g := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
      (ContinuousMap.Homotopic.refl g).comp hr
  exact homotopyInverse_of_homotopic hh.symm (homotopyInverse_comp _ _ ⟨f, hr, hl⟩ hgf)

end HomotopyInverses

section CartesianComparison
open private cartesian_codomain_cast from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedIntervalProjection

open KTheoryFoundations.Specs Functor

variable {W B D : Type u} [SmallCategory W] [SmallCategory B] [SmallCategory D]
variable {p : W ⥤ B} {C C' : B} (f : C ⟶ C')
variable {F : D ⥤ p.Fiber C} {G : D ⥤ p.Fiber C'}
  (R : ∀ b, StructuredArrow b p ⥤ p.Fiber b) (adj : ∀ b, strictFiberToComma p b ⊣ R b)
  (hR : ∀ (b : B) (Z : StructuredArrow b p),
    p.IsStronglyCartesian Z.hom ((adj b).counit.app Z).right)
  (k : F ⋙ Fiber.fiberInclusion ⟶ G ⋙ Fiber.fiberInclusion)
  (hk : ∀ X, p.IsStronglyCartesian f (k.app X))

include hk in
private def cartesianCommaTransformation :
    F ⋙ strictFiberToComma p C ⟶ G ⋙ strictFiberToComma p C' ⋙ StructuredArrow.map f where
  app X := StructuredArrow.homMk (k.app X) (by
    have := hk X
    change eqToHom (F.obj X).property.symm ≫ p.map (k.app X) =
      f ≫ eqToHom (G.obj X).property.symm
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      using congrArg (fun t => eqToHom (F.obj X).property.symm ≫ t)
        (IsHomLift.fac' p f (k.app X)))
  naturality X Y a := StructuredArrow.hom_ext _ _ (k.naturality a)

include hR hk in
/-- A natural family of cartesian lifts identifies its source functor with
base change of its target functor. -/
def cartesianLiftIso : F ≅ G ⋙ fiberBaseChange p R f := by
  let T := G ⋙ strictFiberToComma p C' ⋙ StructuredArrow.map f
  let m := cartesianCommaTransformation f k hk
  let n : F ⟶ T ⋙ R C := whiskerLeft F (adj C).unit ≫ whiskerRight m (R C)
  have hn (X : D) :
      Fiber.fiberInclusion.map (n.app X) ≫ ((adj C).counit.app (T.obj X)).right = k.app X := by
    have h₁ := congrArg StructuredArrow.Hom.right
      ((adj C).counit.naturality (m.app X))
    have h₂ := congrArg StructuredArrow.Hom.right
      ((adj C).left_triangle_components (F.obj X))
    change Fiber.fiberInclusion.map ((R C).map (m.app X)) ≫
      ((adj C).counit.app (T.obj X)).right =
      ((adj C).counit.app ((strictFiberToComma p C).obj (F.obj X))).right ≫ k.app X at h₁
    change Fiber.fiberInclusion.map ((adj C).unit.app (F.obj X)) ≫
        ((adj C).counit.app ((strictFiberToComma p C).obj (F.obj X))).right = 𝟙 _ at h₂
    change (Fiber.fiberInclusion.map ((adj C).unit.app (F.obj X)) ≫
      Fiber.fiberInclusion.map ((R C).map (m.app X))) ≫ _ = _
    rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.id_comp]
  letI (X : D) : IsIso (n.app X) := by
    let a := ((adj C).counit.app (T.obj X)).right
    have ha := hR C (T.obj X)
    change p.IsStronglyCartesian (f ≫ eqToHom (G.obj X).property.symm) a at ha
    have h₁ : p.IsStronglyCartesian f a :=
      cartesian_codomain_cast p
        (G.obj X).property.symm f a ha
    have h₂ := hk X
    let e := IsCartesian.domainUniqueUpToIso p f a (k.app X)
    have he : Fiber.fiberInclusion.map (n.app X) = e.hom :=
      IsCartesian.map_uniq p f a (k.app X) _ (hn X)
    let v : (T ⋙ R C).obj X ⟶ F.obj X := Fiber.homMk p C e.inv
    refine ⟨⟨v, Fiber.hom_ext ?_, Fiber.hom_ext ?_⟩⟩
    · change Fiber.fiberInclusion.map (n.app X) ≫ e.inv = _
      rw [he, e.hom_inv_id]
      rfl
    · change e.inv ≫ Fiber.fiberInclusion.map (n.app X) = _
      rw [he, e.inv_hom_id]
      rfl
  letI := NatIso.isIso_of_isIso_app n
  exact asIso n

end CartesianComparison

section ContractibleBase

open TopologyModelSpec (HomotopyFiber fiberProjection fiberPath)
open P202Specs.Topology (HasHomotopyInverse)
open scoped unitInterval

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def pathFamilyMap {T : Type*} [TopologicalSpace T] (f : C(X, Y)) (y : Y)
    (x : C(T, X)) (P : ∀ t, Path (f (x t)) y)
    (hP : Continuous (fun z : T × I => P z.1 z.2)) : C(T, HomotopyFiber f y) :=
  ⟨fun t => ⟨(x t, (P t).toContinuousMap), (P t).source, (P t).target⟩,
    (x.continuous.prodMk (⟨_, hP⟩ : C(T × I, Y)).curry.continuous).subtype_mk _⟩

private def paddedParameter (s : I) : I :=
  Set.projIcc 0 1 zero_le_one (4 * (s : ℝ) - 1)

private theorem paddedParameter_zero : paddedParameter 0 = 0 := by
  apply Subtype.ext
  norm_num [paddedParameter, Set.projIcc]

private theorem paddedParameter_one : paddedParameter 1 = 1 := by
  apply Subtype.ext
  norm_num [paddedParameter, Set.projIcc]

private theorem paddedParameter_apply {a b : Y} (γ : Path a b) (s : I) :
    γ (paddedParameter s) = ((Path.refl a).trans γ).trans (Path.refl b) s := by
  change γ.extend (4 * (s : ℝ) - 1) = _
  rw [← Path.extend_extends' (((Path.refl a).trans γ).trans (Path.refl b)) s]
  obtain hs | hs := le_total (s : ℝ) (1 / 2)
  · rw [Path.extend_trans_of_le_half _ _ hs]
    obtain ht | ht := le_total (2 * (s : ℝ)) (1 / 2)
    · rw [Path.extend_trans_of_le_half _ _ ht, Path.extend_of_le_zero γ (by linarith)]
      rfl
    · rw [Path.extend_trans_of_half_le _ _ ht]
      congr 1
      ring
  · rw [Path.extend_trans_of_half_le _ _ hs, Path.extend_of_one_le γ (by linarith)]
    rfl

private def contractLeft (f : C(X, Y)) (y : Y)
    (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.const Y y))
    (x : X) (t : I) : Path (f x) (H (t, f x)) where
  toFun s := H (t * s, f x)
  continuous_toFun := H.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

private def contractRight (y : Y)
    (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.const Y y))
    (t : I) : Path (H (t, y)) y :=
  (contractLeft (ContinuousMap.id Y) y H y t).symm

private def contractMiddle (f : C(X, Y)) (y : Y)
    (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.const Y y))
    (p : HomotopyFiber f y) (t : I) : Path (H (t, f p.val.1)) (H (t, y)) where
  toFun s := H (t, p.val.2 s)
  continuous_toFun := H.continuous.comp (by fun_prop)
  source' := by rw [p.property.1]
  target' := by rw [p.property.2]

private theorem continuousPathTrans {T : Type*} [TopologicalSpace T] {a b c : T → Y}
    (p : ∀ t, Path (a t) (b t)) (q : ∀ t, Path (b t) (c t))
    (hp : Continuous (fun z : T × I => p z.1 z.2))
    (hq : Continuous (fun z : T × I => q z.1 z.2)) :
    Continuous (fun z : T × I => ((p z.1).trans (q z.1)) z.2) :=
  Path.trans_continuous_family p hp q hq

/-- Projection from the path homotopy fiber over a contraction point admits a
homotopy inverse. The contraction can move the endpoint during intermediate times. -/
theorem fiberProjection_hasHomotopyInverse (f : C(X, Y)) (y : Y)
    (h : (ContinuousMap.id Y).Homotopic (ContinuousMap.const Y y)) :
    HasHomotopyInverse (fiberProjection f y) := by
  obtain ⟨H⟩ := h
  let P := HomotopyFiber f y
  let left (x : X) : Path (f x) y := (contractLeft f y H x 1).cast rfl (H.apply_one _).symm
  let right : Path y y := (contractRight y H 1).cast (H.apply_one _).symm rfl
  let sectionMap := pathFamilyMap f y (ContinuousMap.id X)
    (fun x => ((left x).trans (Path.refl y)).trans right) (by
      refine continuousPathTrans (fun x => (left x).trans (Path.refl y)) (fun _ => right)
        (continuousPathTrans left (fun _ => Path.refl y) ?_ continuous_const)
        (right.continuous.comp continuous_snd)
      change Continuous (fun z : X × I => H (1 * z.2, f z.1))
      exact H.continuous.comp (by fun_prop))
  have padCont : Continuous paddedParameter :=
    continuous_projIcc.comp (by fun_prop)
  let pad (t : I) (p : P) : Path (f p.val.1) y :=
    { toFun := fun s => p.val.2 (Set.Icc.convexComb s (paddedParameter s) t)
      continuous_toFun := p.val.2.continuous.comp
        (Set.Icc.continuous_convexComb_prod.comp
          (continuous_id.prodMk (padCont.prodMk continuous_const)))
      source' := by simp [paddedParameter_zero, p.property.1]
      target' := by simp [paddedParameter_one, p.property.2] }
  let padMap := pathFamilyMap f y
    ((fiberProjection f y).comp (ContinuousMap.snd : C(I × P, P)))
    (fun z => pad z.1 z.2) (by
      have hp : Continuous (fun z : (I × P) × I => z.1.2.val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      have ha : Continuous (fun z : (I × P) × I =>
          Set.Icc.convexComb z.2 (paddedParameter z.2) z.1.1) :=
        Set.Icc.continuous_convexComb_prod.comp
          (continuous_snd.prodMk ((padCont.comp continuous_snd).prodMk
            (continuous_fst.comp continuous_fst)))
      exact hp.eval ha)
  let Q (z : I × P) : Path (f z.2.val.1) y :=
    ((contractLeft f y H z.2.val.1 z.1).trans (contractMiddle f y H z.2 z.1)).trans
      (contractRight y H z.1)
  let contractMap := pathFamilyMap f y
    ((fiberProjection f y).comp (ContinuousMap.snd : C(I × P, P))) Q (by
      refine continuousPathTrans
        (fun z : I × P => (contractLeft f y H z.2.val.1 z.1).trans (contractMiddle f y H z.2 z.1))
        (fun z => contractRight y H z.1)
        (continuousPathTrans
          (fun z : I × P => contractLeft f y H z.2.val.1 z.1)
          (fun z : I × P => contractMiddle f y H z.2 z.1) ?_ ?_) ?_
      · change Continuous (fun z : (I × P) × I => H (z.1.1 * z.2, f z.1.2.val.1))
        exact H.continuous.comp (((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
          (f.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_fst)))))
      · change Continuous (fun z : (I × P) × I => H (z.1.1, z.1.2.val.2 z.2))
        exact H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_fst))).eval continuous_snd))
      · exact Path.symm_continuous_family (fun z : I × P =>
          contractLeft (ContinuousMap.id Y) y H y z.1) (by
          change Continuous (fun z : (I × P) × I => H (z.1.1 * z.2, y))
          exact H.continuous.comp (by fun_prop)))
  let padded : C(P, P) := padMap.comp ⟨fun p => ((1 : I), p), by fun_prop⟩
  refine ⟨sectionMap, ?_, ?_⟩
  · refine (show (ContinuousMap.id P).Homotopic (sectionMap.comp (fiberProjection f y)) from
      ContinuousMap.Homotopic.trans (g := padded) ⟨⟨padMap, ?_, ?_⟩⟩
        ⟨⟨contractMap, ?_, ?_⟩⟩).symm
    · intro p
      apply Subtype.ext
      refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
      change p.val.2 (Set.Icc.convexComb s (paddedParameter s) 0) = p.val.2 s
      rw [Set.Icc.convexComb_zero]
    · intro p
      rfl
    · intro p
      apply Subtype.ext
      refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
      change Q (0, p) s = p.val.2 (Set.Icc.convexComb s (paddedParameter s) 1)
      rw [Set.Icc.convexComb_one, show p.val.2 (paddedParameter s) = fiberPath p (paddedParameter s) by rfl,
        paddedParameter_apply]
      have hl : contractLeft f y H p.val.1 0 = (Path.refl (f p.val.1)).cast rfl (H.apply_zero _ ) := by
        ext t
        simp [contractLeft]
      have hm : contractMiddle f y H p 0 =
          (fiberPath p).cast (H.apply_zero _) (H.apply_zero _) := by
        ext t
        change H (0, p.val.2 t) = p.val.2 t
        simp
      have hr : contractRight y H 0 = (Path.refl y).cast (H.apply_zero _) rfl := by
        ext t
        simp [contractRight, contractLeft]
      simp [Q, hl, hm, hr, Path.trans_apply]
    · intro p
      apply Subtype.ext
      refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
      have hm : contractMiddle f y H p 1 =
          (Path.refl y).cast (H.apply_one _) (H.apply_one _) := by
        ext t
        simp [contractMiddle]
      change Q (1, p) s = ((left p.val.1).trans (Path.refl y)).trans right s
      simp [Q, hm, left, right, Path.trans_apply]
  · exact ⟨ContinuousMap.Homotopy.refl _⟩

end ContractibleBase

section FiberCriterion

open KTheoryFoundations.Specs Functor TopologyModelSpec
open P202Specs.Topology (HasHomotopyInverse IsWeakHomotopyEquivalence higherInduced PointedMap)
open P202.Topology (weakHomotopyEquivalence_of_homotopic weakHomotopyEquivalence_comp
  homeomorph_weakHomotopyEquivalence componentMap_comp higherInduced_comp)
open private classifyingMap classifyingMap_comp classifyingMap_id
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem weak_of_homotopyInverse {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : HasHomotopyInverse f) : IsWeakHomotopyEquivalence f := by
  obtain ⟨g, hgf, hfg⟩ := hf
  have h₁ := weakHomotopyEquivalence_of_homotopic hgf.symm
    (homeomorph_weakHomotopyEquivalence (Homeomorph.refl X))
  have h₂ := weakHomotopyEquivalence_of_homotopic hfg.symm
    (homeomorph_weakHomotopyEquivalence (Homeomorph.refl Y))
  constructor
  · have hgf' := h₁.1
    have hfg' := h₂.1
    rw [componentMap_comp] at hgf' hfg'
    exact hgf'.of_comp_left hfg'.1.of_comp
  · intro n x
    let f₀ : PointedMap X Y x (f x) := ⟨f, rfl⟩
    let g₀ : PointedMap Y X (f x) (g (f x)) := ⟨g, rfl⟩
    let f₁ : PointedMap X Y (g (f x)) (f (g (f x))) := ⟨f, rfl⟩
    have hgf' : Function.Bijective (higherInduced n (g₀.comp f₀)) := h₁.2 n x
    have hfg' : Function.Bijective (higherInduced n (f₁.comp g₀)) := h₂.2 n (f x)
    rw [higherInduced_comp, MonoidHom.coe_comp] at hgf' hfg'
    exact hgf'.of_comp_left hfg'.1.of_comp

variable {B W : Type u} [SmallCategory B] [SmallCategory W] (p : W ⥤ B) [p.IsFibered]

private theorem commaInclusion_homotopyInverse (b : B) :
    HasHomotopyInverse (classifyingMap (strictFiberToComma p b)) := by
  let adj := IntervalProjection.commaPullbackAdjunction p b
  have hu : (classifyingMap (𝟭 (p.Fiber b))).Homotopic
      (classifyingMap (strictFiberToComma p b ⋙ IntervalProjection.commaPullback p b)) :=
    Topology.classifyingNatTrans adj.unit
  have hc : (classifyingMap (IntervalProjection.commaPullback p b ⋙ strictFiberToComma p b)).Homotopic
      (classifyingMap (𝟭 (StructuredArrow b p))) :=
    Topology.classifyingNatTrans adj.counit
  rw [classifyingMap_comp, classifyingMap_id] at hu hc
  exact ⟨_, hu.symm, hc⟩

private theorem commaRetraction_homotopyInverse (b : B) :
    HasHomotopyInverse (classifyingMap (IntervalProjection.commaPullback p b)) := by
  let adj := IntervalProjection.commaPullbackAdjunction p b
  have hu : (classifyingMap (𝟭 (p.Fiber b))).Homotopic
      (classifyingMap (strictFiberToComma p b ⋙ IntervalProjection.commaPullback p b)) :=
    Topology.classifyingNatTrans adj.unit
  have hc : (classifyingMap (IntervalProjection.commaPullback p b ⋙ strictFiberToComma p b)).Homotopic
      (classifyingMap (𝟭 (StructuredArrow b p))) :=
    Topology.classifyingNatTrans adj.counit
  rw [classifyingMap_comp, classifyingMap_id] at hu hc
  exact ⟨_, hc, hu.symm⟩

/-- The strict-fiber inclusion over a contraction point, under the
base-change hypothesis of Quillen's Theorem B. -/
theorem fiberInclusion_over_contraction
    (b : B)
    (hb : (ContinuousMap.id (classifyingSpace.obj (Cat.of B))).Homotopic
      (ContinuousMap.const _ (classifyingVertex b)))
    (hbase : ∀ {b b' : B} (a : b ⟶ b'),
      HasHomotopyInverse (classifyingMap (IntervalProjection.baseChange p a))) :
    HasHomotopyInverse (classifyingMap (Fiber.fiberInclusion : p.Fiber b ⥤ W)) := by
  have hbcomma {b b' : B} (a : b ⟶ b') :
      IsWeakEquivalence (classifyingMap (StructuredArrow.map (T := p) a)) := by
    let r := classifyingMap (IntervalProjection.commaPullback p b)
    let r' := classifyingMap (IntervalProjection.commaPullback p b')
    let m := classifyingMap (StructuredArrow.map (T := p) a)
    have H : (classifyingMap (StructuredArrow.map a ⋙ IntervalProjection.commaPullback p b)).Homotopic
        (classifyingMap (IntervalProjection.commaPullback p b' ⋙
          strictFiberToComma p b' ⋙ StructuredArrow.map a ⋙ IntervalProjection.commaPullback p b)) :=
      Topology.classifyingNatTrans (IntervalProjection.commaBaseChangeIso p a).hom
    change (classifyingMap (StructuredArrow.map a ⋙ IntervalProjection.commaPullback p b)).Homotopic
        (classifyingMap (IntervalProjection.commaPullback p b' ⋙ IntervalProjection.baseChange p a))
      at H
    rw [classifyingMap_comp, classifyingMap_comp] at H
    have hr := commaRetraction_homotopyInverse p b
    have hr' := commaRetraction_homotopyInverse p b'
    apply (Topology.whiteheadCompatibility m).mpr
    exact weak_of_homotopyInverse (homotopyInverse_cancel_after m r hr
      (P202.Topology.homotopyInverse_of_homotopic H (P202.Topology.homotopyInverse_comp _ _ hr' (hbase a))))
  obtain ⟨c, hc, hproj, _⟩ := QuillenB.quillenB.{u} p hbcomma b
  let pr := fiberProjection (classifyingMap p) (classifyingVertex b)
  have hp := weak_of_homotopyInverse (fiberProjection_hasHomotopyInverse (classifyingMap p) _ hb)
  have hpr : IsWeakHomotopyEquivalence (classifyingMap (StructuredArrow.proj b p)) := by
    have eq : pr.comp c = classifyingMap (StructuredArrow.proj b p) := ContinuousMap.ext hproj
    rw [← eq]
    exact weakHomotopyEquivalence_comp _ _ ((Topology.whiteheadCompatibility c).mp hc) hp
  have htot : IsWeakHomotopyEquivalence
      (classifyingMap (strictFiberToComma p b ⋙ StructuredArrow.proj b p)) := by
    rw [classifyingMap_comp]
    exact weakHomotopyEquivalence_comp _ _ (weak_of_homotopyInverse (commaInclusion_homotopyInverse p b)) hpr
  apply Topology.realizationWhitehead
  apply (Topology.whiteheadCompatibility _).mpr
  exact htot

end FiberCriterion

section RealizationReversal

open Opposite TopologyModelSpec Convexity

private def reverseCoordinates (n : SimplexCategory) :
    SimplexCategory.toTop.{u}.obj n ⟶ SimplexCategory.toTop.{u}.obj n :=
  TopCat.ofHom ⟨fun x => ULift.up (StdSimplex.map Fin.rev x.down),
    continuous_uliftUp.comp ((StdSimplex.continuous_map ℝ Fin.rev).comp continuous_uliftDown)⟩

@[reassoc] private theorem reverseCoordinates_map {n m : SimplexCategory} (f : n ⟶ m) :
    SimplexCategory.toTop.{u}.map f ≫ reverseCoordinates m =
      reverseCoordinates n ≫ SimplexCategory.toTop.map (SimplexCategory.rev.map f) := by
  ext x : 1
  apply ULift.ext
  change (x.down.map f.toOrderHom).map Fin.rev =
    (x.down.map Fin.rev).map (SimplexCategory.rev.map f).toOrderHom
  simp only [← StdSimplex.map_comp, Function.comp_def, SimplexCategory.rev_map_apply, Fin.rev_rev]
  rfl

@[reassoc] private theorem reverseCoordinates_twice (n : SimplexCategory) :
    reverseCoordinates n ≫ reverseCoordinates n = 𝟙 (SimplexCategory.toTop.{u}.obj n) := by
  ext x : 1
  apply ULift.ext
  change (x.down.map Fin.rev).map Fin.rev = x.down
  rw [← StdSimplex.map_comp, show Fin.rev ∘ Fin.rev = (id : Fin (n.len + 1) → _) from
    funext Fin.rev_rev, StdSimplex.map_id]

private def reversalCocone (X : SSet.{u}) : Cocone (simplexDiagram X.op) where
  pt := realization.obj X
  ι :=
    { app j := reverseCoordinates j.unop.1.unop ≫ simplexMap (SSet.opObjEquiv j.unop.2)
      naturality j k f := by
        let a := f.unop.1.unop
        change SimplexCategory.toTop.{u}.map a ≫ reverseCoordinates k.unop.1.unop ≫ _ =
          (reverseCoordinates j.unop.1.unop ≫ _) ≫ 𝟙 _
        rw [Category.comp_id, reverseCoordinates_map_assoc, Topology.simplexOperators]
        have he := f.unop.2
        change X.op.map a.op k.unop.2 = j.unop.2 at he
        rw [SSet.op_map] at he
        exact congrArg (fun x => reverseCoordinates j.unop.1.unop ≫ simplexMap x)
          (SSet.opObjEquiv.symm_apply_eq.mp he) }

private def realizeOp (X : SSet.{u}) : realization.obj X.op ⟶ realization.obj X :=
  (Topology.realizationCoconeIsColimit X.op).desc (reversalCocone X)

@[reassoc] private theorem simplexMap_realizeOp (X : SSet.{u}) {n : SimplexCategory}
    (x : X.op.obj (op n)) :
    simplexMap x ≫ realizeOp X = reverseCoordinates n ≫ simplexMap (SSet.opObjEquiv x) :=
  (Topology.realizationCoconeIsColimit X.op).fac (reversalCocone X) (op (X.op.elementsMk (op n) x))

private theorem realization_hom_ext {X : SSet.{u}} {Y : TopCat.{u}}
    {f g : realization.obj X ⟶ Y}
    (h : ∀ {n : SimplexCategory} (x : X.obj (op n)), simplexMap x ≫ f = simplexMap x ≫ g) :
    f = g := (Topology.realizationCoconeIsColimit X).hom_ext fun j => h j.unop.2

@[reassoc] private theorem realizeOp_natural {X Y : SSet.{u}} (f : X ⟶ Y) :
    realization.map (SSet.opFunctor.map f) ≫ realizeOp Y = realizeOp X ≫ realization.map f := by
  apply realization_hom_ext
  intro n x
  rw [← Category.assoc, Topology.simplexMapNaturality, simplexMap_realizeOp,
    simplexMap_realizeOp_assoc, Topology.simplexMapNaturality]
  rfl

private def realizeOpInv (X : SSet.{u}) : realization.obj X ⟶ realization.obj X.op :=
  realization.map (SSet.opFunctorCompOpFunctorIso.inv.app X) ≫ realizeOp X.op

@[reassoc] private theorem simplexMap_realizeOpInv (X : SSet.{u}) {n : SimplexCategory}
    (x : X.obj (op n)) :
    simplexMap x ≫ realizeOpInv X = reverseCoordinates n ≫ simplexMap (SSet.opObjEquiv.symm x) := by
  rw [realizeOpInv, ← Category.assoc, Topology.simplexMapNaturality, simplexMap_realizeOp]
  rfl

/-- Reversing the barycentric coordinates identifies the realization of the
reversed simplicial set with the original realization. -/
def realizationOpIso (X : SSet.{u}) : realization.obj X.op ≅ realization.obj X where
  hom := realizeOp X
  inv := realizeOpInv X
  hom_inv_id := by
    apply realization_hom_ext
    intro n x
    simp only [simplexMap_realizeOp_assoc, simplexMap_realizeOpInv,
      reverseCoordinates_twice_assoc, SSet.opObjEquiv.symm_apply_apply,
      Category.comp_id]
  inv_hom_id := by
    apply realization_hom_ext
    intro n x
    simp only [simplexMap_realizeOpInv_assoc, simplexMap_realizeOp,
      reverseCoordinates_twice_assoc, SSet.opObjEquiv.apply_symm_apply,
      Category.comp_id]

end RealizationReversal

section NerveReversal

open Opposite TopologyModelSpec

variable {D : Type u} [SmallCategory D]

private def reverseString {n : ℕ} (x : ComposableArrows D n) :
    ComposableArrows Dᵒᵖ n where
  obj i := op (x.obj i.rev)
  map f := (x.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f)))).op
  map_id i := by
    rw [show homOfLE (Fin.rev_le_rev.mpr (leOfHom (𝟙 i))) = 𝟙 i.rev from Subsingleton.elim _ _,
      x.map_id]
    rfl
  map_comp f g := by
    rw [← op_comp, ← Functor.map_comp]
    rfl

private def unreverseString {n : ℕ} (x : ComposableArrows Dᵒᵖ n) :
    ComposableArrows D n where
  obj i := unop (x.obj i.rev)
  map f := (x.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f)))).unop
  map_id i := by
    rw [show homOfLE (Fin.rev_le_rev.mpr (leOfHom (𝟙 i))) = 𝟙 i.rev from Subsingleton.elim _ _,
      x.map_id]
    rfl
  map_comp f g := by
    rw [← unop_comp, ← Functor.map_comp]
    rfl

private theorem thinMap_heq {n : ℕ} {i j i' j' : Fin (n + 1)}
    (x : ComposableArrows D n) (hi : i = i') (hj : j = j') (f : i ⟶ j) (g : i' ⟶ j') :
    HEq (x.map f) (x.map g) := by
  subst i' j'
  rw [Subsingleton.elim f g]

private theorem thinMap_unop_heq {n : ℕ} {i j i' j' : Fin (n + 1)}
    (x : ComposableArrows Dᵒᵖ n) (hi : i = i') (hj : j = j') (f : i ⟶ j) (g : i' ⟶ j') :
    HEq (x.map f).unop (x.map g).unop := by
  subst i' j'
  rw [Subsingleton.elim f g]

private def unreverseEquiv (n : ℕ) : ComposableArrows Dᵒᵖ n ≃ ComposableArrows D n where
  toFun := unreverseString
  invFun := reverseString
  left_inv x := by
    apply Functor.hext (fun i => by change x.obj i.rev.rev = x.obj i; rw [Fin.rev_rev])
    intro i j f
    exact thinMap_heq x (Fin.rev_rev i) (Fin.rev_rev j) _ _
  right_inv x := by
    apply Functor.hext (fun i => by change x.obj i.rev.rev = x.obj i; rw [Fin.rev_rev])
    intro i j f
    exact thinMap_heq x (Fin.rev_rev i) (Fin.rev_rev j) _ _

/-- Reverse the strings in the nerve of an opposite category. -/
def nerveOpIso (D : Type u) [SmallCategory D] : nerve Dᵒᵖ ≅ (nerve D).op :=
  NatIso.ofComponents (fun n => (unreverseEquiv (D := D) n.unop.len).toIso) (by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    apply Functor.hext
    · intro i
      change unop (x.obj (f.unop.toOrderHom i.rev)) =
        unop (x.obj ((SimplexCategory.rev.map f.unop).toOrderHom i).rev)
      rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
      rfl
    · intro i j a
      have h (k : Fin ((unop m).len + 1)) :
          f.unop.toOrderHom k.rev = ((SimplexCategory.rev.map f.unop).toOrderHom k).rev := by
        rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
        rfl
      exact thinMap_unop_heq x (h j) (h i) _ _)

/-- The canonical homeomorphism of classifying spaces of a category and its opposite. -/
def classifyingOpIso (D : Type u) [SmallCategory D] :
    classifyingSpace.obj (Cat.of Dᵒᵖ) ≅ classifyingSpace.obj (Cat.of D) :=
  realization.mapIso (nerveOpIso D) ≪≫ realizationOpIso (nerve D)

@[reassoc] theorem classifyingOpIso_natural {D E : Type u}
    [SmallCategory D] [SmallCategory E] (F : D ⥤ E) :
    classifyingSpace.map F.op.toCatHom ≫ (classifyingOpIso E).hom =
      (classifyingOpIso D).hom ≫ classifyingSpace.map F.toCatHom := by
  have H : nerveMap F.op ≫ (nerveOpIso E).hom = (nerveOpIso D).hom ≫ SSet.opFunctor.map (nerveMap F) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  change realization.map (nerveMap F.op) ≫
        realization.map (nerveOpIso E).hom ≫ realizeOp (nerve E) =
      (realization.map (nerveOpIso D).hom ≫ realizeOp (nerve D)) ≫ realization.map (nerveMap F)
  rw [← Category.assoc, ← Functor.map_comp, H, Functor.map_comp, Category.assoc,
    realizeOp_natural, Category.assoc]

end NerveReversal


section OppositeFibration

open CategoryTheory.Functor Opposite TopologyModelSpec
open P202Specs.Topology (HasHomotopyInverse)
open P202.Topology (homotopyInverse_comp homeomorph_hasHomotopyInverse)
open private classifyingMap from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {B W : Type u} [SmallCategory B] [SmallCategory W] (p : W ⥤ B)

private theorem homLift_op {b c : B} {X Y : W} {f : b ⟶ c} {g : X ⟶ Y}
    (h : p.IsHomLift f g) : p.op.IsHomLift f.op g.op := by
  cases h
  exact IsHomLift.map p.op g.op

private theorem homLift_unop {b c : Bᵒᵖ} {X Y : Wᵒᵖ} {f : b ⟶ c} {g : X ⟶ Y}
    (h : p.op.IsHomLift f g) : p.IsHomLift f.unop g.unop := by
  cases h
  exact IsHomLift.map p g.unop

theorem op_cartesian_of_cocartesian {b c : B} {X Y : W} (f : b ⟶ c) (g : X ⟶ Y)
    (h : p.IsStronglyCocartesian f g) : p.op.IsStronglyCartesian f.op g.op := by
  have hLift := h.toIsHomLift
  refine { toIsHomLift := homLift_op p hLift, universal_property' := ?_ }
  intro Z a k hk
  have hx : p.IsHomLift (f ≫ a.unop) k.unop := homLift_unop p hk
  obtain ⟨l, ⟨hl, hkl⟩, hu⟩ := h.universal_property' a.unop k.unop
  refine ⟨l.op, ⟨homLift_op p hl, ?_⟩, ?_⟩
  · exact Quiver.Hom.unop_inj hkl
  · rintro l' ⟨hl', hkl'⟩
    exact Quiver.Hom.unop_inj (hu _ ⟨homLift_unop p hl', congrArg Quiver.Hom.unop hkl'⟩)

def fiberOpEquivalence (b : B) : (p.Fiber b)ᵒᵖ ≌ p.op.Fiber (op b) where
  functor :=
    { obj := fun x => ⟨op x.unop.val, congrArg op x.unop.property⟩
      map := fun f => ⟨f.unop.val.op, by simpa only [op_id] using homLift_op p f.unop.prop⟩ }
  inverse :=
    { obj := fun x => op ⟨x.val.unop, congrArg unop x.property⟩
      map {x y} f := by
        let a : p.Fiber b := ⟨y.val.unop, congrArg unop y.property⟩
        let b' : p.Fiber b := ⟨x.val.unop, congrArg unop x.property⟩
        let g : a ⟶ b' := ⟨f.val.unop, by simpa only [unop_id] using homLift_unop p f.prop⟩
        exact g.op }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

@[simp] private theorem simplexMap_vertex {X : SSet.{u}}
    (a : X.obj (op (SimplexCategory.mk 0))) :
    simplexMap a default = vertex a := by
  change realization.map (SSet.yonedaEquiv.symm a) (SSet.toTopSimplex.inv.app _ default) =
    realization.map (SSet.yonedaEquiv.symm a) default
  congr 1

@[simp] theorem classifyingOpIso_vertex (b : B) :
    (classifyingOpIso B).hom (classifyingVertex (op b)) = classifyingVertex b := by
  change (classifyingOpIso B).hom (vertex (nerveEquiv.symm (op b))) = vertex (nerveEquiv.symm b)
  rw [← simplexMap_vertex, ← simplexMap_vertex]
  change (simplexMap (nerveEquiv.symm (op b)) ≫
    realization.map (nerveOpIso B).hom ≫ realizeOp (nerve B)) default = _
  rw [← Category.assoc, Topology.simplexMapNaturality, simplexMap_realizeOp]
  have he : SSet.opObjEquiv ((nerveOpIso B).hom.app (op (SimplexCategory.mk 0)) (nerveEquiv.symm (op b))) =
      (nerveEquiv.symm b : ComposableArrows B 0) := ComposableArrows.ext₀ rfl
  rw [he, TopCat.comp_app]
  exact congrArg (simplexMap _) (Subsingleton.elim _ _)

theorem classifyingOp_homotopyInverse_iff (F : W ⥤ B) :
    HasHomotopyInverse (classifyingMap F.op) ↔ HasHomotopyInverse (classifyingMap F) := by
  let a := (classifyingOpIso W).hom.hom
  let b := (classifyingOpIso B).hom.hom
  have ha : HasHomotopyInverse a := homeomorph_hasHomotopyInverse (TopCat.homeoOfIso (classifyingOpIso W))
  have hb : HasHomotopyInverse b := homeomorph_hasHomotopyInverse (TopCat.homeoOfIso (classifyingOpIso B))
  have hh : b.comp (classifyingMap F.op) = (classifyingMap F).comp a :=
    congrArg TopCat.Hom.hom (classifyingOpIso_natural F)
  constructor
  · intro h
    apply homotopyInverse_cancel_before _ _ ha
    rw [← hh]
    exact homotopyInverse_comp _ _ h hb
  · intro h
    apply homotopyInverse_cancel_after _ _ hb
    rw [hh]
    exact homotopyInverse_comp _ _ ha h

/-- A contraction of a classifying space also contracts the space of the opposite. -/
theorem oppositeContraction (b : B)
    (h : (ContinuousMap.id (classifyingSpace.obj (Cat.of B))).Homotopic
      (ContinuousMap.const _ (classifyingVertex b))) :
    (ContinuousMap.id (classifyingSpace.obj (Cat.of Bᵒᵖ))).Homotopic
      (ContinuousMap.const _ (classifyingVertex (op b))) := by
  let e := classifyingOpIso B
  let h' := ((ContinuousMap.Homotopic.refl e.inv.hom).comp h).comp
    (ContinuousMap.Homotopic.refl e.hom.hom)
  convert h' using 1
  · ext x
    exact (e.hom_inv_id_apply x).symm
  · ext x
    change classifyingVertex (op b) = e.inv (classifyingVertex b)
    rw [← classifyingOpIso_vertex b]
    exact (e.hom_inv_id_apply _).symm

end OppositeFibration


section CocartesianComparison

open CategoryTheory.Functor Opposite TopologyModelSpec
open P202Specs.Topology (HasHomotopyInverse)
open P202.Topology (homotopyInverse_comp homotopyInverse_of_homotopic)
open private classifyingMap classifyingMap_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {W B : Type u} [SmallCategory W] [SmallCategory B] (p : W ⥤ B)

@[simp] theorem fiberOpEquivalence_inclusion (b : B) :
    (fiberOpEquivalence p b).functor ⋙ Fiber.fiberInclusion =
      (Fiber.fiberInclusion : p.Fiber b ⥤ W).op := rfl

private theorem opposite_isFibered
    (hlift : ∀ (X : W) (j : B) (g : p.obj X ⟶ j),
      ∃ (Y : W) (a : X ⟶ Y), p.IsStronglyCocartesian g a) :
    p.op.IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro X j g
  obtain ⟨Y, a, ha⟩ := hlift X.unop j.unop g.unop
  exact ⟨op Y, a.op, op_cartesian_of_cocartesian p g.unop a ha⟩

/-- The paired cocartesian lifts imply the base-change hypothesis of Quillen B
for the opposite fibration. The conclusion concerns the original strict-fiber
inclusion at the contraction vertex. -/
theorem cocartesianFiberInclusion_over_contraction :
    CocartesianFiberComparisonSpec.FiberInclusionOverContraction.{u} := by
  intro W B _ _ p b hlift hb htransport
  let _ : p.op.IsFibered := opposite_isFibered p hlift
  have hbase {i j : Bᵒᵖ} (g : i ⟶ j) :
      HasHomotopyInverse (classifyingMap (IntervalProjection.baseChange p.op g)) := by
    obtain ⟨D, hD, F, G, k, hk, hF, hG⟩ := htransport g.unop
    let _ : SmallCategory D := hD
    let F' := G.op ⋙ (fiberOpEquivalence p i.unop).functor
    let G' := F.op ⋙ (fiberOpEquivalence p j.unop).functor
    let k' : F' ⋙ Fiber.fiberInclusion ⟶ G' ⋙ Fiber.fiberInclusion :=
      { app X := (k.app X.unop).op
        naturality X Y a := Quiver.Hom.unop_inj (k.naturality a.unop).symm }
    have hk' (X : Dᵒᵖ) : p.op.IsStronglyCartesian g (k'.app X) :=
      op_cartesian_of_cocartesian p g.unop (k.app X.unop) (hk X.unop)
    let e : F' ≅ G' ⋙ IntervalProjection.baseChange p.op g :=
      cartesianLiftIso g (IntervalProjection.commaPullback p.op)
        (IntervalProjection.commaPullbackAdjunction p.op)
        (fun _ Z => IntervalProjection.commaPullback_counit_cartesian p.op Z) k' hk'
    have hF' : HasHomotopyInverse (classifyingMap F') := by
      rw [classifyingMap_comp]
      exact homotopyInverse_comp _ _ ((classifyingOp_homotopyInverse_iff G).mpr hG)
        (Topology.classifyingEquivalence (fiberOpEquivalence p i.unop))
    have hG' : HasHomotopyInverse (classifyingMap G') := by
      rw [classifyingMap_comp]
      exact homotopyInverse_comp _ _ ((classifyingOp_homotopyInverse_iff F).mpr hF)
        (Topology.classifyingEquivalence (fiberOpEquivalence p j.unop))
    have H : (classifyingMap F').Homotopic
        ((classifyingMap (IntervalProjection.baseChange p.op g)).comp (classifyingMap G')) := by
      rw [← classifyingMap_comp]
      exact Topology.classifyingNatTrans e.hom
    exact homotopyInverse_cancel_before _ _ hG'
      (homotopyInverse_of_homotopic H.symm hF')
  have hOpp := fiberInclusion_over_contraction p.op (op b) (oppositeContraction b hb) hbase
  have h := homotopyInverse_comp _ _
    (Topology.classifyingEquivalence (fiberOpEquivalence p b)) hOpp
  apply (classifyingOp_homotopyInverse_iff (Fiber.fiberInclusion : p.Fiber b ⥤ W)).mp
  rw [← fiberOpEquivalence_inclusion, classifyingMap_comp]
  exact h

end CocartesianComparison

end KTheoryFoundations.CocartesianFiberComparison
