import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeCubeLifting
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMCellComparison
import Mathlib.Algebra.FiveLemma

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.EMCellComparison
open Cohomology (CW IsObject Susp ConeModel collapse)
open Homology
universe u
set_option backward.isDefEq.respectTransparency false

structure Family (T U : Theory.{u}) (j : ℤ) where
  app : ∀ X, T.H j X →+ U.H j X
  nat : ∀ {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : T.H j X),
    app Y (T.push j f x) = U.push j f (app X x)
  sphere : ∀ (n : ℕ) (X : CW.{u}) (e : X.val ≃ₜ LinearizeSpec.S.{u} n),
    e X.val.point = (LinearizeSpec.S.{u} n).point → Function.Bijective (app X)

def Good (X : CW.{u}) : Prop :=
  ∀ (T U : Theory.{u}) (j : ℤ) (a : Family T U j), Function.Bijective (a.app X)

theorem sphere_good (n : ℕ) (X : CW.{u}) (e : X.val ≃ₜ LinearizeSpec.S.{u} n)
    (h : e X.val.point = (LinearizeSpec.S.{u} n).point) : Good X :=
  fun _ _ _ a => a.sphere n X e h

open scoped DirectSum Classical in
theorem wedge_good {J : Type u} (X : J → CW.{u})
    (w : IsObject (Spaces.bouquet fun i => (X i).val)) (h : ∀ i, Good (X i)) :
    Good ⟨_,w⟩ := by
  intro T U j a
  let W : CW := ⟨_,w⟩
  let e := fun i => AddEquiv.ofBijective (a.app (X i)) (h i T U j a)
  let l := AddEquiv.ofBijective (inclusions T.toGradedFunctor j X w) (T.wedge j X w)
  let r := AddEquiv.ofBijective (inclusions U.toGradedFunctor j X w) (U.wedge j X w)
  let b := DirectSum.toAddMonoid fun i =>
    (T.push j (X := X i) (Y := W) (wedgeInclusion (fun k => (X k).val) i)).comp
      (e i).symm.toAddMonoidHom
  have hb : (a.app W).comp b = r.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i y
    simp only [b, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, a.nat]
    rw [show a.app (X i) ((e i).symm.toAddMonoidHom y) = y from (e i).apply_symm_apply y]
    change _ = inclusions U.toGradedFunctor j X w (DirectSum.of _ i y)
    rw [inclusions, DirectSum.toAddMonoid_of]
  have hl : b.comp (r.symm.toAddMonoidHom.comp ((a.app W).comp l.toAddMonoidHom)) =
      l.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i x
    let f := wedgeInclusion (fun k => (X k).val) i
    have L : l.toAddMonoidHom (DirectSum.of _ i x) = T.push j (X := X i) (Y := W) f x :=
      by simp [l, AddEquiv.ofBijective, inclusions, f, W]
    have R : U.push j (X := X i) (Y := W) f (a.app (X i) x) =
        r (DirectSum.of _ i (a.app (X i) x)) := by simp [r, AddEquiv.ofBijective, inclusions, f, W]
    change b (r.symm (a.app W (l.toAddMonoidHom (DirectSum.of _ i x)))) = l.toAddMonoidHom _
    rw [L, a.nat, R, AddEquiv.symm_apply_apply]
    simp only [b, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
    exact congrArg (T.push j (X := X i) (Y := W) f) ((e i).symm_apply_apply x)
  have left : Function.LeftInverse (fun y => b (r.symm y)) (a.app W) := by
    intro x
    obtain ⟨z,rfl⟩ := l.surjective x
    exact DFunLike.congr_fun hl z
  exact ⟨left.injective, fun y => ⟨b (r.symm y),
    (DFunLike.congr_fun hb (r.symm y)).trans (r.apply_symm_apply y)⟩⟩

variable {T U : Theory.{u}} {j : ℤ}

def shifted (a : Family T U (j+1)) (X : CW.{u}) (s : IsObject (suspension X.val)) :
    T.H j X →+ U.H j X :=
  (U.shift j X s).symm.toAddMonoidHom.comp
    ((a.app (Susp X s)).comp (T.shift j X s).toAddMonoidHom)

lemma shifted_nat (a : Family T U (j+1)) {X Y : CW.{u}} (f : BasedMap X.val Y.val)
    (s : IsObject (suspension X.val)) (t : IsObject (suspension Y.val)) (x : T.H j X) :
    shifted a Y t (T.push j f x) = U.push j f (shifted a X s x) := by
  apply (U.shift j Y t).injective
  rw [U.natural j f s t]
  simp only [shifted, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply, T.natural j f s t, a.nat]

lemma cone_bijective {A X C : CW.{u}} (f : BasedMap A.val X.val) (D : ConeModel f C)
    (s : IsObject (suspension A.val)) (t : IsObject (suspension X.val))
    (a : Family T U (j+1)) (ha : Function.Bijective (a.app A))
    (hx : Function.Bijective (a.app X)) (hs : Function.Bijective (a.app (Susp A s)))
    (ht : Function.Bijective (a.app (Susp X t))) : Function.Bijective (a.app C) := by
  let i := D.fromCone.comp (coneInclusion f)
  have E := T.cofiber j f D s
  have F := U.cofiber j f D s
  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (T.push (j+1) f) (T.push (j+1) (X := X) (Y := C) i)
    (boundary T.toGradedFunctor j D s) (T.push j f)
    (U.push (j+1) f) (U.push (j+1) (X := X) (Y := C) i)
    (boundary U.toGradedFunctor j D s) (U.push j f)
    (a.app A) (a.app X) (a.app C) (shifted a A s) (shifted a X t)
    (AddMonoidHom.ext fun x => (a.nat f x).symm)
    (AddMonoidHom.ext fun x => (a.nat (X := X) (Y := C) i x).symm)
    ?_ (AddMonoidHom.ext fun x => (shifted_nat a f s t x).symm)
    (T.cofiber (j+1) f D s).1 E.2.1 E.2.2
    (U.cofiber (j+1) f D s).1 F.2.1 F.2.2 ha.2 hx
    ((U.shift j A s).symm.bijective.comp (hs.comp (T.shift j A s).bijective))
    ((U.shift j X t).symm.injective.comp (ht.1.comp (T.shift j X t).injective))
  apply AddMonoidHom.ext
  intro x
  simp only [boundary, shifted, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply, a.nat]

open JointGeometry.RelativeExcision.SuspensionPairs
open private mathlibCW mathlibCellMap mathlibCellMap_open_image from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs
open private openCell_eq from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

def present (X : CW.{u}) : BasedCW.{u} := by
  let c := X.property.2.some
  letI : P202.Cellular.CWStructure X.val := c.val
  refine ⟨X.val,inferInstance,mathlibCW X.val.point,?_⟩
  obtain ⟨j,hj⟩ := c.property
  refine ⟨j,?_⟩
  change X.val.point ∈ mathlibCellMap X.val.point 0 j '' Metric.ball 0 1
  rwa [mathlibCellMap_open_image]

def ofCW (X : BasedCW.{u}) : CW.{u} := by
  refine ⟨X.toBasedSpace,basedCW_isCGWH X,?_⟩
  obtain ⟨j,hj⟩ := X.pointCell
  exact ⟨JointGeometry.SpaceCofibers.cwStructure X,j,(openCell_eq X 0 j).symm ▸ hj⟩

theorem susp_object (X : CW.{u}) : IsObject (suspension X.val) :=
  (ofCW (suspensionCW (present X))).property

def suspHomeo {X Y : BasedSpace.{u}} (e : X ≃ₜ Y) (h : e X.point = Y.point) :
    suspension X ≃ₜ suspension Y :=
  let f : BasedMap X Y := ⟨⟨e,e.continuous⟩,h⟩
  let g : BasedMap Y X := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩
  { toFun := suspMap f
    invFun := suspMap g
    continuous_toFun := (suspMap f).hom.continuous
    continuous_invFun := (suspMap g).hom.continuous
    left_inv := by
      rintro ⟨t,x⟩
      exact congrArg (suspMk X t) (e.symm_apply_apply x)
    right_inv := by
      rintro ⟨t,y⟩
      exact congrArg (suspMk Y t) (e.apply_symm_apply y) }

def desuspend (a : Family T U (j+1)) : Family T U j where
  app X := shifted a X (susp_object X)
  nat f x := shifted_nat a f _ _ x
  sphere n X e h := by
    let E := (suspHomeo (X := X.val) (Y := LinearizeSpec.S n) e h).trans
      (Linearize.sphereHomeo n)
    have he : E (suspension X.val).point = (LinearizeSpec.S (n+1)).point := by
      let f : BasedMap X.val (LinearizeSpec.S n) := ⟨⟨e,e.continuous⟩,h⟩
      exact (congrArg (Linearize.sphereHomeo n) (suspMap f).point_eq).trans
        (Linearize.sphereStep n).point_eq
    exact (U.shift j X _).symm.bijective.comp
      ((a.sphere (n+1) (Susp X (susp_object X)) E he).comp (T.shift j X _).bijective)

theorem Good.susp {X : CW.{u}} (h : Good X) (s : IsObject (suspension X.val)) :
    Good (Susp X s) := by
  intro T U k
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, k = j+1 := ⟨k-1,by omega⟩
  intro a
  have b := (U.shift j X s).bijective.comp
    ((h T U j (desuspend a)).comp (T.shift j X s).symm.bijective)
  convert b using 1
  funext x
  simp [desuspend, shifted]

theorem cone_good {A X C : CW.{u}} (f : BasedMap A.val X.val) (D : ConeModel f C)
    (ha : Good A) (hx : Good X) : Good C := by
  intro T U k
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, k = j+1 := ⟨k-1,by omega⟩
  intro a
  exact cone_bijective f D (susp_object A) (susp_object X) a (ha T U _ a) (hx T U _ a)
    (ha.susp _ T U _ a) (hx.susp _ T U _ a)

section Gluing
variable {A B X Y C : CW.{u}} {f : BasedMap A.val B.val} {i : BasedMap X.val Y.val}
  (D : ConeModel f C) (E : ConeModel i C) (g : BasedMap A.val X.val)

def Compatible : Prop :=
  ((collapse i).comp E.toCone).hom.HomotopicRel
    (((suspMap g).comp ((collapse f).comp D.toCone))).hom {C.val.point}

lemma boundary_square (h : Compatible D E g) (V : Theory.{u}) (k : ℤ) (y : V.H (k+1) C) :
    boundary V.toGradedFunctor k E (susp_object X) y =
      V.push k g (boundary V.toGradedFunctor k D (susp_object A) y) := by
  apply (V.shift k X (susp_object X)).injective
  rw [V.natural k g (susp_object A) (susp_object X)]
  simp only [boundary, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  rw [V.homotopy (k+1) (X := C) (Y := Susp X (susp_object X)) _ _ h,
    V.composition (k+1) (X := C) (Y := Susp A (susp_object A))
      (Z := Susp X (susp_object X))]
  rfl

lemma kernel_glue (h : Compatible D E g) (V : Theory.{u}) (k : ℤ) (x : V.H k X) :
    V.push k i x = 0 ↔ ∃ z : V.H k A, V.push k f z = 0 ∧ V.push k g z = x := by
  rw [(V.cofiber k i E (susp_object X)).2.2]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, ((V.cofiber k f D (susp_object A)).2.2 _).mpr ⟨y,rfl⟩,
      (boundary_square D E g h V k y).symm⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,rfl⟩ := ((V.cofiber k f D (susp_object A)).2.2 z).mp hz
    exact ⟨y,boundary_square D E g h V k y⟩

/-- In a homotopy pushout the two horizontal maps have a common cofiber.
The boundary comparison is needed only within each of the two theories. -/
theorem glue_good (h : Compatible D E g) (ha : Good A) (hb : Good B) (hx : Good X) :
    Good Y := by
  have hc := cone_good f D ha hb
  intro T U k
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, k = j+1 := ⟨k-1,by omega⟩
  intro a
  let q := E.fromCone.comp (coneInclusion i)
  have natq := a.nat (X := Y) (Y := C) q
  have H := T.cofiber j i E (susp_object X)
  have K := U.cofiber j i E (susp_object X)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have hq : T.push (j+1) (X := Y) (Y := C) q y = 0 := by
      apply (hc T U _ a).1
      rw [natq, hy, map_zero, map_zero]
    obtain ⟨x,rfl⟩ := ((T.cofiber (j+1) i E (susp_object X)).1 y).mp hq
    rw [a.nat] at hy
    obtain ⟨z,hz,hx'⟩ := (kernel_glue D E g h U _ _).mp hy
    obtain ⟨w,rfl⟩ := (ha T U _ a).2 z
    apply (kernel_glue D E g h T _ _).mpr
    refine ⟨w,(hb T U _ a).1 ?_,(hx T U _ a).1 ?_⟩
    · rw [a.nat, hz, map_zero]
    · rw [a.nat, hx']
  · intro y
    obtain ⟨c,hc'⟩ := (hc T U _ a).2 (U.push (j+1) (X := Y) (Y := C) q y)
    have hd : boundary T.toGradedFunctor j E (susp_object X) c = 0 := by
      have inj : Function.Injective (shifted a X (susp_object X)) :=
        (U.shift j X _).symm.injective.comp
          ((hx.susp _ T U _ a).1.comp (T.shift j X _).injective)
      apply inj
      rw [map_zero]
      have H' := (K.2.1 (a.app C c)).mpr ⟨y,hc'.symm⟩
      simpa only [shifted, boundary, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply, a.nat] using H'
    obtain ⟨z,hz⟩ := (H.2.1 c).mp hd
    have hz' : U.push (j+1) (X := Y) (Y := C) q (y - a.app Y z) = 0 := by
      change T.push (j+1) (X := Y) (Y := C) q z = c at hz
      rw [map_sub, ← natq, hz, hc', sub_self]
    obtain ⟨x,hx'⟩ := ((U.cofiber (j+1) i E (susp_object X)).1 _).mp hz'
    obtain ⟨w,rfl⟩ := (hx T U _ a).2 x
    exact ⟨T.push (j+1) i w + z, by rw [map_add, a.nat, hx', sub_add_cancel]⟩
end Gluing

theorem retract_good {X Y : CW.{u}} (f : BasedMap X.val Y.val) (g : BasedMap Y.val X.val)
    (h : (g.comp f).hom.HomotopicRel (BasedMap.id X.val).hom {X.val.point})
    (hy : Good Y) : Good X := by
  intro T U j a
  have inv (V : Theory.{u}) (x : V.H j X) : V.push j g (V.push j f x) = x := by
    change ((V.push j g).comp (V.push j f)) x = x
    rw [← V.composition, V.homotopy _ _ _ h, V.identity]
    rfl
  constructor
  · intro x z e
    have eq : T.push j f x = T.push j f z := (hy T U j a).1 (by rw [a.nat,a.nat,e])
    exact (inv T x).symm.trans ((congrArg (T.push j g) eq).trans (inv T z))
  · intro x
    obtain ⟨y,ey⟩ := (hy T U j a).2 (U.push j f x)
    exact ⟨T.push j g y, by rw [a.nat,ey,inv]⟩

open Topology in
theorem discrete_object (X : BasedSpace.{u}) [DiscreteTopology X] : IsObject X := by
  let Y : BasedCW := ⟨X,inferInstance,CWComplex.ofDiscreteTopology,
    ⟨⟨X.point,Set.mem_univ _⟩,0,Metric.mem_ball_self zero_lt_one,rfl⟩⟩
  obtain ⟨j,hj⟩ := Y.pointCell
  exact ⟨basedCW_isCGWH Y,⟨JointGeometry.SpaceCofibers.cwStructure Y,j,
    (openCell_eq Y 0 j).symm ▸ hj⟩⟩

open private jzero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
open OrthogonalSpec LinearizeSpec
open scoped OnePoint in
theorem discrete_good (X : CW.{u}) [DiscreteTopology X.val] : Good X := by
  classical
  have : Finite (J 0 0) := Set.finite_univ_iff.mp (by
    apply (Set.finite_singleton (unit 0) |>.insert ∞).subset
    intro j _
    exact jzero j)
  have : DiscreteTopology (S.{u} 0) := inferInstanceAs (DiscreteTopology (ULift.{u} (J 0 0)))
  let Z : CW.{u} := ⟨S 0,discrete_object _⟩
  let F : X.val → BasedSpace.{u} := fun _ => S 0
  have : DiscreteTopology (wedgeSpace F) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    apply (isQuotientMap_quot_mk (r := wedgeRel F)).isOpen_preimage.mp
    exact isOpen_discrete _
  let W : CW.{u} := ⟨wedgeSpace F,discrete_object _⟩
  have hw : Good W := wedge_good (fun _ : X.val => Z) W.property
    (fun _ => sphere_good 0 Z (Homeomorph.refl _) rfl)
  let v : S.{u} 0 := ⟨unit 0⟩
  have hv : v ≠ (S 0).point := by
    change (ULift.up (unit 0) : ULift.{u} (J 0 0)) ≠ ⟨∞⟩
    simp [unit]
  let p : PUnit ⊕ (Σ i, F i) → X.val :=
    Sum.elim (fun _ => X.val.point) fun z => if z.2 = v then z.1 else X.val.point
  have hp : ∀ a b, wedgeRel F a b → p a = p b := by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact ite_eq_right hv.symm
  let g : BasedMap W.val X.val := ⟨⟨Quot.lift p hp,continuous_of_discreteTopology⟩,rfl⟩
  let f : BasedMap X.val W.val :=
    ⟨⟨fun x => if x = X.val.point then W.val.point else wedgeInclusion F x v,
      continuous_of_discreteTopology⟩, ite_eq_left rfl⟩
  apply retract_good f g _ hw
  have eq : g.comp f = BasedMap.id X.val := by
    apply BasedMap.ext
    intro x
    by_cases hx : x = X.val.point
    · subst x
      exact (g.comp f).point_eq
    change g (if x = X.val.point then W.val.point else wedgeInclusion F x v) = x
    rw [ite_eq_right hx]
    exact ite_eq_left rfl
  rw [eq]
  exact ContinuousMap.HomotopicRel.refl _

section Pairs
open JointGeometry.SpaceCofibers.Specs
open private quotientCW subspaceCW from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM

private lemma precomp {X Y Z : BasedSpace.{u}} {f g : BasedMap Y Z}
    (h : f.hom.HomotopicRel g.hom {Y.point}) (a : BasedMap X Y) :
    (f.comp a).hom.HomotopicRel (g.comp a).hom {X.point} := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.toHomotopy.compContinuousMap a.hom,?_⟩⟩
  rintro t x (rfl : x = X.point)
  exact H.prop t _ a.point_eq

private lemma inverse_post {X Y Z : BasedSpace.{u}} {f : BasedMap X Y}
    (hf : HasBasedInverse f) (e : Y ≃ₜ Z) (he : e Y.point = Z.point) :
    HasBasedInverse ((⟨⟨e,e.continuous⟩,he⟩ : BasedMap Y Z).comp f) := by
  obtain ⟨g,l,r⟩ := hf
  let a : BasedMap Y Z := ⟨⟨e,e.continuous⟩,he⟩
  let b : BasedMap Z Y := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he.symm⟩
  refine ⟨g.comp b,?_,?_⟩
  · have E : (g.comp b).comp (a.comp f) = g.comp f :=
      BasedMap.ext fun x => congrArg g (e.symm_apply_apply (f x))
    rw [E]
    exact l
  · have E : a.comp b = BasedMap.id Z := BasedMap.ext fun x => e.apply_symm_apply x
    have H := (precomp (f := f.comp g) (g := BasedMap.id Y) r b).comp_continuousMap a.hom
    change ((a.comp f).comp (g.comp b)).hom.HomotopicRel (a.comp b).hom {Z.point} at H
    rw [E] at H
    exact H

theorem glue_quotient {A B X Y C : CW.{u}} (f : BasedMap A.val B.val)
    (i : BasedMap X.val Y.val) (g : BasedMap A.val X.val) (b : BasedMap B.val Y.val)
    (h : ∀ x, b (f x) = i (g x))
    (q : BasedMap (mappingCone f) C.val) (r : BasedMap (mappingCone i) C.val)
    (hq : HasBasedInverse q) (hr : HasBasedInverse r)
    (hc : r.comp (coneMap f i g b h) = q)
    (ha : Good A) (hb : Good B) (hx : Good X) : Good Y := by
  obtain ⟨s,ls,rs⟩ := hq
  obtain ⟨t,lt,rt⟩ := hr
  let D : ConeModel f C := ⟨s,q,rs,ls⟩
  let m := coneMap f i g b h
  have L : (r.comp (m.comp s)).hom.HomotopicRel (BasedMap.id C.val).hom {C.val.point} := by
    change ((r.comp (coneMap f i g b h)).comp s).hom.HomotopicRel _ _
    rw [hc]
    exact rs
  have M : (m.comp s).hom.HomotopicRel t.hom {C.val.point} :=
    (precomp (f := t.comp r) (g := BasedMap.id _) lt (m.comp s)).symm.trans
      (L.comp_continuousMap t.hom)
  let E : ConeModel i C := ⟨m.comp s,r,L,
    (precomp (f := m.comp s) (g := t) M r).trans lt⟩
  apply glue_good D E g _ ha hb hx
  have N := (JointGeometry.SpaceCofibers.puppeNaturality f i g b h).2.1
  change (((coneBoundary i).comp (coneMap f i g b h)).comp s).hom.HomotopicRel _ _
  rw [N]
  exact ContinuousMap.HomotopicRel.refl _

theorem pair_cone {Y : BasedCW.{u}} (X : BasedPair Y) (hx : Good (ofCW (subspaceCW X)))
    (hy : Good (ofCW Y)) : Good (ofCW (quotientCW X)) := by
  obtain ⟨s,l,r⟩ := JointGeometry.SpaceCofibers.quotientHomotopyEquivalence X
  exact cone_good (A := ofCW (subspaceCW X)) (X := ofCW Y) (inclusion X)
    ⟨s,collapseCone X,r,l⟩ hx hy

theorem pair_glue {B Y : BasedCW.{u}} (A : BasedPair B) (X : BasedPair Y)
    (g : BasedMap (subspace A) (subspace X)) (b : BasedMap B.toBasedSpace Y.toBasedSpace)
    (h : ∀ x, b (inclusion A x) = inclusion X (g x))
    (e : quotient A ≃ₜ quotient X)
    (he : ∀ z, e (quotientMap A z) = quotientMap X (b z))
    (ha : Good (ofCW (subspaceCW A))) (hb : Good (ofCW B))
    (hx : Good (ofCW (subspaceCW X))) : Good (ofCW Y) := by
  have hp : e (quotient A).point = (quotient X).point :=
    (he B.point).trans (congrArg (quotientMap X) b.point_eq)
  let u : BasedMap (quotient A) (quotient X) := ⟨⟨e,e.continuous⟩,hp⟩
  apply glue_quotient (A := ofCW (subspaceCW A)) (B := ofCW B)
    (X := ofCW (subspaceCW X)) (Y := ofCW Y) (C := ofCW (quotientCW X))
    (inclusion A) (inclusion X) g b h (u.comp (collapseCone A)) (collapseCone X)
    (inverse_post (JointGeometry.SpaceCofibers.quotientHomotopyEquivalence A) e hp)
    (JointGeometry.SpaceCofibers.quotientHomotopyEquivalence X) _ ha hb hx
  apply BasedMap.ext
  rintro ⟨z|p⟩
  · exact (he z).symm
  · exact hp.symm

open Topology P202.GoodPairQuotient in
theorem attachment_good {B Y : BasedCW.{u}} (A : BasedPair B) (X : BasedPair Y)
    (b : BasedMap B.toBasedSpace Y.toBasedSpace)
    (pre : ∀ z, b z ∈ X.subcomplex ↔ z ∈ A.subcomplex)
    (inj : Set.InjOn b (A.subcomplex : Set B.toBasedSpace)ᶜ)
    (top : IsQuotientMap (Sum.elim (inclusion X) b))
    (ha : Good (ofCW (subspaceCW A))) (hb : Good (ofCW B))
    (hx : Good (ofCW (subspaceCW X))) : Good (ofCW Y) := by
  let g : BasedMap (subspace A) (subspace X) :=
    ⟨⟨fun z => ⟨b z.val,(pre _).mpr z.property⟩,
      (b.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩,Subtype.ext b.point_eq⟩
  have rel (z w : B.toBasedSpace) :
      quotientMap X (b z) = quotientMap X (b w) ↔ quotientMap A z = quotientMap A w := by
    rw [show quotientMap X (b z) = quotientMap X (b w) ↔
      b z = b w ∨ (b z ∈ X.subcomplex ∧ b w ∈ X.subcomplex) from
      quotient_eq_iff (pair X) _ _, pre, pre]
    refine Iff.trans ?_ (quotient_eq_iff (pair A) z w).symm
    constructor
    · rintro (h|h)
      · by_cases hz : z ∈ A.subcomplex
        · exact Or.inr ⟨hz,(pre w).mp (h ▸ (pre z).mpr hz)⟩
        · exact Or.inl (inj hz (fun hw => hz ((pre z).mp (h.symm ▸ (pre w).mpr hw))) h)
      · exact Or.inr h
    · rintro (rfl|h)
      · exact Or.inl rfl
      · exact Or.inr h
  let e : quotient A → quotient X := Quotient.lift (fun z => quotientMap X (b z))
    (fun z w h => (rel z w).mpr (Quotient.sound h))
  have ei : Function.Injective e := by
    rintro ⟨z⟩ ⟨w⟩ h
    exact (rel z w).mp h
  have eqt : IsQuotientMap e := by
    apply (quotientProjection_isQuotientMap (pair A)).of_comp_isQuotientMap
    change IsQuotientMap ((quotientMap X) ∘ b)
    have base (x : subspace X) : quotientMap X (inclusion X x) = (quotient X).point :=
      Quotient.sound (Or.inr ⟨x.property,X.point_mem⟩)
    have H : IsQuotientMap ((quotientMap X) ∘ Sum.elim (inclusion X) b) :=
      (quotientProjection_isQuotientMap (pair X)).comp top
    refine isQuotientMap_iff_isClosed.mpr ⟨?_,fun S => ⟨fun h =>
      h.preimage ((quotientMap X).hom.continuous.comp b.hom.continuous),fun h => ?_⟩⟩
    · intro y
      obtain ⟨x|z,rfl⟩ := H.surjective y
      · exact ⟨B.point,(congrArg (quotientMap X) b.point_eq).trans (base x).symm⟩
      · exact ⟨z,rfl⟩
    · apply H.isClosed_preimage.mp
      apply isClosed_sum_iff.mpr
      refine ⟨?_,h⟩
      change IsClosed ((fun x : subspace X => quotientMap X (inclusion X x)) ⁻¹' S)
      rw [funext base]
      by_cases hp : (quotient X).point ∈ S <;> simp [Set.preimage, hp]
  have eh := isHomeomorph_iff_isQuotientMap_injective.mpr ⟨eqt,ei⟩
  exact pair_glue A X g b (fun _ => rfl) (eh.homeomorph e) (fun _ => rfl) ha hb hx

end Pairs


theorem transport_object {Y : BasedSpace.{u}} (X : CW.{u}) (e : X.val ≃ₜ Y)
    (he : e X.val.point = Y.point) : IsObject Y := by
  let V := present X
  have t : T2Space X.val := V.hausdorff
  have : T2Space Y := e.symm.isEmbedding.t2Space
  let Z : BasedCW := ⟨Y,inferInstance,Linearize.transportCW V.cells e,by
    obtain ⟨j,x,hx,h⟩ := V.pointCell
    exact ⟨j,x,hx,(congrArg e h).trans he⟩⟩
  exact (ofCW Z).property

theorem homeo_good {X Y : CW.{u}} (e : X.val ≃ₜ Y.val) (he : e X.val.point = Y.val.point)
    (h : Good X) : Good Y := by
  let f : BasedMap X.val Y.val := ⟨⟨e,e.continuous⟩,he⟩
  let g : BasedMap Y.val X.val := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he.symm⟩
  apply retract_good g f _ h
  rw [show f.comp g = BasedMap.id Y.val from BasedMap.ext fun x => e.apply_symm_apply x]
  exact ContinuousMap.HomotopicRel.refl _

section Coproduct
variable {J : Type u} (V : J → TopCat.{u})
abbrev sumPlus := Spaces.plus (TopCat.of (Σ i, V i))
abbrev wedgePlus := wedgeSpace (fun i => Spaces.plus (V i))

def sumToWedge : BasedMap (sumPlus V) (wedgePlus V) :=
  ⟨⟨Sum.elim (fun z => wedgeInclusion (fun i => Spaces.plus (V i)) z.1 (.inl z.2))
    (fun _ => (wedgePlus V).point), (continuous_sigma fun i =>
      (wedgeInclusion (fun k => Spaces.plus (V k)) i).hom.continuous.comp
        continuous_inl).sumElim continuous_const⟩,rfl⟩

def wedgeToSum : BasedMap (wedgePlus V) (sumPlus V) := by
  let p : PUnit ⊕ (Σ i, Spaces.plus (V i)) → sumPlus V :=
    Sum.elim (fun _ => (sumPlus V).point) (fun z =>
      Sum.elim (fun v => Sum.inl ⟨z.1,v⟩) Sum.inr z.2)
  have hp : ∀ a b, wedgeRel (fun i => Spaces.plus (V i)) a b → p a = p b := by
    rintro _ _ ⟨i,rfl,rfl⟩
    rfl
  have hc : Continuous p := by
    apply Continuous.sumElim continuous_const
    apply continuous_sigma
    intro i
    change Continuous (Sum.elim (fun v : V i => Sum.inl (Sigma.mk (β := fun i => ↥(V i)) i v))
      (Sum.inr (α := (Σ i, V i)) (β := PUnit.{u+1})))
    apply Continuous.sumElim _ continuous_inr
    apply Continuous.comp continuous_inl
    exact continuous_sigmaMk
  exact ⟨⟨Quot.lift p hp,continuous_quot_lift _ hc⟩,rfl⟩

def sumHomeo : sumPlus V ≃ₜ wedgePlus V where
  toFun := sumToWedge V
  invFun := wedgeToSum V
  continuous_toFun := (sumToWedge V).hom.continuous
  continuous_invFun := (wedgeToSum V).hom.continuous
  left_inv := by rintro (⟨i,v⟩|⟨⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨⟩|⟨i,v|⟨⟩⟩⟩
    · rfl
    · rfl
    · exact (wedgeInclusion (fun i => Spaces.plus (V i)) i).point_eq.symm

theorem sum_good (w : IsObject (sumPlus V)) (v : ∀ i, IsObject (Spaces.plus (V i)))
    (h : ∀ i, Good ⟨_,v i⟩) : Good ⟨_,w⟩ := by
  have hw := transport_object (Y := wedgePlus V) ⟨_,w⟩ (sumHomeo V) rfl
  exact homeo_good (X := ⟨_,hw⟩) (Y := ⟨_,w⟩) (sumHomeo V).symm rfl
    (wedge_good (fun i => ⟨_,v i⟩) hw h)

end Coproduct


open scoped unitInterval in
theorem contractible_plus (V : TopCat.{u}) [ContractibleSpace V] (w : IsObject (Spaces.plus V)) :
    Good ⟨_,w⟩ := by
  obtain ⟨v,⟨H⟩⟩ := id_nullhomotopic V
  let Y := Spaces.plus (TopCat.of (PUnit : Type u))
  have : DiscreteTopology Y := inferInstanceAs (DiscreteTopology
    ((PUnit : Type u) ⊕ (PUnit : Type u)))
  let Z : CW := ⟨Y,discrete_object Y⟩
  let f : BasedMap (Spaces.plus V) Y :=
    ⟨⟨Sum.elim (fun _ => Sum.inl PUnit.unit) Sum.inr,
      continuous_const.sumElim continuous_inr⟩,rfl⟩
  let g : BasedMap Y (Spaces.plus V) :=
    ⟨⟨Sum.elim (fun _ => Sum.inl v) Sum.inr,continuous_of_discreteTopology⟩,rfl⟩
  apply retract_good (X := ⟨_,w⟩) (Y := Z) f g _ (discrete_good Z)
  apply ContinuousMap.HomotopicRel.symm
  let F : I × Spaces.plus V → Spaces.plus V :=
    Sum.elim (fun p => Sum.inl (H p)) (fun p : I × (PUnit : Type u) => Sum.inr p.2) ∘
      (Homeomorph.prodSumDistrib (X := ↥I) (Y := ↥V) (Z := (PUnit : Type u)))
  have hc : Continuous F :=
    ((continuous_inl.comp H.continuous).sumElim
      (continuous_inr.comp continuous_snd)).comp (Homeomorph.prodSumDistrib (X := ↥I) (Y := ↥V) (Z := (PUnit : Type u))).continuous
  refine ⟨⟨⟨⟨F,hc⟩,?_,?_⟩,?_⟩⟩
  · rintro (x|⟨⟩)
    · exact congrArg Sum.inl (H.map_zero_left x)
    · rfl
  · rintro (x|⟨⟩)
    · exact congrArg Sum.inl (H.map_one_left x)
    · rfl
  · rintro t _ (rfl : _ = (Spaces.plus V).point)
    rfl

open P202.Cellular in
theorem dimension_zero (X : CW.{u}) (c : Spaces.basedCells X.val)
    (h : Spaces.dimensionLE X.val c 0) : Good X := by
  let : CWStructure X.val := c.val
  have : DiscreteTopology X.val := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    apply isClosed_compl_iff.mp
    apply (CWStructure.weak_topology _).mpr
    intro n i
    have hn : n = 0 := Nat.eq_zero_of_le_zero (h n ⟨i⟩)
    subst n
    have : Subsingleton (Disk 0) := inferInstance
    exact isClosed_discrete _
  exact discrete_good X

namespace Geometry
open private subspaceCW from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
open P202.Cellular P202.Topology.CellularApproximation Set Topology
open scoped unitInterval
universe v

section Union
variable {J : Type u} (V : J → Type v) [∀ i, TopologicalSpace (V i)]
  [∀ i, CWStructure (V i)]

abbrev UnionSpace := (Σ i, V i) ⊕ (PUnit : Type (max u v))

abbrev unionIndex (n : ℕ) := (Σ i, Cell (V i) n) ⊕ PLift (n = 0)

def unionChar (n : ℕ) : unionIndex V n → C(Disk n, UnionSpace V)
  | Sum.inl ⟨i,c⟩ => ⟨fun z => Sum.inl ⟨i,characteristic (V i) n c z⟩,
    continuous_inl.comp (continuous_sigmaMk.comp (characteristic (V i) n c).continuous)⟩
  | Sum.inr _ => ContinuousMap.const _ (Sum.inr PUnit.unit)

@[instance_reducible] def unionCells : CellStructure (UnionSpace V) :=
  ⟨unionIndex V,unionChar V⟩
local instance : CellStructure (UnionSpace V) := unionCells V

lemma union_open (n : ℕ) (i : J) (c : Cell (V i) n) :
    openCell (UnionSpace V) n (Sum.inl ⟨i,c⟩) =
      (fun y => Sum.inl ⟨i,y⟩) '' openCell (V i) n c :=
  range_comp (fun y => (Sum.inl ⟨i,y⟩ : UnionSpace V)) (interiorMap (V i) n c)

lemma union_point : Sum.inr PUnit.unit ∈ openCell (UnionSpace V) 0 (Sum.inr ⟨rfl⟩) :=
  ⟨⟨0,Metric.mem_ball_self zero_lt_one⟩,rfl⟩

@[instance_reducible] def unionCW : CWStructure (UnionSpace V) := by
  classical
  letI : ∀ i, T2Space (V i) := fun _ => CWStructure.hausdorff
  refine P202.Topology.cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_
  · rintro n (⟨i,c⟩|⟨⟨rfl⟩⟩)
    · exact IsEmbedding.inl.comp (IsEmbedding.sigmaMk.comp (CWStructure.interior_embedding n c))
    · exact IsEmbedding.of_subsingleton _
  · rintro ⟨n,a⟩ _ ⟨m,b⟩ _ ne
    apply disjoint_left.mpr
    rintro z ⟨x,rfl⟩ ⟨y,h⟩
    rcases a with ⟨i,c⟩|⟨⟨rfl⟩⟩ <;> rcases b with ⟨j,d⟩|⟨⟨rfl⟩⟩
    · change Sum.inl (Sigma.mk (β := V) j (interiorMap (V j) m d y)) =
        (Sum.inl ⟨i,interiorMap (V i) n c x⟩ : UnionSpace V) at h
      obtain ⟨rfl,h'⟩ := Sigma.mk.inj (Sum.inl.inj h)
      have he : (⟨m,d⟩ : Σ k, Cell (V j) k) = ⟨n,c⟩ :=
        cellIndex_unique (mem_range_self y) ⟨x,(eq_of_heq h').symm⟩
      cases he
      exact ne rfl
    · cases h
    · cases h
    · exact ne rfl
  · apply eq_univ_of_forall
    rintro (⟨i,x⟩|⟨⟩)
    · have hx : x ∈ ⋃ n, ⋃ c, openCell (V i) n c := by rw [CWStructure.cover]; trivial
      obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨n,Sum.inl ⟨i,c⟩,by rw [union_open]; exact mem_image_of_mem _ hc⟩
    · exact mem_iUnion₂.mpr ⟨0,Sum.inr ⟨rfl⟩,union_point V⟩
  · rintro n (⟨i,c⟩|⟨⟨rfl⟩⟩) z _
    · obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands n c (mem_univ z))
      obtain ⟨d,hd⟩ := mem_iUnion.mp h
      exact mem_iUnion₂.mpr ⟨k,hk,mem_iUnion.mpr ⟨Sum.inl ⟨i,d⟩,by
        rw [union_open]; exact mem_image_of_mem _ hd⟩⟩
    · have h := z.property
      simp [Metric.sphere_eq_empty_of_subsingleton] at h
  · rintro n (⟨i,c⟩|⟨⟨rfl⟩⟩)
    · obtain ⟨F,hF⟩ := CWStructure.closure_finite n c
      let incl : (Σ m, Cell (V i) m) → (Σ m, Cell (UnionSpace V) m) :=
        fun d => ⟨d.1,Sum.inl ⟨i,d.2⟩⟩
      refine ⟨F.image incl,?_⟩
      rintro _ ⟨z,rfl⟩
      obtain ⟨d,hd,h⟩ := mem_iUnion₂.mp (hF (mem_range_self z))
      refine mem_iUnion₂.mpr ⟨incl d,Finset.mem_image_of_mem incl hd,?_⟩
      change Sum.inl ⟨i,characteristic (V i) n c z⟩ ∈
        openCell (UnionSpace V) d.1 (Sum.inl ⟨i,d.2⟩)
      rw [union_open]
      exact mem_image_of_mem _ h
    · refine ⟨{⟨0,Sum.inr ⟨rfl⟩⟩},?_⟩
      rintro _ ⟨z,rfl⟩
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_singleton_self _,union_point V⟩
  · intro S
    refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,fun h => ?_⟩
    apply isClosed_sum_iff.mpr
    refine ⟨isClosed_sigma_iff.mpr ?_, isClosed_discrete _⟩
    intro i
    exact (CWStructure.weak_topology _).mpr (fun n c => h n (Sum.inl ⟨i,c⟩))

end Union

open P202.Topology.CellularApproximation.Cylinder

lemma sk_eq (V : Type u) [TopologicalSpace V] [CWStructure V] (n : ℕ) :
    skeletonLT V n = skeleton V ((n : ℤ)-1) := by
  ext x
  simp only [skeletonLT,skeleton,mem_iUnion]
  have H (m : ℕ) : m < n ↔ (m : ℤ) ≤ ↑n - 1 := by omega
  simp_rw [H]

lemma full_sk {V : Type u} [TopologicalSpace V] [CWStructure V] {n : ℕ}
    (h : ∀ k, Nonempty (Cell V k) → k ≤ n) : skeleton V (n : ℤ) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ ⋃ k, ⋃ c, openCell V k c := by rw [CWStructure.cover]; trivial
  obtain ⟨k,c,hc⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨k,by exact_mod_cast h k ⟨c⟩,mem_iUnion.mpr ⟨c,hc⟩⟩

theorem disk_model (n : ℕ) :
    ∃ (V : TopCat.{0}) (C : CWStructure V) (e : V ≃ₜ Disk n),
      letI := C
      (∀ k, Nonempty (Cell V k) → k ≤ n) ∧
      ∀ x, x ∉ skeletonLT V n ↔ ‖(e x).val‖ < 1 := by
  induction n with
  | zero =>
    let p : Disk 0 := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    let : DiscreteTopology (based (Disk 0) p) := inferInstanceAs (DiscreteTopology (Disk 0))
    let D : BasedCW := ⟨based (Disk 0) p, inferInstanceAs (T2Space (Disk 0)),
      CWComplex.ofDiscreteTopology,⟨⟨p,mem_univ _⟩,0,Metric.mem_ball_self zero_lt_one,rfl⟩⟩
    refine ⟨TopCat.of (Disk 0), JointGeometry.SpaceCofibers.cwStructure D, Homeomorph.refl _,?_,?_⟩
    · rintro (_|k) ⟨c⟩
      · exact le_rfl
      · exact c.elim
    · intro x
      have hx : x = p := Subsingleton.elim _ _
      subst x
      simp [skeletonLT,p]
  | succ n ih =>
    obtain ⟨V,C,e,dim,rim⟩ := ih
    let := C
    let := cylinderCWStructure V
    let E := ((Homeomorph.refl ↥I).prodCongr e).trans (prismHomeomorph n).symm
    refine ⟨TopCat.of (I × V), cylinderCWStructure V,E,?_,?_⟩
    · rintro k ⟨c⟩
      change CylinderCell V k at c
      cases c with
      | horizontal k b c => exact (dim k ⟨c⟩).trans (Nat.le_succ n)
      | prism k c => exact Nat.succ_le_succ (dim k ⟨c⟩)
    · rintro ⟨t,x⟩
      change (t,x) ∉ skeletonLT (I × V) (n+1) ↔ ‖(E (t,x)).val‖ < 1
      rw [sk_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, cylinderCW_skeleton,
        full_sk dim, ← sk_eq, prismHomeomorph_interior]
      have he : prismHomeomorph n (E (t,x)) = (t,e x) :=
        (prismHomeomorph n).apply_symm_apply _
      rw [he, ← rim x]
      simp only [mem_union,mem_prod,mem_univ,and_true,true_and,mem_insert_iff,
        mem_singleton_iff,not_or]
      have h0 : 0 < (t : ℝ) ↔ t ≠ 0 := by
        change (0 : I) < t ↔ _
        exact (show (0 : I) ≤ t from t.property.1).lt_iff_ne.trans ne_comm
      have h1 : (t : ℝ) < 1 ↔ t ≠ 1 := by
        change t < (1 : I) ↔ _
        exact (show t ≤ (1 : I) from t.property.2).lt_iff_ne
      rw [h0,h1,and_assoc]

section Realization
open JointGeometry.SpaceCofibers.Specs (BasedPair subspace inclusion)
open KTheoryFoundations.RelativeObstructionStages

def realize (X : BasedSpace.{u}) [CWStructure X]
    (p : ∃ i, X.point ∈ openCell X 0 i) : BasedCW.{u} := by
  refine ⟨X,inferInstance,mathlibCW X.point,?_⟩
  obtain ⟨j,hj⟩ := p
  refine ⟨j,?_⟩
  change X.point ∈ mathlibCellMap X.point 0 j '' Metric.ball 0 1
  rwa [mathlibCellMap_open_image]

def Bounded (n : ℕ) : Prop := ∀ (X : CW.{u}) (c : Spaces.basedCells X.val),
    Spaces.dimensionLE X.val c n → Good X

theorem low_pair (X : BasedSpace.{u}) [CWStructure X]
    (p : ∃ i, X.point ∈ openCell X 0 i) {n : ℕ} (ih : Bounded.{u} n) :
    ∃ A : BasedPair (realize X p), (A.subcomplex : Set (realize X p).toBasedSpace) = skeletonLT X (n+1) ∧
      Good (ofCW (subspaceCW A)) := by
  let := mathlibCW X.point
  let L := CWComplex.skeletonLT (univ : Set X) (↑(n+1 : ℕ))
  have hl : (L : Set X) = skeletonLT X (n+1) := by
    ext x
    change x ∈ CWComplex.skeletonLT (univ : Set X) (↑(n+1 : ℕ)) ↔ _
    rw [CWComplex.mem_skeletonLT_iff]
    simp only [skeletonLT,mem_iUnion]
    constructor
    · rintro ⟨m,hm,c,hc⟩
      change x ∈ mathlibCellMap X.point m c '' Metric.ball 0 1 at hc
      rw [mathlibCellMap_open_image] at hc
      exact ⟨m,by exact_mod_cast hm,c,hc⟩
    · rintro ⟨m,hm,c,hc⟩
      refine ⟨m,by exact_mod_cast hm,c,?_⟩
      change x ∈ mathlibCellMap X.point m c '' Metric.ball 0 1
      rwa [mathlibCellMap_open_image]
  obtain ⟨j,hj⟩ := p
  have hp : X.point ∈ (L : Set X) := by
    rw [hl]
    exact mem_iUnion₂.mpr ⟨0,Nat.succ_pos _,mem_iUnion.mpr ⟨j,hj⟩⟩
  let A : BasedPair (realize X ⟨j,hj⟩) := ⟨L,hp⟩
  refine ⟨A,hl,?_⟩
  let O : Subcomplex X := ⟨fun _ => ∅,fun _ _ h => False.elim h⟩
  let P := withSkeletonLT O (n+1)
  have he : P.carrier = (L : Set X) := by
    rw [hl,withSkeletonLT_carrier]
    simp [Subcomplex.carrier,O]
  have bound (S : Set X) (e : P.carrier = S) (pt : X.point ∈ S) :
      ∃ c : Spaces.basedCells (based S ⟨X.point,pt⟩),
        Spaces.dimensionLE (based S ⟨X.point,pt⟩) c n := by
    subst S
    let := subcomplexCWStructure P
    have hj' : j ∈ P.cells 0 := Or.inr (Nat.succ_pos _)
    have hv : (⟨X.point,pt⟩ : P) ∈ openCell P 0 ⟨j,hj'⟩ := by
      obtain ⟨z,hz⟩ := hj
      exact ⟨z,Subtype.ext hz⟩
    refine ⟨⟨subcomplexCWStructure P,⟨j,hj'⟩,hv⟩,?_⟩
    rintro k ⟨c⟩
    change P.cells k at c
    exact Nat.le_of_lt_succ (c.property.resolve_left (fun h => h))
  obtain ⟨c,hc⟩ := bound _ he hp
  exact ih _ c hc

end Realization

section Blocks
variable (J : Type u) (V : Type) [TopologicalSpace V]
abbrev blocks := based (UnionSpace fun _ : J => V) (Sum.inr PUnit.unit)

lemma contractible_blocks [ContractibleSpace V] (w : Cohomology.IsObject (blocks J V)) :
    Good ⟨_,w⟩ := by
  obtain ⟨v,⟨H⟩⟩ := id_nullhomotopic V
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  let Y := Spaces.plus (TopCat.of J)
  have : DiscreteTopology Y := inferInstanceAs (DiscreteTopology (J ⊕ (PUnit : Type u)))
  let Z : CW := ⟨Y,discrete_object Y⟩
  let f : BasedMap (blocks J V) Y :=
    ⟨⟨Sum.elim (fun z => Sum.inl z.1) Sum.inr,
      (continuous_sigma fun i => (show Continuous (fun _ : V => (Sum.inl i : Y)) from continuous_const)).sumElim continuous_inr⟩,rfl⟩
  let g : BasedMap Y (blocks J V) :=
    ⟨⟨Sum.elim (fun j => Sum.inl ⟨j,v⟩) Sum.inr,continuous_of_discreteTopology⟩,rfl⟩
  apply retract_good (X := ⟨_,w⟩) (Y := Z) f g _ (discrete_good Z)
  apply ContinuousMap.HomotopicRel.symm
  let p : (Σ _ : J, V × I) → blocks J V := fun z => Sum.inl ⟨z.1,H (z.2.2,z.2.1)⟩
  have cp : Continuous p := continuous_sigma fun _ =>
    continuous_inl.comp (continuous_sigmaMk.comp (H.continuous.comp continuous_swap))
  let e : I × (Σ _ : J, V) ≃ₜ (Σ _ : J, V × I) :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  let d : I × blocks J V ≃ₜ (I × (Σ _ : J, V)) ⊕ (I × (PUnit : Type u)) :=
    Homeomorph.prodSumDistrib
  let F : I × blocks J V → blocks J V :=
    Sum.elim (p ∘ e) (fun z => Sum.inr z.2) ∘ d
  have hc : Continuous F := ((cp.comp e.continuous).sumElim
    (continuous_inr.comp continuous_snd)).comp d.continuous
  refine ⟨⟨⟨⟨F,hc⟩,?_,?_⟩,?_⟩⟩
  · rintro (⟨j,x⟩|⟨⟩)
    · exact congrArg (fun y => (Sum.inl ⟨j,y⟩ : blocks J V)) (H.map_zero_left x)
    · rfl
  · rintro (⟨j,x⟩|⟨⟩)
    · exact congrArg (fun y => (Sum.inl ⟨j,y⟩ : blocks J V)) (H.map_one_left x)
    · rfl
  · rintro t _ (rfl : _ = (blocks J V).point)
    rfl

variable [CWStructure V]
local instance : CWStructure (blocks J V) := unionCW (fun _ : J => V)

lemma block_vertex : ∃ c, (blocks J V).point ∈ openCell (blocks J V) 0 c :=
  ⟨Sum.inr ⟨rfl⟩,union_point _⟩

lemma block_old (n : ℕ) (i : J) (y : V) :
    (Sum.inl ⟨i,y⟩ : blocks J V) ∈ skeletonLT (blocks J V) n ↔ y ∈ skeletonLT V n := by
  simp only [skeletonLT,mem_iUnion]
  constructor
  · rintro ⟨m,hm,c,z,hz⟩
    change unionIndex (fun _ : J => V) m at c
    rcases c with ⟨j,c⟩|h
    · change (Sum.inl ⟨j,interiorMap V m c z⟩ : blocks J V) = Sum.inl ⟨i,y⟩ at hz
      obtain ⟨rfl,h⟩ := Sigma.mk.inj (Sum.inl.inj hz)
      exact ⟨m,hm,c,z,eq_of_heq h⟩
    · cases hz
  · rintro ⟨m,hm,c,z,rfl⟩
    exact ⟨m,hm,Sum.inl ⟨i,c⟩,z,rfl⟩

end Blocks

theorem quotient_of_disks {X : Type u} [TopologicalSpace X] [CWStructure X]
    {Z : Type v} [TopologicalSpace Z] (f : Z → X) (hf : Continuous f)
    (h : ∀ n (c : Cell X n), ∃ g : C(Disk n,Z), ∀ z, f (g z) = characteristic X n c z) :
    IsQuotientMap f := by
  refine isQuotientMap_iff_isClosed.mpr ⟨?_,fun S =>
    ⟨fun hs => hs.preimage hf,fun hs => (CWStructure.weak_topology _).mpr ?_⟩⟩
  · intro x
    have hx : x ∈ ⋃ k, ⋃ c, openCell X k c := by rw [CWStructure.cover]; trivial
    obtain ⟨n,c,z,rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨g,hg⟩ := h n c
    exact ⟨_,hg (interiorInclusion n z)⟩
  · intro n c
    obtain ⟨g,hg⟩ := h n c
    rw [← show f ∘ g = characteristic X n c from funext hg]
    exact hs.preimage g.continuous

lemma disk_old {X : Type u} [TopologicalSpace X] [CWStructure X] {n : ℕ}
    (c : Cell X n) (z : Disk n) :
    characteristic X n c z ∉ skeletonLT X n ↔ ‖z.val‖ < 1 := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := interior_lift_of_not_old c z h
    exact (show ‖x.val‖ < 1 by simpa only [Metric.mem_ball,dist_zero_right] using x.property)
  · intro h
    let x : OpenDisk n := ⟨z.val,by simpa [Metric.mem_ball] using h⟩
    exact disjoint_left.mp (P202.Topology.openCellDisjointSkeletonLT n c) (mem_range_self x)

open JointGeometry.SpaceCofibers.Specs (BasedPair subspace inclusion)

theorem bounded_succ (n : ℕ) (ih : Bounded.{u} n) : Bounded.{u} (n+1) := by
  intro X C dim
  let : CWStructure X.val := C.val
  let J := Cell X.val (n+1)
  obtain ⟨V,D,e,_,rim⟩ := disk_model (n+1)
  let := D
  let Z := blocks J V
  let : CWStructure Z := unionCW (fun _ : J => ↥V)
  let Y := realize X.val C.property
  let B := realize Z (block_vertex J V)
  obtain ⟨A,hA,ga⟩ := low_pair Z (block_vertex J V) ih
  obtain ⟨L,hL,gl⟩ := low_pair X.val C.property ih
  let b : BasedMap B.toBasedSpace Y.toBasedSpace :=
    ⟨⟨Sum.elim (fun z : Σ _ : J, V => characteristic X.val (n+1) z.1 (e z.2))
       (fun _ => X.val.point), (continuous_sigma fun i =>
        (characteristic X.val (n+1) i).continuous.comp e.continuous).sumElim continuous_const⟩,rfl⟩
  have ml (x : X.val) : x ∈ L.subcomplex ↔ x ∈ skeletonLT X.val (n+1) := Set.ext_iff.mp hL x
  have ma (z : Z) : z ∈ A.subcomplex ↔ z ∈ skeletonLT Z (n+1) := Set.ext_iff.mp hA z
  have pre (z : B.toBasedSpace) : b z ∈ L.subcomplex ↔ z ∈ A.subcomplex := by
    rcases z with ⟨i,y⟩|⟨⟩
    · refine (ml _).trans (Iff.trans ?_ (ma _).symm)
      change characteristic X.val (n+1) i (e y) ∈ skeletonLT X.val (n+1) ↔
        (Sum.inl ⟨i,y⟩ : blocks J V) ∈ skeletonLT (blocks J V) (n+1)
      rw [block_old]
      exact not_iff_not.mp ((disk_old i (e y)).trans (rim y).symm)
    · exact iff_of_true L.point_mem A.point_mem
  have gb : Good (ofCW B) := by
    have : ContractibleSpace (Disk (n+1)) := (convex_closedBall _ _).contractibleSpace
      ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    have := e.contractibleSpace
    exact contractible_blocks J V (ofCW B).property
  apply attachment_good (B := B) (Y := Y) A L b pre _ _ ga gb gl
  · rintro (⟨i,y⟩|⟨⟩) hi (⟨j,z⟩|⟨⟩) hj h
    · have ho := mt (pre (Sum.inl ⟨i,y⟩)).mp hi
      have ho := mt (ml _).mpr ho
      obtain ⟨rfl,he⟩ := disk_fibre_unique i j (e y) (e z) h ho
      rw [e.injective he]
    · exact False.elim (hj A.point_mem)
    · exact False.elim (hi A.point_mem)
    · rfl
  · apply quotient_of_disks (X := X.val) _ ((inclusion L).hom.continuous.sumElim b.hom.continuous)
    intro k c
    rcases (show k ≤ n+1 from dim k ⟨c⟩).eq_or_lt with rfl|hk
    · refine ⟨⟨fun z => Sum.inr (Sum.inl ⟨c,e.symm z⟩),
        continuous_inr.comp (continuous_inl.comp (continuous_sigmaMk.comp e.symm.continuous))⟩,?_⟩
      intro z
      exact congrArg (characteristic X.val _ c) (e.apply_symm_apply z)
    · let χ : C(Disk k, X.val) := characteristic X.val k c
      have mem (z : Disk k) : χ.toFun z ∈ L.subcomplex := by
        apply (ml _).mpr
        exact P202.Topology.skeletonLT_mono (Nat.succ_le_of_lt hk)
          (closedCell_subset_skeletonLT k c (mem_range_self z))
      exact ⟨⟨fun z => Sum.inl ⟨_,mem z⟩,continuous_inl.comp
        (χ.continuous.subtype_mk _)⟩,fun _ => rfl⟩

theorem bounded (n : ℕ) : Bounded.{u} n := by
  induction n with
  | zero => exact dimension_zero
  | succ n ih => exact bounded_succ n ih

section Telescope
variable (X : Type u) [TopologicalSpace X] [CWStructure X]

abbrev stage (n : ℕ) := skeletonLT X (n+1)
def region : Set (X × ℝ) := {p | ∃ n : ℕ, p.1 ∈ stage X n ∧ ↑n ≤ p.2}
abbrev Tel := ↥(region X)
def proj : C(Tel X,X) := ⟨fun z => z.val.1,continuous_subtype_val.fst⟩

lemma up_closed {x : X} {t s : ℝ} (h : (x,t) ∈ region X) (le : t ≤ s) :
    (x,s) ∈ region X := by
  obtain ⟨n,hn,ht⟩ := h
  exact ⟨n,hn,ht.trans le⟩

open private cube_homotopy_extension from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback

open P202Specs.Topology KTheoryFoundations.Topology in
theorem proj_weak : IsWeakHomotopyEquivalence (proj X) := by
  apply (whiteheadCompatibility _).mp
  apply (RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mpr
  intro n u v h
  obtain ⟨A,ha,hv⟩ := P202.Topology.compactImageFiniteSupport v
  obtain ⟨m,hm⟩ := P202.Homology.CellularComparison.finiteSubcomplex_bounded X A ha
  have hi (x : UnitCube n) : (v x,(m : ℝ)) ∈ region X :=
    ⟨m,P202.Topology.skeletonLT_mono (Nat.le_succ m) (hm (hv (mem_range_self x))),le_rfl⟩
  let F : C(UnitCube n, Tel X) := ⟨fun x => ⟨_,hi x⟩,
    (v.continuous.prodMk continuous_const).subtype_mk _⟩
  let r (x : CubeBoundary n) (t : I) := (1-(t : ℝ)) * m + t * (u x).val.2
  have hr (x : CubeBoundary n) (t : I) : (v x,r x t) ∈ region X := by
    have hu : (v x,(u x).val.2) ∈ region X := by rw [← h x]; exact (u x).property
    rcases le_total (m : ℝ) (u x).val.2 with hle|hle
    · apply up_closed X (hi x)
      unfold r
      nlinarith [mul_le_mul_of_nonneg_left hle t.property.1]
    · apply up_closed X hu
      unfold r
      nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr t.property.2)]
  let b : C(↥(CubeBoundary n) × I, Tel X) := ⟨fun p => ⟨_,hr p.1 p.2⟩, by
    apply Continuous.subtype_mk
    unfold r
    fun_prop⟩
  obtain ⟨H,h0,hs⟩ := cube_homotopy_extension n F b (by
    intro x
    apply Subtype.ext
    exact Prod.ext rfl (show r x 0 = ↑m by simp [r]))
  let w : C(UnitCube n,Tel X) := ⟨fun x => H (x,1),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨w,?_,?_⟩
  · intro x
    change H (x.val,1) = u x
    rw [hs x 1]
    exact Subtype.ext (Prod.ext (h x).symm (show r x 1 = _ by simp [r]))
  · refine ⟨⟨⟨⟨fun p => proj X (H (p.2,p.1)),
      (proj X).continuous.comp (H.continuous.comp continuous_swap)⟩,?_,?_⟩,?_⟩⟩
    · intro x
      change proj X (H (x,0)) = v x
      rw [h0]
      rfl
    · exact fun _ => rfl
    · intro t x hx
      change proj X (H (x,t)) = v x
      rw [hs ⟨x,hx⟩ t]
      rfl
end Telescope

section Strips
open KTheoryFoundations.RelativeObstructionStages
open P202.Topology.CellularApproximation.Cylinder
variable (X : Type u) [TopologicalSpace X] [CWStructure X]
def layer (j : ℕ) : Subcomplex X :=
  withSkeletonLT ⟨fun _ => ∅,fun _ _ h => False.elim h⟩ (j+1)
lemma layer_eq (j : ℕ) : (layer X j).carrier = stage X j := by
  rw [layer,withSkeletonLT_carrier]
  simp [Subcomplex.carrier,stage]
abbrev S (j : ℕ) := ↥(layer X j)
local instance stageCW (j : ℕ) : CWStructure (S X j) := subcomplexCWStructure (layer X j)
local instance stripCW (j : ℕ) : CWStructure (I × S X j) := cylinderCWStructure _
lemma stage_dim (j k : ℕ) (c : Cell (S X j) k) : k ≤ j :=
  Nat.le_of_lt_succ (c.property.resolve_left fun h => h)

def tile (j : ℕ) : C(I × S X j,Tel X) :=
  ⟨fun p => ⟨(p.2.val,(j : ℝ) + p.1),j,by rw [← layer_eq]; exact p.2.property,
    le_add_of_nonneg_right p.1.property.1⟩,by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))⟩

lemma tile_embed (j : ℕ) : IsClosedEmbedding (tile X j) := by
  have h : IsClosedEmbedding ((Subtype.val : Tel X → X × ℝ) ∘ tile X j) := by
    have h₁ : IsClosedEmbedding (fun t : I => (j : ℝ) + t) :=
      (Homeomorph.addLeft (j : ℝ)).isClosedEmbedding.comp
        isClosed_Icc.isClosedEmbedding_subtypeVal
    have h₂ := (P202.Topology.subcomplexClosed (layer X j)).isClosedEmbedding_subtypeVal
    exact (h₂.prodMap h₁).comp (Homeomorph.prodComm _ _).isClosedEmbedding
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp h.isEmbedding,?_⟩
  rw [show range (tile X j) = (Subtype.val : Tel X → _) ⁻¹'
      range ((Subtype.val : Tel X → _) ∘ tile X j) by
    rw [range_comp,preimage_image_eq _ Subtype.val_injective]]
  exact h.isClosed_range.preimage continuous_subtype_val

lemma tile_cover (z : Tel X) : ∃ j, z ∈ range (tile X j) := by
  obtain ⟨⟨x,r⟩,n,hx,hr⟩ := z
  change ↑n ≤ r at hr
  have h0 : 0 ≤ r := (Nat.cast_nonneg n).trans hr
  let j := ⌊r⌋₊
  have hj : n ≤ j := Nat.le_floor hr
  have hx' : x ∈ (layer X j).carrier := by
    rw [layer_eq]
    exact P202.Topology.skeletonLT_mono (Nat.succ_le_succ hj) hx
  let t : I := ⟨r-j,sub_nonneg.mpr (Nat.floor_le h0),by
    have : r < (j : ℝ) + 1 := Nat.lt_floor_add_one r
    linarith⟩
  exact ⟨j,⟨t,⟨x,hx'⟩⟩,Subtype.ext (Prod.ext rfl (add_sub_cancel _ _))⟩

lemma strips_closed (F : ℕ → Set (Tel X)) (hf : ∀ j, IsClosed (F j))
    (sub : ∀ j, F j ⊆ range (tile X j)) : IsClosed (⋃ j, F j) := by
  apply LocallyFinite.isClosed_iUnion _ hf
  intro z
  obtain ⟨n,hn⟩ := exists_nat_gt z.val.2
  refine ⟨{w | w.val.2 < n},(isOpen_lt (continuous_subtype_val.snd)
    continuous_const).mem_nhds hn,(finite_lt_nat n).subset ?_⟩
  rintro j ⟨w,hw,hwn⟩
  obtain ⟨⟨t,x⟩,rfl⟩ := sub j hw
  change (j : ℝ) + t < n at hwn
  exact_mod_cast (show (j : ℝ) < n from lt_of_le_of_lt
    (le_add_of_nonneg_right t.property.1) hwn)

lemma tile_test (B : Set (Tel X)) (h : ∀ j, IsClosed (tile X j ⁻¹' B)) : IsClosed B := by
  have eq : B = ⋃ j, tile X j '' (tile X j ⁻¹' B) := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,x,rfl⟩ := tile_cover X z
      exact mem_iUnion.mpr ⟨j,x,hz,rfl⟩
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact image_preimage_subset _ _ hj
  exact eq.symm ▸ strips_closed X _ (fun j => (tile_embed X j).isClosedMap _ (h j))
    (fun _ => image_subset_range _ _)

def primary (j : ℕ) : ∀ {n}, CylinderCell (S X j) n → Prop
  | _, .horizontal _ b _ => b = false
  | _, .prism _ _ => True

abbrev TileIndex (n : ℕ) := Σ j, {c : CylinderCell (S X j) n // primary X j c}

@[instance_reducible] def telCells : CellStructure (Tel X) where
  Cell := TileIndex X
  characteristic n a := (tile X a.1).comp (characteristic (I × S X a.1) n a.2.val)
local instance : CellStructure (Tel X) := telCells X

def raiseCell (j n : ℕ) (c : Cell (S X j) n) : Cell (S X (j+1)) n :=
  ⟨c.val,Or.inr (by have := stage_dim X j n c; omega)⟩

def tileIndex (j : ℕ) : ∀ {n}, CylinderCell (S X j) n → TileIndex X n
  | _, .horizontal n false c => ⟨j,.horizontal n false c,rfl⟩
  | _, .horizontal n true c => ⟨j+1,.horizontal n false (raiseCell X j n c),rfl⟩
  | _, .prism n c => ⟨j,.prism n c,trivial⟩

lemma tile_char (j n : ℕ) (c : Cell (I × S X j) n) (z : Disk n) :
    characteristic (Tel X) n (tileIndex X j c) z =
      tile X j (characteristic (I × S X j) n c z) := by
  change CylinderCell (S X j) n at c
  cases c with
  | prism => rfl
  | horizontal n b c =>
    cases b
    · rfl
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · change ((j+1 : ℕ) : ℝ) + (0 : I) = (j : ℝ) + (1 : I)
        simp

lemma tile_open (j n : ℕ) (c : Cell (I × S X j) n) :
    openCell (Tel X) n (tileIndex X j c) = tile X j '' openCell (I × S X j) n c := by
  rw [openCell,openCell,← range_comp]
  exact congrArg range (funext fun x => tile_char X j n c (interiorInclusion n x))

lemma index_time (j n : ℕ) (c : CylinderCell (S X j) n) (hc : primary X j c)
    {p : I × S X j} (hp : p ∈ openCell (I × S X j) n c) :
    (p.1 : ℝ) < 1 := by
  cases c with
  | horizontal n b c =>
    rw [openCell_horizontal] at hp
    have h : b = false := hc
    rw [mem_singleton_iff.mp hp.1,h]
    exact zero_lt_one
  | prism n c =>
    rw [openCell_prism] at hp
    exact hp.1.2

lemma tile_unique (j k : ℕ) (p : I × S X j) (q : I × S X k)
    (hp : (p.1 : ℝ) < 1) (hq : (q.1 : ℝ) < 1) (h : tile X j p = tile X k q) : j = k := by
  have he : (j : ℝ) + p.1 = k + (q.1 : ℝ) := congrArg (fun z => z.val.2) h
  have hj : (j : ℝ) < ↑(k+1 : ℕ) := by push_cast; linarith [p.1.property.1]
  have hk : (k : ℝ) < ↑(j+1 : ℕ) := by push_cast; linarith [q.1.property.1]
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast hj))
    (Nat.le_of_lt_succ (by exact_mod_cast hk))

lemma tel_disjoint : (univ : Set (Σ n, Cell (Tel X) n)).PairwiseDisjoint
    (fun c => openCell (Tel X) c.1 c.2) := by
  rintro ⟨n,j,a,ha⟩ _ ⟨m,k,b,hb⟩ _ ne
  apply disjoint_left.mpr
  rintro z ⟨x,rfl⟩ ⟨y,h⟩
  have e := tile_unique X k j (interiorMap (I × S X k) m b y)
    (interiorMap (I × S X j) n a x) (index_time X k m b hb (mem_range_self y))
    (index_time X j n a ha (mem_range_self x)) h
  subst k
  have eq : interiorMap (I × S X j) m b y = interiorMap (I × S X j) n a x :=
    (tile_embed X j).injective h
  have e' : (⟨n,a⟩ : Σ l, Cell (I × S X j) l) = ⟨m,b⟩ :=
    cellIndex_unique (mem_range_self x) ⟨y,eq⟩
  cases e'
  exact ne rfl

@[instance_reducible] def telCW : CWStructure (Tel X) := by
  classical
  refine P202.Topology.cwStructureOfWeak ?_ (tel_disjoint X) ?_ ?_ ?_ ?_
  · rintro n ⟨j,c,hc⟩
    exact (tile_embed X j).isEmbedding.comp (CWStructure.interior_embedding (X := I × S X j) n c)
  · apply eq_univ_of_forall
    intro z
    obtain ⟨j,p,rfl⟩ := tile_cover X z
    have hp : p ∈ ⋃ n, ⋃ c, openCell (I × S X j) n c := by rw [CWStructure.cover]; trivial
    obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion₂.mpr ⟨n,tileIndex X j c,by rw [tile_open]; exact mem_image_of_mem _ hc⟩
  · rintro n ⟨j,c,hc⟩ z _
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp
      (CWStructure.boundary_lands (X := I × S X j) n c (mem_univ z))
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    refine mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨tileIndex X j d,?_⟩⟩
    rw [tile_open]
    exact mem_image_of_mem _ hd
  · rintro n ⟨j,c,hc⟩
    obtain ⟨F,hF⟩ := CWStructure.closure_finite (X := I × S X j) n c
    let g : (Σ k, Cell (I × S X j) k) → (Σ k, Cell (Tel X) k) :=
      fun d => ⟨d.1,tileIndex X j d.2⟩
    refine ⟨F.image g,?_⟩
    rintro z ⟨x,rfl⟩
    obtain ⟨d,hd,h⟩ := mem_iUnion₂.mp (hF (mem_range_self x))
    refine mem_iUnion₂.mpr ⟨g d,Finset.mem_image_of_mem g hd,?_⟩
    change _ ∈ openCell (Tel X) d.1 (tileIndex X j d.2)
    rw [tile_open]
    exact mem_image_of_mem _ h
  · intro B
    refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,fun h => tile_test X B ?_⟩
    intro j
    apply (CWStructure.weak_topology _).mpr
    intro n c
    rw [← preimage_comp,show tile X j ∘ characteristic (I × S X j) n c =
      characteristic (Tel X) n (tileIndex X j c) from funext (fun z => (tile_char X j n c z).symm)]
    exact h _ _
end Strips

open JointGeometry.SpaceCofibers.Specs (BasedPair subspace inclusion)
open Cohomology (CW IsObject)

section Packs
variable {J : Type u} (V : J → Type u) [∀ i, TopologicalSpace (V i)]
    [∀ i, CWStructure (V i)]

abbrev box := based (UnionSpace V) (Sum.inr PUnit.unit)
local instance boxCW : CWStructure (box V) := unionCW V

def pack : BasedCW.{u} := realize (box V) ⟨Sum.inr ⟨rfl⟩,union_point V⟩

def Saturated (R : Set (Σ i, V i)) : Prop :=
  ∀ i n (c : Cell (V i) n) x y, x ∈ openCell (V i) n c → y ∈ openCell (V i) n c →
    Sigma.mk i x ∈ R → Sigma.mk i y ∈ R

def subPack (R : Set (Σ i, V i)) (cl : IsClosed R) (sat : Saturated V R) :
    BasedPair (pack V) := by
  let U : Set (box V) := {z | Sum.elim (fun a => a ∈ R) (fun _ => True) z}
  have hU : IsClosed U := isClosed_sum_iff.mpr ⟨cl,isClosed_discrete _⟩
  letI := mathlibCW (box V).point
  refine ⟨⟨U,fun n => {c | openCell (box V) n c ⊆ U},hU,?_⟩,trivial⟩
  rw [empty_union]
  ext x
  constructor
  · intro hx
    obtain ⟨n,⟨c,hc⟩,h⟩ := mem_iUnion₂.mp hx
    change x ∈ mathlibCellMap (box V).point n c '' Metric.ball 0 1 at h
    rw [mathlibCellMap_open_image] at h
    exact hc h
  · intro hx
    have h : x ∈ ⋃ n, ⋃ c, openCell (box V) n c := by rw [CWStructure.cover]; trivial
    obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp h
    have sub : openCell (box V) n c ⊆ U := by
      change unionIndex V n at c
      rcases c with ⟨i,c⟩|e
      · let : CellStructure (UnionSpace V) := unionCells V
        change x ∈ openCell (UnionSpace V) n (Sum.inl ⟨i,c⟩) at hc
        rw [union_open V] at hc
        obtain ⟨a,ha,rfl⟩ := hc
        change openCell (UnionSpace V) n (Sum.inl ⟨i,c⟩) ⊆ U
        rw [union_open V]
        rintro _ ⟨b,hb,rfl⟩
        exact sat i n c a b ha hb hx
      · rintro _ ⟨z,rfl⟩
        exact True.intro
    refine mem_iUnion₂.mpr ⟨n,⟨c,sub⟩,?_⟩
    change x ∈ mathlibCellMap (box V).point n c '' Metric.ball 0 1
    rwa [mathlibCellMap_open_image]

abbrev Aug (W : Type u) [TopologicalSpace W] := Spaces.plus (TopCat.of W)
def PlusGood (W : Type u) [TopologicalSpace W] : Prop :=
  ∃ w : IsObject (Aug W), Good ⟨_,w⟩

lemma pack_good (h : ∀ i, PlusGood (V i)) : Good (ofCW (pack V)) := by
  choose v hv using h
  exact sum_good (fun i => TopCat.of (V i)) (ofCW (pack V)).property v hv

lemma image_good {K : Type u} (W : K → Type u) [∀ k, TopologicalSpace (W k)]
    [∀ k, CWStructure (W k)] (h : ∀ k, PlusGood (W k))
    (f : (Σ k, W k) → (Σ i, V i)) (hf : IsClosedEmbedding f)
    (sat : Saturated V (range f)) :
    Good (ofCW (subspaceCW (subPack V (range f) hf.isClosed_range sat))) := by
  let A := subPack V (range f) hf.isClosed_range sat
  let F : box W → box V := Sum.map f id
  have emb : IsEmbedding F := (show IsClosedEmbedding F from
    .of_continuous_injective_isClosedMap (hf.continuous.sumMap continuous_id)
      (hf.injective.sumMap Function.injective_id) (hf.isClosedMap.sumMap IsClosedMap.id)).isEmbedding
  have eq : range F = (A.subcomplex : Set (pack V).toBasedSpace) := by
    ext x
    rcases x with z|⟨⟩
    · change (∃ y, Sum.map f (id : PUnit.{u+1} → _) y = Sum.inl z) ↔ ∃ w, f w = z
      constructor
      · rintro ⟨y|y,h⟩
        · exact ⟨y,Sum.inl.inj h⟩
        · cases h
      · rintro ⟨y,rfl⟩
        exact ⟨Sum.inl y,rfl⟩
    · exact iff_of_true ⟨Sum.inr PUnit.unit,rfl⟩ A.point_mem
  let e := emb.toHomeomorph.trans (Homeomorph.setCongr eq)
  exact homeo_good (X := ofCW (pack W)) (Y := ofCW (subspaceCW A)) e rfl (pack_good W h)
end Packs

abbrev single (V : Type u) := fun _ : PUnit.{u+1} => V

def singleHomeo (V : Type u) [TopologicalSpace V] : box (single V) ≃ₜ Aug V :=
  let e : (Σ _ : PUnit.{u+1}, V) ≃ₜ V :=
    { toFun := fun z => z.2
      invFun := fun x => ⟨PUnit.unit,x⟩
      left_inv := by rintro ⟨⟨⟩,x⟩; rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_sigma fun _ => continuous_id
      continuous_invFun := continuous_sigmaMk («σ» := single V) (i := PUnit.unit) }
  e.sumCongr (Homeomorph.refl _)

theorem plus_of_pack {V : Type u} [TopologicalSpace V] [CWStructure V]
    (h : Good (ofCW (pack (single V)))) : PlusGood V := by
  let X := ofCW (pack (single V))
  let w := transport_object (Y := Aug V) X (singleHomeo V) rfl
  exact ⟨w,homeo_good (X := X) (Y := ⟨_,w⟩) (singleHomeo V) rfl h⟩

theorem plus_bounded {V : Type u} [TopologicalSpace V] [CWStructure V]
    (n : ℕ) (dim : ∀ k, Cell V k → k ≤ n) : PlusGood V := by
  apply plus_of_pack
  apply bounded n _ ⟨unionCW (single V),Sum.inr ⟨rfl⟩,union_point (single V)⟩
  rintro k ⟨c⟩
  change unionIndex (single V) k at c
  rcases c with ⟨i,c⟩|⟨⟨rfl⟩⟩
  · exact dim k c
  · exact Nat.zero_le _

section Decomposition
open P202.Topology.CellularApproximation.Cylinder
variable (X : Type u) [TopologicalSpace X] [CWStructure X]
attribute [local instance] stageCW stripCW
local instance : CWStructure (Tel X) := telCW X
abbrev Levels := ULift.{u} ℕ
abbrev Pieces (j : Levels.{u}) := S X j.down
abbrev Strips (j : Levels.{u}) := I × S X j.down
abbrev Ends (j : Levels.{u} × Bool) := S X j.1.down

def row (j : ℕ) (x : S X j) := tile X j (0,x)
lemma closedMk {D : Type u} [TopologicalSpace D] (t : I) : IsClosedEmbedding (Prod.mk t : D → I × D) := by
  refine ⟨isEmbedding_prodMkRight _,?_⟩
  rw [show range (Prod.mk t : D → I × D) = Prod.fst ⁻¹' {t} by
    ext ⟨a,b⟩; exact ⟨fun ⟨x,h⟩ => (congrArg Prod.fst h).symm,fun (h : a = t) => ⟨b,by rw [h]⟩⟩]
  exact isClosed_singleton.preimage continuous_fst


lemma row_embed (j : ℕ) : IsClosedEmbedding (row X j) := by
  apply (tile_embed X j).comp
  exact closedMk _

def rows : (Σ j, Pieces X j) → (Σ i, single (Tel X) i) :=
  fun z => ⟨PUnit.unit,row X z.1.down z.2⟩

lemma rows_embed : IsClosedEmbedding (rows X) := by
  let r : (Σ j, Pieces X j) → Tel X := fun z => row X z.1.down z.2
  apply (show IsClosedEmbedding (Sigma.mk (β := single (Tel X)) PUnit.unit) from .sigmaMk).comp (f := r)
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact continuous_sigma fun j => (row_embed X j.down).continuous
  · rintro ⟨⟨j⟩,x⟩ ⟨⟨k⟩,y⟩ he
    have e := tile_unique X j k (0,x) (0,y) zero_lt_one zero_lt_one he
    subst k
    have h : x = y := (row_embed X j).injective he
    rw [h]
  · intro F hf
    have eq : r '' F = ⋃ j : ℕ, row X j '' (Sigma.mk (β := Pieces X) ⟨j⟩ ⁻¹' F) := by
      ext z
      constructor
      · rintro ⟨⟨⟨j⟩,x⟩,hx,rfl⟩
        exact mem_iUnion.mpr ⟨j,x,hx,rfl⟩
      · intro hz
        obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp hz
        exact ⟨⟨⟨j⟩,x⟩,hx,rfl⟩
    rw [eq]
    apply strips_closed X
    · exact fun j => (row_embed X j).isClosedMap _ (hf.preimage continuous_sigmaMk)
    · rintro j _ ⟨x,_,rfl⟩
      exact ⟨(0,x),rfl⟩

def ends : (Σ j, Ends X j) → (Σ i, Strips X i) :=
  fun z => ⟨z.1.1,endpoint z.1.2,z.2⟩

lemma ends_range (j : Levels.{u}) (t : I) (x : S X j.down) :
    Sigma.mk (β := Strips X) j (t,x) ∈ range (ends X) ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨⟨⟨i,b⟩,y⟩,h⟩
    have ht : endpoint b = t := congrArg (fun z => z.2.1) h
    cases b
    · exact Or.inl ht.symm
    · exact Or.inr ht.symm
  · rintro (rfl|rfl)
    · exact ⟨⟨(j,false),x⟩,rfl⟩
    · exact ⟨⟨(j,true),x⟩,rfl⟩

lemma ends_embed : IsClosedEmbedding (ends X) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · apply continuous_sigma
    intro j
    exact (continuous_sigmaMk («σ» := Strips X) (i := j.1)).comp (closedMk (D := S X j.1.down) (endpoint j.2)).continuous
  · rintro ⟨⟨i,a⟩,x⟩ ⟨⟨j,b⟩,y⟩ h
    have he : i = j := congrArg Sigma.fst h
    subst j
    have h' : (endpoint a,x) = (endpoint b,y) := eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨hab,hxy⟩ := Prod.mk.inj h'
    have e : a = b := by cases a <;> cases b <;> simp_all [endpoint]
    subst b
    subst y
    rfl
  · intro F hf
    apply isClosed_sigma_iff.mpr
    intro j
    let g (b : Bool) (x : S X j.down) := (endpoint b,x)
    have eq : Sigma.mk j ⁻¹' (ends X '' F) =
        ⋃ b, g b '' (Sigma.mk (β := Ends X) (j,b) ⁻¹' F) := by
      ext p
      constructor
      · rintro ⟨⟨⟨i,b⟩,y⟩,hy,h⟩
        have e : i = j := congrArg Sigma.fst h
        subst i
        exact mem_iUnion.mpr ⟨b,y,hy,eq_of_heq (Sigma.mk.inj h).2⟩
      · intro h
        obtain ⟨b,y,hy,rfl⟩ := mem_iUnion.mp h
        exact ⟨⟨(j,b),y⟩,hy,rfl⟩
    rw [eq]
    exact isClosed_iUnion_of_finite fun b =>
      (show IsClosedEmbedding (g b) from closedMk _).isClosedMap _
        (hf.preimage continuous_sigmaMk)

lemma rows_tile (j : ℕ) (p : I × S X j) :
    Sigma.mk (β := single (Tel X)) PUnit.unit (tile X j p) ∈ range (rows X) ↔
      p.1 = 0 ∨ p.1 = 1 := by
  constructor
  · rintro ⟨⟨⟨k⟩,x⟩,h⟩
    have e : tile X k (0,x) = tile X j p := eq_of_heq (Sigma.mk.inj h).2
    rcases (show p.1 ≤ (1 : I) from p.1.property.2).eq_or_lt with ht|ht
    · exact Or.inr ht
    obtain rfl := tile_unique X k j (0,x) p zero_lt_one ht e
    exact Or.inl (congrArg Prod.fst ((tile_embed X k).injective e)).symm
  · rcases p with ⟨t,x⟩
    change t = 0 ∨ t = 1 → _
    rintro (rfl|rfl)
    · exact ⟨⟨⟨j⟩,x⟩,rfl⟩
    · have hx : x.val ∈ (layer X (j+1)).carrier := by
        rw [layer_eq]
        apply P202.Topology.skeletonLT_mono (Nat.le_succ (j+1))
        rw [← show (layer X j).carrier = skeletonLT X (j+1) from layer_eq X j]
        exact x.property
      refine ⟨⟨⟨j+1⟩,⟨_,hx⟩⟩,?_⟩
      apply congrArg (Sigma.mk (β := single (Tel X)) PUnit.unit)
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change ((j+1 : ℕ) : ℝ) + (0 : I) = (j : ℝ) + (1 : I)
        simp

lemma strip_sat (j n : ℕ) (c : Cell (I × S X j) n) (x y : I × S X j)
    (hx : x ∈ openCell (I × S X j) n c) (hy : y ∈ openCell (I × S X j) n c)
    (h : x.1 = 0 ∨ x.1 = 1) : y.1 = 0 ∨ y.1 = 1 := by
  change CylinderCell (S X j) n at c
  cases c with
  | horizontal m b d =>
    rw [openCell_horizontal] at hy
    rw [mem_singleton_iff.mp hy.1]
    cases b <;> simp [endpoint]
  | prism m d =>
    rw [openCell_prism] at hx
    exact (h.elim hx.1.1.ne' hx.1.2.ne).elim

lemma rows_sat : Saturated (single (Tel X)) (range (rows X)) := by
  rintro ⟨⟩ n ⟨j,c,hc⟩ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
  exact (rows_tile X j (interiorMap (I × S X j) n c y)).mpr
    (strip_sat X j n c _ _ (mem_range_self x) (mem_range_self y)
      ((rows_tile X j (interiorMap (I × S X j) n c x)).mp h))

lemma ends_sat : Saturated (Strips X) (range (ends X)) := by
  intro j n c x y hx hy h
  exact (ends_range X j y.1 y.2).mpr (strip_sat X j.down n c x y hx hy
    ((ends_range X j x.1 x.2).mp h))

def assemble : BasedMap (box (Strips X)) (box (single (Tel X))) where
  hom := ⟨Sum.elim (fun z => Sum.inl ⟨PUnit.unit,tile X z.1.down z.2⟩) Sum.inr,by
    apply Continuous.sumElim _ continuous_inr
    apply continuous_sigma
    intro j
    exact continuous_inl.comp ((continuous_sigmaMk («σ» := single (Tel X))
      (i := PUnit.unit)).comp (tile X j.down).continuous)⟩
  point_eq := rfl

lemma assemble_quotient : IsQuotientMap (assemble X) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨?_,fun U =>
    ⟨fun h => h.preimage (assemble X).hom.continuous,fun h => ?_⟩⟩
  · rintro (⟨⟨⟩,z⟩|⟨⟩)
    · obtain ⟨j,p,rfl⟩ := tile_cover X z
      exact ⟨Sum.inl ⟨⟨j⟩,p⟩,rfl⟩
    · exact ⟨Sum.inr PUnit.unit,rfl⟩
  · apply isClosed_sum_iff.mpr
    refine ⟨isClosed_sigma_iff.mpr ?_,isClosed_discrete _⟩
    rintro ⟨⟩
    apply tile_test X
    intro j
    exact isClosed_sigma_iff.mp (isClosed_sum_iff.mp h).1 ⟨j⟩

theorem tel_good : PlusGood (Tel X) := by
  apply plus_of_pack
  let B := pack (Strips X)
  let Y := pack (single (Tel X))
  let A := subPack (Strips X) (range (ends X)) (ends_embed X).isClosed_range (ends_sat X)
  let L := subPack (single (Tel X)) (range (rows X)) (rows_embed X).isClosed_range (rows_sat X)
  have ga : Good (ofCW (subspaceCW A)) :=
    image_good (Strips X) (Ends X) (fun j => plus_bounded _ (stage_dim X j.1.down))
      _ (ends_embed X) (ends_sat X)
  have gl : Good (ofCW (subspaceCW L)) :=
    image_good (single (Tel X)) (Pieces X) (fun j => plus_bounded _ (stage_dim X j.down))
      _ (rows_embed X) (rows_sat X)
  have gb : Good (ofCW B) := by
    apply pack_good (Strips X)
    intro j
    apply plus_bounded (j.down+1)
    intro k c
    change CylinderCell (S X j.down) k at c
    cases c with
    | horizontal k b d => exact (stage_dim X _ k d).trans (Nat.le_succ _)
    | prism k d => exact Nat.succ_le_succ (stage_dim X _ k d)
  apply attachment_good (B := B) (Y := Y) A L (assemble X) _ _ _ ga gb gl
  · rintro (⟨j,p⟩|⟨⟩)
    · exact (rows_tile X j.down p).trans (ends_range X j p.1 p.2).symm
    · exact iff_of_true L.point_mem A.point_mem
  · rintro (⟨⟨j⟩,p⟩|⟨⟩) hp (⟨⟨k⟩,q⟩|⟨⟩) hq h
    · have ht (i : ℕ) (x : I × S X i)
          (hh : (Sum.inl ⟨⟨i⟩,x⟩ : box (Strips X)) ∉ A.subcomplex) : (x.1 : ℝ) < 1 := by
        apply (show x.1 ≤ (1 : I) from x.1.property.2).lt_of_ne
        exact fun e => hh ((ends_range X ⟨i⟩ x.1 x.2).mpr (Or.inr e))
      have e : tile X j p = tile X k q := eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      obtain rfl := tile_unique X j k p q (ht j p hp) (ht k q hq) e
      rw [(tile_embed X j).injective e]
    · exact False.elim (hq A.point_mem)
    · exact False.elim (hp A.point_mem)
    · rfl
  · exact IsQuotientMap.of_comp (f := Sum.inr) continuous_inr
      ((inclusion L).hom.continuous.sumElim (assemble X).hom.continuous) (assemble_quotient X)
end Decomposition

theorem plusGood_all (V : Type u) [TopologicalSpace V] [CWStructure V] : PlusGood V := by
  let : CWStructure (Tel V) := telCW V
  obtain ⟨s,_,⟨H⟩⟩ := P202.Topology.whitehead (proj V) (proj_weak V)
  obtain ⟨w,hw⟩ := tel_good V
  let X := ofCW (pack (single V))
  let wx := transport_object (Y := Aug V) X (singleHomeo V) rfl
  let f := TheoriesSpec.plusMap (A := TopCat.of V) (X := TopCat.of (Tel V)) s
  let g := TheoriesSpec.plusMap (A := TopCat.of (Tel V)) (X := TopCat.of V) (proj V)
  refine ⟨wx,retract_good (X := ⟨_,wx⟩) (Y := ⟨_,w⟩) f g ?_ hw⟩
  let d : I × Aug V ≃ₜ (I × V) ⊕ (I × PUnit.{u+1}) := Homeomorph.prodSumDistrib
  let F : I × Aug V → Aug V :=
    Sum.elim (fun p => Sum.inl (H p)) (fun p : I × PUnit.{u+1} => Sum.inr p.2) ∘ d
  have hc : Continuous F :=
    ((continuous_inl.comp H.continuous).sumElim (continuous_inr.comp continuous_snd)).comp d.continuous
  refine ⟨⟨⟨⟨F,hc⟩,?_,?_⟩,?_⟩⟩
  · rintro (x|⟨⟩)
    · exact congrArg Sum.inl (H.map_zero_left x)
    · rfl
  · rintro (x|⟨⟩)
    · exact congrArg Sum.inl (H.map_one_left x)
    · rfl
  · rintro t _ (rfl : _ = (Aug V).point)
    rfl

open JointGeometry.SpaceCofibers.Specs (quotient quotientMap pair)
open private quotientCW from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM

theorem all_good (X : CW.{u}) : Good X := by
  obtain ⟨C⟩ := X.property.2
  let : CWStructure X.val := C.val
  let V := single X.val
  let Y := pack V
  let pt : Σ i, V i := ⟨PUnit.unit,X.val.point⟩
  have hs : Saturated V {pt} := by
    rintro ⟨⟩ n c x y hx hy (h : Sigma.mk (β := V) PUnit.unit x = pt)
    have he : x = X.val.point := eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨j,hj⟩ := C.property
    have e : (⟨n,c⟩ : Σ k, Cell X.val k) = ⟨0,j⟩ :=
      cellIndex_unique hx (he.symm ▸ hj)
    cases e
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    rw [Subsingleton.elim b a]
    exact h
  let A := subPack V {pt} isClosed_singleton hs
  have ha : Good (ofCW (subspaceCW A)) := by
    let : T2Space Y.toBasedSpace := Y.hausdorff
    have fin : (A.subcomplex : Set Y.toBasedSpace).Finite := by
      apply (finite_singleton (Sum.inl pt : box V) |>.insert (box V).point).subset
      rintro (z|⟨⟩) hz
      · exact Or.inr (congrArg Sum.inl (show z = pt from hz))
      · exact Or.inl rfl
    have hd : DiscreteTopology (ofCW (subspaceCW A)).val := isDiscrete_iff_discreteTopology.mp fin.isDiscrete
    exact discrete_good (ofCW (subspaceCW A))
  obtain ⟨w,hw⟩ := plusGood_all X.val
  have gy : Good (ofCW Y) := homeo_good (X := ⟨_,w⟩) (Y := ofCW Y)
    (singleHomeo X.val).symm rfl hw
  have gq := pair_cone A ha gy
  let f : BasedMap X.val (quotient A) :=
    ⟨⟨fun x => quotientMap A (Sum.inl ⟨PUnit.unit,x⟩),
      (quotientMap A).hom.continuous.comp (continuous_inl.comp
        (continuous_sigmaMk («σ» := V) (i := PUnit.unit)))⟩,
      Quotient.sound (Or.inr ⟨show pt ∈ ({pt} : Set _) from rfl,A.point_mem⟩)⟩
  let p : Y.toBasedSpace → X.val := Sum.elim (fun z => z.2) (fun _ => X.val.point)
  have cp : Continuous p := (continuous_sigma fun _ => continuous_id).sumElim continuous_const
  have hp (x : Y.toBasedSpace) (hx : x ∈ A.subcomplex) : p x = X.val.point := by
    rcases x with z|z
    · exact congrArg (fun t : Σ i, V i => t.2) (show z = pt from hx)
    · rfl
  have rel : ∀ x y, (P202Specs.GoodPairQuotient.collapseSetoid (pair A)).r x y → p x = p y := by
    rintro x y (rfl|⟨hx,hy⟩)
    · rfl
    · exact (hp x hx).trans (hp y hy).symm
  let g : BasedMap (quotient A) X.val :=
    ⟨⟨Quotient.lift p rel,continuous_quot_lift _ cp⟩,rfl⟩
  exact retract_good (X := X) (Y := ofCW (quotientCW A)) f g
    (ContinuousMap.HomotopicRel.refl _) gq

end Geometry

theorem detect_of_good (all : ∀ X : CW.{u}, Good X) : EMCellComparisonSpec.detect.{u} := by
  intro T U a nat sph _ j X
  exact all X T U j ⟨a j,nat j,fun n Z e h => sph n Z e h j⟩

/-- Sphere detection for natural additive comparisons, with no compatibility
assumption on the suspension isomorphisms. -/
theorem detect : EMCellComparisonSpec.detect.{u} :=
  detect_of_good Geometry.all_good

end IndexGeometry.TOP05.EMCellComparison
