import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Pointed
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.OperatorSegal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentDiscrete
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SimplicialOperators
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.InertChoices
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentComposition

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Limits Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.SOp
open Specs.JointFoundations.FND08.Operadic Specs.JointFoundations.FND08.OperatorSegal
noncomputable section
namespace JointFoundations.FND08.OperatorSegal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] uliftCategory

attribute [local instance] base
lemma discrete : HC.DiscreteHoms (S := base.{u}) FinStar :=
  fun _ _ _ x => ⟨x,rfl⟩
attribute [local instance 10] HC.vertices

def readBase : Specs.JointFoundations.FND08.CoherentNerve FinStar ⟶ Base.{u} where
  app d := ↾fun F => {
    obj := fun i => ULift.up (F.obj i)
    map := fun {_ _} f => ((HCDiscrete.read discrete F).map f).down
    map_id := fun i => congrArg ULift.down ((HCDiscrete.read discrete F).map_id i)
    map_comp := fun f g => congrArg ULift.down ((HCDiscrete.read discrete F).map_comp f g) }
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro D
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j g
    rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact congrArg ULift.down (HCDiscrete.corner_eq discrete (D.map _ _) _ _).symm

variable (P : SimplicialOperad.{v,u,w})
abbrev E := Specs.JointFoundations.FND08.CoherentNerve (Obj P)

def proj : E P ⟶ Base where
  app d := ↾fun D => {
    obj := fun i => ULift.up (D.obj i).1
    map := fun {_ _} f => (readBase.app d (HC.comp D (SOp.projection P))).map f
    map_id := fun i => (readBase.app d (HC.comp D (SOp.projection P))).map_id i
    map_comp := fun f g => (readBase.app d (HC.comp D (SOp.projection P))).map_comp f g }
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro D
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j h
    rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact congrArg ULift.down (HCDiscrete.corner_eq discrete
      ((HC.comp D (SOp.projection P)).map _ _) _ _).symm

lemma proj_labels : Large.labels P (proj P) := by
  intro d D
  refine ⟨fun i => rfl, ?_⟩
  intro i j f e r a ha
  have he : (D.map i j).app e r = a := eq_of_heq ha
  subst a
  let F := HC.comp D (SOp.projection P)
  obtain ⟨x,hx⟩ := cubeConstant discrete i j (leOfHom f) _ _ (F.map i j)
  exact heq_of_eq (congrArg ULift.down ((hx _ (HCDiscrete.corner (leOfHom f))).trans
    (hx _ r).symm))

lemma inner {T : SSet.{u}} [Quasicategory T] (p : T ⟶ Base) : IsInnerFibration p := by
  constructor
  rintro _ _ _ ⟨i,h0,hn⟩
  constructor
  intro a b sq
  obtain ⟨z,hz⟩ := Quasicategory.hornFilling h0 hn a
  refine ⟨⟨⟨z,hz.symm,?_⟩⟩⟩
  apply (Ordinary.inner (ULift.{u} FinStar) _ i h0 hn (a ≫ p)).unique
  · rw [← Category.assoc, ← hz]
  · exact sq.w.symm

/-- Extend a function on components to a simplicial map with constant target. -/
abbrev disc (I : Type u) : SSet.{u} := (Functor.const _).obj I

section
variable {T : SSet.{u}} {I : Type u}

def classify (c : π₀ T → I) : T ⟶ disc I where
  app d := ↾fun x => c (mapπ₀ (yonedaEquiv.symm x)
    (π₀.mk (stdSimplex.obj₀Equiv.symm 0)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply congrArg c
    change mapπ₀ (yonedaEquiv.symm (T.map f.unop.op x)) _ = _
    rw [← SSet.yonedaEquiv_symm_naturality_left (X := T) f.unop x, mapπ₀_comp_apply]
    rw [mapπ₀_mk]
    symm
    refine π₀.sound (Edge.map ?_ (SSet.yonedaEquiv.symm x))
    refine Edge.mk (stdSimplex.edge _ 0 (f.unop.toOrderHom 0) (Fin.zero_le _)) ?_ ?_ <;> apply stdSimplex.obj₀Equiv.injective <;> rfl

lemma classify_zero (c : π₀ T → I) (x : T _⦋0⦌) :
    (classify c).app _ x = c (π₀.mk x) :=
  by
    apply congrArg c
    rw [mapπ₀_mk]
    apply congrArg π₀.mk
    change T.map (stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.symm 0)).op x = x
    rw [show (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm (0 : Fin 1))).op = 𝟙 _ from Subsingleton.elim _ _, T.map_id]
    rfl

lemma disc_ext {g h : T ⟶ disc I} (e : ∀ x : T _⦋0⦌, g.app _ x = h.app _ x) :
    g = h := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  let k := HCDiscrete.point d 0
  exact (HC.natPoint g k x).symm.trans ((e _).trans (HC.natPoint h k x))
end

variable (X Y : Obj P)
abbrev Ar := ULift.{u} (X.1 ⟶ Y.1)
def tag : hom P X Y ⟶ disc (Ar P X Y) where
  app _ := ↾fun a => ⟨a.1⟩
  naturality _ _ _ := rfl

abbrev terminalMap (T : SSet.{u}) := stdSimplex.isTerminalObj₀.from T

lemma partPB (a : X.1 ⟶ Y.1) :
    IsPullback (terminalMap _) (SOp.includePart P X Y a)
      (SSet.const (Y := disc (Ar P X Y)) ⟨a⟩) (tag P X Y) := by
  refine IsPullback.mk' rfl (fun _ _ _ _ h => SOp.cancelPart P X Y a h) ?_
  intro T l r h
  have ha (d) (x : T.obj d) : (r.app d x).1 = a :=
    congrArg ULift.down (HC.atPoint h.symm d x)
  have aux (d) (x : T.obj d) :
      ∃ y, (SOp.includePart P X Y a).app d y = r.app d x := by
    generalize he : r.app d x = v
    have hh := ha d x
    rw [he] at hh
    obtain ⟨f,b⟩ := v
    change f = a at hh
    subst f
    exact ⟨b,rfl⟩
  choose s hs using aux
  let q : T ⟶ part P a X.2 Y.2 := {
    app d := ↾(s d)
    naturality d e f := by
      apply ConcreteCategory.hom_ext; intro x
      have eq := (hs e (T.map f x)).trans ((HC.natPoint r f x).trans
        ((congrArg ((hom P X Y).map f) (hs d x).symm).trans
          (HC.natPoint (SOp.includePart P X Y a) f _).symm))
      exact eq_of_heq (Sigma.mk.inj eq).2 }
  refine ⟨q,stdSimplex.ext₀,?_⟩
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; exact hs d

open WideComposition
abbrev v (Z : Obj P) : (E P) _⦋0⦌ := PQ.vertex Z

def edgeEquiv (m n : FinStar) :=
  Equiv.ofBijective _ (NerveRight.arrows (ULift.up.{u} m) (ULift.up.{u} n))

lemma transportArrow {m n m' n' : FinStar} (l : m = m') (r : n' = n)
    (f : m' ⟶ n') : HEq (eqToHom l ≫ f ≫ eqToHom r) f := by
  subst m n
  rfl

lemma fstHEq {A B C D : Obj P} (l : A = C) (r : B = D)
    {a : (hom P A B) _⦋0⦌} {b : (hom P C D) _⦋0⦌}
    (h : HEq a b) : HEq a.1 b.1 := by
  subst C D
  cases eq_of_heq h
  rfl

abbrev corner : (HC.hom.{u} (n := ⦋1⦌) 0 1) _⦋0⦌ := HCDiscrete.corner (by decide)

lemma arrowOf (e : Edge (v P X) (v P Y)) (a : (hom P X Y) _⦋0⦌)
    (h : HEq ((e.edge.map 0 1).app _ corner) a) :
    arrow (proj P) e = a.1 := by
  have l : e.edge.obj 0 = X := congrArg (fun D => D.obj 0) e.src_eq
  have r : e.edge.obj 1 = Y := congrArg (fun D => D.obj 0) e.tgt_eq
  apply eq_of_heq
  refine HEq.trans ?_ (fstHEq P l r h)
  exact transportArrow (congrArg Sigma.fst l.symm) (congrArg Sigma.fst r)
    ((e.edge.map 0 1).app _ corner).1

section
variable (P : SimplicialOperad.{u,u,w}) (X Y : Obj P)
def wideTag : Wide.M X Y ⟶ disc (Ar P X Y) :=
  classify fun z => ULift.up ((edgeEquiv.{u} X.1 Y.1).symm
    (desc _ _ (mapπ₀ (WideMapPost (v P X) (v P Y) (proj P)) z)))

lemma wideTag_point (e : Edge (v P X) (v P Y)) :
    (wideTag P X Y).app _ (point _ _ e) = ULift.up (arrow (proj P) e) := by
  have h : (WideMapPost _ _ (proj P)).app _ (point _ _ e) = point _ _ (e.map (proj P)) := by
    apply Subtype.ext
    change (WideComposition.pt e).val ≫ proj P = (WideComposition.pt (e.map (proj P))).val
    rw [pt_val,pt_val,Category.assoc,SSet.yonedaEquiv_symm_comp]
    rfl
  unfold wideTag
  rw [classify_zero,mapπ₀_mk]
  have he := (congrArg (fun z => desc _ _ (π₀.mk z)) h).trans (rep (e.map (proj P)))
  refine (congrArg (fun a => ULift.up ((edgeEquiv.{u} X.1 Y.1).symm a)) he).trans ?_
  apply ULift.ext
  apply (edgeEquiv.{u} X.1 Y.1).injective
  rw [Equiv.apply_symm_apply]
  change edgeClass (e.map (proj P)) = edgeClass (nerve.edgeMk (nerve.homEquiv (e.map (proj P))))
  exact congrArg edgeClass (nerve.homEquiv.injective (nerve.homEquiv_edgeMk _).symm)

lemma wideTag_iff (z : (Wide.M X Y) _⦋0⦌) (a : X.1 ⟶ Y.1) :
    (wideTag P X Y).app _ z = ULift.up a ↔ z.val ≫ proj P = snd _ _ ≫ line a := by
  obtain ⟨e,rfl⟩ := (point _ _).surjective z
  rw [wideTag_point, Choices.mem]
  constructor
  · intro h
    have ha : arrow (proj P) e = a := congrArg ULift.down h
    subst a
    exact Choices.canonical _ _
  · intro h
    unfold Choices.Over line at h
    rw [SSet.yonedaEquiv_symm_comp] at h
    have he : e.map (proj P) = nerve.edgeMk (x := ULift.up X.1) (y := ULift.up Y.1) a :=
      Edge.ext (SSet.yonedaEquiv.symm.injective h)
    exact congrArg ULift.up ((congrArg nerve.homEquiv he).trans (nerve.homEquiv_edgeMk a))

lemma relativePB (a : X.1 ⟶ Y.1) :
    IsPullback (terminalMap _) (relative (proj P) (v P X) (v P Y) a).ι
      (SSet.const (Y := disc (Ar P X Y)) ⟨a⟩) (wideTag P X Y) := by
  refine IsPullback.mk' (disc_ext fun x => ((wideTag_iff P X Y _ a).mpr x.property).symm)
    (fun _ _ _ _ h => (cancel_mono _).mp h) ?_
  intro T l r h
  obtain ⟨q,hq⟩ := Choices.restrict (p := proj P) (a := a) r
    (fun t => (wideTag_iff P X Y _ a).mp (HC.atPoint h.symm _ t))
  exact ⟨q,stdSimplex.ext₀,hq⟩

lemma thetaArrow (x : (hom P X Y) _⦋0⦌) (e : Edge (v P X) (v P Y))
    (he : point _ _ e = (TriangleProof.theta X Y).app _ x) :
    arrow (proj P) e = x.1 := by
  apply arrowOf P X Y e x
  have h := (MappingProof.theta_spec X Y ⦋0⦌ x).2
    (k := ⦋1⦌) (OrderHom.const _ 0) (OrderHom.id) (i := 0) (j := 1) rfl rfl corner
  change point (PQ.vertex X) (PQ.vertex Y) e =
    (MappingProof.theta X Y ≫ RightPinch _ _).app _ x at he
  rw [← he] at h
  have hh : Wide.dataOf (k := ⦋1⦌) (n := ⦋0⦌) (point _ _ e)
      (OrderHom.const _ 0) OrderHom.id = e.edge := by
    unfold Wide.dataOf
    rw [show (point _ _ e).val = _ from pt_val e]
    change (E P).map (𝟙 _) e.edge = e.edge
    rw [CategoryTheory.Functor.map_id]; rfl
  rw [hh] at h
  refine HEq.trans h (heq_of_eq ?_)
  change (hom P X Y).map _ x = x
  refine (congrArg (fun f => (hom P X Y).map f x) (Subsingleton.elim _ (𝟙 _))).trans ?_
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma tag_theta : TriangleProof.theta X Y ≫ wideTag P X Y = tag P X Y := by
  apply disc_ext
  intro x
  obtain ⟨e,he⟩ := (point _ _).surjective ((TriangleProof.theta X Y).app _ x)
  change (wideTag P X Y).app _ ((TriangleProof.theta X Y).app _ x) = _
  rw [← he,wideTag_point P X Y,thetaArrow P X Y x e he]
  rfl

variable (hP : ∀ {I : Type w} [Finite I] (x : I → P.Color) z, IsKanComplex (P.Op x z))
include hP

theorem relativeComparison : comparison P (proj P) TriangleProof.theta := by
  intro X Y a
  have hp := partPB P X Y a
  rw [← tag_theta] at hp
  have hq := relativePB P X Y a
  let r := SOp.includePart P X Y a ≫ TriangleProof.theta X Y
  let q := hq.lift (terminalMap _) r (by unfold r; rw [Category.assoc]; exact hp.w)
  have eq : q ≫ (relative (proj P) (v P X) (v P Y) a).ι = r := hq.lift_snd _ _ _
  have ht := (MappingProof.theta_tests (SOp.kan P hP) X Y).2.2
  have := SOp.kan P hP X Y
  have := ht.1
  refine ⟨q,Mapping.fibers _ ht.2.2.2 _ _ _ _ _ _ _ hp hq q eq,?_⟩
  intro d b c h
  cases eq_of_heq h
  exact HC.atPoint eq d b

omit hP in
lemma coherentData (hk : LocallyKan (Obj P)) :
    Quasicategory (E P) ∧ IsInnerFibration (proj P) ∧
    ∃ (_ : Quasicategory (E P)) (W : Specs.JointFoundations.FND08.WideComposition.Theory.{u}),
      ∀ X Y Z : Obj P, CoherentComposition.compatible TriangleProof.theta W X Y Z := by
  have h := coherentQuasicategory _ hk
  exact ⟨h,inner _,h,theory,TriangleProof.compatibility theory hk⟩

end
namespace Large
open WideComposition
abbrev up := SSet.uliftFunctor.{v,u}
abbrev liftR := Models.R Wide.W.{u} ⋙ up.{u,v}
instance upLimits : PreservesLimitsOfSize.{0,0} up.{u,v} := by
  unfold up SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance
def wideTag : Wide.M X Y ⟶ disc (ULift.{v} (Ar P X Y)) :=
  classify fun z => ULift.up (ULift.up ((edgeEquiv.{max u v} X.1 Y.1).symm
    (desc _ _ (mapπ₀ (WideMapPost (v P X) (v P Y) (proj P)) z))))

lemma wideTag_point (e : Edge (v P X) (v P Y)) :
    (wideTag P X Y).app _ (point _ _ e) = ULift.up (ULift.up (arrow (proj P) e)) := by
  have h : (WideMapPost _ _ (proj P)).app _ (point _ _ e) = point _ _ (e.map (proj P)) := by
    apply Subtype.ext
    change (WideComposition.pt e).val ≫ proj P = (WideComposition.pt (e.map (proj P))).val
    rw [pt_val,pt_val,Category.assoc,SSet.yonedaEquiv_symm_comp]
    rfl
  unfold wideTag
  rw [classify_zero,mapπ₀_mk]
  have he := (congrArg (fun z => desc _ _ (π₀.mk z)) h).trans (rep (e.map (proj P)))
  refine (congrArg (fun a => ULift.up (ULift.up ((edgeEquiv.{max u v} X.1 Y.1).symm a))) he).trans ?_
  apply ULift.ext
  apply ULift.ext
  apply (edgeEquiv.{max u v} X.1 Y.1).injective
  rw [Equiv.apply_symm_apply]
  change edgeClass (e.map (proj P)) = edgeClass (nerve.edgeMk (nerve.homEquiv (e.map (proj P))))
  exact congrArg edgeClass (nerve.homEquiv.injective (nerve.homEquiv_edgeMk _).symm)

lemma wideTag_iff (z : (Wide.M X Y) _⦋0⦌) (a : X.1 ⟶ Y.1) :
    (wideTag P X Y).app _ z = ULift.up (ULift.up a) ↔ z.val ≫ proj P = snd _ _ ≫ line a := by
  obtain ⟨e,rfl⟩ := (point _ _).surjective z
  rw [wideTag_point, Choices.mem]
  constructor
  · intro h
    have ha : arrow (proj P) e = a := congrArg ULift.down (congrArg ULift.down h)
    subst a
    exact Choices.canonical _ _
  · intro h
    unfold Choices.Over line at h
    rw [SSet.yonedaEquiv_symm_comp] at h
    have he : e.map (proj P) = nerve.edgeMk (x := ULift.up X.1) (y := ULift.up Y.1) a :=
      Edge.ext (SSet.yonedaEquiv.symm.injective h)
    exact congrArg ULift.up (congrArg ULift.up ((congrArg nerve.homEquiv he).trans (nerve.homEquiv_edgeMk a)))

lemma relativePB (a : X.1 ⟶ Y.1) :
    IsPullback (terminalMap _) (relative (proj P) (v P X) (v P Y) a).ι
      (SSet.const (Y := disc (ULift.{v} (Ar P X Y))) ⟨⟨a⟩⟩) (wideTag P X Y) := by
  refine IsPullback.mk' (disc_ext fun x => ((wideTag_iff P X Y _ a).mpr x.property).symm)
    (fun _ _ _ _ h => (cancel_mono _).mp h) ?_
  intro T l r h
  obtain ⟨q,hq⟩ := Choices.restrict (p := proj P) (a := a) r
    (fun t => (wideTag_iff P X Y _ a).mp (HC.atPoint h.symm _ t))
  exact ⟨q,stdSimplex.ext₀,hq⟩
lemma thetaArrow (x : (hom P X Y) _⦋0⦌) (e : Edge (v P X) (v P Y))
    (he : point _ _ e = (LargeTriangle.theta X Y).app _ ⟨x⟩) :
    arrow (proj P) e = x.1 := by
  apply arrowOf P X Y e x
  have h := LargeTriangle.matchesTheta X Y ⦋0⦌ x
    (k := ⦋1⦌) (OrderHom.const _ 0) (OrderHom.id) (i := 0) (j := 1) rfl rfl corner
  rw [← he] at h
  have hh : Wide.dataOf (k := ⦋1⦌) (n := ⦋0⦌) (point _ _ e)
      (OrderHom.const _ 0) OrderHom.id = e.edge := by
    unfold Wide.dataOf
    rw [show (point _ _ e).val = _ from pt_val e]
    change (E P).map (𝟙 _) e.edge = e.edge
    rw [CategoryTheory.Functor.map_id]; rfl
  rw [hh] at h
  refine HEq.trans h (heq_of_eq ?_)
  change (hom P X Y).map _ x = x
  refine (congrArg (fun f => (hom P X Y).map f x) (Subsingleton.elim _ (𝟙 _))).trans ?_
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma tag_theta : LargeTriangle.theta X Y ≫ wideTag P X Y = up.map (tag P X Y) := by
  apply disc_ext
  rintro ⟨x⟩
  obtain ⟨e,he⟩ := (point _ _).surjective ((LargeTriangle.theta X Y).app _ ⟨x⟩)
  change (wideTag P X Y).app _ ((LargeTriangle.theta X Y).app _ ⟨x⟩) = _
  rw [← he,wideTag_point P X Y,thetaArrow P X Y x e he]
  rfl

end Large
end JointFoundations.FND08.OperatorSegal

namespace JointFoundations.FND08.OperatorPrism
open TriangleProof Specs.JointFoundations.FND08.HC
open Specs.JointFoundations.FND08.Wide (Path trace mk W)
open Specs.JointFoundations.FND08.WideComposition
open Wide (restrictW joinLow joinHigh tracePre tracePush)
open PQ (ordered mapExt)
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {A : Type v} [S : SimplicialCategory.{u} A] {a b c : A}
variable {n m k d l : SimplexCategory} {i j t : V k}
variable (s : V k →o V n) (r : V k →o Fin 2)

/-- Use the full flag of a cut, so the input family can be an arbitrary
wide simplex. The fallback is ignored by val on an uncrossed cut. -/
def cut (i j : V k) : HC.hom.{u} i j ⟶ W.obj n :=
  if h : r i = 0 ∧ r j = 1 then restrictW s r h.1 h.2
  else SSet.const (JointFoundations.FND08.Wide.Contraction n).2.choose

abbrev readCut {T : SSet.{u}} (x : W.obj n ⟶ T) (w : Path.{u} i j d) :=
  (cut s r i j ≫ x).app (op d) w

lemma cross {T : SSet.{u}} (x : W.obj n ⟶ T) (w : Path.{u} i j d)
    (p : r i = 0) (q : r j = 1) :
    readCut s r x w = x.app _ (mk (trace s r p q w)) := by
  unfold readCut cut
  rw [dite_eq_left ⟨p,q⟩]
  rfl

lemma split {T : SSet.{u}} (x : W.obj n ⟶ T) (w : Path.{u} i j d) (v : Path.{u} j t d) :
    Split (r i) (r j) (r t) (readCut s r x w) (readCut s r x v)
      (readCut s r x ((HC.mul i j t).app _ (v,w))) := by
  constructor
  · intro p q h
    rw [cross s r x _ p h,cross s r x v q h,joinLow s r p q h w v]
  · intro p q h
    rw [cross s r x _ p h,cross s r x w p q,joinHigh s r p q h w v]

variable (R : V k →o Fin 3) (x : W.obj n ⟶ S.Hom a b) (y : W.obj n ⟶ S.Hom b c)
def columns : SimplicialFunctor (V k) A where
  obj i := col a b c (R i)
  map i j := {
    app e := ↾fun w => val (R i) (R j) (R.monotone (ordered w))
      (readCut s (lo.comp R) x w) (readCut s (hi.comp R) y w)
    naturality e f g := by
      apply ConcreteCategory.hom_ext; intro w
      exact (congrArg₂ (val _ _ (R.monotone (ordered w)))
        (HC.natPoint (cut s (lo.comp R) i j ≫ x) g w)
        (HC.natPoint (cut s (hi.comp R) i j ≫ y) g w)).trans
          (val_nat _ _ _ _ _ g.unop) }
  map_id i := by
    apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; intro z
    exact val_unit (R i) (readCut s (lo.comp R) x ((HC.one i).app e z))
      (readCut s (hi.comp R) y ((HC.one i).app e z))
  map_comp i j t := by
    apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; rintro ⟨v,w⟩
    exact val_mul _ _ _ (R.monotone (ordered w)) (R.monotone (ordered v))
      _ _ _ _ _ _ (split s (lo.comp R) x w v) (split s (hi.comp R) y w v)

lemma preCutW {T : SSet.{u}} (z : W.obj n ⟶ T) (f : l ⟶ k) {p q : V l}
    (w : Path.{u} p q d) (h : r (f.toOrderHom p) = 0) (l : r (f.toOrderHom q) = 1) :
    readCut (s.comp f.toOrderHom) (r.comp f.toOrderHom) z w =
      readCut s r z (((action f).map p q).app _ w) := by
  rw [cross _ (r.comp f.toOrderHom) z w h l, cross s r z _ h l,tracePre]

lemma pushCutW {T : SSet.{u}} (z : W.obj m ⟶ T) (f : n ⟶ m)
    (w : Path.{u} i j d) (h : r i = 0) (l : r j = 1) :
    readCut s r (W.map f ≫ z) w = readCut (f.toOrderHom.comp s) r z w := by
  rw [cross s r _ w h l,cross _ r z w h l,tracePush]
  rfl

def fill : Δn.{max u v} n ⊗ Δ[2] ⟶ CoherentNerve A where
  app e := ↾fun z => columns (stdSimplex.objEquiv z.1).toOrderHom
    (stdSimplex.objEquiv z.2).toOrderHom x y
  naturality e f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨u,v⟩
    let p := (stdSimplex.objEquiv u).toOrderHom
    let q := (stdSimplex.objEquiv v).toOrderHom
    change columns (p.comp g.unop.toOrderHom) (q.comp g.unop.toOrderHom) x y =
      HC.comp (action g.unop) (columns p q x y)
    refine mapExt (fun _ => rfl) ?_
    intro i j d w
    apply heq_of_eq
    refine val_congr _ _ (q.monotone (g.unop.toOrderHom.monotone (ordered w))) _ _ _ _ ?_ ?_
    · exact preCutW p (lo.comp q) x g.unop w
    · exact preCutW p (hi.comp q) y g.unop w

lemma fillNat (f : m ⟶ n) :
    fill (W.map f ≫ x) (W.map f ≫ y) = SSet.stdSimplex.map f ▷ Δ[2] ≫ fill x y := by
  apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; rintro ⟨u,v⟩
  let p := (stdSimplex.objEquiv u).toOrderHom
  let q := (stdSimplex.objEquiv v).toOrderHom
  change columns p q _ _ = columns (f.toOrderHom.comp p) q x y
  refine mapExt (fun _ => rfl) ?_
  intro i j d w
  apply heq_of_eq
  refine val_congr _ _ (q.monotone (ordered w)) _ _ _ _ ?_ ?_
  · exact pushCutW p (lo.comp q) x f w
  · exact pushCutW p (hi.comp q) y f w

lemma boundary {a' b' : A} (j : Fin 3) (z : W.obj n ⟶ S.Hom a' b')
    (ho : ∀ i, col a b c (face j i) = Wide.color a' b' i)
    (hz : ∀ {l d} (p : V l →o V n) (q : V l →o Fin 2) {i t : V l}
      (w : Path.{u} i t d), q i = 0 → q t = 1 →
      HEq (val (face j 0) (face j 1) ((face j).monotone (by decide))
        (readCut p (lo.comp ((face j).comp q)) x w)
        (readCut p (hi.comp ((face j).comp q)) y w)) (readCut p q z w)) :
    side j (fill x y) = (Wide.pack z).val := by
  apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; rintro ⟨u,v⟩
  let p := (stdSimplex.objEquiv u).toOrderHom
  let q := (stdSimplex.objEquiv v).toOrderHom
  let q : V e.unop →o Fin 2 := q
  let Q := (face j).comp q
  change columns p Q x y = Wide.assemble p q z
  refine mapExt (fun i => ho (q i)) ?_
  intro i t d w
  let U := readCut p (lo.comp Q) x w
  let V' := readCut p (hi.comp Q) y w
  by_cases h : q i = q t
  · refine (val_change (Q.monotone (ordered w)) le_rfl rfl
      (congrArg (face j) h.symm) U V').trans ?_
    rw [val_unit]
    exact (PQ.unit_heq (ho (q i))).trans (Wide.rawSame p q z w h).symm
  have := q.monotone (ordered w)
  have hi : q i = 0 := by omega
  have ht : q t = 1 := by omega
  refine (val_change (Q.monotone (ordered w)) ((face j).monotone (by decide : (0 : Fin 2) ≤ 1))
    (congrArg (face j) hi) (congrArg (face j) ht) U V').trans ((hz p q w hi ht).trans ?_)
  rw [cross p q z w hi ht]
  exact (Wide.rawCross p q z hi ht w).symm

lemma leftSide : side 2 (fill x y) = (Wide.pack x).val := by
  refine boundary x y _ _ (by intro p; fin_cases p <;> rfl) ?_
  intro l d p q i t w _ _
  rw [lowFace]; rfl

lemma rightSide : side 0 (fill x y) = (Wide.pack y).val := by
  refine boundary x y _ _ (by intro p; fin_cases p <;> rfl) ?_
  intro l d p q i t w _ _
  rw [highFace]; rfl

lemma diagonalSide : side 1 (fill x y) = (Wide.pack (a := a) (b := c)
    (lift y x ≫ S.comp a b c)).val := by
  refine boundary x y _ _ (by intro p; fin_cases p <;> rfl) ?_
  intro l d p q i t w _ _
  rw [(bothFace q).1,(bothFace q).2]; rfl

open Specs.JointFoundations.FND08.Models
abbrev Rw := Models.R Wide.W.{u}
def decode (a b : A) : Wide.M a b ≅ OperatorSegal.Large.liftR.{u,v}.obj (S.Hom a b) :=
  (LargeTriangle.wideModel a b).choose

lemma decoded (v : (Wide.M a b).obj (op n)) :
    Wide.pack ((decode a b).hom.app _ v).down.down = v :=
  (Wide.uniqueM v _ (((LargeTriangle.wideModel a b).choose_spec n v _).mp rfl)).symm

variable {T : SSet.{max u v}} (f : T ⟶ Wide.M a b) (g : T ⟶ Wide.M b c)
abbrev read (f : T ⟶ Wide.M a b) {d} (z : T.obj d) :=
  ((f ≫ (decode a b).hom).app d z).down.down

theorem compose (h : T ⟶ Wide.M a c)
    (eq : ∀ d (z : T.obj d), lift (read g z) (read f z) ≫ S.comp a b c = read h z) :
    composite f g h := by
  have l (d) (z : T.obj d) : side 2 (fill (read f z) (read g z)) = (f.app d z).val :=
    (leftSide _ _).trans (congrArg Subtype.val (decoded (f.app d z)))
  have r (d) (z : T.obj d) : side 0 (fill (read f z) (read g z)) = (g.app d z).val :=
    (rightSide _ _).trans (congrArg Subtype.val (decoded (g.app d z)))
  have m (d) (z : T.obj d) : side 1 (fill (read f z) (read g z)) = (h.app d z).val := by
    rw [diagonalSide,eq]; exact congrArg Subtype.val (decoded (h.app d z))
  let B : T ⟶ Tri (PQ.vertex a) (PQ.vertex b) (PQ.vertex c) := {
    app d := ↾fun z => ⟨fill (read f z) (read g z), by
      refine ⟨?_,?_,?_⟩
      · rw [l]; exact (f.app d z).property
      · rw [r]; exact (g.app d z).property
      · rw [m]; exact (h.app d z).property⟩
    naturality d e k := by
      apply ConcreteCategory.hom_ext; intro z
      apply Subtype.ext
      change fill (read f (T.map k z)) (read g (T.map k z)) = _
      unfold OperatorPrism.read
      rw [HC.natPoint,HC.natPoint]
      exact fillNat _ _ k.unop }
  refine ⟨B,?_,?_⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    exact Prod.ext (Subtype.ext (l d z)) (Subtype.ext (r d z))
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    exact Subtype.ext (m d z)
end JointFoundations.FND08.OperatorPrism

namespace JointFoundations.FND08.OperatorSegal
open OperatorPrism
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
attribute [local instance] uliftCategory
abbrev cmp (K : SSet.{u}) := Mapping.compare (Wide.pinch ≫ PQ.proj) K

lemma cmpNat {K L : SSet.{u}} (g : K ⟶ L) : g ≫ cmp L = cmp K ≫ Rw.map g := by
  unfold cmp
  rw [← MappingProof.adjPost,Adjunction.homEquiv_naturality_right]
  rfl

variable (P : SimplicialOperad.{v,u,w}) (X Y : Obj P)
namespace Large
lemma decode_theta : LargeTriangle.theta X Y ≫ (decode X Y).hom = up.map (cmp (hom P X Y)) := by
  unfold LargeTriangle.theta decode
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

lemma upCmpNat {K L : SSet.{u}} (g : K ⟶ L) :
    up.{u,v}.map g ≫ up.map (cmp L) = up.map (cmp K) ≫ liftR.map g := by
  change _ = _ ≫ up.map (Rw.map g)
  rw [← Functor.map_comp,← Functor.map_comp,cmpNat]

lemma decodeTag :
    wideTag P X Y ≫ up.map (cmp (disc (Ar P X Y))) =
      (decode X Y).hom ≫ liftR.map (tag P X Y) := by
  have hi : IsIso (cmp (disc (Ar P X Y))) := (Mapping.naturalModels.2 _).2.2
  apply (cancel_mono (up.{u,v}.map (inv (cmp (disc (Ar P X Y)))))).mp
  apply disc_ext (I := ULift.{v} (Ar P X Y))
  intro z
  obtain ⟨c,hc⟩ := (MappingProof.components Models.modelAdjunction.2
    (Wide.Contraction ⦋1⦌).2 (hom P X Y)).2
    (π₀.mk (X := Rw.obj (hom P X Y)) (((decode X Y).hom.app _ z).down))
  obtain ⟨x,rfl⟩ := π₀.mk_surjective c
  have he : mapπ₀ (up.{u,v}.map (cmp (hom P X Y))) (π₀.mk ⟨x⟩) =
      mapπ₀ (decode X Y).hom (π₀.mk z) :=
    congrArg (CoherentComposition.Large.upComponents.{u,v} _) hc
  rw [← decode_theta,mapπ₀_comp_apply] at he
  have hz := (TestProof.bij (TestProof.iso (decode X Y))).1 he
  suffices ∀ g h : Wide.M X Y ⟶ disc (ULift.{v} (Ar P X Y)),
      LargeTriangle.theta X Y ≫ g = LargeTriangle.theta X Y ≫ h →
      g.app _ z = h.app _ z by
    apply this
    simp only [← Category.assoc,tag_theta,decode_theta]
    rw [upCmpNat]
  intro g h eq
  change MappingProof.color g (π₀.mk z) = MappingProof.color h (π₀.mk z)
  rw [← hz,mapπ₀_mk]
  exact HC.atPoint eq _ ⟨x⟩

abbrev rel (a : X.1 ⟶ Y.1) := relative (proj P) (v P X) (v P Y) a

lemma represent (a : X.1 ⟶ Y.1) :
    ∃ B : (rel P X Y a).toSSet ≅ liftR.{u,v}.obj (part P a X.2 Y.2),
      B.hom ≫ liftR.map (SOp.includePart P X Y a) =
        (rel P X Y a).ι ≫ (decode X Y).hom := by
  have : Rw.{u}.IsRightAdjoint := ⟨_,⟨Mapping.adj Wide.W⟩⟩

  have h := ((partPB P X Y a).map Rw).map up.{u,v}
  let i := (rel P X Y a).ι
  have hi : IsIso (cmp (disc (Ar P X Y))) := (Mapping.naturalModels.2 _).2.2
  have ht := IsTerminal.isTerminalObj up.{u,v} _ (IsTerminal.isTerminalObj Rw _ (stdSimplex.isTerminalObj₀.{u}))
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso ht
  let l := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (IsTerminal.isTerminalObj up.{u,v} _ (stdSimplex.isTerminalObj₀.{u}))
  have he : e.hom = l.hom ≫ up.map (cmp Δ[0]) := ht.hom_ext _ _
  have k : IsPullback (terminalMap _ ≫ e.hom) (i ≫ (decode X Y).hom)
      (liftR.map (SSet.const (X := Δ[0]) (Y := disc (Ar P X Y)) ⟨a⟩))
      (liftR.map (tag P X Y)) := by
    refine (relativePB P X Y a).of_iso (Iso.refl _) e (decode X Y)
      (asIso (up.map (cmp (disc (Ar P X Y)))))
      (Category.id_comp _).symm (Category.id_comp _).symm ?_ (decodeTag P X Y)
    rw [he,Category.assoc,← upCmpNat,← Category.assoc]
    rfl
  exact ⟨k.isoIsPullback _ _ h,k.isoIsPullback_hom_snd _ _ h⟩

abbrev model (a : X.1 ⟶ Y.1) := (represent P X Y a).choose


theorem relativeComparison (hP : ∀ {I : Type w} [Finite I] (x : I → P.Color) z,
    IsKanComplex (P.Op x z)) :
    Specs.JointFoundations.FND08.OperatorSegal.Large.comparison P (proj P) LargeTriangle.theta := by
  intro X Y a
  let K := part P a X.2 Y.2
  have : KanComplex K := SOp.partKan P hP a X.2 Y.2
  let B := model P X Y a
  let q := up.{u,v}.map (cmp K) ≫ B.inv
  refine ⟨q,⟨(Mapping.models K).2.1,B.symm,rfl⟩,?_⟩
  have eq : q ≫ (rel P X Y a).ι =
      up.map (SOp.includePart P X Y a) ≫ LargeTriangle.theta X Y := by
    apply (cancel_mono (decode X Y).hom).mp
    rw [Category.assoc q,Category.assoc _ (LargeTriangle.theta X Y),decode_theta,upCmpNat,← (represent P X Y a).choose_spec]
    unfold q B model
    rw [Category.assoc,Iso.inv_hom_id_assoc]
  intro d b c h
  cases eq_of_heq h
  exact HC.atPoint eq d ⟨b⟩
end Large
open Large (liftR model rel represent decode_theta up)
lemma readRel {T : SSet.{max u v}} {a : X.1 ⟶ Y.1} (g : T ⟶ (rel P X Y a).toSSet)
    {d} (z : T.obj d) :
    read (g ≫ (rel P X Y a).ι) z =
      ((g ≫ (model P X Y a).hom).app d z).down.down ≫ SOp.includePart P X Y a := by
  unfold OperatorPrism.read
  rw [Category.assoc,← (represent P X Y a).choose_spec]
  rfl

abbrev global (T : SSet.{u}) {U : SSet.{u}} (s : 𝟙_ SSet ⟶ U) :=
  isTerminalTensorUnit.from T ≫ s


def upPoint {U : SSet.{u}} (s : 𝟙_ SSet ⟶ U) : 𝟙_ SSet ⟶ up.{u,v}.obj U where
  app d := ↾fun _ => ⟨s.app d PUnit.unit⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up (HC.natPoint s f PUnit.unit)

abbrev edgeOf (s : 𝟙_ SSet ⟶ hom P X Y) :=
  (WideComposition.point (v P X) (v P Y)).symm
    ((LargeTriangle.theta X Y).app (op ⦋0⦌) ⟨s.app _ PUnit.unit⟩)

lemma globalFix (s : 𝟙_ SSet ⟶ hom P X Y) (T : SSet.{max u v}) :
    fixes (edgeOf P X Y s) (global T (upPoint s) ≫ LargeTriangle.theta X Y) := by
  refine ⟨_,WideComposition.pt_val (edgeOf P X Y s),?_⟩
  change _ = SSet.const (WideComposition.point _ _ (edgeOf P X Y s))
  unfold edgeOf
  rw [Equiv.apply_symm_apply]
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  exact HC.natPoint (upPoint s ≫ LargeTriangle.theta X Y) (toPoint d.unop).op PUnit.unit

lemma globalRead (s : 𝟙_ SSet ⟶ hom P X Y) {T : SSet.{max u v}} {d} (z : T.obj d) :
    read (global T (upPoint s) ≫ LargeTriangle.theta X Y) z = global (Wide.W.obj d.unop) s := by
  unfold OperatorPrism.read
  rw [Category.assoc,decode_theta]
  change ((cmp _).app (op d.unop) (s.app d PUnit.unit)).down = _
  rw [MappingProof.formula Models.modelAdjunction.2]
  have eq : SSet.yonedaEquiv.symm (s.app d PUnit.unit) = global _ s := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [eq]
  unfold global
  rw [← Category.assoc]
  exact congrArg (· ≫ s) (isTerminalTensorUnit.hom_ext _ _)

abbrev opEdge (a : X.1 ⟶ Y.1) (s : 𝟙_ SSet ⟶ part P a X.2 Y.2) :=
  edgeOf P X Y (s ≫ SOp.includePart P X Y a)

lemma opArrow (a : X.1 ⟶ Y.1) (s : 𝟙_ SSet ⟶ part P a X.2 Y.2) :
    arrow (proj P) (opEdge P X Y a s) = a :=
  Large.thetaArrow P X Y ((SOp.includePart P X Y a).app _ (s.app _ PUnit.unit)) _
    (Equiv.apply_symm_apply _ _)

variable (Z : Obj P)
lemma compOver {a : X.1 ⟶ Y.1} {b : Y.1 ⟶ Z.1}
    {T : SSet.{max u v}} (f : T ⟶ Wide.M X Y) (g : T ⟶ Wide.M Y Z)
    (h : T ⟶ (rel P X Z (a ≫ b)).toSSet)
    (F : T ⟶ liftR.{u,v}.obj (part P a X.2 Y.2)) (G : T ⟶ liftR.{u,v}.obj (part P b Y.2 Z.2))
    (hf : ∀ d (z : T.obj d), read f z = (F.app d z).down.down ≫ SOp.includePart P X Y a)
    (hg : ∀ d (z : T.obj d), read g z = (G.app d z).down.down ≫ SOp.includePart P Y Z b)
    (hh : ∀ d (z : T.obj d) e (w : (Wide.W.obj d.unop).obj e),
      ((h ≫ (model P X Z (a ≫ b)).hom).app d z).down.down.app e w =
        Specs.JointFoundations.FND08.Operators.compose (P := level P e)
          (f := a) (g := b) (X := X.2) (Y := Y.2) (Z := Z.2)
          ((F.app d z).down.down.app e w) ((G.app d z).down.down.app e w)) :
    composite f g (h ≫ (rel P X Z (a ≫ b)).ι) := by
  apply OperatorPrism.compose
  intro d z
  rw [hf,hg,readRel]
  apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; intro w
  exact congrArg ((SOp.includePart P X Z (a ≫ b)).app e) (hh d z e w).symm

abbrev constFamily {U : SSet.{u}} (T : SSet.{max u v}) (s : 𝟙_ SSet ⟶ U) : T ⟶ liftR.{u,v}.obj U where
  app _ := ↾fun _ => ⟨⟨global _ s⟩⟩
  naturality _ _ _ := rfl

lemma coCart (a : X.1 ⟶ Y.1) (s : 𝟙_ SSet ⟶ part P a X.2 Y.2)
    (hs : ∀ (Z : Obj P) (b : Y.1 ⟶ Z.1),
      ∃ B : part P b Y.2 Z.2 ≅ part P (a ≫ b) X.2 Z.2,
      ∀ d z, B.hom.app d z = Specs.JointFoundations.FND08.Operators.compose
        (P := level P d) (f := a) (g := b) (X := X.2) (Y := Y.2) (Z := Z.2)
        (s.app d PUnit.unit) z) :
    CoCartesian (proj P) (opEdge P X Y a s) := by
  intro z
  obtain ⟨Z,rfl⟩ : ∃ Z, v P Z = z :=
    ⟨z.obj 0,Box.zero_ext _ _ rfl⟩
  intro b
  rw [opArrow]
  obtain ⟨B,hB⟩ := hs Z b
  let H := model P Y Z b ≪≫ liftR.{u,v}.mapIso B ≪≫ (model P X Z (a ≫ b)).symm
  let u := s ≫ SOp.includePart P X Y a
  refine ⟨_,H.hom,globalFix P X Y u _,?_,TestProof.iso H⟩
  refine compOver P X Y Z (a := a) (b := b) _ _ H.hom (constFamily _ s)
    ((𝟙 _) ≫ (model P Y Z b).hom) (fun d t => globalRead P X Y u t) ?_ ?_
  · intro d t
    simpa only [Category.id_comp] using readRel P Y Z (a := b) (𝟙 _) t
  intro d t e w
  have eq : H.hom ≫ (model P X Z (a ≫ b)).hom =
      (model P Y Z b).hom ≫ liftR.{u,v}.map B.hom := by simp [H]
  rw [eq]
  exact hB _ _

lemma inertLifts (x : (E P) _⦋0⦌) (n : FinStar) (a : arity (proj P) x ⟶ n)
    (ha : IsInert a) : HasLift (proj P) x a := by
  obtain ⟨X,rfl⟩ : ∃ X, v P X = x := ⟨x.obj 0,Box.zero_ext _ _ rfl⟩
  obtain ⟨s,_,hs⟩ := SOp.inert P ha X.2
  let Y : Obj P := ⟨n,imageTuple P ha X.2⟩
  refine ⟨v P Y, opEdge P X Y a s,?_,coCart P X Y a s (fun Z b => hs b Z.2)⟩
  have h := Choices.canonical (proj P) (opEdge P X Y a s)
  rw [opArrow] at h
  exact h

open Specs.JointFoundations.FND08.Operators
open private cancel relabel reBij from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_02

section
variable {m n : FinStar}

def singletonBlock (j : Fin n.size) (k : Fin 1) :
    PUnit.{w+1} ≃ Block.{w} (rho (n := n) j) k where
  toFun _ := ⟨⟨j, by change (if some j = some j then some (0 : Fin 1) else none) = some k;
                       simp [Subsingleton.elim k 0]⟩⟩
  invFun _ := .unit
  left_inv _ := rfl
  right_inv i := by
    apply ULift.ext; apply Subtype.ext
    exact Option.some.inj ((rho_inert j k).unique (by
      change (if some j = some j then some (0 : Fin 1) else none) = some k
      simp [Subsingleton.elim k 0]) i.down.property)

lemma blockEq (j : Fin n.size) (k : Fin 1) :
    oneBlock.{w} (rho_inert (n := n) j) k = singletonBlock j k := by
  apply Equiv.ext; intro i; apply ULift.ext; apply Subtype.ext
  exact Option.some.inj ((rho_inert j k).unique ((oneBlock.{w} (rho_inert j) k i).down.property)
    ((singletonBlock.{w} j k i).down.property))

abbrev single (Y : Family P n) (j : Fin n.size) : Family P ⟨1⟩ := fun _ => Y j
abbrev component (Y : Obj P) (j : Fin Y.1.size) : Obj P := ⟨⟨1⟩,single P Y.2 j⟩

lemma singleLift (Y : Family P n) (j : Fin n.size) :
    ∃ s : 𝟙_ SSet ⟶ part P (rho j) Y (single P Y j),
      (∀ d (k : Fin 1), (level P d).reindex (singletonBlock j k)
        (x := fun i => Y (idx i)) (z := Y j) (s.app d PUnit.unit k) =
        (level P d).unit (Y j)) ∧
      ∀ {p : FinStar} (b : FinStar.mk 1 ⟶ p) (Z : Family P p),
      ∃ B : part P b (single P Y j) Z ≅ part P (rho j ≫ b) Y Z,
        ∀ d z, B.hom.app d z = Operators.compose (P := level P d)
          (f := rho j) (g := b) (X := Y) (Y := single P Y j) (Z := Z)
          (s.app d PUnit.unit) z := by
  have h := SOp.inert P (rho_inert j) Y
  dsimp only at h
  unfold imageTuple at h
  rw [show oneBlock.{w} (rho_inert j) = singletonBlock j from funext (blockEq j)] at h
  exact h

def select (Y : Family P n) (j : Fin n.size) := (singleLift P Y j).choose

def reorder (a : m ⟶ n) (j : Fin n.size) (k : Fin 1) :
    Block.{w} a j ≃ Block.{w} (a ≫ rho j) k :=
  let D := Equiv.sigmaCongr (β₁ := fun _ => Block.{w} a j)
    (β₂ := fun t : Block.{w} (rho j) k => Block.{w} a (idx t)) (singletonBlock j k)
    (fun _ => Equiv.refl _)
  let E := (Equiv.sigmaEquivProd PUnit.{w+1} (Block.{w} a j)).trans (Equiv.punitProd _)
  (E.symm.trans D).trans (splitBlock a (rho j) k).symm

lemma postFormula (a : m ⟶ n) (U : Family P m) (Y : Family P n) (j : Fin n.size)
    (k : Fin 1) d (b : (part P a U Y).obj d) :
    (level P d).reindex (reorder a j k) (x := fun i => U (idx i)) (z := Y j)
      (Operators.compose (P := level P d) (f := a) (g := rho j)
        (X := U) (Y := Y) (Z := single P Y j) b ((select P Y j).app d PUnit.unit) k) = b j := by
  let Q := level P d
  let D := Equiv.sigmaCongr (β₁ := fun _ => Block.{w} a j)
    (β₂ := fun t : Block.{w} (rho j) k => Block.{w} a (idx t)) (singletonBlock j k)
    (fun _ => Equiv.refl _)
  let E := (Equiv.sigmaEquivProd PUnit.{w+1} (Block.{w} a j)).trans (Equiv.punitProd _)
  have h := (singleLift P Y j).choose_spec.1 d k
  unfold Operators.compose
  erw [Q.reindex_trans]
  apply eq_of_heq
  refine (relabel _ (d := E.symm.trans D) ?_).trans ?_
  · exact Equiv.ext fun i => (splitBlock a (rho j) k).apply_symm_apply _
  unfold D
  erw [← Q.reindex_trans,Q.reindex_subst,h]
  have hh : (fun _ : PUnit.{w+1} => Q.reindex (Equiv.refl _) (b j)) = fun _ => b j :=
    funext fun _ => Q.reindex_refl _
  erw [hh,Q.unit_subst]
  exact cancel _ _

def post (a : m ⟶ n) (U : Family P m) (Y : Family P n) (j : Fin n.size) :
    part P a U Y ⟶ part P (a ≫ rho j) U (single P Y j) where
  app d := ↾fun b => Operators.compose (P := level P d) (f := a) (g := rho j)
    (X := U) (Y := Y) (Z := single P Y j) b ((select P Y j).app d PUnit.unit)
  naturality d e g := by
    apply ConcreteCategory.hom_ext; intro b
    have h := SOp.comp_nat P (f := a) (g := rho j) (X := U) (Y := Y)
      (Z := single P Y j) g b ((select P Y j).app d PUnit.unit)
    rw [← HC.natPoint] at h
    exact h.symm

lemma postBij (a : m ⟶ n) (U : Family P m) (Y : Family P n) d :
    Function.Bijective (fun b : (part P a U Y).obj d =>
      fun j => (post P a U Y j).app d b) := by
  let back : (∀ j, (part P (a ≫ rho j) U (single P Y j)).obj d) → (part P a U Y).obj d :=
    fun c j => (level P d).reindex (reorder a j 0) (x := fun i => U (idx i))
      (z := Y j) (c j 0)
  have inj : Function.Injective back := by
    intro c e h
    funext j k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact (reBij (P := level P d) (reorder a j 0) (fun i => U (idx i)) (Y j)).1 (congrFun h j)
  have inv : Function.LeftInverse back (fun b => fun j => (post P a U Y j).app d b) :=
    fun b => funext fun j => postFormula P a U Y j 0 d b
  exact ⟨inv.injective,fun c => ⟨back c,inj (inv _)⟩⟩
end

section
variable {I : Type} {A : SSet.{u}} {B : I → SSet.{u}} (p : ∀ i, A ⟶ B i)
def Joint : Prop := ∀ d, Function.Bijective
  (fun a : A.obj d => fun i => (p i).app d a)

lemma jointHom (h : Joint p) (T : SSet.{u}) :
    Function.Bijective (fun a : T ⟶ A => fun i => a ≫ p i) := by
  constructor
  · intro a b e
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    exact (h d).1 (funext fun i => HC.atPoint (congrFun e i) d z)
  intro g
  choose a ha using fun d (z : T.obj d) => (h d).2 (fun i => (g i).app d z)
  let f : T ⟶ A := {
    app d := ↾(a d)
    naturality d e l := by
      apply ConcreteCategory.hom_ext; intro z
      apply (h e).1; funext i
      exact (congrFun (ha e (T.map l z)) i).trans ((HC.natPoint (g i) l z).trans
        ((congrArg ((B i).map l) (congrFun (ha d z) i).symm).trans
          (HC.natPoint (p i) l _).symm)) }
  refine ⟨f,?_⟩
  funext i; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
  exact congrFun (ha d z) i

lemma jointIso (h : Joint p) : IsIso (Pi.lift p) := by
  obtain ⟨g,hg⟩ := (jointHom p h (∏ᶜ B)).2 (Pi.π B)
  refine ⟨g, (jointHom p h A).1 ?_, ?_⟩
  · funext i
    change (Pi.lift p ≫ g) ≫ p i = 𝟙 A ≫ p i
    rw [Category.assoc,show g ≫ p i = _ from congrFun hg i,Pi.lift_comp_π,Category.id_comp]
  · apply Pi.hom_ext; intro i
    rw [Category.assoc,Pi.lift_comp_π,Category.id_comp]
    exact congrFun hg i

lemma jointR (h : Joint p) : Joint (B := fun i => Rw.obj (B i)) (fun i => Rw.map (p i)) := by
  intro d
  constructor
  · intro a b e
    apply ULift.ext
    exact (jointHom p h _).1 (funext fun i => congrArg ULift.down (congrFun e i))
  intro g
  obtain ⟨a,ha⟩ := (jointHom p h (Wide.W.obj d.unop)).2 (fun i => (g i).down)
  exact ⟨⟨a⟩,funext fun i => ULift.ext (congrFun ha i)⟩


lemma jointUp (h : Joint p) :
    Joint (B := fun i => up.{u,v}.obj (B i)) (fun i => up.map (p i)) := by
  intro d
  constructor
  · intro a b e
    exact ULift.ext ((h d).1 (funext fun i => congrArg ULift.down (congrFun e i)))
  intro g
  obtain ⟨a,ha⟩ := (h d).2 (fun i => (g i).down)
  exact ⟨⟨a⟩,funext fun i => ULift.ext (congrFun ha i)⟩
lemma jointChange {A' : SSet.{u}} {B' : I → SSet.{u}} (e : A' ≅ A)
    (f : ∀ i, B i ≅ B' i) (h : Joint p) :
    Joint (B := B') (fun i => e.hom ≫ p i ≫ (f i).hom) := by
  intro d
  exact (Function.Bijective.piMap (f := fun i => (f i).hom.app d)
    (fun i => (isIso_iff_bijective _).mp inferInstance)).comp
      ((h d).comp ((isIso_iff_bijective (e.hom.app d)).mp inferInstance))
end

abbrev rhoEdge (j : Fin Y.1.size) :=
  opEdge P Y (component P Y j) (rho j) (select P Y.2 j)

lemma rhoCoCart (j : Fin Y.1.size) : CoCartesian (proj P) (rhoEdge P Y j) :=
  coCart P Y (component P Y j) _ _ (fun Z b => (singleLift P Y.2 j).choose_spec.2 b Z.2)

lemma rhoOver (j : Fin Y.1.size) :
    Choices.Over (proj P) (rho (n := Y.1) j) (rhoEdge P Y j) := by
  have h := Choices.canonical (proj P) (rhoEdge P Y j)
  unfold rhoEdge at h
  rw [opArrow] at h
  exact h

lemma selectedTest (a : X.1 ⟶ Y.1) :
    Choices.test (proj P) (v P Y) (fun j => v P (component P Y j)) (rhoEdge P Y)
      (v P X) a := by
  let B := fun j => (rel P X (component P Y j) (a ≫ rho j)).toSSet
  let F : ∀ j, (rel P X Y a).toSSet ⟶ B j := fun j =>
    (model P X Y a).hom ≫ liftR.{u,v}.map (post P a X.2 Y.2 j) ≫
      (model P X (component P Y j) (a ≫ rho j)).inv
  have hj : Joint (B := B) F :=
    jointChange _ (model P X Y a) (fun j => (model P X (component P Y j) (a ≫ rho j)).symm)
      (jointUp _ (jointR (B := fun j => part P (a ≫ rho j) X.2 (single P Y.2 j)) (post P a X.2 Y.2)
        (postBij P a X.2 Y.2)))
  have hi := jointIso (B := B) F hj
  refine ⟨Pi.lift F,TestProof.iso (asIso (Pi.lift F)),?_⟩
  intro j
  let Z := component P Y j
  let s := select P Y.2 j
  let u := s ≫ SOp.includePart P Y Z (rho j)
  refine ⟨_,globalFix P Y Z u _,?_⟩
  change composite _ _ (Pi.lift F ≫ Pi.π B j ≫ (rel P X Z (a ≫ rho j)).ι)
  rw [Pi.lift_comp_π_assoc]
  refine compOver P X Y Z (a := a) (b := rho j) _ _ (F j)
    ((𝟙 _) ≫ (model P X Y a).hom) (constFamily _ s) ?_
    (fun d t => globalRead P Y Z u t) ?_
  · intro d t
    simpa only [Category.id_comp] using readRel P X Y (a := a) (𝟙 _) t
  intro d t e w
  have eq : F j ≫ (model P X Z (a ≫ rho j)).hom =
      (model P X Y a).hom ≫ liftR.{u,v}.map (post P a X.2 Y.2 j) := by simp [F,Z]
  rw [eq]; rfl

lemma mapping [Quasicategory (E P)] : MappingSegal (proj P) := by
  intro y ys e he
  obtain ⟨Y,rfl⟩ : ∃ Y, v P Y = y := ⟨y.obj 0,Box.zero_ext _ _ rfl⟩
  have hd := Choices.independence (proj P) (v P Y) (fun j => v P (component P Y j)) ys
    (rhoEdge P Y) e (fun j => ⟨rhoOver P Y j,rhoCoCart P Y j⟩) he
  intro x a
  apply (hd.1 x a).mp
  obtain ⟨X,rfl⟩ : ∃ X, v P X = x := ⟨x.obj 0,Box.zero_ext _ _ rfl⟩
  exact selectedTest P X Y a

open private ident leftUnit rightUnit associative from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_02
section
variable {m : FinStar} (U V L : Family P m)

def vid : 𝟙_ SSet ⟶ part P (𝟙 m) U U where
  app d := ↾fun _ => ident (P := level P d) U
  naturality d e f := by
    apply ConcreteCategory.hom_ext; intro z
    exact eq_of_heq (Sigma.mk.inj (HC.natPoint (SOp.one P ⟨m,U⟩) f z)).2

def vmul : part P (𝟙 m) V L ⊗ part P (𝟙 m) U V ⟶ part P (𝟙 m) U L where
  app d := ↾fun a => Operators.compose (P := level P d) (X := U) (Y := V) (Z := L)
    (f := 𝟙 m) (g := 𝟙 m) a.2 a.1
  naturality d e f := by
    apply ConcreteCategory.hom_ext; intro z
    exact (SOp.comp_nat P (X := U) (Y := V) (Z := L) (f := 𝟙 m) (g := 𝟙 m) f z.2 z.1).symm

local instance vertical (P : SimplicialOperad.{v,u,w}) (m : FinStar) :
    SimplicialCategory.{u} (Family P m) where
  Hom := part P (𝟙 m)
  id := vid P
  comp := vmul P
  left_unit U V := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
    exact rightUnit (P := level P d) (X := U) (Y := V) (f := 𝟙 m) a
  right_unit U V := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
    exact leftUnit (P := level P d) (X := U) (Y := V) (f := 𝟙 m) a
  assoc U V L M := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
    exact (associative (P := level P d) (X := U) (Y := V) (Z := L) (W := M)
      (f := 𝟙 m) (g := 𝟙 m) (h := 𝟙 m) a.2.2 a.2.1 a.1).symm

def embed (m : FinStar) : SimplicialFunctor (Family P m) (Obj P) where
  obj U := ⟨m,U⟩
  map U V := SOp.includePart P ⟨m,U⟩ ⟨m,V⟩ (𝟙 m)
  map_id _ := rfl
  map_comp _ _ _ := rfl

abbrev Fib (m : FinStar) := CoherentNerve (Family P m)

def toFiber (m : FinStar) : Fib P m ⟶ (fiber (proj P) m).toSSet :=
  Subcomplex.lift (CoherentNerveMap (embed P m)) (by
    rintro d _ ⟨D,rfl⟩
    apply (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr
    refine ⟨toPoint d.unop,?_⟩
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j f
    rfl)

lemma toFiber_inj d : Function.Injective ((toFiber P m).app d) := by
  rintro ⟨X,f,h,k⟩ ⟨Y,g,l,r⟩ e
  have E : HC.comp (A := HC.V d.unop) ⟨X,f,h,k⟩ (embed P m) =
      HC.comp ⟨Y,g,l,r⟩ (embed P m) := congrArg Subtype.val e
  have hxy : X = Y := by
    funext i
    exact eq_of_heq (Sigma.mk.inj (congrArg (fun F => F.obj i) E)).2
  subst Y
  refine HC.functor_ext rfl ?_
  apply heq_of_eq; funext i j
  have hh : (fun i j => f i j ≫ (embed P m).map (X i) (X j)) =
      (fun i j => g i j ≫ (embed P m).map (X i) (X j)) :=
    eq_of_heq (VFunctor.mk.inj E).2
  exact SOp.cancelPart P ⟨m,X i⟩ ⟨m,X j⟩ (𝟙 m) (congrFun (congrFun hh i) j)

lemma toFiber_surj d : Function.Surjective ((toFiber P m).app d) := by
  rintro ⟨D,hD⟩
  obtain ⟨q,he⟩ := (Subcomplex.mem_ofSimplex_obj_iff (pt m) ((proj P).app d D)).mp hD
  have e (i : HC.V d.unop) : (D.obj i).1 = m :=
    congrArg (fun G => (G.obj i).down) he.symm
  have aux (i : HC.V d.unop) : ∃ X : Family P m, D.obj i = ⟨m,X⟩ := by
    generalize ht : D.obj i = t
    obtain ⟨k,x⟩ := t
    have hh : k = m := (congrArg Sigma.fst ht).symm.trans (e i)
    subst k
    exact ⟨x,rfl⟩
  choose X hX using aux
  clear e
  have hx : D.obj = fun i => ⟨m,X i⟩ := funext hX
  clear hX
  obtain ⟨o,f,h,k⟩ := D
  change o = _ at hx
  subst o
  let D : (E P).obj d := ⟨fun i => ⟨m,X i⟩,f,h,k⟩
  have hh (i j : HC.V d.unop) (l : i ⟶ j) :
      ((proj P).app d D).map l = 𝟙 m := by
    have eq : (Base.map q.op (pt m)) = ((proj P).app d D) := he
    have aux {F G : (Base.{max u v}).obj d} (h : F = G) : HEq (G.map l) (F.map l) := by cases h; rfl
    exact eq_of_heq (aux eq)
  have factor (i j : HC.V d.unop) :
      ∃ g : HC.hom i j ⟶ part P (𝟙 m) (X i) (X j),
        g ≫ SOp.includePart P ⟨m,X i⟩ ⟨m,X j⟩ (𝟙 m) = f i j := by
    have pb := partPB P ⟨m,X i⟩ ⟨m,X j⟩ (𝟙 m)
    have comm : terminalMap _ ≫ SSet.const (Y := disc (Ar P ⟨m,X i⟩ ⟨m,X j⟩)) ⟨𝟙 m⟩ =
        f i j ≫ tag P ⟨m,X i⟩ ⟨m,X j⟩ := by
      apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro w
      let l := homOfLE (PQ.ordered w)
      exact congrArg ULift.up ((hh i j l).symm.trans
        (eq_of_heq ((proj_labels P d D).2 i j l t w ((f i j).app t w) HEq.rfl)))
    exact ⟨_,pb.lift_snd _ _ comm⟩
  choose g hg using factor
  have id (i) : HC.one i ≫ g i i = vid P (X i) := by
    apply SOp.cancelPart P ⟨m,X i⟩ ⟨m,X i⟩ (𝟙 m)
    rw [Category.assoc,hg]
    exact h i
  have mul (i j l) : HC.mul i j l ≫ g i l = (g j l ⊗ₘ g i j) ≫ vmul P _ _ _ := by
    apply SOp.cancelPart P ⟨m,X i⟩ ⟨m,X l⟩ (𝟙 m)
    rw [Category.assoc,hg]
    refine (k i j l).trans ?_
    rw [← hg j l,← hg i j]
    rfl
  refine ⟨⟨X,g,id,mul⟩,Subtype.ext ?_⟩
  exact HC.functor_ext rfl (heq_of_eq (funext fun i => funext fun j => hg i j))

def fiberIso (m : FinStar) : Fib P m ≅ (fiber (proj P) m).toSSet := by
  have : IsIso (toFiber P m) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d => (isIso_iff_bijective _).mpr ⟨toFiber_inj P d,toFiber_surj P d⟩
  exact asIso (toFiber P m)

def preIso (j : Fin m.size) :
    part P (𝟙 _) (single P U j) (single P V j) ≅ part P (rho j) U (single P V j) :=
  ((singleLift P U j).choose_spec.2 (𝟙 _) (single P V j)).choose

def project (j : Fin m.size) : part P (𝟙 m) U V ⟶ part P (𝟙 _) (single P U j) (single P V j) :=
  post P (𝟙 m) U V j ≫ (preIso P U V j).inv

lemma commute (j : Fin m.size) d (b : (part P (𝟙 m) U V).obj d) :
    Operators.compose (P := level P d) (f := rho j) (g := 𝟙 _) (X := U)
      (Y := single P U j) (Z := single P V j) ((select P U j).app d PUnit.unit)
      ((project P U V j).app d b) = (post P (𝟙 m) U V j).app d b := by
  have h := ((singleLift P U j).choose_spec.2 (𝟙 _) (single P V j)).choose_spec
  exact (h d _).symm.trans (HC.atPoint (show project P U V j ≫ (preIso P U V j).hom =
    post P (𝟙 m) U V j from by simp [project]) d b)

lemma cancelSelect (j : Fin m.size) d (b c : (part P (𝟙 _) (single P U j) (single P V j)).obj d)
    (h : Operators.compose (P := level P d) (f := rho j) (g := 𝟙 _) (X := U)
      (Y := single P U j) (Z := single P V j) ((select P U j).app d PUnit.unit) b =
      Operators.compose (P := level P d) (f := rho j) (g := 𝟙 _) (X := U)
      (Y := single P U j) (Z := single P V j) ((select P U j).app d PUnit.unit) c) : b = c := by
  have e := ((singleLift P U j).choose_spec.2 (𝟙 _) (single P V j)).choose_spec
  apply ((isIso_iff_bijective ((preIso P U V j).hom.app d)).mp inferInstance).1
  exact (e _ _).trans (h.trans (e _ _).symm)

local instance unary (P : SimplicialOperad.{v,u,w}) : SimplicialCategory.{u} (Family P ⟨1⟩) := vertical P ⟨1⟩

def coordinate (j : Fin m.size) : SimplicialFunctor (Family P m) (Family P ⟨1⟩) where
  obj U := single P U j
  map U V := project P U V j
  map_id U := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    apply cancelSelect P U U j d
    refine (commute P U U j d (ident (P := level P d) U)).trans ?_
    exact (leftUnit (P := level P d) (X := U) (Y := single P U j) (f := rho j)
      ((select P U j).app d PUnit.unit)).trans
      (rightUnit (P := level P d) (X := U) (Y := single P U j) (f := rho j) _).symm
  map_comp U V L := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨c,b⟩
    apply cancelSelect P U L j d
    refine (commute P U L j d ((vmul P U V L).app d (c,b))).trans ?_
    refine (associative (P := level P d) (X := U) (Y := V) (Z := L) (W := single P L j)
      (f := 𝟙 m) (g := 𝟙 m) (h := rho j) b c ((select P L j).app d PUnit.unit)).trans ?_
    refine Eq.trans ?_ (associative (P := level P d) (X := U) (Y := single P U j)
      (Z := single P V j) (W := single P L j) (f := rho j) (g := 𝟙 _) (h := 𝟙 _)
      ((select P U j).app d PUnit.unit) ((project P U V j).app d b) ((project P V L j).app d c))
    rw [commute]
    have e := associative (P := level P d) (X := U) (Y := V) (Z := single P V j)
      (W := single P L j) (f := 𝟙 m) (g := rho j) (h := 𝟙 _) b
      ((select P V j).app d PUnit.unit) ((project P V L j).app d c)
    rw [commute] at e
    exact e.symm

lemma jointCoord (U V : Family P m) : Joint
    (B := fun j => part P (𝟙 _) (single P U j) (single P V j))
    (fun j => (coordinate P j).map U V) :=
  fun d => (Function.Bijective.piMap (f := fun j => (preIso P U V j).inv.app d)
    (fun _ => (isIso_iff_bijective _).mp inferInstance)).comp (postBij P (𝟙 m) U V d)

lemma singleBij (m : FinStar) : Function.Bijective
    (fun U : Family P m => fun j => single P U j) := by
  constructor
  · intro U V h; exact funext fun j => congrFun (congrFun h j) 0
  · intro g
    exact ⟨fun j => g j 0,funext fun j => funext fun k =>
      congrArg (g j) (Subsingleton.elim 0 k)⟩

section
variable {A B : Type v} [S : SimplicialCategory.{u} A] [D : SimplicialCategory.{u} B]
  {I : Type} (F : I → SimplicialFunctor A B)
  (ho : Function.Bijective (fun a => fun i => (F i).obj a))
  (hf : ∀ a b, Joint (B := fun i => D.Hom ((F i).obj a) ((F i).obj b))
    (fun i => (F i).map a b))

include ho hf in
lemma jointNerve : Joint (B := fun _ => CoherentNerve B) (fun i => CoherentNerveMap (F i)) := by
  intro d
  constructor
  · rintro ⟨X,f,h,k⟩ ⟨Y,g,l,r⟩ e
    have eq (i) : HC.comp (A := HC.V d.unop) ⟨X,f,h,k⟩ (F i) =
        HC.comp ⟨Y,g,l,r⟩ (F i) := congrFun e i
    have hx : X = Y := funext fun j => ho.1 (funext fun i => congrArg (fun G => G.obj j) (eq i))
    subst Y
    refine HC.functor_ext rfl ?_
    apply heq_of_eq; funext j t
    apply (jointHom _ (hf (X j) (X t)) _).1
    funext i
    have hh : (fun j t => f j t ≫ (F i).map (X j) (X t)) =
        (fun j t => g j t ≫ (F i).map (X j) (X t)) :=
      eq_of_heq (VFunctor.mk.inj (eq i)).2
    exact congrFun (congrFun hh j) t
  intro G
  choose X hX using fun j => ho.2 (fun i => (G i).obj j)
  have aux (i) : ∃ f h k, G i = ⟨fun j => (F i).obj (X j), f,h,k⟩ := by
    have he : (G i).obj = fun j => (F i).obj (X j) := funext fun j => (congrFun (hX j) i).symm
    generalize G i = H at *
    obtain ⟨o,g,h,k⟩ := H
    change o = _ at he
    subst o
    exact ⟨g,h,k,rfl⟩
  choose f h k e using aux
  choose g hg using fun j t => (jointHom _ (hf (X j) (X t)) (HC.hom j t)).2
    (fun i => f i j t)
  have eq (i j t) : g j t ≫ (F i).map (X j) (X t) = f i j t := congrFun (hg j t) i
  have unit (j) : HC.one j ≫ g j j = S.id (X j) := by
    apply (jointHom _ (hf _ _) _).1
    funext i
    change (HC.one j ≫ g j j) ≫ (F i).map _ _ = S.id _ ≫ (F i).map _ _
    rw [Category.assoc,eq,(F i).map_id]
    exact h i j
  have mul (j t l) : HC.mul j t l ≫ g j l =
      (g t l ⊗ₘ g j t) ≫ S.comp (X j) (X t) (X l) := by
    apply (jointHom _ (hf _ _) _).1
    funext i
    change (HC.mul j t l ≫ g j l) ≫ (F i).map _ _ =
      ((g t l ⊗ₘ g j t) ≫ S.comp _ _ _) ≫ (F i).map _ _
    rw [Category.assoc,eq,Category.assoc,(F i).map_comp,← Category.assoc,
      tensorHom_comp_tensorHom,eq,eq]
    exact k i j t l
  refine ⟨⟨X,g,unit,mul⟩,?_⟩
  funext i
  refine Eq.trans ?_ (e i).symm
  exact HC.functor_ext rfl (heq_of_eq (funext fun j => funext fun t => eq i j t))
end

def coordMap (j : Fin m.size) : (fiber (proj P) m).toSSet ⟶ (fiber (proj P) ⟨1⟩).toSSet :=
  (fiberIso P m).inv ≫ CoherentNerveMap (coordinate P j) ≫ (fiberIso P ⟨1⟩).hom

def tupleIso (m : FinStar) : (fiber (proj P) m).toSSet ≅ powers (proj P) m := by
  have h := jointNerve (coordinate P (m := m)) (singleBij P m) (jointCoord P)
  have hj : Joint (B := fun _ => (fiber (proj P) ⟨1⟩).toSSet) (coordMap P (m := m)) :=
    jointChange _ (fiberIso P m).symm (fun _ => fiberIso P ⟨1⟩) h
  have := jointIso _ hj
  exact asIso (Pi.lift (coordMap P (m := m)))

variable (j : Fin m.size)
def stage (j : Fin m.size) (U : Family P m) (i : Fin 2) : Obj P :=
  if i = 0 then ⟨m,U⟩ else component P ⟨m,U⟩ j

def route (i k : Fin 2) (h : i ≤ k) : part P (𝟙 m) U V ⟶
    hom P (stage P j U i) (stage P j V k) := by
  obtain ⟨(_|_|i),hi⟩ := i
  all_goals try exact False.elim (by omega)
  all_goals obtain ⟨(_|_|k),hk⟩ := k
  all_goals try exact False.elim (by simp only [Fin.mk_le_mk] at h; omega)
  · exact (embed P m).map U V
  · exact post P (𝟙 m) U V j ≫ SOp.includePart P ⟨m,U⟩ (component P ⟨m,V⟩ j) (rho j)
  · exact project P U V j ≫ (embed P ⟨1⟩).map _ _

lemma routeId (i : Fin 2) d :
    (route P U U j i i le_rfl).app d ((vid P U).app d PUnit.unit) =
      PQ.unit (stage P j U i) d := by
  fin_cases i
  · rfl
  · exact HC.atPoint (HC.comp (coordinate P j) (embed P ⟨1⟩) |>.map_id U) d PUnit.unit

lemma routeMul (i k l : Fin 2) (h : i ≤ k) (t : k ≤ l) d
    (a : (part P (𝟙 m) U V).obj d) (b : (part P (𝟙 m) V L).obj d) :
    (route P U L j i l (h.trans t)).app d ((vmul P U V L).app d (b,a)) =
      (SOp.mul P _ _ _).app d ((route P V L j k l t).app d b,(route P U V j i k h).app d a) := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> try exact absurd h (by decide)
  all_goals try exact absurd t (by decide)
  · rfl
  · exact congrArg ((SOp.includePart P ⟨m,U⟩ (component P ⟨m,L⟩ j) (rho j)).app d)
      (associative (P := level P d) (X := U) (Y := V) (Z := L) (W := single P L j)
        (f := 𝟙 m) (g := 𝟙 m) (h := rho j) a b ((select P L j).app d PUnit.unit))
  · have e := associative (P := level P d) (X := U) (Y := V) (Z := single P V j)
      (W := single P L j) (f := 𝟙 m) (g := rho j) (h := 𝟙 _) a
      ((select P V j).app d PUnit.unit) ((project P V L j).app d b)
    rw [commute] at e
    exact congrArg ((SOp.includePart P ⟨m,U⟩ (component P ⟨m,L⟩ j) (rho j)).app d)
      ((associative (P := level P d) (X := U) (Y := V) (Z := L) (W := single P L j)
        (f := 𝟙 m) (g := 𝟙 m) (h := rho j) a b ((select P L j).app d PUnit.unit)).trans e.symm)
  · exact HC.atPoint ((HC.comp (coordinate P j) (embed P ⟨1⟩)).map_comp U V L) d (b,a)

open Specs.JointFoundations.FND08.HC (V)
variable {n : SimplexCategory}
def cylinder (j : Fin m.size) (D : (Fib P m).obj (op n)) (r : HC.V n →o Fin 2) :
    (E P).obj (op n) where
  obj i := stage P j (D.obj i) (r i)
  map i k := {
    app d := ↾fun w => (route P (D.obj i) (D.obj k) j (r i) (r k)
      (r.monotone (PQ.ordered w))).app d ((D.map i k).app d w)
    naturality d e f := by
      apply ConcreteCategory.hom_ext; intro w
      exact HC.natPoint (D.map i k ≫ route P _ _ j _ _ (r.monotone (PQ.ordered w))) f w }
  map_id i := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    exact (congrArg ((route P (D.obj i) (D.obj i) j (r i) (r i) le_rfl).app d)
      (HC.atPoint (D.map_id i) d z)).trans (routeId P _ j _ _)
  map_comp i k l := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨v,w⟩
    let a := r.monotone (PQ.ordered w)
    let b := r.monotone (PQ.ordered v)
    exact (congrArg ((route P (D.obj i) (D.obj l) j _ _ (a.trans b)).app d)
      (HC.atPoint (D.map_comp i k l) d (v,w))).trans
        (routeMul P _ _ _ j _ _ _ a b d ((D.map i k).app d w) ((D.map k l).app d v))

def prism (j : Fin m.size) : Fib P m ⊗ Δ[1] ⟶ E P where
  app d := ↾fun z => cylinder P j z.1 (stdSimplex.objEquiv z.2).toOrderHom
  naturality d e f := by
    apply ConcreteCategory.hom_ext; intro z
    refine PQ.mapExt (fun _ => rfl) ?_
    intros; rfl

lemma prismLeft : ι₀ ≫ prism P j = CoherentNerveMap (embed P m) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
  refine PQ.mapExt (fun _ => rfl) ?_
  intros; rfl

lemma prismRight : ι₁ ≫ prism P j =
    CoherentNerveMap (coordinate P j) ≫ CoherentNerveMap (embed P ⟨1⟩) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
  refine PQ.mapExt (fun _ => rfl) ?_
  intros; rfl

lemma prismBase : prism P j ≫ proj P = snd _ _ ≫ line (rho (n := m) j) := by
  apply Ordinary.extEdges
  rintro ⟨D,t⟩
  let r : Fin 2 →o Fin 2 := (stdSimplex.objEquiv t).toOrderHom
  change (proj P).app (op ⦋1⦌) (cylinder P j D r) =
    (line (rho (n := m) j)).app _ (stdSimplex.objMk r)
  have h : r = OrderHom.const _ 0 ∨ r = OrderHom.id ∨ r = OrderHom.const _ 1 := by
    have hr := r.monotone (by decide : (0 : Fin 2) ≤ 1)
    by_cases h : r 1 = 0
    · left; apply OrderHom.ext; funext i; fin_cases i <;> simp <;> omega
    by_cases k : r 0 = 1
    · right; right; apply OrderHom.ext; funext i; fin_cases i <;> simp <;> omega
    right; left; apply OrderHom.ext; funext i; fin_cases i <;> simp <;> omega
  rcases h with h|h|h <;> rw [h] <;> refine ComposableArrows.ext₁ rfl rfl ?_ <;> rfl

lemma prismPoint (U : Family P m) :
    lift (SSet.const (PQ.vertex U)) (𝟙 Δ[1]) ≫ prism P j =
      SSet.yonedaEquiv.symm (rhoEdge P ⟨m,U⟩ j).edge := by
  let X : Obj P := ⟨m,U⟩
  let Y := component P X j
  let s := select P U j ≫ SOp.includePart P X Y (rho j)
  let e := edgeOf P X Y s
  let z := WideComposition.point _ _ e
  have he : z = (LargeTriangle.theta X Y).app _ ⟨s.app (op ⦋0⦌) PUnit.unit⟩ :=
    Equiv.apply_symm_apply _ _
  have hz : Wide.Matches (n := ⦋0⦌) z (global _ s) := by
    rw [he]
    have hs := globalRead P X Y s (T := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)
    intro k; exact ((LargeTriangle.wideModel X Y).choose_spec _ _ _).mp hs
  have hu (k : SimplexCategory) (r : HC.V k →o Fin 2) :
      cylinder P j (PQ.constant U k) r =
        Wide.dataOf (n := ⦋0⦌) z (OrderHom.const _ 0) r := by
    let c : HC.V k →o HC.V ⦋0⦌ := OrderHom.const _ 0
    have ho (i : Fin 2) : stage P j U i = Wide.color X Y i := by fin_cases i <;> rfl
    refine PQ.mapExt (fun i => (ho (r i)).trans (Wide.objEq z c r i).symm) ?_
    intro i t d w
    have h := r.monotone (PQ.ordered w)
    change HEq ((route P U U j (r i) (r t) h).app (op d) ((vid P U).app _ PUnit.unit)) _
    by_cases q : r i = r t
    · refine HEq.trans ?_ (Wide.rowUnit z c r w q).symm
      revert h; rw [← q]; intro h; rw [routeId]
      exact PQ.unit_heq (ho _)
    have h0 : r i = 0 := by omega
    have h1 : r t = 1 := by omega
    refine HEq.trans ?_ (hz c r h0 h1 w).symm
    change HEq _ (s.app (op d) PUnit.unit)
    revert h; rw [h0,h1]; intro h
    exact heq_of_eq (congrArg ((SOp.includePart P X Y (rho j)).app (op d))
      (leftUnit (P := level P (op d)) (X := U) (Y := single P U j) (f := rho j)
        ((select P U j).app (op d) PUnit.unit)))
  have hv : z.val = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := WideComposition.pt_val e
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
  let r := (stdSimplex.objEquiv t).toOrderHom
  refine (hu d.unop r).trans ?_
  unfold Wide.dataOf
  rw [hv]
  rfl

lemma moveEdge {T : SSet.{u}} (p : T ⟶ Base) {x y x' y' : T _⦋0⦌}
    (hx : x = x') (hy : y = y') (e : Edge x' y') (h : CoCartesian p e) :
    ∃ f : Edge x y, SSet.yonedaEquiv.symm f.edge = SSet.yonedaEquiv.symm e.edge ∧ CoCartesian p f := by
  subst x y; exact ⟨e,rfl,h⟩

lemma projectionCoordinates : Specs.JointFoundations.FND08.OperatorSegal.Large.coordinates P (proj P) := by
  intro m
  refine ⟨tupleIso P m,?_⟩
  intro j
  let i := (fiberIso P m).inv
  let H := i ▷ Δ[1] ≫ prism P j
  let B := fun _ : Fin m.size => (fiber (proj P) ⟨1⟩).toSSet
  let G := (tupleIso P m).hom ≫ Pi.π B j ≫ (fiber (proj P) ⟨1⟩).ι
  have hl : i ≫ CoherentNerveMap (embed P m) = (fiber (proj P) m).ι := by
    change (fiberIso P m).inv ≫ (fiberIso P m).hom ≫ (fiber (proj P) m).ι = _
    rw [Iso.inv_hom_id_assoc]
  have hr : G = i ≫ CoherentNerveMap (coordinate P j) ≫ CoherentNerveMap (embed P ⟨1⟩) := by
    change Pi.lift (coordMap P (m := m)) ≫ Pi.π B j ≫ (fiber (proj P) ⟨1⟩).ι = _
    rw [Pi.lift_comp_π_assoc]
    unfold coordMap
    rw [Category.assoc,Category.assoc]
    rfl
  refine ⟨H,?_,?_,?_,?_⟩
  · unfold H
    rw [ι₀_comp_assoc,prismLeft,hl]
  · unfold H
    rw [ι₁_comp_assoc,prismRight]
    exact hr.symm
  · unfold H
    rw [Category.assoc,prismBase]
    simp
  intro t
  obtain ⟨U,hU⟩ : ∃ U : Family P m, i.app _ t = PQ.vertex U :=
    ⟨(i.app _ t).obj 0,Box.zero_ext _ _ rfl⟩
  have hx : (fiber (proj P) m).ι.app _ t = v P ⟨m,U⟩ := by
    rw [← hl,NatTrans.comp_app,ConcreteCategory.comp_apply,hU]
    exact Box.zero_ext _ _ rfl
  have hy : G.app _ t = v P (component P ⟨m,U⟩ j) := by
    rw [hr,NatTrans.comp_app,ConcreteCategory.comp_apply,hU]
    exact Box.zero_ext _ _ rfl
  obtain ⟨e,he,hc⟩ := moveEdge (proj P) hx hy _ (rhoCoCart P ⟨m,U⟩ j)
  refine ⟨e,he.trans ?_,hc⟩
  unfold H
  rw [← Category.assoc,← prismPoint]
  have eq : lift (SSet.const t) (𝟙 Δ[1]) ≫ i ▷ Δ[1] = lift (SSet.const (PQ.vertex U)) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
    exact congrArg SSet.const hU
  rw [eq]

end

lemma transportQC {A B : SSet.{u}} (e : A ≅ B) [Quasicategory A] : Quasicategory B where
  hornFilling' _ _ f l r := by
    obtain ⟨g,h⟩ := Quasicategory.hornFilling l r (f ≫ e.inv)
    exact ⟨g ≫ e.hom,by rw [← Category.assoc,← h]; simp⟩

lemma trivialEquivalence (T : SSet.{u}) [Quasicategory T] :
    NaturalEquivalence (𝟙 T) (𝟙 T) := by
  refine ⟨fst _ _,by simp,by simp,?_⟩
  intro x
  refine ⟨.id x,?_,?_⟩
  · rw [lift_fst]
    change SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x
    rw [Edge.id_edge,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
  · unfold IsEquivalenceEdge
    change IsIso (Specs.JointFoundations.FND08.edgeClass (.id x))
    rw [edgeTheory.unit]
    infer_instance

attribute [local instance] vertical unary
lemma fiberCondition (hP : ∀ {I : Type w} [Finite I] (x : I → P.Color) z,
    IsKanComplex (P.Op x z)) : FiberSegal (proj P) := by
  intro m
  have hk : LocallyKan (Family P m) := fun X Y => SOp.partKan P hP (𝟙 m) X Y
  have h := coherentQuasicategory (Family P m) hk
  have q := transportQC (fiberIso P m)
  obtain ⟨F,hF⟩ := projectionCoordinates P m
  have r := transportQC F
  refine ⟨q,r,F.hom,⟨F.inv,?_,?_⟩,hF⟩
  · rw [Iso.hom_inv_id]; exact trivialEquivalence _
  · rw [Iso.inv_hom_id]; exact trivialEquivalence _

theorem infinity (hP : ∀ {I : Type w} [Finite I] (x : I → P.Color) z,
    IsKanComplex (P.Op x z)) : InfinityOperad (proj P) := by
  have h : Quasicategory (E P) := coherentQuasicategory _ (SOp.kan P hP)
  exact ⟨h,inertLifts P,mapping P,fiberCondition P hP⟩

theorem result : Specs.JointFoundations.FND08.OperatorSegal.result.{u,w} := by
  intro P hP
  obtain ⟨_,h,e⟩ := coherentData P (SOp.kan P hP)
  refine ⟨SOp.category P,SOp.realizes P,proj P,proj_labels P,infinity P hP,h,
    projectionCoordinates P,Choices.independence,TriangleProof.theta,relativeComparison P hP,?_,e⟩
  intro A B S U F a b n x
  exact (MappingProof.theta_nat F a b n.unop x).2


theorem Large.result : Specs.JointFoundations.FND08.OperatorSegal.Large.result.{u,v,w} := by
  intro P hP
  have hk := SOp.kan P hP
  have h := coherentQuasicategory _ hk
  refine ⟨SOp.category P,SOp.realizes P,proj P,proj_labels P,infinity P hP,inner _,
    projectionCoordinates P,Choices.independence,LargeTriangle.theta,
    Large.relativeComparison P hP,?_,h,WideComposition.theory,LargeTriangle.compatibility WideComposition.theory hk⟩
  intro A B S U F a b n x
  exact LargeTriangle.naturalTheta F a b n.unop x

/-- Any family of vertices of the unary fiber is realized by a tuple,
even if the projection edges are chosen anew at that tuple. -/
theorem tupleExistence [Quasicategory (E P)] (n : FinStar)
    (ts : Fin n.size → (fiber (proj P) ⟨1⟩).toSSet _⦋0⦌) :
    ∃ U : Family P n, ∀ (ys : Fin n.size → (E P) _⦋0⦌)
      (e : ∀ j, Edge (v P ⟨n,U⟩) (ys j)),
      Choices.projections (proj P) (v P ⟨n,U⟩) ys e →
      Choices.realizes (proj P) ys (fun j => (fiber (proj P) ⟨1⟩).ι.app _ (ts j)) := by
  let A := fun j => (fiberIso P ⟨1⟩).inv.app _ (ts j)
  obtain ⟨U,hU⟩ := (singleBij P n).2 (fun j => (A j).obj 0)
  let X : Obj P := ⟨n,U⟩
  refine ⟨U,?_⟩
  intro ys e he
  have hc : Choices.projections (proj P) (v P X) (fun j => v P (component P X j))
      (rhoEdge P X) := fun j => ⟨rhoOver P X j,rhoCoCart P X j⟩
  apply ((Choices.independence (proj P) (v P X) _ ys _ e hc he).2 _).mp
  intro j
  have eq : (fiber (proj P) ⟨1⟩).ι.app _ (ts j) = v P (component P X j) := by
    have hj : (fiberIso P ⟨1⟩).hom.app _ (A j) = ts j :=
      HC.atPoint (fiberIso P ⟨1⟩).inv_hom_id _ (ts j)
    rw [← hj]
    exact Box.zero_ext _ _ (congrArg (Sigma.mk (β := Family P) (FinStar.mk 1))
      (congrFun hU j).symm)
  change ∃ c : Edge (v P (component P X j)) ((fiber (proj P) ⟨1⟩).ι.app _ (ts j)), Choices.vertical (proj P) ⟨1⟩ c
  rw [eq]
  have h := Choices.idOver (proj P) (v P (component P X j))
  exact ⟨.id _,h,.id _,h,⟨.idComp _⟩,⟨.idComp _⟩⟩

end JointFoundations.FND08.OperatorSegal
