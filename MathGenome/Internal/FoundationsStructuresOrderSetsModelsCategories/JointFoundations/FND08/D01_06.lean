import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentComposition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentLifts
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentDiscrete
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_05

open CategoryTheory SSet Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.CoherentComposition
noncomputable section
universe u v
namespace CoherentDetection
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {A B : Type u} [S : SimplicialCategory.{u} A] [U : SimplicialCategory.{u} B]

lemma component (t : Comparison.{u}) (W : WideComposition.Theory.{u})
    [Quasicategory (CoherentNerve B)] (h : ∀ a b c : B, compatible t W a b c)
    (a b : B) :
    Nonempty (vertex (PQ.vertex a) ≅ vertex (PQ.vertex b)) ↔ ComponentIso a b := by
  have bij (p q : B) := (h p q p).2.2.2.1
  have inverse (p q : B) (x : (U.Hom p q) _⦋0⦌) (y : (U.Hom q p) _⦋0⦌) :
      π₀.mk ((U.comp p q p).app _ (y,x)) = π₀.mk (PQ.unit p (op ⦋0⦌)) ↔
      onHom t W p q (π₀.mk x) ≫ onHom t W q p (π₀.mk y) = 𝟙 _ := by
    obtain ⟨_,_,_,_,unit,comp⟩ := h p q p
    rw [← comp x y, ← unit, (bij p p).1.eq_iff]
  constructor
  · rintro ⟨e⟩
    obtain ⟨s,hs⟩ := (bij a b).2 e.hom
    obtain ⟨r,hr⟩ := (bij b a).2 e.inv
    obtain ⟨x,rfl⟩ := π₀.mk_surjective s
    obtain ⟨y,rfl⟩ := π₀.mk_surjective r
    refine ⟨x,y,(inverse a b x y).mpr ?_,(inverse b a y x).mpr ?_⟩
    · rw [hs,hr,e.hom_inv_id]
    · rw [hr,hs,e.inv_hom_id]
  · rintro ⟨x,y,l,r⟩
    exact ⟨⟨_,_,(inverse a b x y).mp l,(inverse b a y x).mp r⟩⟩

lemma square {X Y K L : SSet.{u}} (p : X ⟶ Y) (a b : X _⦋0⦌)
    (c d : Y _⦋0⦌) (hc : p.app _ a = c) (hd : p.app _ b = d)
    (f : K ⟶ L) (i : K ⟶ MapR a b) (j : L ⟶ MapR c d)
    (hi : WeakHomotopyEquivalence i) (hj : WeakHomotopyEquivalence j)
    (h : ∀ n (x : K.obj (op n)), (j.app _ (f.app _ x)).val = (i.app _ x).val ≫ p) :
    WeakHomotopyEquivalence (MapRPost a b p) ↔ WeakHomotopyEquivalence f := by
  subst c d
  have e : f ≫ j = i ≫ MapRPost a b p := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (j.app _ (f.app _ x)).val = 𝟙 _ ≫ (i.app _ x).val ≫ p
    rw [Category.id_comp]
    exact h n.unop x
  have l := JointFoundations.FND08.weakTwoOfThree f j
  have r := JointFoundations.FND08.weakTwoOfThree i (MapRPost a b p)
  constructor
  · intro hp
    apply l.2.2 hj
    rw [e]
    exact r.1 hi hp
  · intro hf
    apply r.2.1 hi
    rw [← e]
    exact l.1 hf hj

lemma atObject (F : SimplicialFunctor A B) (a : A) :
    (CoherentNerveMap F).app _ (PQ.vertex a) = PQ.vertex (F.obj a) :=
  JointFoundations.FND08.Box.zero_ext _ _ rfl

lemma allVertices (x : (CoherentNerve A) _⦋0⦌) : ∃ a : A, PQ.vertex a = x :=
  ⟨x.obj 0,JointFoundations.FND08.Box.zero_ext _ _ rfl⟩

theorem criterion : CoherentCriterion.{u} := by
  intro A B S U F hA hB
  obtain ⟨t,W,_,_,comp,_⟩ := JointFoundations.FND08.CoherentComposition.comparison.{u}
  obtain ⟨_,qA,_⟩ := comp hA
  obtain ⟨_,qB,h⟩ := comp hB
  refine ⟨qA,qB,?_⟩
  have iso (a : A) (b : B) :
      Nonempty (vertex ((CoherentNerveMap F).app _ (PQ.vertex a)) ≅ vertex (PQ.vertex b)) ↔
      ComponentIso (F.obj a) b := by
    rw [atObject]
    exact component t W (fun i j k => (h i j k).2) _ _
  obtain ⟨r,_,test,nat⟩ := JointFoundations.FND08.Mapping.coherent.{u}
  have maps (a b : A) :
      WeakHomotopyEquivalence (MapRPost (PQ.vertex a) (PQ.vertex b) (CoherentNerveMap F)) ↔
      WeakHomotopyEquivalence (F.map a b) :=
    square _ _ _ _ _ (atObject F a) (atObject F b) (F.map a b) (r a b)
      (r (F.obj a) (F.obj b)) (test hA a b).1.2.2.2
      (test hB _ _).1.2.2.2 (fun n x => (nat F a b n x).1)
  rw [JointFoundations.FND08.D01_05]
  apply and_congr
  · constructor
    · intro ess b
      obtain ⟨x,hx⟩ := ess (PQ.vertex b)
      obtain ⟨a,rfl⟩ := allVertices x
      exact ⟨a,(iso a b).mp hx⟩
    · intro ess y
      obtain ⟨b,rfl⟩ := allVertices y
      obtain ⟨a,ha⟩ := ess b
      exact ⟨PQ.vertex a,(iso a b).mpr ha⟩
  · constructor
    · exact fun hw a b => (maps a b).mp (hw _ _)
    · intro hw x y
      obtain ⟨a,rfl⟩ := allVertices x
      obtain ⟨b,rfl⟩ := allVertices y
      exact (maps a b).mpr (hw a b)

end CoherentDetection

namespace JointFoundations.FND08

theorem D01_06 : Specs.JointFoundations.FND08.D01_06.{u,v} :=
  ⟨coherentQuasicategory, coherentInner, coherentTrivial, Mapping.coherent,
    CoherentComposition.comparison, CoherentDetection.criterion, discreteComparison⟩

end JointFoundations.FND08

open Specs.JointFoundations.FND08.CoherentComposition.Large
open MonoidalCategory CartesianMonoidalCategory
namespace CoherentDetection
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {K L : SSet.{u}} {n : ℕ}
open JointFoundations.FND08 (basedClass_surjective basedClass_eq_iff basedMap_class
  weakTwoOfThree kanWeakCriterion homotopyEquivalenceWeak)

def upSimplex (f : Δ[n] ⟶ K) : Δ[n] ⟶ Upl.{u,v} K where
  app _ := ↾fun x => ⟨f.app _ ⟨x.down⟩⟩
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up (f.naturality_apply g ⟨x.down⟩)

lemma upKan [KanComplex K] : KanComplex (Upl.{u,v} K) := by
  apply KanComplex.iff.mpr
  intro m i f h
  let l : (Λ[m+1,i] : SSet.{u}) ⟶ K := {
    app _ := ↾fun x => (h.desc.app _ ⟨⟨x.val.down⟩,x.property⟩).down
    naturality _ _ g := by
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg ULift.down (h.desc.naturality_apply g ⟨⟨x.val.down⟩,x.property⟩) }
  obtain ⟨b,hb⟩ := KanComplex.hornFilling l
  have e : HornInclusion (m+1) i ≫ upSimplex.{u,v} b = h.desc := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app hb.symm d)
      ⟨⟨x.val.down⟩,x.property⟩)
  refine ⟨upSimplex b,fun j hj => ?_⟩
  unfold HornInclusion at e
  simpa using congrArg (fun k => horn.ι i j hj ≫ k) e

def upRep (x : K _⦋0⦌) (a : BasedRepresentative x n) :
    BasedRepresentative (K := Upl.{u,v} K) ⟨x⟩ n :=
  ⟨upSimplex a.val, by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app a.property d)
      ⟨⟨z.val.down⟩,z.property⟩)⟩

def downRep (x : K _⦋0⦌) (a : BasedRepresentative (K := Upl.{u,v} K) ⟨x⟩ n) :
    BasedRepresentative x n :=
  ⟨{ app _ := ↾fun z => (a.val.app _ ⟨z.down⟩).down
     naturality _ _ g := by
       apply ConcreteCategory.hom_ext
       intro z
       exact congrArg ULift.down (a.val.naturality_apply g ⟨z.down⟩) }, by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a.property d)
      ⟨⟨z.val.down⟩,z.property⟩)⟩

lemma upEq (x : K _⦋0⦌) (a b : BasedRepresentative x n)
    (h : basedClass x a = basedClass x b) :
    basedClass _ (upRep.{u,v} x a) = basedClass _ (upRep.{u,v} x b) := by
  rw [basedClass_eq_iff] at h
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel a b h =>
    obtain ⟨H,l,r,s⟩ := h
    apply (basedClass_eq_iff _ _ _).mpr
    apply Relation.EqvGen.rel
    refine ⟨{ app _ := ↾fun z => ⟨H.app _ (Prod.mk (ULift.up z.1.down) (ULift.up z.2.down))⟩
              naturality _ _ g := by
                apply ConcreteCategory.hom_ext
                intro z
                exact congrArg ULift.up (HC.natPoint H g (Prod.mk (ULift.up z.1.down) (ULift.up z.2.down))) },?_,?_,?_⟩
    all_goals apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    · exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app l d) ⟨z.down⟩)
    · exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app r d) ⟨z.down⟩)
    · exact congrArg ULift.up (HC.atPoint s d
        (Prod.mk (Subtype.mk (ULift.up z.1.val.down) z.1.property) (ULift.up z.2.down)))

lemma downEq (x : K _⦋0⦌) (a b : BasedRepresentative (K := Upl.{u,v} K) ⟨x⟩ n)
    (h : basedClass _ a = basedClass _ b) :
    basedClass _ (downRep.{u,v} x a) = basedClass _ (downRep.{u,v} x b) := by
  rw [basedClass_eq_iff] at h
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel a b h =>
    obtain ⟨H,l,r,s⟩ := h
    apply (basedClass_eq_iff _ _ _).mpr
    apply Relation.EqvGen.rel
    refine ⟨{ app _ := ↾fun z => (H.app _ (Prod.mk (ULift.up z.1.down) (ULift.up z.2.down))).down
              naturality _ _ g := by
                apply ConcreteCategory.hom_ext
                intro z
                exact congrArg ULift.down (HC.natPoint H g (Prod.mk (ULift.up z.1.down) (ULift.up z.2.down))) },?_,?_,?_⟩
    all_goals apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app l d) ⟨z.down⟩)
    · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app r d) ⟨z.down⟩)
    · exact congrArg ULift.down (HC.atPoint s d
        (Prod.mk (Subtype.mk (ULift.up z.1.val.down) z.1.property) (ULift.up z.2.down)))

/-- Relative homotopies lift and descend simplexwise. Thus lifting a based
representative induces a bijection on positive homotopy classes. -/
lemma higher (x : K _⦋0⦌) (n : ℕ) :
    ∃ e : BasedClasses x (n+1) ≃ BasedClasses (K := Upl.{u,v} K) ⟨x⟩ (n+1),
      ∀ a : BasedRepresentative x n, e (basedClass x a) = basedClass _ (upRep x a) := by
  let f := fun y : BasedClasses x (n+1) =>
    basedClass _ (upRep.{u,v} x ((basedClass_surjective x n y).choose))
  have h (a : BasedRepresentative x n) : f (basedClass x a) = basedClass _ (upRep x a) :=
    upEq x _ _ (basedClass_surjective x n _).choose_spec
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,h⟩
  · intro y z
    obtain ⟨a,rfl⟩ := basedClass_surjective x n y
    obtain ⟨b,rfl⟩ := basedClass_surjective x n z
    rw [h,h]
    exact downEq x _ _
  · intro y
    obtain ⟨a,rfl⟩ := basedClass_surjective (K := Upl.{u,v} K) ⟨x⟩ n y
    exact ⟨_,h (downRep x a)⟩

lemma viaSquare {A B C D : Type*} {i : A → C} {j : B → D} (hi : Function.Bijective i)
    (hj : Function.Bijective j) (f : A → B) (g : C → D) (h : ∀ x, j (f x) = g (i x)) :
    Function.Bijective g ↔ Function.Bijective f := by
  constructor
  · intro hg
    have e : Function.Bijective (j ∘ f) := (show g ∘ i = j ∘ f from (funext h).symm) ▸ hg.comp hi
    exact ⟨fun _ _ a => e.1 (congrArg j a),fun b => by
      obtain ⟨a,ha⟩ := e.2 (j b)
      exact ⟨a,hj.1 ha⟩⟩
  · intro hf
    have e : Function.Bijective (g ∘ i) := (show j ∘ f = g ∘ i from funext h) ▸ hj.comp hf
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := hi.2 x
      obtain ⟨b,rfl⟩ := hi.2 y
      exact fun he => congrArg i (e.1 he)
    · intro y
      obtain ⟨a,ha⟩ := e.2 y
      exact ⟨i a,ha⟩

/-- Compare the Kan tests in the two universes, including all basepoints. -/
lemma upWeak [KanComplex K] [KanComplex L] (f : K ⟶ L) :
    WeakHomotopyEquivalence (SSet.uliftFunctor.{v,u}.map f) ↔ WeakHomotopyEquivalence f := by
  rw [kanWeakCriterion _ upKan upKan,kanWeakCriterion f ‹KanComplex K› ‹KanComplex L›]
  apply and_congr
  · apply viaSquare (LargeTriangle.upBij.{v,u} K) (LargeTriangle.upBij.{v,u} L)
    intro x
    obtain ⟨x,rfl⟩ := π₀.mk_surjective x
    rfl
  · have eq (n : ℕ) (x : K _⦋0⦌) :
        Function.Bijective (basedMap (K := Upl.{u,v} K) ⟨x⟩ (SSet.uliftFunctor.{v,u}.map f) rfl (n+1)) ↔
        Function.Bijective (basedMap x f rfl (n+1)) := by
      obtain ⟨i,hi⟩ := higher.{u,v} x n
      obtain ⟨j,hj⟩ := higher.{u,v} (f.app _ x) n
      apply viaSquare i.bijective j.bijective
      intro y
      obtain ⟨a,rfl⟩ := basedClass_surjective x n y
      refine (congrArg j (basedMap_class x f rfl a)).trans ?_
      refine (hj (postRepresentative x f rfl a)).trans ?_
      symm
      refine (congrArg (basedMap (K := Upl.{u,v} K) ⟨x⟩ (SSet.uliftFunctor.{v,u}.map f) rfl (n+1)) (hi a)).trans ?_
      exact basedMap_class _ _ rfl (upRep.{u,v} x a)
    exact ⟨fun h n x => (eq n x).mp (h n ⟨x⟩), fun h n x => (eq n x.down).mpr (h n x.down)⟩

variable {A B : Type v} [S : SimplicialCategory.{u} A] [U : SimplicialCategory.{u} B]

lemma rightModel (a b : A) :
    ∃ e : PQ.R a b ≅ Upl.{u,v} ((Models.R PQ.Q).obj (S.Hom a b)),
      ∀ n z g, (e.hom.app (op n) z).down.down = g ↔ PQ.Matches (n := n) z g := by
  obtain ⟨E,h,k⟩ := JointFoundations.FND08.PQ.Identification A a b
  let e := NatIso.ofComponents (F := PQ.R a b)
    (G := Upl.{u,v} ((Models.R PQ.Q).obj (S.Hom a b)))
    (fun n => Equiv.toIso (((E n.unop).trans Equiv.ulift.symm).trans Equiv.ulift.symm)) (by
      intro i j f
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg ULift.up (congrArg ULift.up (k f.unop x)))
  exact ⟨e,h⟩

def rightMap (a b : A) : Upl.{u,v} (S.Hom a b) ⟶ PQ.R a b :=
  SSet.uliftFunctor.{v,u}.map (Mapping.compare PQ.proj _) ≫ (rightModel a b).choose.inv

lemma rightWeak (h : LocallyKan A) (a b : A) :
    WeakHomotopyEquivalence (rightMap a b) := by
  have := h a b
  have t := (JointFoundations.FND08.Mapping.models (S.Hom a b)).1
  have := t.1
  exact (weakTwoOfThree _ _).1 ((upWeak _).mpr t.2.2.2)
    (homotopyEquivalenceWeak _ (JointFoundations.FND08.TestProof.iso (rightModel a b).choose.symm))

lemma rightMatches (a b : A) (n : SimplexCategory) (x : (S.Hom a b).obj (op n)) :
    PQ.Matches (n := n) ((rightMap a b).app _ ⟨x⟩) (PQ.proj.app n ≫ yonedaEquiv.symm x) := by
  apply ((rightModel a b).choose_spec _ _ _).mp
  change ((rightMap a b ≫ (rightModel a b).choose.hom).app (op n) ⟨x⟩).down.down = _
  unfold rightMap
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact MappingProof.formula JointFoundations.FND08.Models.modelAdjunction.1 x

lemma rightNatural (F : SimplicialFunctor A B) (a b : A) (n : SimplexCategory)
    (x : (S.Hom a b).obj (op n)) :
    ((rightMap (F.obj a) (F.obj b)).app _ ⟨(F.map a b).app _ x⟩).val =
      ((rightMap a b).app _ ⟨x⟩).val ≫ CoherentNerveMap F := by
  have h := rightMatches (F.obj a) (F.obj b) n ((F.map a b).app _ x)
  rw [← SSet.yonedaEquiv_symm_comp,← Category.assoc] at h
  obtain ⟨E,d,_⟩ := JointFoundations.FND08.PQ.Identification B (F.obj a) (F.obj b)
  obtain ⟨z,hz,hd⟩ := JointFoundations.FND08.PQ.Functorial F _ _ (rightMatches a b n x)
  exact (congrArg Subtype.val ((E n).injective (((d _ _ _).mpr h).trans
    ((d _ _ _).mpr hd).symm))).trans hz

lemma componentLarge (t : Large.Comparison.{u,v}) (W : WideComposition.Theory.{max u v})
    [Quasicategory (CoherentNerve B)] (h : ∀ a b c : B, Large.compatible t W a b c)
    (a b : B) :
    Nonempty (vertex (PQ.vertex a) ≅ vertex (PQ.vertex b)) ↔ ComponentIso a b := by
  have bij (p q : B) := (h p q p).2.2.2.1
  have inverse (p q : B) (x : (U.Hom p q) _⦋0⦌) (y : (U.Hom q p) _⦋0⦌) :
      π₀.mk ((U.comp p q p).app _ (y,x)) = π₀.mk (PQ.unit p (op ⦋0⦌)) ↔
      Large.onHom t W p q (π₀.mk x) ≫ Large.onHom t W q p (π₀.mk y) = 𝟙 _ := by
    obtain ⟨_,_,_,_,unit,comp⟩ := h p q p
    rw [← comp x y, ← unit, (bij p p).1.eq_iff]
  constructor
  · rintro ⟨e⟩
    obtain ⟨s,hs⟩ := (bij a b).2 e.hom
    obtain ⟨r,hr⟩ := (bij b a).2 e.inv
    obtain ⟨x,rfl⟩ := π₀.mk_surjective s
    obtain ⟨y,rfl⟩ := π₀.mk_surjective r
    refine ⟨x,y,(inverse a b x y).mpr ?_,(inverse b a y x).mpr ?_⟩
    · rw [hs,hr,e.hom_inv_id]
    · rw [hr,hs,e.inv_hom_id]
  · rintro ⟨x,y,l,r⟩
    exact ⟨⟨_,_,(inverse a b x y).mp l,(inverse b a y x).mp r⟩⟩

/-- The wide comparison specified by its simplex formula is precisely the
right comparison followed by the pinch map. -/
lemma pinchEq (a b : A) (t : Upl.{u,v} (S.Hom a b) ⟶ Wide.M a b)
    (h : ∀ n (x : (S.Hom a b).obj (op n)), Wide.Matches (n := n) (t.app _ ⟨x⟩)
        (Wide.pinch.app n ≫ PQ.proj.app n ≫ yonedaEquiv.symm x)) :
    rightMap a b ≫ RightPinch _ _ = t := by
  obtain ⟨E,d,_⟩ := JointFoundations.FND08.Wide.Identification A a b
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  apply (E n.unop).injective
  exact ((d _ _ _).mpr (JointFoundations.FND08.Wide.Comparison _ _
    (rightMatches a b n.unop x))).trans ((d _ _ _).mpr (h _ x)).symm

theorem mappingLarge : LargeMapping.{u,v} := by
  refine ⟨fun a b => rightMap a b,?_,fun F a b n x => rightNatural F a b n x,
    fun a b t => pinchEq a b t⟩
  intro A S h a b
  have := h a b
  have : Quasicategory (CoherentNerve A) := JointFoundations.FND08.coherentQuasicategory A h
  have : KanComplex (PQ.R a b) := JointFoundations.FND08.mapR_kan _ _
  have : KanComplex (Wide.M a b) := JointFoundations.FND08.wideKan _ _
  have : KanComplex (Upl.{u,v} (S.Hom a b)) := upKan
  have hr := rightWeak h a b
  have hw : WeakHomotopyEquivalence (rightMap a b ≫ RightPinch _ _) := by
    rw [pinchEq a b (LargeTriangle.theta a b) (LargeTriangle.matchesTheta a b)]
    have t := (JointFoundations.FND08.Mapping.models (S.Hom a b)).2.1
    have := t.1
    exact (weakTwoOfThree _ _).1 ((upWeak _).mpr t.2.2.2)
      (homotopyEquivalenceWeak _ (JointFoundations.FND08.TestProof.iso
        (LargeTriangle.wideModel a b).choose.symm))
  exact ⟨upKan,MappingProof.ofWeak hr,MappingProof.ofWeak ((weakTwoOfThree _ _).2.1 hr hw),
    MappingProof.ofWeak hw⟩

lemma atObjectLarge (F : SimplicialFunctor A B) (a : A) :
    (CoherentNerveMap F).app _ (PQ.vertex a) = PQ.vertex (F.obj a) :=
  JointFoundations.FND08.Box.zero_ext _ _ rfl

lemma allVerticesLarge (x : (CoherentNerve A) _⦋0⦌) : ∃ a : A, PQ.vertex a = x :=
  ⟨x.obj 0,JointFoundations.FND08.Box.zero_ext _ _ rfl⟩

theorem criterionLarge : CoherentCriterionLarge.{u,v} := by
  intro A B S U F hA hB
  obtain ⟨t,W,_,_,comp,_⟩ := JointFoundations.FND08.CoherentComposition.comparisonLarge.{v,u}
  obtain ⟨_,qA,_⟩ := comp hA
  obtain ⟨_,qB,h⟩ := comp hB
  refine ⟨qA,qB,?_⟩
  have iso (a : A) (b : B) :
      Nonempty (vertex ((CoherentNerveMap F).app _ (PQ.vertex a)) ≅ vertex (PQ.vertex b)) ↔
      ComponentIso (F.obj a) b := by
    rw [atObjectLarge]
    exact componentLarge t W (fun i j k => (h i j k).2) _ _
  have maps (a b : A) :
      WeakHomotopyEquivalence (MapRPost (PQ.vertex a) (PQ.vertex b) (CoherentNerveMap F)) ↔
      WeakHomotopyEquivalence (F.map a b) := by
    have := hA a b
    have := hB (F.obj a) (F.obj b)
    exact (square _ _ _ _ _ (atObjectLarge F a) (atObjectLarge F b)
      (SSet.uliftFunctor.{v,u}.map (F.map a b)) (rightMap a b)
      (rightMap (F.obj a) (F.obj b)) (rightWeak hA _ _) (rightWeak hB _ _)
      (fun n x => rightNatural F a b n x.down)).trans (upWeak _)
  rw [JointFoundations.FND08.D01_05]
  apply and_congr
  · constructor
    · intro ess b
      obtain ⟨x,hx⟩ := ess (PQ.vertex b)
      obtain ⟨a,rfl⟩ := allVerticesLarge x
      exact ⟨a,(iso a b).mp hx⟩
    · intro ess y
      obtain ⟨b,rfl⟩ := allVerticesLarge y
      obtain ⟨a,ha⟩ := ess b
      exact ⟨PQ.vertex a,(iso a b).mpr ha⟩
  · constructor
    · exact fun hw a b => (maps a b).mp (hw _ _)
    · intro hw x y
      obtain ⟨a,rfl⟩ := allVerticesLarge x
      obtain ⟨b,rfl⟩ := allVerticesLarge y
      exact (maps a b).mpr (hw a b)

end CoherentDetection


namespace JointFoundations.FND08

theorem D01_06Large : Specs.JointFoundations.FND08.D01_06Large.{u,v} :=
  ⟨D01_06, Mapping.representatives, CoherentDetection.mappingLarge,
    CoherentComposition.comparisonLarge, CoherentDetection.criterionLarge⟩

end JointFoundations.FND08
