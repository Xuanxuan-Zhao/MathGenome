import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInverseFiberTest
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMonoidal

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInverseLargeExtensions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInverseSmallExtensions
/-!
# Adjoining a tensor inverse

For a Segal diagram, multiplication by an invertible object is an
equivalence. Restricting it to the core gives the space of inverse
choices as a contractible homotopy fiber over any chosen unit.

The coproduct adjoins one generator, then a pushout supplies an
isomorphism from the product of the given object and the new generator
to the unit.
Restriction factors through the full space of functors inverting the
object. We construct this factorization for the original arrow and for
its coherent universe lift. The last theorem uses the two extension
premises to show that each factorization is a weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInverse
open Mot Mot.Inverse Mot.Monoidal Mot.MappingCore MotMappingCore SSet

/-- A boundary of inverse choices gives a boundary of objects together with
paths to the unit. Extend both simultaneously by homotopy lifting. -/
theorem contractibleChoices {A C : SSet.{u}} [A.KanComplex] [C.KanComplex]
    (p : A ⟶ C) (hp : Mot.WeakEquivalence p) (e : Vertex C) :
    Contractible (paths p (SSet.const e)) := by
  intro n a
  let H := uncurry (a ≫ second _ _)
  have h := condition a
  obtain ⟨d,K,hd,h₀,h₁,hK⟩ := (MotKan.homotopyTest p).mpr hp n
    (a ≫ first _ _) (SSet.const e) ((β_ _ _).hom ≫ H) h.1 h.2
  have k : atEnd 0 Δ[n] ≫ (β_ _ _).hom ≫ K = d ≫ p ∧
      atEnd 1 Δ[n] ≫ (β_ _ _).hom ≫ K = d ≫ SSet.const e := ⟨h₀,h₁⟩
  refine ⟨makePath d _ k, over_ext hd ?_⟩
  change ∂Δ[n].ι ≫ curry ((β_ _ _).hom ≫ K) = a ≫ second _ _
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  apply (cancel_epi (β_ (∂Δ[n] : SSet) Δ[1]).hom).mp
  exact hK

variable {C D : SSet.{u}}
open Pointwise GeoVolumeTwo.MotYonedaFree.Transport

def onCore (f : C ⟶ D) : Inverse.core C ⟶ Inverse.core D :=
  Subcomplex.lift ((SmallCategories.core C).ι ≫ f) (by
    rintro n _ ⟨x,rfl⟩ a
    change Good (D.map a.op (f.app _ x.val))
    rw [← NatTrans.naturality_apply]
    exact good_map f (x.property a))

def coreVertex (x : Vertex C) : Vertex (Inverse.core C) :=
  ⟨x, by
    intro a
    have h : a = SimplexCategory.σ 0 := Subsingleton.elim _ _
    rw [h]
    exact goodConstant C x⟩

lemma evalName (p : C ⟶ D) (x : Vertex C) : (evaluate D x).app _ (Named p) = p.app _ x := by
  let E := uncurry (𝟙 (Mapping C D))
  have w : (C ◁ name p) ≫ E = (ρ_ C).hom ≫ p := by
    unfold E
    rw [← uncurry_natural_left, Category.comp_id, name, uncurry_curry]
  have b := congrArg (fun q : C ⊗ 𝟙_ SSet ⟶ D => q.app (op ⦋0⦌) (x,PUnit.unit)) w
  change E.app _ ((SSet.const (X := Mapping C D) x).app _ (Named p), Named p) = _
  rw [show (SSet.const (X := Mapping C D) x).app _ (Named p) = x by simp]
  exact b

lemma sameAt {f g : C ⟶ D} (h : NaturallyEquivalent f g) (x : Vertex C) :
    Same (f.app _ x) (g.app _ x) := by
  have transport {A B : SSet.{u}} (m : A ⟶ B) {a b : Vertex A} (e : Same a b) :
      Same (m.app _ a) (m.app _ b) := ⟨(mapHomotopyCategory m).mapIso e.some⟩
  have k := transport (evaluate D x) (a := Named f) (b := Named g) h
  rw [evalName,evalName] at k
  exact k

def pairWith (x : Vertex C) : C ⟶ power C 2 where
  app n := ↾fun y i => if i = 0 then (SSet.const x : C ⟶ C).app n y else y
  naturality := by
    intro n m f
    ext y; funext i
    change (if i = 0 then (SSet.const x : C ⟶ C).app _ (C.map f y) else C.map f y) =
      C.map f (if i = 0 then (SSet.const x : C ⟶ C).app _ y else y)
    split
    · exact NatTrans.naturality_apply (SSet.const x : C ⟶ C) f y
    · rfl

def coord (C : SSet.{u}) (i : Fin 2) : power C 2 ⟶ C where
  app _ := ↾fun y => y i
  naturality _ _ _ := rfl

lemma tensorSection (F : SymmetricMonoidal.{u}) (x : Vertex (value F.val 1)) :
    ∃ t : value F.val 1 ⟶ value F.val 2,
      NaturallyEquivalent (t ≫ projection F.val 2 0) (SSet.const x) ∧
      NaturallyEquivalent (t ≫ projection F.val 2 1) (𝟙 _) := by
  obtain ⟨g,_,h⟩ := F.property 2
  let C := value F.val 1
  have aux (i : Fin 2) : NaturallyEquivalent (pairWith x ≫ g ≫ projection F.val 2 i)
      (pairWith x ≫ coord C i) := by
    let w := (pre (pairWith x)).app (power C 2) ≫ (ihom C).map (coord C i)
    have hw (p : power C 2 ⟶ power C 2) :
        w.app _ (Named p) = Named (pairWith x ≫ p ≫ coord C i) := by
      have q : name p ≫ w = name (pairWith x ≫ p ≫ coord C i) := by
        apply uncurry_injective
        unfold w name
        rw [← Category.assoc,uncurry_natural_right,uncurry_pre_app,uncurry_curry,uncurry_curry]
        rfl
      exact ConcreteCategory.congr_hom (NatTrans.congr_app q (op ⦋0⦌)) PUnit.unit
    have e := (mapHomotopyCategory w).mapIso h.some
    rw [mapHomotopyCategory_obj_mk,mapHomotopyCategory_obj_mk,hw,hw] at e
    exact ⟨e⟩
  exact ⟨pairWith x ≫ g,aux 0,aux 1⟩

lemma pathSame (f : C ⟶ C) (e : Vertex C)
    (z : Vertex (paths (onCore f) (SSet.const (coreVertex e)))) :
    Same (f.app _ z.val.1.val) e := by
  let P := SSet.const (X := 𝟙_ SSet) z
  let H := uncurry (P ≫ second _ _)
  let l : Edge (SSet.stdSimplex.obj₀Equiv.symm 0 : Vertex (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (stdSimplex.edge 1 0 1 (by decide)) (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)
  let a := l.map ((ρ_ _).inv ≫ H)
  let b := a.map (SmallCategories.core C).ι
  have hb : IsIso (HomotopyCategory.homMk b) := by
    apply (good_iff b).mp
    have h := a.edge.property (𝟙 ⦋1⦌)
    change Good (C.map (𝟙 _) a.edge.val) at h
    rw [C.map_id] at h
    exact h
  have aux (i : Fin 2) :
      ((ρ_ _).inv ≫ H).app _ (stdSimplex.obj₀Equiv.symm i) =
        (atEnd i _ ≫ H).app _ PUnit.unit := by
    change H.app _ (stdSimplex.obj₀Equiv.symm i, PUnit.unit) =
      H.app _ ((SSet.const (X := 𝟙_ SSet) (stdSimplex.const 1 i _)).app _ PUnit.unit, PUnit.unit)
    simp
  have h := condition P
  have E := asIso (HomotopyCategory.homMk b)
  have s : Same (((ρ_ _).inv ≫ H).app _ (stdSimplex.obj₀Equiv.symm 0)).val
      (((ρ_ _).inv ≫ H).app _ (stdSimplex.obj₀Equiv.symm 1)).val := ⟨E⟩
  rw [aux, aux] at s
  unfold H at s
  rw [h.1,h.2] at s
  unfold P at s
  change Same (f.app _ (((SSet.const (X := 𝟙_ SSet) z).app _ PUnit.unit).val.1.val))
    ((SSet.const (X := 𝟙_ SSet) (coreVertex e)).app _ PUnit.unit).val at s
  simp at s
  exact s

lemma choicesOfTensorEquivalence (F : SymmetricMonoidal.{u}) (x e : Vertex (value F.val 1))
    (he : UnitAt F.val e) [hK : (Inverse.core (value F.val 1)).KanComplex]
    (mul : ∀ t : value F.val 1 ⟶ value F.val 2,
      NaturallyEquivalent (t ≫ projection F.val 2 0) (SSet.const x) →
      NaturallyEquivalent (t ≫ projection F.val 2 1) (𝟙 _) →
      Inverse.Invertible F.val x → CategoricalEquivalence (t ≫ Monoidal.fold F.val) ∧
        Mot.WeakEquivalence (onCore (t ≫ Monoidal.fold F.val))) :
    Choices F.val x e := by
  obtain ⟨t,h₀,h₁⟩ := tensorSection F x
  let f := t ≫ Monoidal.fold F.val
  refine ⟨t,onCore f,coreVertex e,h₀,h₁,rfl,rfl,?_,?_⟩
  · constructor
    · rintro ⟨z⟩
      let y := z.val.1.val
      refine ⟨y,e,he,t.app _ y,?_,sameAt h₁ y,pathSame f e z⟩
      have h := sameAt h₀ y
      simpa using h
    · intro hx
      have c := contractibleChoices (onCore f) (mul t h₀ h₁ hx).2 (coreVertex e)
      obtain ⟨d,_⟩ := c 0 (by rw [boundary_zero]; exact Subcomplex.isInitialBot.to _)
      exact ⟨SSet.yonedaEquiv d⟩
  · intro hx
    obtain ⟨a,b⟩ := mul t h₀ h₁ hx
    exact ⟨a,b,contractibleChoices _ b _⟩


lemma generatorOfFree (free : Monoidal.Expected.free.{u})
    (K : SSet.{u}) (hK : K.Quasicategory) : Nonempty (Generator K) := by
  obtain ⟨F,s,hs,hc,hf⟩ := free K hK
  have hn : unname (Named F.val) = F.val := by
    rw [unname,constName,show toUnit (𝟙_ SSet.{u+1}) = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,uncurry_curry,
      Iso.inv_hom_id_assoc]
  have h : Segal (Named F.val) := by
    unfold Segal
    rw [hn]
    exact F.property
  let z : Vertex SM.{u} := ⟨Named F.val, by
    intro a
    rw [show a = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id]
    exact h⟩
  have ex : ∃ r : tuples K ⟶ value (unname z.val) 1,
      CategoricalEquivalence r ∧ Concatenates (unname z.val) r ∧
      ∃ p, Free ⟨unname z.val,p⟩ r := by
    dsimp only [z]
    rw [hn]
    exact ⟨s,hs,hc,F.property,hf⟩
  obtain ⟨r,hr,u,v⟩ := ex
  exact ⟨⟨z,r,hr,u,v⟩⟩

def toWalking (b : Vertex C → ULift.{u} Bool) : C ⟶ walking.{u} where
  app n := ↾fun x i => b (C.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
  naturality := by
    intro n m f
    ext x; funext i
    change b (C.map _ (C.map f x)) = b (C.map _ x)
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
    rfl

lemma extendWalking {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (p : A ⟶ walking) :
    ∃ q, i ≫ q = p := by
  let c : Vertex A → ULift.{u} Bool := fun x => p.app _ x 0
  have h := (mono_iff_injective (i.app (op ⦋0⦌))).mp inferInstance
  refine ⟨toWalking (Function.extend (i.app _) c (fun _ => ULift.up false)), ?_⟩
  ext n x; funext j
  let f := (SimplexCategory.const ⦋0⦌ n.unop j).op
  change Function.extend (i.app _) c (fun _ => ULift.up false) (B.map f (i.app _ x)) = p.app _ x j
  rw [← NatTrans.naturality_apply, h.extend_apply]
  unfold c
  rw [NatTrans.naturality_apply]
  rfl

open HomotopicalAlgebra Limits
open scoped SSet.modelCategoryQuillen
lemma walkingKan : walking.{u}.KanComplex := by
  apply (isFibrant_iff _).mpr
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {p _} _ => ?_⟩
  obtain ⟨q,e⟩ := extendWalking (horn _ i).ι p
  exact ⟨⟨q,e,by subsingleton⟩⟩

lemma freeGenerators (free : Monoidal.Expected.free.{u}) :
    Nonempty (Generator (Δ[0] : SSet.{u})) ∧ Nonempty (Generator two.{u}) ∧
    Nonempty (Generator walking.{u}) := by
  have := walkingKan.{u}
  have : (Δ[0] : SSet.{u}).KanComplex := by
    apply kanOfExtensions
    intro A B i hi p
    exact ⟨stdSimplex.isTerminalObj₀.from B, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨generatorOfFree free _ inferInstance, generatorOfFree free _ inferInstance,
    generatorOfFree free _ inferInstance⟩

section CoreEquivalences
open MotKan SSet.HomotopyCategory

lemma edgeCore {x : C _⦋1⦌} (h : Good x) :
    x ∈ (SmallCategories.core C).obj (op ⦋1⦌) := by
  intro a
  change ⦋1⦌ ⟶ ⦋1⦌ at a
  by_cases ma : Mono a
  · rw [SimplexCategory.eq_id_of_mono a,op_id,C.map_id]
    exact h
  · obtain ⟨i,b,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective a
      (by rwa [← SimplexCategory.mono_iff_injective])
    rw [show i = 0 from by omega,op_comp,C.map_comp]
    exact goodConstant _ _

lemma corePath [C.Quasicategory] {x y : Vertex C} (h : Same x y) :
    ∃ q : Δ[1] ⟶ Inverse.core C,
      SSet.const (X := 𝟙_ SSet) (stdSimplex.obj₀Equiv.symm 0) ≫ q =
        SSet.const (coreVertex x) ∧
      SSet.const (X := 𝟙_ SSet) (stdSimplex.obj₀Equiv.symm 1) ≫ q =
        SSet.const (coreVertex y) := by
  obtain ⟨e,he⟩ := representative h.some.hom
  have ge := (good_iff e).mpr (by rw [he]; exact h.some.isIso_hom)
  let a : Inverse.core C _⦋1⦌ := ⟨e.edge,edgeCore ge⟩
  refine ⟨SSet.yonedaEquiv.symm a, ?_, ?_⟩
  · have w := stdSimplex.δ_comp_yonedaEquiv_symm a (1 : Fin 2)
    rw [stdSimplex.δ_one_eq_const, const_comp,yonedaEquiv_symm_zero] at w
    rw [const_comp,show (SSet.yonedaEquiv.symm a).app _ (stdSimplex.obj₀Equiv.symm 0) =
      coreVertex x from by
        have t := congrArg SSet.yonedaEquiv w
        rw [yonedaEquiv_const,yonedaEquiv_const] at t
        exact t.trans (Subtype.ext e.src_eq)]
  · have w := stdSimplex.δ_comp_yonedaEquiv_symm a (0 : Fin 2)
    rw [stdSimplex.δ_zero_eq_const, const_comp,yonedaEquiv_symm_zero] at w
    rw [const_comp,show (SSet.yonedaEquiv.symm a).app _ (stdSimplex.obj₀Equiv.symm 1) =
      coreVertex y from by
        have t := congrArg SSet.yonedaEquiv w
        rw [yonedaEquiv_const,yonedaEquiv_const] at t
        exact t.trans (Subtype.ext e.tgt_eq)]

def restrictKan [C.KanComplex] (f : C ⟶ D) : C ⟶ Inverse.core D :=
  Subcomplex.lift f (by
    rintro n _ ⟨x,rfl⟩ a
    rw [← NatTrans.naturality_apply]
    exact good_map f (Comparison.kanGood C _))

lemma sphereOfHomotopy [C.KanComplex] (f : C ⟶ C) (H : C ⊗ Δ[1] ⟶ C)
    (a : ι₀ ≫ H = f) (b : ι₁ ≫ H = 𝟙 _) : SphereIso f := by
  let p := curry ((β_ _ _).hom ≫ H)
  have hp (i : Fin 2) : p ≫ evalAt _ 1 i = atEnd i _ ≫ (β_ _ _).hom ≫ H := by
    rw [← end_uncurry]; unfold p; rw [uncurry_curry]
  have w := sectionIso _ (endTrivial C 1) p ((hp 1).trans b)
  have v := w.comp (trivialIso _ (endTrivial C 0))
  rwa [(hp 0).trans a] at v

lemma bijectiveOfComposites {A B D E : Type*} (f : A → B) (g : B → D) (k : D → E)
    (a : Function.Bijective (g ∘ f)) (b : Function.Bijective (k ∘ g)) :
    Function.Bijective f := by
  refine ⟨Function.Injective.of_comp a.1, fun y => ?_⟩
  obtain ⟨x,h⟩ := a.2 (g y)
  exact ⟨x, (Function.Injective.of_comp b.1) h⟩

lemma sphereOfComposites {f : C ⟶ D} {g : D ⟶ C} (a : SphereIso (f ≫ g))
    (b : SphereIso (g ≫ f)) : SphereIso f := by
  constructor
  · have s := a.1
    have t := b.1
    rw [compZero] at s t
    exact bijectiveOfComposites _ _ _ s t
  intro n x
  have s := a.2 n x
  have t := b.2 n (f.app _ x)
  rw [groupComp] at s t
  exact bijectiveOfComposites _ _ _ s t

lemma sphereCoreId [C.Quasicategory] (f : C ⟶ C) (h : NaturallyEquivalent f (𝟙 C)) :
    SphereIso (onCore f) := by
  let j := (SmallCategories.core C).ι
  let k := (SmallCategories.core (Mapping C C)).ι
  have := MotMonoidal.Hom.coreKan C
  have := MotMonoidal.Hom.coreKan (Mapping C C)
  have := productKan (A := Inverse.core C) (B := Inverse.core (Mapping C C))
  let E := restrictKan ((j ⊗ₘ k) ≫ uncurry (𝟙 (Mapping C C)))
  obtain ⟨q,h₀,h₁⟩ := corePath (C := Mapping C C) (x := Named f) (y := Named (𝟙 C)) h
  have ends (g : C ⟶ C) (t : Vertex (Δ[1] : SSet.{u}))
      (ht : SSet.const (X := 𝟙_ SSet) t ≫ q = SSet.const (coreVertex (Named g))) :
      lift (𝟙 (Inverse.core C)) (SSet.const t) ≫ (Inverse.core C ◁ q) ≫ E = onCore g := by
    apply (cancel_mono (SmallCategories.core C).ι).mp
    let a := SSet.const (X := 𝟙_ SSet) t
    have b : a ≫ q ≫ k = name g := by
      rw [← Category.assoc,show a ≫ q = _ from ht,const_comp]
      change SSet.const (Named g) = _
      rw [constName,show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    change j ≫ (ρ_ C).inv ≫ (C ◁ (a ≫ q ≫ k)) ≫ uncurry (𝟙 (Mapping C C)) = j ≫ g
    rw [b,← uncurry_natural_left,Category.comp_id,name,uncurry_curry,Iso.inv_hom_id_assoc]
  exact sphereOfHomotopy _ ((Inverse.core C ◁ q) ≫ E) (ends _ _ h₀) (ends _ _ h₁)

theorem coreWeak [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D)
    (h : CategoricalEquivalence f) : Mot.WeakEquivalence (onCore f) := by
  have := MotMonoidal.Hom.coreKan C
  have := MotMonoidal.Hom.coreKan D
  obtain ⟨g,a,b⟩ := h
  exact (weakIso _).mpr (sphereOfComposites (g := onCore g) (sphereCoreId _ a) (sphereCoreId _ b))

end CoreEquivalences

section Action
open SSet.HomotopyCategory
variable {A B : SSet.{u}}

lemma neRefl (f : A ⟶ B) : NaturallyEquivalent f f := ⟨Iso.refl _⟩
lemma neSymm {f g : A ⟶ B} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent g f := ⟨h.some.symm⟩
lemma neTrans {f g k : A ⟶ B} (h : NaturallyEquivalent f g) (i : NaturallyEquivalent g k) :
    NaturallyEquivalent f k := ⟨h.some ≪≫ i.some⟩

lemma neWhisker {f g : C ⟶ D} (p : A ⟶ C) (q : D ⟶ B) (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (p ≫ f ≫ q) (p ≫ g ≫ q) := by
  let w := (pre p).app D ≫ (ihom A).map q
  have hw (r : C ⟶ D) : w.app _ (Named r) = Named (p ≫ r ≫ q) := by
    have e : name r ≫ w = name (p ≫ r ≫ q) := by
      apply uncurry_injective
      unfold w name
      rw [← Category.assoc,uncurry_natural_right,uncurry_pre_app,uncurry_curry,uncurry_curry]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit
  have e := (mapHomotopyCategory w).mapIso h.some
  rw [mapHomotopyCategory_obj_mk,mapHomotopyCategory_obj_mk,hw,hw] at e
  exact ⟨e⟩

lemma nePre {f g : C ⟶ D} (p : A ⟶ C) (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (p ≫ f) (p ≫ g) := by
  simpa using neWhisker p (𝟙 D) h

lemma nePost {f g : C ⟶ D} (q : D ⟶ B) (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (f ≫ q) (g ≫ q) := by
  simpa using neWhisker (𝟙 C) q h

lemma neConst {x y : Vertex C} (h : Same x y) :
    NaturallyEquivalent (SSet.const (X := A) x) (SSet.const y) := by
  have e := (mapHomotopyCategory (diagonal A C)).mapIso h.some
  rw [mapHomotopyCategory_obj_mk,mapHomotopyCategory_obj_mk,diagonalNamed,diagonalNamed] at e
  exact ⟨e⟩

lemma neFamily [D.Quasicategory] (H : Δ[1] ⊗ C ⟶ D) (h : CoreFamily H) :
    NaturallyEquivalent (atEnd 0 _ ≫ H) (atEnd 1 _ ≫ H) := by
  let p := curry ((β_ _ _).hom ≫ H)
  let a := SSet.yonedaEquiv p
  have eq (i : Fin 2) : (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) ≫ p =
      SSet.const (Named (atEnd i _ ≫ H)) := by
    rw [constName]
    apply uncurry_injective
    unfold p name
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
    rfl
  let e : Edge (Named (atEnd 0 _ ≫ H)) (Named (atEnd 1 _ ≫ H)) := Edge.mk a
    (by apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm,show SSet.yonedaEquiv.symm a = p from
          Equiv.symm_apply_apply _ _,stdSimplex.δ_one_eq_const,eq,yonedaEquiv_symm_zero])
    (by apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm,show SSet.yonedaEquiv.symm a = p from
          Equiv.symm_apply_apply _ _,stdSimplex.δ_zero_eq_const,eq,yonedaEquiv_symm_zero])
  have he : IsIso (homMk e) := by
    apply (good_iff e).mp
    apply detect
    intro x
    change Good ((evaluate D x).app _ a)
    have t := Prism.evaluate_un a x
    unfold Prism.un a p at t
    rw [Equiv.symm_apply_apply,uncurry_curry] at t
    rw [← SSet.yonedaEquiv.apply_symm_apply ((evaluate D x).app _ a), t]
    change Good (H.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x))
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
    exact h (𝟙 _) x
  exact ⟨asIso (homMk e)⟩

abbrev CatEdge := CoherentSimplex Quasicategory.{u} true ⦋1⦌
abbrev CatTriangle := CoherentSimplex Quasicategory.{u} true ⦋2⦌

lemma edgeFull (m : SimplexCategory) :
    Admissible (n := ⦋1⦌) (m := m) 0 1 (fun _ => Set.univ) :=
  ⟨monotone_const, fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩

lemma edgeRun (T : CatEdge.{u}) (m : SimplexCategory) (x : (T.ob 0).val.obj (op m)) :
    (edgeFunctor T).app _ x = run (T.act _ _ _ _ (edgeFull m)) x := by
  erw [T.natural _ _ _ _ (edgeFull ⦋0⦌) _ (m.const ⦋0⦌ 0) (edgeFull m)]
  rfl

def through : Mot.Flag ⦋2⦌ ⦋1⦌ := fun i => {z | z ≠ 1 ∨ i = 1}
lemma throughAdmissible : Admissible 0 2 through := by
  refine ⟨fun i j hij z h => ?_,fun _ => ⟨Or.inl (by decide),Or.inl (by decide),
    fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  change z ≠ 1 ∨ i = 1 at h
  change z ≠ 1 ∨ j = 1
  rcases h with h|h
  · exact Or.inl h
  · subst i; exact Or.inr (le_antisymm (Fin.le_last _) hij)

def compositeFamily (T : CatTriangle.{u}) := T.act _ _ _ _ throughAdmissible

lemma compositeStart (T : CatTriangle.{u}) :
    atEnd 0 _ ≫ compositeFamily T = edgeFunctor (T.restrict (SimplexCategory.δ 1)) := by
  ext m x
  refine Eq.trans ?_ (edgeRun (T.restrict (SimplexCategory.δ 1)) m.unop x).symm
  let f := m.unop.const ⦋1⦌ 0
  have e : imageFlag (SimplexCategory.δ (1 : Fin 3)) (fun _ : Index m.unop => Set.univ) =
      through ∘ f.toOrderHom := by
    funext i
    ext j
    simp only [imageFlag,Set.mem_image,Set.mem_univ,true_and]
    change (∃ k : Fin 2, (SimplexCategory.δ (1 : Fin 3)).toOrderHom k = j) ↔
      j ≠ 1 ∨ (0 : Fin 2) = 1
    revert j
    decide
  change _ = run (T.act 0 2 _ _ (admissible_image (SimplexCategory.δ 1) (edgeFull m.unop))) x
  have aux (s : Mot.Flag ⦋2⦌ m.unop) (hs : Admissible 0 2 s) (he : s = through ∘ f.toOrderHom) :
      (atEnd 0 _ ≫ compositeFamily T).app m x = run (T.act _ _ _ _ hs) x := by
    subst s
    rw [T.natural _ _ _ _ throughAdmissible _ f hs]
    rfl
  exact aux _ _ e

lemma compositeFinish (T : CatTriangle.{u}) :
    atEnd 1 _ ≫ compositeFamily T =
      edgeFunctor (T.restrict (SimplexCategory.δ 2)) ≫
        edgeFunctor (T.restrict (SimplexCategory.δ 0)) := by
  ext m x
  let f := m.unop.const ⦋1⦌ 1
  have d : Admissible 0 2 (through ∘ f.toOrderHom) :=
    ⟨throughAdmissible.1.comp f.toOrderHom.monotone,fun _ => throughAdmissible.2 _⟩
  have w := T.comp 0 1 2 _ _ _ _ (admissible_image (SimplexCategory.δ 2) (edgeFull m.unop))
    (admissible_image (SimplexCategory.δ 0) (edgeFull m.unop)) d (by
      intro k
      ext j
      simp only [imageFlag,Set.mem_union,Set.mem_image,Set.mem_univ,true_and]
      change (j ≠ 1 ∨ (1 : Fin 2) = 1) ↔
        (∃ t : Fin 2, (SimplexCategory.δ (2 : Fin 3)).toOrderHom t = j) ∨
        (∃ t : Fin 2, (SimplexCategory.δ (0 : Fin 3)).toOrderHom t = j)
      revert j
      decide) x
  have r : (atEnd 1 _ ≫ compositeFamily T).app m x = run (T.act _ _ _ _ d) x := by
    rw [T.natural _ _ _ _ throughAdmissible _ f d]
    rfl
  let p := T.restrict (SimplexCategory.δ 2)
  let q := T.restrict (SimplexCategory.δ 0)
  exact r.trans (w.trans ((congrArg ((edgeFunctor q).app m) (edgeRun p m.unop x)).trans
    (edgeRun q m.unop _)).symm)

def catAct {x y : Vertex Categories.{u}} (e : Edge x y) : underlying x ⟶ underlying y :=
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

lemma catActEq {x y : Vertex Categories.{u}} (e : Edge x y) (a : CatEdge.{u}) (ha : e.edge = a)
    (l : (a.ob 0).val = underlying x) (r : (a.ob 1).val = underlying y) :
    catAct e = eqToHom l.symm ≫ edgeFunctor a ≫ eqToHom r := by
  subst a; rfl

lemma castComposite {A' B' C' : SSet.{u}} (l : A = A') (m : B = B') (r : C = C')
    {p : A ⟶ B} {q : B ⟶ C} {f : A ⟶ C} (h : NaturallyEquivalent f (p ≫ q)) :
    NaturallyEquivalent (eqToHom l.symm ≫ f ≫ eqToHom r)
      ((eqToHom l.symm ≫ p ≫ eqToHom m) ≫ (eqToHom m.symm ≫ q ≫ eqToHom r)) := by
  subst A' B' C'; simpa using h

lemma catActTriangle {x y z : Vertex Categories.{u}} {p : Edge x y} {q : Edge y z}
    {r : Edge x z} (t : Edge.CompStruct p q r) :
    NaturallyEquivalent (catAct r) (catAct p ≫ catAct q) := by
  let T : CatTriangle.{u} := t.simplex
  have l : (T.ob 0).val = underlying x := congrArg underlying
    ((congrArg (Categories.δ 1) t.d₂).trans p.src_eq)
  have m : (T.ob 1).val = underlying y := congrArg underlying
    ((congrArg (Categories.δ 0) t.d₂).trans p.tgt_eq)
  have u : (T.ob 2).val = underlying z := congrArg underlying
    ((congrArg (Categories.δ 0) t.d₀).trans q.tgt_eq)
  have : (T.ob 2).val.Quasicategory := (T.ob 2).property
  have c := neFamily (compositeFamily T) (T.inv _ _ _ _ throughAdmissible rfl)
  rw [compositeStart,compositeFinish] at c
  rw [catActEq r _ t.d₁.symm l u,catActEq p _ t.d₂.symm l m,catActEq q _ t.d₀.symm m u]
  exact castComposite l m u c


lemma catActId (x : Vertex Categories.{u}) : catAct (Edge.id x) = 𝟙 _ := by
  let a : CatEdge.{u} := Categories.σ 0 x
  erw [catActEq _ a rfl rfl rfl,eqToHom_refl,Category.id_comp,Category.comp_id]
  ext m z
  refine (edgeRun a m.unop z).trans ?_
  apply x.unit 0 _ _ (admissible_image (SimplexCategory.σ (0 : Fin 1)) (edgeFull m.unop))
  intro k
  ext i
  simp only [imageFlag,Set.mem_image,Set.mem_univ,true_and,Set.mem_singleton_iff]
  revert i; decide

abbrev Ar (n m : ℕ) := Fin n → Option (Fin m)
def act (F : MonoidalDiagram.{u}) {n m : ℕ} (p : Ar n m) : value F n ⟶ value F m :=
  catAct ((nerve.edgeMk (x := (⟨n⟩ : PointedArity.{u+1})) (y := ⟨m⟩) p).map F)

lemma actComp (F : MonoidalDiagram.{u}) {n m l : ℕ} (p : Ar n m) (q : Ar m l) (r : Ar n l)
    (h : ∀ i, (p i).bind q = r i) :
    NaturallyEquivalent (act F p ≫ act F q) (act F r) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff
    (x₀ := (⟨n⟩ : PointedArity.{u+1})) (x₁ := ⟨m⟩) (x₂ := ⟨l⟩) p q r).mpr (funext h)
  exact neSymm (catActTriangle (t.map F))

lemma actId (F : MonoidalDiagram.{u}) (n : ℕ) :
    act F (some : Ar n n) = 𝟙 _ := by
  change catAct ((nerve.edgeMk (𝟙 (⟨n⟩ : PointedArity.{u+1}))).map F) = _
  erw [nerve.edgeMk_id,Edge.map_id,catActId]
  rfl
end Action

section Segal
variable {n : ℕ}

def pack (p : Fin n → (C ⟶ D)) : C ⟶ power D n where
  app m := ↾fun x i => (p i).app m x
  naturality := by
    intro a b f
    ext x; funext i
    exact NatTrans.naturality_apply (p i) f x

def piMap (D : SSet.{u}) {n : ℕ} (i : Fin n) : power D n ⟶ D where
  app _ := ↾fun x => x i
  naturality _ _ _ := rfl

lemma tupleExt {p q : C ⟶ power D n} (h : ∀ i, p ≫ piMap D i = q ≫ piMap D i) : p = q := by
  ext m x; funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) x

lemma variablePack (p : Fin n → (Mapping C D ⟶ Mapping C D))
    {f g : C ⟶ D} (h : NaturallyEquivalent f g)
    (a b : Fin n → (C ⟶ D))
    (ha : ∀ i, (p i).app _ (Named f) = Named (a i))
    (hb : ∀ i, (p i).app _ (Named g) = Named (b i)) :
    NaturallyEquivalent (pack a) (pack b) := by
  let w := curry (pack (fun i => uncurry (p i)))
  have hw (k : C ⟶ D) (l : Fin n → (C ⟶ D))
      (hl : ∀ i, (p i).app _ (Named k) = Named (l i)) :
      w.app _ (Named k) = Named (pack l) := by
    have e : name k ≫ w = name (pack l) := by
      apply uncurry_injective
      unfold w
      rw [uncurry_natural_left,uncurry_curry]
      apply tupleExt
      intro i
      have r : name k ≫ p i = name (l i) := by
        have t := congrArg (SSet.const (X := 𝟙_ SSet)) (hl i)
        rw [← const_comp,constName,constName] at t
        rwa [show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,
          Category.id_comp,Category.id_comp] at t
      rw [name,name,uncurry_curry]
      change (C ◁ name k) ≫ uncurry (p i) = (ρ_ C).hom ≫ l i
      rw [← uncurry_natural_left,r,name,uncurry_curry]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit
  have e := (mapHomotopyCategory w).mapIso h.some
  rw [mapHomotopyCategory_obj_mk,mapHomotopyCategory_obj_mk,hw f a ha,hw g b hb] at e
  exact ⟨e⟩

lemma packTwo (p q : Fin 2 → (C ⟶ D))
    (h₀ : NaturallyEquivalent (p 0) (q 0)) (h₁ : NaturallyEquivalent (p 1) (q 1)) :
    NaturallyEquivalent (pack p) (pack q) := by
  let r := fun i : Fin 2 => if i = 0 then q i else p i
  have h : NaturallyEquivalent (pack p) (pack r) := by
    apply variablePack (fun i => if i = 0 then 𝟙 _ else SSet.const (Named (p i))) h₀
    · intro i; fin_cases i <;> simp 
    · intro i; fin_cases i <;> simp [r]
  have k : NaturallyEquivalent (pack r) (pack q) := by
    apply variablePack (fun i => if i = 1 then 𝟙 _ else SSet.const (Named (q i))) h₁
    · intro i; fin_cases i <;> simp [r]
    · intro i; fin_cases i <;> simp 
  exact neTrans h k

lemma cancelEquiv {B : SSet.{u}} {a b : C ⟶ D} {p : D ⟶ B} (e : CategoricalEquivalence p)
    (h : NaturallyEquivalent (a ≫ p) (b ≫ p)) : NaturallyEquivalent a b := by
  obtain ⟨g,s,_⟩ := e
  have l := nePre a s
  have r := nePre b s
  rw [Category.comp_id,← Category.assoc] at l r
  exact neTrans (neSymm l) (neTrans (nePost g h) r)

lemma segalTwo (F : SymmetricMonoidal.{u}) (a b : C ⟶ value F.val 2)
    (h₀ : NaturallyEquivalent (a ≫ projection F.val 2 0) (b ≫ projection F.val 2 0))
    (h₁ : NaturallyEquivalent (a ≫ projection F.val 2 1) (b ≫ projection F.val 2 1)) :
    NaturallyEquivalent a b := by
  let p := fun i => a ≫ projection F.val 2 i
  let q := fun i => b ≫ projection F.val 2 i
  apply cancelEquiv (F.property 2)
  exact packTwo p q h₀ h₁

end Segal

section Products
variable {F : SymmetricMonoidal.{u}}
abbrev V (F : SymmetricMonoidal.{u}) := value F.val 1
abbrev pick {n : ℕ} (i : Fin n) : Ar n 1 := fun j => if j = i then some 0 else none
abbrev total (n : ℕ) : Ar n 1 := fun _ => some 0

def Times (F : SymmetricMonoidal.{u}) (a b d : C ⟶ V F) : Prop :=
  ∃ u : C ⟶ value F.val 2,
    NaturallyEquivalent (u ≫ projection F.val 2 0) a ∧
    NaturallyEquivalent (u ≫ projection F.val 2 1) b ∧
    NaturallyEquivalent (u ≫ Monoidal.fold F.val) d

variable {a b c d e f g : C ⟶ V F}

lemma Times.unique (h : Times F a b c) (k : Times F a b d) :
    NaturallyEquivalent c d := by
  obtain ⟨s,l,r,t⟩ := h
  obtain ⟨s',l',r',t'⟩ := k
  have p := segalTwo F s s' (neTrans l (neSymm l')) (neTrans r (neSymm r'))
  exact neTrans (neSymm t) (neTrans (nePost _ p) t')

lemma Times.change (h : Times F a b c) (p : NaturallyEquivalent a d)
    (q : NaturallyEquivalent b e) : Times F d e c := by
  obtain ⟨s,l,r,t⟩ := h
  exact ⟨s,neTrans l p,neTrans r q,t⟩

lemma actPick (F : MonoidalDiagram.{u}) {n : ℕ} (i : Fin n) :
    act F (pick i) = projection F n i := rfl
lemma actTotal (F : MonoidalDiagram.{u}) : act F (total 2) = Monoidal.fold F := rfl

lemma timesAct {u : C ⟶ value F.val 2}
    (l : NaturallyEquivalent (u ≫ act F.val (pick 0)) a)
    (r : NaturallyEquivalent (u ≫ act F.val (pick 1)) b)
    (t : NaturallyEquivalent (u ≫ act F.val (total 2)) c) : Times F a b c := by
  rw [actPick] at l r
  rw [actTotal] at t
  exact ⟨u,l,r,t⟩

lemma chainAct {n : ℕ} (u : C ⟶ value F.val n) (w : Ar n 2) (q : Ar 2 1) (x : Ar n 1)
    (h : ∀ i, (w i).bind q = x i) :
    NaturallyEquivalent ((u ≫ act F.val w) ≫ act F.val q) (u ≫ act F.val x) := by
  rw [Category.assoc]
  exact nePre u (actComp F.val w q x h)

lemma Times.swap (h : Times F a b c) : Times F b a c := by
  obtain ⟨s,l,r,t⟩ := h
  let w : Ar 2 2 := fun i => some i.rev
  rw [← actPick] at l r
  rw [← actTotal] at t
  refine timesAct (u := s ≫ act F.val w) ?_ ?_ ?_
  · exact neTrans (chainAct (F := F) s w (pick 0) (pick 1) (by decide)) r
  · exact neTrans (chainAct (F := F) s w (pick 1) (pick 0) (by decide)) l
  · exact neTrans (chainAct (F := F) s w (total 2) (total 2) (by decide)) t

lemma segalLift (F : SymmetricMonoidal.{u}) {n : ℕ} (a : Fin n → (C ⟶ V F)) :
    ∃ r : C ⟶ value F.val n, ∀ i, NaturallyEquivalent (r ≫ projection F.val n i) (a i) := by
  obtain ⟨s,_,h⟩ := F.property n
  refine ⟨pack a ≫ s,fun i => ?_⟩
  have w := neWhisker (pack a) (piMap (V F) i) h
  rw [Category.id_comp] at w
  exact w

lemma grouped (r : C ⟶ value F.val 3) (w : Ar 3 2) (x y z : Ar 3 1)
    (hx : ∀ i, (w i).bind (pick 0) = x i)
    (hy : ∀ i, (w i).bind (pick 1) = y i)
    (hz : ∀ i, (w i).bind (total 2) = z i) :
    Times F (r ≫ act F.val x) (r ≫ act F.val y) (r ≫ act F.val z) :=
  timesAct (u := r ≫ act F.val w) (chainAct (F := F) r w _ x hx)
    (chainAct (F := F) r w _ y hy) (chainAct (F := F) r w _ z hz)

lemma assocTimes (ab : Times F a b d) (bc : Times F b c e) (dc : Times F d c f)
    (ae : Times F a e g) : NaturallyEquivalent f g := by
  let p : Fin 3 → (C ⟶ V F) := fun i => if i = 0 then a else if i = 1 then b else c
  obtain ⟨r,h⟩ := segalLift F p
  simp only [← actPick] at h
  let l : Ar 3 1 := fun i => if i = 2 then none else some 0
  let k : Ar 3 1 := fun i => if i = 0 then none else some 0
  have dl := grouped (F := F) r (fun i => if i = 2 then none else some (if i = 0 then 0 else 1))
    (pick 0) (pick 1) l (by decide) (by decide) (by decide)
  have ek := grouped (F := F) r (fun i => if i = 0 then none else some (if i = 1 then 0 else 1))
    (pick 1) (pick 2) k (by decide) (by decide) (by decide)
  have ld := (dl.change (h 0) (h 1)).unique ab
  have ke := (ek.change (h 1) (h 2)).unique bc
  have left := grouped (F := F) r (fun i => some (if i = 2 then 1 else 0))
    l (pick 2) (total 3) (by decide) (by decide) (by decide)
  have right := grouped (F := F) r (fun i => some (if i = 0 then 0 else 1))
    (pick 0) k (total 3) (by decide) (by decide) (by decide)
  exact neTrans (dc.unique (left.change ld (h 2))) ((right.change (h 0) ke).unique ae)

lemma unitTimes {z : Vertex (V F)} (hz : UnitAt F.val z) (a : C ⟶ V F) :
    Times F (SSet.const z) a a := by
  obtain ⟨w,hw⟩ := hz
  let u : Ar 1 2 := fun _ => some 1
  let v : Ar 1 0 := fun _ => none
  let j : Ar 0 1 := fun _ => none
  have l := actComp F.val u (pick 0) (fun _ => none) (by decide)
  have r := actComp F.val v j (fun _ => none) (by decide)
  have unique : NaturallyEquivalent (a ≫ act F.val v) (SSet.const w) := by
    apply cancelEquiv (F.property 0)
    have e : (a ≫ act F.val v) ≫ segalMap F.val 0 =
        SSet.const (X := C) w ≫ segalMap F.val 0 := tupleExt (fun i => Fin.elim0 i)
    rw [e]
    exact neRefl _
  have e := nePost (unitMap F.val) unique
  rw [const_comp] at e
  have id (q : Ar 2 1) (h : ∀ i, (u i).bind q = some i) :
      NaturallyEquivalent ((a ≫ act F.val u) ≫ act F.val q) a := by
    have t := nePre a (actComp F.val u q some h)
    rw [actId,Category.comp_id] at t
    exact t
  refine timesAct (u := a ≫ act F.val u) ?_ (id (pick 1) (by decide)) (id (total 2) (by decide))
  rw [Category.assoc]
  have eq : act F.val j = unitMap F.val := rfl
  rw [eq] at r
  rw [Category.assoc] at e
  exact neTrans (nePre a (neTrans l (neSymm r))) (neTrans e (neConst hw))

lemma constTimes {x y z : Vertex (V F)} (h : ProductAt F.val x y z) :
    Times F (SSet.const (X := C) x) (SSet.const y) (SSet.const z) := by
  obtain ⟨w,h₀,h₁,h₂⟩ := h
  refine ⟨SSet.const w,?_,?_,?_⟩
  · rw [const_comp]; exact neConst h₀
  · rw [const_comp]; exact neConst h₁
  · rw [const_comp]; exact neConst h₂

lemma Times.precomp {A : SSet.{u}} (h : Times F a b c) (p : A ⟶ C) :
    Times F (p ≫ a) (p ≫ b) (p ≫ c) := by
  obtain ⟨s,l,r,t⟩ := h
  refine ⟨p ≫ s,?_,?_,?_⟩ <;> rw [Category.assoc]
  · exact nePre p l
  · exact nePre p r
  · exact nePre p t

lemma tensorCancel {x y z : Vertex (V F)} {p q : V F ⟶ V F}
    (h : Times F (SSet.const (X := V F) x) (SSet.const y) (SSet.const z))
    (hz : UnitAt F.val z)
    (hp : Times F (SSet.const x) (𝟙 _) p) (hq : Times F (SSet.const y) (𝟙 _) q) :
    NaturallyEquivalent (q ≫ p) (𝟙 _) := by
  have k := hp.precomp q
  rw [comp_const,Category.comp_id] at k
  exact neSymm (assocTimes h hq (unitTimes hz _) k)

lemma tensorEquivalence (F : SymmetricMonoidal.{u}) (x : Vertex (V F))
    (t : V F ⟶ value F.val 2)
    (l : NaturallyEquivalent (t ≫ projection F.val 2 0) (SSet.const x))
    (r : NaturallyEquivalent (t ≫ projection F.val 2 1) (𝟙 _))
    (hx : Inverse.Invertible F.val x) : CategoricalEquivalence (t ≫ Monoidal.fold F.val) := by
  obtain ⟨y,z,hz,h⟩ := hx
  obtain ⟨s,l',r'⟩ := tensorSection F y
  have a : Times F (SSet.const x) (𝟙 _) (t ≫ Monoidal.fold F.val) := ⟨t,l,r,neRefl _⟩
  have b : Times F (SSet.const y) (𝟙 _) (s ≫ Monoidal.fold F.val) := ⟨s,l',r',neRefl _⟩
  have p := constTimes (F := F) (C := V F) h
  exact ⟨s ≫ Monoidal.fold F.val,tensorCancel p.swap hz b a,tensorCancel p hz a b⟩

/-- The homotopy fiber of multiplication over the unit detects invertibility
and is contractible whenever the object is invertible. -/
theorem choices_conditional : Inverse.Expected.choices.{u} := by
  intro F x e he
  have : (V F).Quasicategory := ((F.val.app (op ⦋0⦌) (nerveEquiv.symm (⟨1⟩ : PointedArity.{u+1})) : Vertex Categories.{u}).ob 0).property
  have := MotMonoidal.Hom.coreKan (V F)
  apply choicesOfTensorEquivalence F x e he
  intro t l r hx
  have k := tensorEquivalence F x t l r hx
  exact ⟨k,coreWeak _ k⟩

end Products

section Transport
variable {A B J : SSet.{u}}

def pathsMap (f g : A ⟶ C) (f' g' : B ⟶ D) (i : A ⟶ B) (e : C ⟶ D)
    (h : f ≫ e = i ≫ f') (k : g ≫ e = i ≫ g') : paths f g ⟶ paths f' g' := by
  let l : paths f g ⟶ A := first (ends f g) (ends (evalAt C 1 0) (evalAt C 1 1))
  let r : paths f g ⟶ Mapping Δ[1] C := second (ends f g) (ends (evalAt C 1 0) (evalAt C 1 1))
  have w := condition (𝟙 (paths f g))
  have w : atEnd 0 _ ≫ uncurry r = l ≫ f ∧ atEnd 1 _ ≫ uncurry r = l ≫ g := w
  refine pairOver (l ≫ i) (r ≫ (ihom Δ[1]).map e) (end_condition.mpr ?_)
  erw [uncurry_natural_right]
  constructor
  · erw [← Category.assoc,w.1,Category.assoc,h,Category.assoc]
  · erw [← Category.assoc,w.2,Category.assoc,k,Category.assoc]

def pathsIso (f g : A ⟶ C) (f' g' : B ⟶ D) (i : A ≅ B) (e : C ≅ D)
    (h : f ≫ e.hom = i.hom ≫ f') (k : g ≫ e.hom = i.hom ≫ g') :
    paths f g ≅ paths f' g' := by
  have a : f' ≫ e.inv = i.inv ≫ f := by
    apply (cancel_mono e.hom).mp
    simp [h]
  have b : g' ≫ e.inv = i.inv ≫ g := by
    apply (cancel_mono e.hom).mp
    simp [k]
  refine ⟨pathsMap _ _ _ _ _ _ h k, pathsMap _ _ _ _ _ _ a b,
    over_ext ?_ ?_,over_ext ?_ ?_⟩
  · change first _ _ ≫ i.hom ≫ i.inv = first (ends f g) (ends (evalAt C 1 0) (evalAt C 1 1))
    simp
  · change second _ _ ≫ (ihom Δ[1]).map e.hom ≫ (ihom Δ[1]).map e.inv =
      second (ends f g) (ends (evalAt C 1 0) (evalAt C 1 1))
    simp [← CategoryTheory.Functor.map_comp]
  · change first _ _ ≫ i.inv ≫ i.hom = first (ends f' g') (ends (evalAt D 1 0) (evalAt D 1 1))
    simp
  · change second _ _ ≫ (ihom Δ[1]).map e.inv ≫ (ihom Δ[1]).map e.hom =
      second (ends f' g') (ends (evalAt D 1 0) (evalAt D 1 1))
    simp [← CategoryTheory.Functor.map_comp]

def coconeIso (e : C ≅ D) (f : J ⟶ C) (g : J ⟶ D) (h : f ≫ e.hom = g) :
    cocones f ≅ cocones g := by
  subst g
  refine pathsIso _ _ _ _ e ((ihom J).mapIso e) ?_ ?_
  · change (toUnit C ≫ name f) ≫ (ihom J).map e.hom = e.hom ≫ toUnit D ≫ name (f ≫ e.hom)
    rw [Category.assoc,← Category.assoc e.hom,show e.hom ≫ toUnit D = toUnit C from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,name,← curry_natural_right,Category.assoc]
    rfl
  · change diagonal J C ≫ (ihom J).map e.hom = _
    rw [diagonal,← curry_natural_right,diagonal,← curry_natural_left]
    rfl

lemma transportInitial (e : C ≅ D) (x : Vertex C) (h : ∀ y, Contractible (mappingSpace x y)) :
    ∀ y, Contractible (mappingSpace (e.hom.app _ x) y) := by
  intro y
  let w : mappingSpace x (e.inv.app _ y) ≅ mappingSpace (e.hom.app _ x) y :=
    pathsIso _ _ _ _ (Iso.refl _) e (by simp) (by
      rw [const_comp,← ConcreteCategory.comp_apply,← NatTrans.comp_app,e.inv_hom_id]
      rfl)
  intro n a
  obtain ⟨b,k⟩ := h _ n (a ≫ w.inv)
  exact ⟨b ≫ w.hom,by rw [← Category.assoc,k,Category.assoc,w.inv_hom_id,Category.comp_id]⟩

lemma colimitsIso (e : C ≅ D) (h : HasSmallColimits.{u,v} C) : HasSmallColimits.{u,v} D := by
  intro J hj g
  obtain ⟨x,hx⟩ := h J hj (g ≫ e.inv)
  let w := coconeIso e (g ≫ e.inv) g (by simp)
  exact ⟨w.hom.app _ x,transportInitial w x hx⟩

end Transport

lemma quasiRetract (p : C ⟶ D) (q : D ⟶ C) (h : p ≫ q = 𝟙 _) [D.Quasicategory] : C.Quasicategory := by
  constructor
  intro n i f lo hi
  obtain ⟨g,k⟩ := Quasicategory.hornFilling lo hi (f ≫ p)
  exact ⟨g ≫ q,by rw [← Category.assoc,← k,Category.assoc,h,Category.comp_id]⟩

lemma monoidalColimits (reflection : Monoidal.Expected.reflection.{u}) :
    SM.{u}.Quasicategory ∧ HasSmallColimits.{u+1,u} SM.{u} := by
  obtain ⟨r,D,L,i,_,localSegal,hd,⟨loc,full⟩,_,_,hc⟩ := reflection
  let p : D ⟶ SM.{u} := Subcomplex.lift i (by
    rintro n _ ⟨x,rfl⟩ a
    rw [← NatTrans.naturality_apply]
    exact (localSegal _).mp (loc _))
  have h (x : Vertex SM.{u}) : Relations.Local (Monoidal.relations r) (inc.app _ x) := by
    apply (localSegal _).mpr
    have k := x.property (𝟙 _)
    rw [Ambient.map_id] at k
    exact k
  obtain ⟨q,hq,uq⟩ := full SM inc h
  have l : p ≫ q = 𝟙 _ := by
    obtain ⟨a,ha,u⟩ := full D i loc
    exact (u _ (by change (p ≫ q) ≫ i = i; rw [Category.assoc,hq]; rfl)).trans (u _ (Category.id_comp i)).symm
  have t : q ≫ p = 𝟙 _ := by
    apply (cancel_mono inc).mp
    rw [Category.id_comp,Category.assoc]
    exact hq
  have : D.Quasicategory := hd.1.choose_spec.1
  exact ⟨quasiRetract q p t,colimitsIso ⟨p,q,l,t⟩ hc⟩

section Legs
variable {J : SSet.{u}}

lemma nameRead (x : Vertex (Mapping J C)) : Named (unname x) = x := by
  have w : name (unname x) = SSet.const x := by
    rw [name,unname,Iso.hom_inv_id_assoc,curry_uncurry]
  unfold Named
  rw [w]
  simp

def readEdge (x : Vertex (Mapping Δ[1] C)) :
    Edge ((evalAt C 1 0).app _ x) ((evalAt C 1 1).app _ x) := by
  let f := unname x
  have h (i : Fin 2) : (evalAt C 1 i).app _ x = f.app _ (stdSimplex.obj₀Equiv.symm i) := by
    change (evaluate C (stdSimplex.obj₀Equiv.symm i)).app _ x = _
    exact (congrArg ((evaluate C (stdSimplex.obj₀Equiv.symm i)).app _) (nameRead x).symm).trans
      (evalName f _)
  refine Edge.mk (SSet.yonedaEquiv f) ?_ ?_
  · rw [h,show C.δ 1 = C.map (SimplexCategory.δ (1 : Fin 2)).op from rfl,
      SSet.yonedaEquiv_naturality]
    change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ f) = _
    rw [stdSimplex.δ_one_eq_const,const_comp,yonedaEquiv_const]
  · rw [h,show C.δ 0 = C.map (SimplexCategory.δ (0 : Fin 2)).op from rfl,
      SSet.yonedaEquiv_naturality]
    change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ f) = _
    rw [stdSimplex.δ_zero_eq_const,const_comp,yonedaEquiv_const]

lemma legEdge (f : J ⟶ C) (c : Vertex (cocones f)) (j : Vertex J) :
    ∃ a : Edge (f.app _ j) (apex f c), Relations.component (legs f c) j = a.edge := by
  let e := readEdge c.val.2
  have s : (evalAt _ 1 0).app _ c.val.2 = Named f := (congrArg Prod.fst c.property).symm
  have t : (evalAt _ 1 1).app _ c.val.2 = (diagonal J C).app _ c.val.1 :=
    (congrArg Prod.snd c.property).symm
  let d := e.map (evaluate C j)
  have k : (flip J C 1).symm (legs f c) = e.edge := by
    apply (flip J C 1).injective
    rw [Equiv.apply_symm_apply,flip_def]
    change _ = curry ((β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (unname c.val.2))))
    rw [Equiv.symm_apply_apply]
    rfl
  have w := Comparison.eval_flip (legs f c) j
  rw [k] at w
  refine ⟨Edge.mk d.edge (d.src_eq.trans ?_) (d.tgt_eq.trans ?_),w.symm⟩
  · rw [s,evalName]
  · rw [t,diagonalNamed,evalName]
    simp [apex]

end Legs
section Shapes

lemma pairSmall : Small.{u} pair.{u}.N := by
  have : ∀ n : ℕ, Small.{u} (pair.{u} _⦋n⦌) := by
    intro n
    refine small_of_injective (f := fun x : pair.{u} _⦋n⦌ =>
      fun j : Fin (n+1) => (x.obj j).as.down) ?_
    intro x y h
    apply nerve.ext_of_isThin
    funext i
    exact Discrete.ext (ULift.ext (congrFun h i))
  refine small_of_surjective (f := fun p : Σ n, pair.{u}.nonDegenerate n =>
    SSet.N.mk p.2.val p.2.property) ?_
  exact fun x => ⟨⟨x.dim,x.simplex,x.nonDegenerate⟩,rfl⟩

def twoDiagram (x : Bool → Vertex C) : two.{u} ⟶ C where
  app n := ↾fun z => C.map (n.unop.const ⦋0⦌ 0).op (x (z.obj 0).as.down)
  naturality := by
    intro n m a
    ext z
    have h := Discrete.eq_of_hom (z.map (homOfLE (Fin.zero_le (a.unop.toOrderHom 0))))
    change C.map _ (x (z.obj (a.unop.toOrderHom 0)).as.down) = C.map a (C.map _ (x (z.obj 0).as.down))
    rw [← h,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
    rfl

lemma twoDiagramPoint (x : Bool → Vertex C) (b : Bool) : (twoDiagram x).app _ (point b) = x b := by
  change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (x b) = _
  rw [SimplexCategory.const_eq_id,op_id,C.map_id]
  rfl

lemma coproduct (hc : HasSmallColimits.{u+1,u} SM.{u}) (A U : Vertex SM.{u}) :
    ∃ (B : Vertex SM.{u}) (a : Edge A B) (b : Edge U B)
      (d : pair.{u} ⟶ SM.{u}) (c : Vertex (cocones d)),
      IsColimit d c ∧ Leg c (point false) a ∧ Leg c (point true) b := by
  let x : Bool → Vertex SM.{u} := fun i => if i then U else A
  let d := twoDiagram x
  obtain ⟨c,hc⟩ := hc _ pairSmall d
  obtain ⟨a,ha⟩ := legEdge d c (point false)
  obtain ⟨b,hb⟩ := legEdge d c (point true)
  have l : d.app _ (point false) = A := twoDiagramPoint x false
  have r : d.app _ (point true) = U := twoDiagramPoint x true
  exact ⟨apex _ c,Edge.mk a.edge (a.src_eq.trans l) a.tgt_eq,
    Edge.mk b.edge (b.src_eq.trans r) b.tgt_eq,d,c,hc,ha,hb⟩

lemma pushout (hc : HasSmallColimits.{u+1,u} SM.{u}) {D B₀ J : Vertex SM.{u}}
    (l : Edge D B₀) (r : Edge D J) :
    ∃ (B : Vertex SM.{u}) (s : fork.{u} ⟶ SM.{u}) (p : Vertex (cocones s)) (q : Edge B₀ B),
      SSet.yonedaEquiv (arm 2 (by decide) ≫ s) = l.edge ∧
      SSet.yonedaEquiv (arm 1 (by decide) ≫ s) = r.edge ∧ IsColimit s p ∧
      Leg p ((arm 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)) q := by
  obtain ⟨s,hl,hr⟩ := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm l.edge)
    (SSet.yonedaEquiv.symm r.edge) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm,l.src_eq,r.src_eq])
  have small : Small.{u} fork.{u}.N := by infer_instance
  obtain ⟨p,hp⟩ := hc _ small s
  obtain ⟨q,hq⟩ := legEdge s p ((arm 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1))
  have a : arm 2 (by decide) ≫ s = _ := hl
  have b : arm 1 (by decide) ≫ s = _ := hr
  have t : s.app _ ((arm 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)) = B₀ := by
    change ((arm 2 (by decide) ≫ s).app _ _) = _
    rw [a]
    have e := congrArg SSet.yonedaEquiv
      (stdSimplex.δ_comp_yonedaEquiv_symm l.edge (0 : Fin 2))
    rw [stdSimplex.δ_zero_eq_const,const_comp,yonedaEquiv_const,Equiv.apply_symm_apply] at e
    exact e.trans l.tgt_eq
  exact ⟨apex _ p,s,p,Edge.mk q.edge (q.src_eq.trans t) q.tgt_eq,
    by rw [a,Equiv.apply_symm_apply],by rw [b,Equiv.apply_symm_apply],hp,hq⟩

end Shapes
section Realize

lemma categoryVertexExt (x y : Vertex Categories.{u}) (e : underlying x = underlying y) : x = y := by
  have ob : x.ob = y.ob := by
    funext i
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
    exact Subtype.ext e
  have unit (v : Vertex Categories.{u}) (i : Index ⦋0⦌) (m : SimplexCategory)
      (s : Mot.Flag ⦋0⦌ m) (h : Admissible i i s) : v.act i i m s h = snd _ _ := by
    ext n z
    let f := stdSimplex.objEquiv z.1
    have k : Admissible i i (s ∘ f.toOrderHom) :=
      ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
    have u := v.unit i n.unop _ k (fun t => Set.ext (fun j =>
      ⟨fun _ => Subsingleton.elim (α := Fin 1) j i,fun hj =>
        (show j = i from hj).symm ▸ (k.2 t).1⟩)) z.2
    rw [v.natural _ _ _ _ h _ f k] at u
    change (v.act i i m s h).app n (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) = z.2 at u
    rw [Category.id_comp,show stdSimplex.objEquiv.{u}.symm f = z.1 from
      stdSimplex.objEquiv.symm_apply_apply _] at u
    exact u
  have eq (v : Vertex Categories.{u}) :
      v.act = fun i j m s h => snd (stdSimplex.obj m) (v.ob i).val ≫
        eqToHom (congrArg (fun a => (v.ob a).val) (Subsingleton.elim (α := Fin 1) i j)) := by
    funext i j m s h
    obtain rfl := Subsingleton.elim (α := Fin 1) i j
    rw [unit,eqToHom_refl,Category.comp_id]
  apply CoherentSimplex.ext_act ob
  rw [eq,eq,ob]

def edgeObjects (x y : Vertex Categories.{u}) (i : Index ⦋1⦌) : InfinityCategory.{u} :=
  if i = 0 then x.ob 0 else y.ob 0

def edgeMap {x y : Vertex Categories.{u}} (f : underlying x ⟶ underlying y)
    (i j : Index ⦋1⦌) (h : i ≤ j) : (edgeObjects x y i).val ⟶ (edgeObjects x y j).val := by
  unfold edgeObjects
  split
  · split
    · exact 𝟙 _
    · exact f
  · split
    · rename_i hi hj; exact False.elim (hi (le_antisymm (h.trans hj.le) (Fin.zero_le _)))
    · exact 𝟙 _

lemma admissibleLe {n m} {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s) : i ≤ j :=
  ((h.2 0).2.2 (h.2 0).1).2

def functorSimplex {x y : Vertex Categories.{u}} (f : underlying x ⟶ underlying y) :
    CatEdge.{u} where
  ob := edgeObjects x y
  act i j _ _ h := snd _ _ ≫ edgeMap f i j (admissibleLe h)
  inv i j _ _ h _ a z := by
    let p := edgeMap f i j (admissibleLe h)
    change Good (p.app _ ((edgeObjects x y i).val.σ 0 z))
    exact good_map _ (goodConstant _ _)
  natural _ _ _ _ _ _ _ _ := rfl
  unit i _ _ h _ z := by
    fin_cases i <;> rfl
  comp i j k _ _ _ _ h g _ _ z := by
    have l := admissibleLe h
    have r := admissibleLe g
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | contradiction

lemma catActSurjective (x y : Vertex Categories.{u}) (f : underlying x ⟶ underlying y) :
    ∃ a : Edge x y, catAct a = f := by
  let p := functorSimplex f
  let a : Edge x y := Edge.mk p (categoryVertexExt _ _ rfl) (categoryVertexExt _ _ rfl)
  refine ⟨a,?_⟩
  erw [catActEq _ p rfl rfl rfl,eqToHom_refl,Category.id_comp,Category.comp_id]
  rfl

end Realize

section MapPoints
open SSet.HomotopyCategory
variable {x y : Vertex C}

lemma readEnds (a : Vertex (mappingSpace x y)) :
    (evalAt C 1 0).app _ a.val.2 = x ∧ (evalAt C 1 1).app _ a.val.2 = y := by
  have l : (evalAt C 1 0).app _ a.val.2 = (SSet.const (X := 𝟙_ SSet) x).app _ PUnit.unit :=
    congrArg Prod.fst a.property.symm
  have r : (evalAt C 1 1).app _ a.val.2 = (SSet.const (X := 𝟙_ SSet) y).app _ PUnit.unit :=
    congrArg Prod.snd a.property.symm
  exact ⟨by simpa using l,by simpa using r⟩

def asEdge (a : Vertex (mappingSpace x y)) : Edge x y :=
  let p := readEdge a.val.2
  Edge.mk p.edge (p.src_eq.trans (readEnds a).1) (p.tgt_eq.trans (readEnds a).2)

def asPoint (a : Edge x y) : Vertex (mappingSpace x y) := by
  let f := SSet.yonedaEquiv.symm a.edge
  have h (i : Fin 2) : f.app _ (stdSimplex.obj₀Equiv.symm i.rev) = C.δ i a.edge := by
    have k := congrArg SSet.yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm a.edge i)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [stdSimplex.δ_zero_eq_const,const_comp,yonedaEquiv_const,Equiv.apply_symm_apply] at k
      exact k
    · rw [stdSimplex.δ_one_eq_const,const_comp,yonedaEquiv_const,Equiv.apply_symm_apply] at k
      exact k
  refine ⟨(PUnit.unit, Named f), Prod.ext ?_ ?_⟩
  · change (SSet.const (X := 𝟙_ SSet) x).app _ PUnit.unit =
      (evaluate C (stdSimplex.obj₀Equiv.symm 0)).app _ (Named f)
    rw [evalName]; simpa using ((h 1).trans a.src_eq).symm
  · change (SSet.const (X := 𝟙_ SSet) y).app _ PUnit.unit =
      (evaluate C (stdSimplex.obj₀Equiv.symm 1)).app _ (Named f)
    rw [evalName]; simpa using ((h 0).trans a.tgt_eq).symm

lemma unName (f : C ⟶ D) : unname (Named f) = f := by
  rw [unname,constName,show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,uncurry_curry,
    Iso.inv_hom_id_assoc]

lemma asEdgePoint (a : Edge x y) : asEdge (asPoint a) = a := by
  ext
  change SSet.yonedaEquiv (unname (Named (SSet.yonedaEquiv.symm a.edge))) = _
  rw [unName,Equiv.apply_symm_apply]

lemma readPrism (z : (Mapping Δ[1] C) _⦋1⦌) (i : Fin 2) :
    C.δ (if i = 0 then 2 else 0) (Prism.side z i) =
      SSet.yonedaEquiv (unname ((Mapping Δ[1] C).δ i.rev z)) := by
  let a := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
  have atZero (w : Vertex (Mapping Δ[1] C)) :
      unname w = (ρ_ _).inv ≫ (Δ[1] ◁ SSet.const a) ≫ Prism.un w := by
    unfold Prism.un
    rw [← uncurry_natural_left,const_comp]
    rfl
  apply SSet.yonedaEquiv.symm.injective
  rw [Prism.side_face,Equiv.symm_apply_apply,atZero,Prism.un_face,← Category.assoc,← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> fin_cases i <;> decide

lemma factorTriangle {z : Vertex C} {a : Edge x y} {b : Edge y z} (t : C _⦋2⦌)
    (l : C.δ 2 t = a.edge) (r : C.δ 0 t = b.edge) :
    ∃ c : Edge x z, Nonempty (a.CompStruct b c) ∧ c.edge = C.δ 1 t := by
  have s : C.δ 1 (C.δ 1 t) = x :=
    (δ_comp_δ_apply (i := 1) (j := 1) (by decide) t).symm.trans
      ((congrArg (C.δ 1) l).trans a.src_eq)
  have u : C.δ 0 (C.δ 1 t) = z :=
    (δ_comp_δ_apply (i := 0) (j := 0) (by decide) t).trans
      ((congrArg (C.δ 0) r).trans b.tgt_eq)
  exact ⟨Edge.mk _ s u,⟨Edge.CompStruct.mk t l r rfl⟩,rfl⟩

lemma readStable {a b : Vertex (mappingSpace x y)} (p : Edge a b) :
    homMk (asEdge a) = homMk (asEdge b) := by
  let z := p.edge.val.2
  have s : C.δ 2 (Prism.side z 0) = (asEdge a).edge := by
    have e : (Mapping Δ[1] C).δ 1 z = a.val.2 := congrArg (fun r => r.val.2) p.src_eq
    exact (readPrism z 0).trans (congrArg (fun t => SSet.yonedaEquiv (unname t)) e)
  have t : C.δ 0 (Prism.side z 1) = (asEdge b).edge := by
    have e : (Mapping Δ[1] C).δ 0 z = b.val.2 := congrArg (fun r => r.val.2) p.tgt_eq
    exact (readPrism z 1).trans (congrArg (fun t => SSet.yonedaEquiv (unname t)) e)
  have l : C.δ 2 (Prism.side z 1) = (Edge.id x).edge :=
    (Prism.eval0 z).trans ((congrArg Prod.fst p.edge.property.symm).trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op x) (Subsingleton.elim _ _)))
  have r : C.δ 0 (Prism.side z 0) = (Edge.id y).edge :=
    (Prism.eval1 z).trans ((congrArg Prod.snd p.edge.property.symm).trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op y) (Subsingleton.elim _ _)))
  obtain ⟨d,⟨u⟩,hd⟩ := factorTriangle _ s r
  obtain ⟨e,⟨v⟩,he⟩ := factorTriangle _ l t
  have k : d = e := Edge.ext_iff.mpr (hd.trans ((Prism.diag z).trans he.symm))
  have eq := (homMk_comp_homMk u).trans ((congrArg homMk k).trans (homMk_comp_homMk v).symm)
  simpa only [homMk_id,Category.comp_id,Category.id_comp] using eq

lemma hitEdge [C.Quasicategory] [D.KanComplex] (p : D ⟶ mappingSpace x y)
    (hp : Mot.WeakEquivalence p) (a : Edge x y) :
    ∃ z : Vertex D, homMk (asEdge (p.app _ z)) = homMk a := by
  have := mappingKan x y
  obtain ⟨i,h⟩ := ((MotKan.weakIso p).mp hp).1.2 (π₀.mk (asPoint a))
  obtain ⟨z,rfl⟩ := π₀.mk_surjective i
  let w : π₀ (mappingSpace x y) → (mk x ⟶ mk y) :=
    π₀.lift (fun t => homMk (asEdge t)) (fun _ _ h => readStable h)
  exact ⟨z,(congrArg w h).trans (congrArg homMk (asEdgePoint a))⟩

end MapPoints

section Restriction
open SSet.HomotopyCategory
lemma catQuasi (h : Monoidal.Expected.ambient.{u}) : Categories.{u}.Quasicategory := by
  have : Ambient.{u}.Quasicategory := h.1.choose_spec.1
  apply quasiRetract (diagonal (nerve PointedArity.{u+1}) Categories.{u}) ev
  ext n x
  have w := uncurry_natural_left (diagonal (nerve PointedArity.{u+1}) Categories.{u}) (𝟙 Ambient)
  rw [Category.comp_id,diagonal,uncurry_curry] at w
  change (diagonal _ _ ≫ (λ_ _).inv ≫ (SSet.const _ ▷ _) ≫ uncurry (𝟙 Ambient.{u})).app n x = _
  have p := congrArg (fun f => (f : nerve PointedArity.{u+1} ⊗ Categories.{u} ⟶ Categories).app n
    (((SSet.const (X := Ambient) (Y := nerve PointedArity.{u+1}) (nerveEquiv.symm ⟨1⟩)).app n
      ((diagonal _ _).app n x)),x)) w
  exact p.symm

lemma edgeClassAct [Categories.{u}.Quasicategory] {x y : Vertex Categories.{u}}
    (a b : Edge x y) (e : homMk a = homMk b) : NaturallyEquivalent (catAct a) (catAct b) := by
  obtain ⟨t⟩ := triangle a (Edge.id y) b (by rw [homMk_id,Category.comp_id,e])
  have h := catActTriangle t
  rw [catActId,Category.comp_id] at h
  exact neSymm h

lemma faceRead (x : Vertex (Mapping Δ[2] C)) (i : Fin 3) :
    C.δ i (SSet.yonedaEquiv (unname x)) =
    SSet.yonedaEquiv (unname ((edgeRestriction C i).app _ x)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  unfold unname edgeRestriction
  rw [← SSet.const_comp,uncurry_pre_app]
  rfl

lemma asEdgeMap {x y : Vertex C} (p : Vertex (mappingSpace x y)) (q : C ⟶ D) :
    SSet.yonedaEquiv (unname (((ihom Δ[1]).map q).app _ p.val.2)) = ((asEdge p).map q).edge := by
  unfold unname
  rw [← SSet.const_comp,uncurry_natural_right,← Category.assoc,SSet.yonedaEquiv_comp]
  rfl

def FreeAt {K : SSet.{u}} (A B : Vertex Ambient.{u}) (s : K ⟶ Ob A) : Prop :=
  ∃ (x : Vertex Categories.{u}) (a : Edge x (ev.app _ A)) (l : underlying x = K),
    catAct a = eqToHom l ≫ s ≫ eqToHom (obEq A) ∧
    ∃ (p : mappingSpace A B ⟶ mappingSpace x (ev.app _ B))
      (h : mappingSpace A B ⟶ Mapping Δ[2] Categories),
      Mot.WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 =
        SSet.const (Named (SSet.yonedaEquiv.symm a.edge)) ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map ev ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

lemma segalVertex (A : Vertex SM.{u}) : Segal A.val := by
  have h := A.property (𝟙 _)
  rw [Ambient.map_id] at h
  exact h

lemma restrictGenerator {K : SSet.{u}} (g : Generator K) (B : Vertex SM.{u}) :
    FreeAt g.obj.val B.val (Monoidal.singleton K ≫ g.s) := by
  obtain ⟨w,a,⟨l,r,e⟩,t,H⟩ := g.free
  obtain ⟨p,h,hp,h₂,h₀,h₁⟩ := H ⟨unname B.val,segalVertex B⟩
  dsimp only at t p h h₂ h₀ h₁ hp
  rw [nameRead] at t
  let b : Edge (Categories.δ 1 a) (ev.app _ g.obj.val) := Edge.mk a rfl t
  refine ⟨_,b,l,?_,?_⟩
  · let u : (a.ob 1).val = underlying (ev.app _ g.obj.val) := r.trans (obEq _)
    rw [catActEq b a rfl rfl u,← e]
    simp only [Category.assoc,eqToHom_trans]
    erw [eqToHom_trans_assoc]
  · have m : ∃ (p : mappingSpace (Named (unname g.obj.val)) (Named (unname B.val)) ⟶
          mappingSpace (Categories.δ 1 a) (ev.app _ (Named (unname B.val))))
        (h : mappingSpace (Named (unname g.obj.val)) (Named (unname B.val)) ⟶ Mapping Δ[2] Categories),
        Mot.WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 =
          SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
        h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map ev ∧
        h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ :=
      ⟨p,h,hp,h₂,h₀,h₁⟩
    rw [nameRead,nameRead] at m
    exact m


lemma mapTriangle {A B : Vertex C} (z : Vertex (mappingSpace A B))
    (q : C ⟶ D) {x : Vertex D} (a : Edge x (q.app _ A))
    (p : Vertex (mappingSpace x (q.app _ B))) (h : Vertex (Mapping Δ[2] D))
    (hl : (edgeRestriction _ 2).app _ h = Named (SSet.yonedaEquiv.symm a.edge))
    (hr : (edgeRestriction _ 0).app _ h = ((ihom Δ[1]).map q).app _ z.val.2)
    (hd : (edgeRestriction _ 1).app _ h = p.val.2) :
    Nonempty (Edge.CompStruct a ((asEdge z).map q) (asEdge p)) := by
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (unname h)) ?_ ?_ ?_⟩
  · rw [faceRead,hl,unName,Equiv.apply_symm_apply]
  · rw [faceRead,hr,asEdgeMap]
  · rw [faceRead,hd]; rfl

def atOne {A B : Vertex Ambient.{u}} (p : Edge A B) : Ob A ⟶ Ob B :=
  eqToHom (obEq A) ≫ catAct (p.map ev) ≫ eqToHom (obEq B).symm

lemma uncastEquiv {K L X Y Y' Z : SSet.{u}} (l : X = K) (r : L = Z) (s : K ⟶ Y)
    (t : Y ⟶ Y') (g : Y' ⟶ Z) (f : K ⟶ L)
    (h : NaturallyEquivalent ((eqToHom l ≫ s ≫ t) ≫ g) (eqToHom l ≫ f ≫ eqToHom r)) :
    NaturallyEquivalent (s ≫ t ≫ g ≫ eqToHom r.symm) f := by
  subst X Z
  simpa only [Category.assoc,eqToHom_refl,Category.id_comp,Category.comp_id] using h

lemma assembleTriangle {A B : Vertex C} (q : C ⟶ D) {x : Vertex D} (a : Edge x (q.app _ A))
    (p : mappingSpace A B ⟶ mappingSpace x (q.app _ B))
    (H : mappingSpace A B ⟶ Mapping Δ[2] D)
    (h₂ : H ≫ edgeRestriction _ 2 = SSet.const (Named (SSet.yonedaEquiv.symm a.edge)))
    (h₀ : H ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map q)
    (h₁ : H ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _)
    (z : Vertex (mappingSpace A B)) :
    Nonempty (Edge.CompStruct a ((asEdge z).map q) (asEdge (p.app _ z))) := by
  refine mapTriangle z q a (p.app _ z) (H.app _ z) ?_ ?_ ?_
  · change ((H ≫ edgeRestriction _ 2).app _ z) = _
    rw [h₂]
    simp
  · change ((H ≫ edgeRestriction _ 0).app _ z) = _
    rw [h₀,NatTrans.comp_app,ConcreteCategory.comp_apply]
    rfl
  · change ((H ≫ edgeRestriction _ 1).app _ z) = _
    rw [h₁,NatTrans.comp_app,ConcreteCategory.comp_apply]
    rfl

lemma rawExtension {A B : Vertex Ambient.{u}} [Ambient.{u}.Quasicategory]
    [Categories.{u}.Quasicategory] {x : Vertex Categories.{u}} (a : Edge x (ev.app _ A))
    (p : mappingSpace A B ⟶ mappingSpace x (ev.app _ B)) (hp : Mot.WeakEquivalence p)
    (comm : ∀ z, Nonempty (Edge.CompStruct a ((asEdge z).map ev) (asEdge (p.app _ z))))
    (f : underlying x ⟶ underlying (ev.app _ B)) :
    ∃ b : Edge A B, NaturallyEquivalent (catAct a ≫ catAct (b.map ev)) f := by
  have := mappingKan A B
  obtain ⟨d,hd⟩ := catActSurjective x (ev.app _ B) f
  obtain ⟨z,hz⟩ := hitEdge p hp d
  have w := edgeClassAct _ _ hz
  rw [hd] at w
  exact ⟨asEdge z,neTrans (neSymm (catActTriangle (comm z).some)) w⟩

lemma extendFree (ambient : Monoidal.Expected.ambient.{u}) {K : SSet.{u}}
    {A B : Vertex Ambient.{u}} {s : K ⟶ Ob A}
    (h : FreeAt A B s) (f : K ⟶ Ob B) :
    ∃ b : Edge A B, NaturallyEquivalent (s ≫ atOne b) f := by
  have := catQuasi ambient
  have : Ambient.{u}.Quasicategory := ambient.1.choose_spec.1
  obtain ⟨x,a,l,ha,p,H,hp,h₂,h₀,h₁⟩ := h
  obtain ⟨b,e⟩ := rawExtension a p hp (assembleTriangle ev a p H h₂ h₀ h₁)
    (eqToHom l ≫ f ≫ eqToHom (obEq B))
  rw [ha] at e
  exact ⟨b,uncastEquiv l (obEq B) s (eqToHom (obEq A)) (catAct (b.map ev)) f e⟩

end Restriction

section ChooseMap
lemma fullEdge {A B : Vertex SM.{u}} (p : Edge A.val B.val) :
    ∃ q : Edge A B, q.map inc = p := by
  have h : p.edge ∈ (GeoVolumeTwo.MotYonedaFree.fullPart Ambient Segal).obj (op ⦋1⦌) := by
    intro a
    have ha : a = (SimplexCategory.δ (1 : Fin 2)).op ∨ a = (SimplexCategory.δ (0 : Fin 2)).op := by
      have : a.unop.toOrderHom 0 = 0 ∨ a.unop.toOrderHom 0 = 1 := by
        generalize a.unop.toOrderHom 0 = i; fin_cases i <;> decide
      rcases this with e|e
      · left; apply Quiver.Hom.unop_inj; apply SimplexCategory.Hom.ext_zero_left; exact e
      · right; apply Quiver.Hom.unop_inj; apply SimplexCategory.Hom.ext_zero_left; exact e
    rcases ha with rfl|rfl
    · change Segal (Ambient.δ 1 p.edge)
      rw [p.src_eq]; exact segalVertex A
    · change Segal (Ambient.δ 0 p.edge)
      rw [p.tgt_eq]; exact segalVertex B
  exact ⟨Edge.mk ⟨p.edge,h⟩ (Subtype.ext p.src_eq) (Subtype.ext p.tgt_eq),Edge.ext rfl⟩

lemma castAct {X Y Z W : SSet.{u}} (l : C = X) (m : X = Y) (r : D = Z) (n : Z = W)
    (f : C ⟶ D) (x : Vertex Y) :
    (eqToHom (l.trans m).symm ≫ f ≫ eqToHom (r.trans n)).app _ x =
      (eqToHom m.symm ≫ (eqToHom l.symm ≫ f ≫ eqToHom r) ≫ eqToHom n).app _ x := by
  subst Y X W Z
  simp

lemma imageAtOne (a : Ambient.{u} _⦋1⦌) (x : Vertex (Ob (Ambient.δ 1 a))) :
    Inverse.image a x = (atOne (Edge.mk' a)).app _ x := by
  let e := (Edge.mk' a).map ev
  exact castAct (congrArg underlying e.src_eq) (obEq _).symm
    (congrArg underlying e.tgt_eq) (obEq _).symm (edgeFunctor e.edge) x

lemma sendAtOne {A B : Vertex SM.{u}} (p : Edge A B) (x : Vertex (Ob A.val)) :
    send p x = (atOne (p.map inc)).app _ x := by
  obtain ⟨a,rfl,rfl⟩ := p
  exact imageAtOne (inc.app _ a) x

lemma chooseMap (ambient : Monoidal.Expected.ambient.{u}) (g : Generator two.{u})
    (B : Vertex SM.{u}) (p : Bool → Vertex (Ob B.val)) :
    ∃ e : Edge g.obj B, ∀ k, Same (send e (g.atObj (point k))) (p k) := by
  obtain ⟨b,h⟩ := extendFree ambient (restrictGenerator g B) (twoDiagram p)
  obtain ⟨e,rfl⟩ := fullEdge b
  refine ⟨e,fun k => ?_⟩
  rw [sendAtOne,← twoDiagramPoint p k]
  exact sameAt h (point k)
end ChooseMap

lemma productUnit (A : Vertex SM.{u}) (x y : Vertex (Ob A.val)) :
    ∃ p e, ProductAt (unname A.val) x y p ∧ UnitAt (unname A.val) e := by
  let F : SymmetricMonoidal.{u} := ⟨unname A.val,segalVertex A⟩
  obtain ⟨t,l,r⟩ := tensorSection F x
  obtain ⟨s,_,_⟩ := F.property 0
  let z := s.app (op ⦋0⦌) (fun i => Fin.elim0 i)
  refine ⟨(Monoidal.fold F.val).app _ (t.app _ y),(unitMap F.val).app _ z,
    ⟨t.app _ y,?_,sameAt r y,⟨Iso.refl _⟩⟩,⟨z,⟨Iso.refl _⟩⟩⟩
  have h := sameAt l y
  simpa using h

/-- Adjoin a generator and impose the inverse relation using the two
distinguished objects of the walking isomorphism. -/
theorem constructInverse (ambient : Monoidal.Expected.ambient.{u})
    (reflection : Monoidal.Expected.reflection.{u}) (free : Monoidal.Expected.free.{u})
    (A : Vertex SM.{u}) (T : Vertex (Ob A.val)) :
    ∃ (B : Vertex SM.{u}) (i : Edge A B), Construction T i := by
  obtain ⟨hQ,hC⟩ := monoidalColimits reflection
  obtain ⟨⟨U⟩,⟨D⟩,⟨J⟩⟩ := freeGenerators free
  obtain ⟨B₀,a,b,d,c,hc,ha,hb⟩ := coproduct hC A U.obj
  obtain ⟨p,e,⟨w,hw,hv,hp⟩,⟨z,hz⟩⟩ :=
    productUnit B₀ (send a T) (send b (U.atObj (stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨l,hl⟩ := chooseMap ambient D B₀ (fun i => if i then e else p)
  obtain ⟨r,hr⟩ := chooseMap ambient D J.obj (fun k => J.atObj (fun _ => ULift.up k))
  obtain ⟨B,s,o,q,hs,ht,ho,hq⟩ := pushout hC l r
  obtain ⟨i,hi⟩ := representative (SSet.HomotopyCategory.homMk a ≫ SSet.HomotopyCategory.homMk q)
  obtain ⟨u⟩ := triangle a q i hi.symm
  refine ⟨B,i,U,D,J,B₀,a,b,d,c,hc,ha,hb,l,r,s,o,q,
    ⟨w,hw,hv,?_⟩,⟨z,?_⟩,hr,hs,ht,ho,hq,u.simplex,u.d₂,u.d₀,u.d₁⟩
  · exact ⟨hp.some ≪≫ (hl false).some.symm⟩
  · exact ⟨hz.some ≪≫ (hl true).some.symm⟩
section Squares
open SSet.HomotopyCategory

def paired {x y : Vertex C} {u v : Vertex D} (p : Edge x y) (q : Edge u v) :
    Edge (X := C ⊗ D) (x,u) (y,v) :=
  Edge.mk (p.edge,q.edge) (Prod.ext p.src_eq q.src_eq) (Prod.ext p.tgt_eq q.tgt_eq)

def compPaired {x y z : Vertex C} {u v w : Vertex D} {p : Edge x y} {q : Edge y z}
    {r : Edge x z} {p' : Edge u v} {q' : Edge v w} {r' : Edge u w}
    (t : p.CompStruct q r) (t' : p'.CompStruct q' r') :
    (paired p p').CompStruct (paired q q') (paired r r') :=
  Edge.CompStruct.mk (t.simplex,t'.simplex) (Prod.ext t.d₂ t'.d₂)
    (Prod.ext t.d₀ t'.d₀) (Prod.ext t.d₁ t'.d₁)

abbrev evalFun (C D : SSet.{u}) := uncurry (𝟙 (Mapping C D))

lemma constOne (x : Vertex C) (t : D _⦋1⦌) : (SSet.const x).app _ t = C.σ 0 x :=
  congrArg (fun a : ⦋1⦌ ⟶ ⦋0⦌ => C.map a.op x) (Subsingleton.elim _ _)

lemma horiz (p : C _⦋1⦌) (z : Vertex (Mapping C D)) :
    (evalFun C D).app _ (p,(Edge.id z).edge) = (unname z).app _ p := by
  have e := uncurry_natural_left (SSet.const (X := 𝟙_ SSet) z) (𝟙 (Mapping C D))
  rw [Category.comp_id] at e
  rw [unname,e]
  change (evalFun C D).app _ (p, (Mapping C D).σ 0 z) =
    (evalFun C D).app _ (p,(SSet.const (X := 𝟙_ SSet) z).app (op ⦋1⦌) PUnit.unit)
  rw [constOne]

lemma vert (x : Vertex C) (p : (Mapping C D) _⦋1⦌) :
    (evalFun C D).app _ ((Edge.id x).edge,p) = (evaluate D x).app _ p := by
  change (evalFun C D).app _ (C.σ 0 x,p) =
    (evalFun C D).app _ ((SSet.const (X := 𝟙_ SSet) x).app (op ⦋1⦌) PUnit.unit,p)
  rw [constOne]

lemma atObject (z : Vertex (Mapping C D)) (x : Vertex C) :
    (evaluate D x).app _ z = (unname z).app _ x :=
  (congrArg ((evaluate D x).app _) (nameRead z).symm).trans (evalName _ _)

def componentEdge {F G : Vertex (Mapping C D)} (p : Edge F G) (x : Vertex C) :
    Edge ((unname F).app _ x) ((unname G).app _ x) :=
  let a := p.map (evaluate D x)
  Edge.mk a.edge (a.src_eq.trans (atObject F x)) (a.tgt_eq.trans (atObject G x))

lemma naturalSquare {x y : Vertex C} {F G : Vertex (Mapping C D)}
    (p : Edge F G) (a : Edge x y) :
    homMk (a.map (unname F)) ≫ homMk (componentEdge p y) =
      homMk (componentEdge p x) ≫ homMk (a.map (unname G)) := by
  let t := (compPaired (Edge.CompStruct.compId a) (Edge.CompStruct.idComp p)).map (evalFun C D)
  let s := (compPaired (Edge.CompStruct.idComp a) (Edge.CompStruct.compId p)).map (evalFun C D)
  obtain ⟨k,⟨h⟩,hk⟩ := factorTriangle (a := a.map (unname F)) (b := componentEdge p y)
    t.simplex (t.d₂.trans (horiz a.edge F)) (t.d₀.trans (vert y p.edge))
  obtain ⟨l,⟨g⟩,hl⟩ := factorTriangle (a := componentEdge p x) (b := a.map (unname G))
    s.simplex (s.d₂.trans (vert x p.edge)) (s.d₀.trans (horiz a.edge G))
  rw [homMk_comp_homMk h,homMk_comp_homMk g]
  exact congrArg homMk (Edge.ext (hk.trans (t.d₁.trans (s.d₁.symm.trans hl.symm))))

lemma catCommutes [Categories.{u}.Quasicategory] {x y z w : Vertex Categories.{u}}
    {p : Edge x y} {q : Edge y z} {p' : Edge x w} {q' : Edge w z}
    (h : homMk p ≫ homMk q = homMk p' ≫ homMk q') :
    NaturallyEquivalent (catAct p ≫ catAct q) (catAct p' ≫ catAct q') := by
  obtain ⟨d,r⟩ := representative (homMk p ≫ homMk q)
  obtain ⟨t⟩ := triangle p q d r.symm
  obtain ⟨s⟩ := triangle p' q' d (r.trans h).symm
  exact neTrans (neSymm (catActTriangle t)) (catActTriangle s)

def atArity {A B : Vertex Ambient.{u}} (p : Edge A B) (n : ℕ) :
    value (unname A) n ⟶ value (unname B) n :=
  catAct (componentEdge p (nerveEquiv.symm (⟨n⟩ : PointedArity.{u+1})))

lemma atArityOne {A B : Vertex Ambient.{u}} (p : Edge A B) :
    atArity p 1 = atOne p := by
  let e := p.map ev
  change eqToHom _ ≫ edgeFunctor e.edge ≫ eqToHom _ =
    eqToHom _ ≫ (eqToHom _ ≫ edgeFunctor e.edge ≫ eqToHom _) ≫ eqToHom _
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc,eqToHom_trans]

lemma operationSquare [Categories.{u}.Quasicategory] {A B : Vertex Ambient.{u}}
    (p : Edge A B) {n m : ℕ} (a : Ar n m) :
    NaturallyEquivalent (act (unname A) a ≫ atArity p m) (atArity p n ≫ act (unname B) a) :=
  catCommutes (naturalSquare p (nerve.edgeMk (x := (⟨n⟩ : PointedArity.{u+1})) (y := ⟨m⟩) a))

end Squares

lemma sameMap (m : C ⟶ D) {x y : Vertex C} (h : Same x y) :
    Same (m.app _ x) (m.app _ y) := ⟨(mapHomotopyCategory m).mapIso h.some⟩

lemma sameTrans {x y z : Vertex C} (h : Same x y) (k : Same y z) : Same x z :=
  ⟨h.some ≪≫ k.some⟩

lemma atOneTriangle {A B E : Vertex Ambient.{u}} {p : Edge A B} {q : Edge B E}
    {r : Edge A E} (t : p.CompStruct q r) :
    NaturallyEquivalent (atOne r) (atOne p ≫ atOne q) :=
  castComposite (obEq A).symm (obEq B).symm (obEq E).symm (catActTriangle (t.map ev))

section Preserve
variable [Categories.{u}.Quasicategory] {A B : Vertex Ambient.{u}} (p : Edge A B)

lemma preserveOp {n : ℕ} (a : Ar n 1) (w : Vertex (value (unname A) n))
    {x : Vertex (Ob A)} (h : Same ((act (unname A) a).app _ w) x) :
    Same ((act (unname B) a).app _ ((atArity p n).app _ w)) ((atOne p).app _ x) := by
  have s := operationSquare p a
  rw [atArityOne] at s
  exact sameTrans (sameAt (neSymm s) w) (sameMap (atOne p) h)

lemma preserveProduct {x y z : Vertex (Ob A)} (h : ProductAt (unname A) x y z) :
    ProductAt (unname B) ((atOne p).app _ x) ((atOne p).app _ y) ((atOne p).app _ z) := by
  obtain ⟨w,l,r,t⟩ := h
  exact ⟨(atArity p 2).app _ w,preserveOp p (pick 0) w l,preserveOp p (pick 1) w r,
    preserveOp p (total 2) w t⟩

lemma preserveUnit {x : Vertex (Ob A)} (h : UnitAt (unname A) x) :
    UnitAt (unname B) ((atOne p).app _ x) := by
  obtain ⟨w,l⟩ := h
  exact ⟨(atArity p 0).app _ w,preserveOp p (fun _ => none) w l⟩

lemma preserveInvertible {x : Vertex (Ob A)} (h : Invertible (unname A) x) :
    Invertible (unname B) ((atOne p).app _ x) := by
  obtain ⟨y,z,l,r⟩ := h
  exact ⟨_,_,preserveUnit p l,preserveProduct p r⟩
end Preserve

section Cone
open SSet.HomotopyCategory
variable {J : SSet.{u}} {f : J ⟶ C}

lemma legEval (c : Vertex (cocones f)) (j : Vertex J) :
    (evaluate C j).app _ (readEdge c.val.2).edge = Relations.component (legs f c) j := by
  have k : (flip J C 1).symm (legs f c) = (readEdge c.val.2).edge := by
    apply (flip J C 1).injective
    rw [Equiv.apply_symm_apply,flip_def]
    change _ = curry ((β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (unname c.val.2))))
    rw [Equiv.symm_apply_apply]
    rfl
  rw [← k]
  exact Comparison.eval_flip (legs f c) j

lemma coneTriangle (c : Vertex (cocones f)) {x y : Vertex J} (a : Edge x y)
    {X Y Z : Vertex C} (l : Edge X Y) (m : Edge Y Z) (n : Edge X Z)
    (ha : (a.map f).edge = l.edge)
    (hm : Relations.component (legs f c) y = m.edge)
    (hn : Relations.component (legs f c) x = n.edge) (hz : apex f c = Z) :
    homMk l ≫ homMk m = homMk n := by
  let p := readEdge c.val.2
  let t := (compPaired (Edge.CompStruct.compId a) (Edge.CompStruct.idComp p)).map (evalFun J C)
  let s := (compPaired (Edge.CompStruct.idComp a) (Edge.CompStruct.compId p)).map (evalFun J C)
  have u : (evalAt _ 1 0).app _ c.val.2 = Named f := (congrArg Prod.fst c.property).symm
  have v : (evalAt _ 1 1).app _ c.val.2 = (diagonal J C).app _ c.val.1 :=
    (congrArg Prod.snd c.property).symm
  obtain ⟨k,⟨h⟩,hk⟩ := factorTriangle (a := l) (b := m)
    t.simplex (t.d₂.trans ((horiz a.edge _).trans (by rw [u,unName]; exact ha)))
      (t.d₀.trans ((vert y p.edge).trans ((legEval c y).trans hm)))
  obtain ⟨b,⟨g⟩,hb⟩ := factorTriangle (a := n) (b := Edge.id Z)
    s.simplex (s.d₂.trans ((vert x p.edge).trans ((legEval c x).trans hn)))
      (s.d₀.trans ((horiz a.edge _).trans (by rw [v,diagonalNamed,unName,constOne,← hz]; rfl)))
  rw [homMk_comp_homMk h, show k = b from Edge.ext (hk.trans (t.d₁.trans (s.d₁.symm.trans hb.symm))),
    ← homMk_comp_homMk g,homMk_id,Category.comp_id]

def simplexEdge (a : Δ[1] ⟶ C) : Edge (a.app _ (stdSimplex.obj₀Equiv.symm 0))
    (a.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  refine Edge.mk (SSet.yonedaEquiv a) ?_ ?_
  · rw [show C.δ 1 = C.map (SimplexCategory.δ (1 : Fin 2)).op from rfl,
      SSet.yonedaEquiv_naturality]
    change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ a) = _
    rw [stdSimplex.δ_one_eq_const,const_comp,yonedaEquiv_const]
  · rw [show C.δ 0 = C.map (SimplexCategory.δ (0 : Fin 2)).op from rfl,
      SSet.yonedaEquiv_naturality]
    change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ a) = _
    rw [stdSimplex.δ_zero_eq_const,const_comp,yonedaEquiv_const]
end Cone

section PushSquare
open SSet.HomotopyCategory

lemma pushSquare {D X Y B : Vertex SM.{u}} (l : Edge D X) (r : Edge D Y)
    {s : fork.{u} ⟶ SM.{u}} (p : Vertex (cocones s)) (q : Edge X B)
    (hl : SSet.yonedaEquiv (arm 2 (by decide) ≫ s) = l.edge)
    (hr : SSet.yonedaEquiv (arm 1 (by decide) ≫ s) = r.edge)
    (hq : Leg p ((arm 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)) q) :
    ∃ b : Edge Y B, homMk l ≫ homMk q = homMk r ≫ homMk b := by
  let a := arm.{u} 2 (by decide)
  let d := arm.{u} 1 (by decide)
  let x := stdSimplex.obj₀Equiv.{u+1}.symm (0 : Fin 2)
  let y := stdSimplex.obj₀Equiv.{u+1}.symm (1 : Fin 2)
  have w : a.app _ x = d.app _ x := by
    have k : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ d := horn₂₀.isPushout.w
    rw [stdSimplex.δ_one_eq_const,const_comp,const_comp] at k
    simpa only [yonedaEquiv_const] using congrArg SSet.yonedaEquiv k
  obtain ⟨j,hj⟩ := legEdge s p (a.app _ y)
  obtain ⟨n,hn⟩ := legEdge s p (a.app _ x)
  obtain ⟨m,hm⟩ := legEdge s p (d.app _ y)
  have z : apex s p = B := j.tgt_eq.symm.trans
    ((congrArg (SM.δ 0) (hj.symm.trans hq)).trans q.tgt_eq)
  have u : ((simplexEdge a).map s).edge = l.edge := hl
  have v : ((simplexEdge d).map s).edge = r.edge := hr
  have t : s.app _ (a.app _ x) = D := ((simplexEdge a).map s).src_eq.symm.trans
    ((congrArg (SM.δ 1) u).trans l.src_eq)
  have o : s.app _ (d.app _ y) = Y := ((simplexEdge d).map s).tgt_eq.symm.trans
    ((congrArg (SM.δ 0) v).trans r.tgt_eq)
  let b := Edge.mk m.edge (m.src_eq.trans o) (m.tgt_eq.trans z)
  let k := Edge.mk n.edge (n.src_eq.trans t) (n.tgt_eq.trans z)
  exact ⟨b,(coneTriangle p (simplexEdge a) l q k u hq hn z).trans
    (coneTriangle p (simplexEdge d) r b k v hm (by rw [← w]; exact hn) z).symm⟩

lemma sameSend {A B : Vertex SM.{u}} (f : Edge A B) {x y : Vertex (Ob A.val)} (h : Same x y) :
    Same (send f x) (send f y) := by
  rw [sendAtOne,sendAtOne]
  exact sameMap _ h

lemma sendTriangle {A B E : Vertex SM.{u}} {p : Edge A B} {q : Edge B E}
    {r : Edge A E} (t : p.CompStruct q r) (x : Vertex (Ob A.val)) :
    Same (send r x) (send q (send p x)) := by
  rw [sendAtOne r,sendAtOne q,sendAtOne p]
  exact sameAt (atOneTriangle (t.map inc)) x

lemma walkSame (J : Generator walking.{u}) :
    Same (J.atObj (fun _ => ULift.up false)) (J.atObj (fun _ => ULift.up true)) := by
  have := walkingKan.{u}
  let e : walking.{u} _⦋1⦌ := fun i => ULift.up (decide (i = 1))
  have : IsIso (homMk (Edge.mk' e)) := Comparison.kanGood walking e
  have h := sameMap (Monoidal.singleton walking ≫ J.s) (x := walking.δ 1 e)
    (y := walking.δ 0 e) ⟨asIso (homMk (Edge.mk' e))⟩
  rw [show walking.δ 1 e = fun _ => ULift.up false by funext i; fin_cases i; rfl,
      show walking.δ 0 e = fun _ => ULift.up true by funext i; fin_cases i; rfl] at h
  exact h
end PushSquare

lemma constructionInverts (ambient : Monoidal.Expected.ambient.{u})
    (reflection : Monoidal.Expected.reflection.{u}) {A B : Vertex SM.{u}}
    {T : Vertex (Ob A.val)} {i : Edge A B} (c : Construction T i) :
    Invertible (unname B.val) (send i T) := by
  have := catQuasi ambient
  have : SM.{u}.Quasicategory := (monoidalColimits reflection).1
  obtain ⟨U,D,J,X,a,b,d,co,_,_,_,l,r,s,p,q,hprod,hunit,hr,hl,hd,_,hq,z,h₂,h₀,h₁⟩ := c
  obtain ⟨j,hj⟩ := pushSquare l r p q hl hd hq
  obtain ⟨m,hm⟩ := representative (SSet.HomotopyCategory.homMk l ≫ SSet.HomotopyCategory.homMk q)
  obtain ⟨t⟩ := triangle l q m hm.symm
  obtain ⟨u⟩ := triangle r j m (hm.trans hj).symm
  have k (w : Bool) : Same (send q (send l (D.atObj (point w))))
      (send j (J.atObj (fun _ => ULift.up w))) :=
    ⟨(sendTriangle t _).some.symm ≪≫ (sendTriangle u _).some ≪≫ (sameSend j (hr w)).some⟩
  have e : Same (send q (send l (D.atObj (point false))))
      (send q (send l (D.atObj (point true)))) :=
    ⟨(k false).some ≪≫ (sameSend j (walkSame J)).some ≪≫ (k true).some.symm⟩
  have v := sendTriangle (Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := q) (e₀₂ := i) z h₂ h₀ h₁) T
  rw [sendAtOne q] at v
  rw [sendAtOne q,sendAtOne q] at e
  obtain ⟨w,hx,hy,he⟩ := preserveProduct (q.map inc) hprod
  exact ⟨_,_,preserveUnit (q.map inc) hunit,w,⟨hx.some ≪≫ v.some.symm⟩,hy,sameTrans he e⟩

section Precompose
open Comparison
lemma existsRestriction [C.Quasicategory] (i : C _⦋1⦌) (G : Vertex C) :
    ∃ p, Relations.Restriction i G p := by
  let M := mappingSpace (C.δ 0 i) G
  let e : M ⟶ Mapping Δ[1] C := SSet.const (Named (SSet.yonedaEquiv.symm i))
  let g := forgetEndpoints (C.δ 0 i) G
  have a := readEnds (asPoint (Edge.mk' i))
  have l : e ≫ Comparison.src C = SSet.const (C.δ 1 i) :=
    (const_comp _ _).trans (congrArg SSet.const a.1)
  have r : e ≫ Comparison.tgt C = SSet.const (C.δ 0 i) :=
    (const_comp _ _).trans (congrArg SSet.const a.2)
  have b := condition (𝟙 M)
  rw [end_uncurry,end_uncurry,comp_const,comp_const] at b
  obtain ⟨h,hu,hv⟩ := Comparison.compose e g (r.trans b.1.symm)
  obtain ⟨x,y,_⟩ := faceEnds h
  rw [hu,l] at x
  rw [hv] at y
  let p : M ⟶ mappingSpace (C.δ 1 i) G := pairOver (toUnit M) (h ≫ edgeRestriction C 1)
    (end_condition.mpr (by
      rw [end_uncurry,end_uncurry,comp_const,comp_const]
      exact ⟨x,y.trans b.2⟩))
  exact ⟨p,h,hu,hv,rfl⟩
end Precompose

lemma restrictionTriangle {i : C _⦋1⦌} {G : Vertex C}
    {p : mappingSpace (C.δ 0 i) G ⟶ mappingSpace (C.δ 1 i) G}
    (h : Relations.Restriction i G p) (x : Vertex (mappingSpace (C.δ 0 i) G)) :
    Nonempty ((Edge.mk' i).CompStruct (asEdge x) (asEdge (p.app _ x))) := by
  obtain ⟨s,l,r,t⟩ := h
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (unname (s.app _ x))) ?_ ?_ ?_⟩
  · rw [faceRead,← NatTrans.comp_app_apply,l]
    simp [unName,Edge.mk']
  · rw [faceRead,← NatTrans.comp_app_apply,r]; rfl
  · rw [faceRead,← NatTrans.comp_app_apply,t]; rfl

lemma invertibleSame {F : MonoidalDiagram.{u}} {x y : Vertex (value F 1)}
    (h : Invertible F y) (e : Same x y) : Invertible F x := by
  obtain ⟨b,z,hz,w,l,r,t⟩ := h
  exact ⟨b,z,hz,w,⟨l.some ≪≫ e.some.symm⟩,r,t⟩

open GeoVolumeTwo.MotYonedaFree in
def invertiblePart (A G : Vertex Ambient.{u}) (T : Vertex (Ob A)) :=
  fullPart (mappingSpace A G) (InvertsAt T)

lemma imageBundled {A G : Vertex Ambient.{u}} (a : Edge A G) (T : Vertex (Ob A)) :
    (eqToHom (congrArg Ob a.tgt_eq)).app _
      (Inverse.image a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ T)) =
      (atOne a).app _ T := by
  obtain ⟨a,rfl,rfl⟩ := a
  exact imageAtOne a T

lemma restrictionFactors (ambient : Monoidal.Expected.ambient.{u})
    (i : Ambient.{u} _⦋1⦌) (T : Vertex (Ob (Ambient.δ 1 i)))
    (hi : Invertible (unname (Ambient.δ 0 i)) (Inverse.image i T)) (G : Vertex Ambient.{u}) :
    ∃ p : mappingSpace (Ambient.δ 0 i) G ⟶ (invertiblePart _ G T).toSSet,
      Relations.Restriction i G (p ≫ (invertiblePart _ G T).ι) := by
  have := catQuasi ambient
  have : Ambient.{u}.Quasicategory := ambient.1.choose_spec.1
  obtain ⟨p,hp⟩ := existsRestriction i G
  refine ⟨Subcomplex.lift p ?_,hp⟩
  rintro n _ ⟨x,rfl⟩ a
  rw [← NatTrans.naturality_apply]
  generalize (mappingSpace (Ambient.δ 0 i) G).map a x = y
  refine ⟨asEdge (p.app _ y),?_,?_⟩
  · change (p.app _ y).val.2 = Named (SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (unname (p.app _ y).val.2)))
    rw [Equiv.symm_apply_apply,nameRead]
  · rw [imageBundled]
    rw [imageAtOne] at hi
    exact invertibleSame (preserveInvertible (asEdge y) hi)
      (sameAt (atOneTriangle (restrictionTriangle hp y).some) T)

lemma constructionImage (ambient : Monoidal.Expected.ambient.{u})
    (reflection : Monoidal.Expected.reflection.{u}) {A B : Vertex SM.{u}}
    {T : Vertex (Ob A.val)} {i : Edge A B} (c : Construction T i) :
    let f := i.map inc
    Invertible (unname (Ambient.δ 0 f.edge))
      (Inverse.image f.edge ((eqToHom (congrArg Ob f.src_eq).symm).app _ T)) := by
  have h := constructionInverts ambient reflection c
  obtain ⟨i,rfl,rfl⟩ := i
  exact h

theorem constructRestriction (ambient : Monoidal.Expected.ambient.{u})
    (reflection : Monoidal.Expected.reflection.{u}) (free : Monoidal.Expected.free.{u})
    (A : Vertex SM.{u}) (T : Vertex (Ob A.val)) :
    ∃ (B : Vertex SM.{u}) (i : Edge A B), Construction T i ∧
      let f := i.map inc
      let t := (eqToHom (congrArg Ob f.src_eq).symm).app _ T
      ∀ G : Vertex Ambient.{u},
        ∃ p : mappingSpace (Ambient.δ 0 f.edge) G ⟶ (invertiblePart _ G t).toSSet,
          Relations.Restriction f.edge G (p ≫ (invertiblePart _ G t).ι) := by
  obtain ⟨B,i,c⟩ := constructInverse ambient reflection free A T
  exact ⟨B,i,c,restrictionFactors ambient _ _ (constructionImage ambient reflection c)⟩

namespace Enlargement
open GeoVolumeTwo.MotYonedaFree Pointwise
variable {A B : SSet.{u}}

lemma quasiLift (A : SSet.{u}) [A.Quasicategory] : (raise.{u,v}.obj A).Quasicategory := by
  constructor
  intro n i p h k
  let q : (Λ[n+2,i] : SSet.{u}) ⟶ A :=
    { app m := ↾fun x => (p.app m ⟨⟨x.val.down⟩,x.property⟩).down
      naturality := by
        intro m l a
        apply ConcreteCategory.hom_ext; intro x
        exact congrArg ULift.down (NatTrans.naturality_apply p a ⟨⟨x.val.down⟩,x.property⟩) }
  obtain ⟨t,w⟩ := Quasicategory.hornFilling h k q
  let r : Δ[n+2] ⟶ raise.{u,v}.obj A :=
    { app m := ↾fun x => ⟨t.app m ⟨x.down⟩⟩
      naturality := by
        intro m l a
        apply ConcreteCategory.hom_ext; intro x
        exact congrArg ULift.up (NatTrans.naturality_apply t a ⟨x.down⟩) }
  refine ⟨r,?_⟩
  ext m x
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app w m) ⟨⟨x.val.down⟩,x.property⟩
  exact congrArg ULift.up h₁

def liftFamily {m : SimplexCategory} (f : Family m A B) :
    Family m (raise.{u,v}.obj A) (raise.{u,v}.obj B) where
  app n := ↾fun x => ⟨f.app n (⟨x.1.down⟩,x.2.down)⟩
  naturality := by
    intro n l a
    apply ConcreteCategory.hom_ext; intro x
    let y : (stdSimplex.obj m ⊗ A).obj n := (⟨x.1.down⟩,x.2.down)
    have h := ConcreteCategory.congr_hom (f.naturality a) y
    exact congrArg ULift.up h

lemma quasiPower (A : SSet.{u}) [A.Quasicategory] (k : ℕ) : (power A k).Quasicategory := by
  constructor
  intro n i p h l
  choose t w using fun j : Fin k => Quasicategory.hornFilling h l (p ≫ piMap A j)
  let f : Δ[n+2] ⟶ power A k :=
    { app m := ↾fun x j => (t j).app m x
      naturality := by
        intro m b a
        apply ConcreteCategory.hom_ext; intro x
        funext j
        exact NatTrans.naturality_apply (t j) a x }
  exact ⟨f,tupleExt (fun j => w j)⟩

def powerIso (A : SSet.{u}) (k : ℕ) :
    raise.{u,v}.obj (power A k) ≅ power (raise.{u,v}.obj A) k where
  hom := { app _ := ↾fun x j => ⟨x.down j⟩
           naturality _ _ _ := rfl }
  inv := { app _ := ↾fun x => ⟨fun j => (x j).down⟩
           naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma postIso {C : SSet.{u}} {p : A ⟶ B} (hp : CategoricalEquivalence p) (e : B ≅ C) :
    CategoricalEquivalence (p ≫ e.hom) := by
  obtain ⟨q,l,r⟩ := hp
  refine ⟨e.inv ≫ q,?_,?_⟩
  · simpa using l
  · simpa [Category.assoc] using neWhisker e.inv e.hom r

open SSet.HomotopyCategory GeoVolumeTwo.MotYonedaFree.Transport

lemma liftGood [A.Quasicategory] {a : A _⦋1⦌} (ha : Good a) :
    Good (C := raise.{u,v}.obj A) (ULift.up a) := by
  let e := Edge.mk' a
  have : IsIso (homMk e) := ha
  obtain ⟨b,hb⟩ := representative (inv (homMk e))
  apply (good_iff (raiseEdge.{u,v} e)).mpr
  exact ⟨homMk (raiseEdge b),
    (raiseComp e b (.id _) (by erw [hb,IsIso.hom_inv_id,homMk_id])).trans (homMk_id _),
    (raiseComp b e (.id _) (by erw [hb,IsIso.inv_hom_id,homMk_id])).trans (homMk_id _)⟩

def liftSimplex {n : SimplexCategory} (a : Categories.{u}.obj (op n)) :
    Categories.{max u v}.obj (op n) where
  ob i := ⟨raise.{u,v}.obj (a.ob i).val,by
    have := (a.ob i).property
    exact quasiLift _⟩
  act i j m s d := liftFamily.{u,v} (a.act i j m s d)
  inv i j m s d _ e x := by
    have := (a.ob j).property
    exact liftGood.{u,v} (A := (a.ob j).val)
      (a := (a.act i j m s d).app _ (stdSimplex.objEquiv.symm e,(a.ob i).val.σ 0 x.down))
      (a.inv i j m s d rfl e x.down)
  natural i j m s d l b k := by
    rw [a.natural i j m s d l b k]
    rfl
  unit i m s d h x := congrArg ULift.up (a.unit i m s d h x.down)
  comp i j k m s t r h g d w x := congrArg ULift.up (a.comp i j k m s t r h g d w x.down)

def liftDiagram (F : MonoidalDiagram.{u}) : MonoidalDiagram.{max u v} where
  app n := ↾fun a => liftSimplex.{u,v} (F.app n (a ⋙ changeArity))
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext; intro a
    exact congrArg liftSimplex.{u,v} (NatTrans.naturality_apply F f (a ⋙ changeArity))

def liftPrism (p : nerve PointedArity.{u+1} ⊗ Δ[1] ⟶ Categories.{u}) :
    nerve PointedArity.{max u v + 1} ⊗ Δ[1] ⟶ Categories.{max u v} where
  app n := ↾fun a => liftSimplex.{u,v} (p.app n (a.1 ⋙ changeArity,⟨a.2.down⟩))
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext; intro a
    let y : (nerve PointedArity.{u+1} ⊗ Δ[1]).obj n := (a.1 ⋙ changeArity,⟨a.2.down⟩)
    exact congrArg liftSimplex.{u,v} (ConcreteCategory.congr_hom (p.naturality f) y)

def liftArrow (i : Ambient.{u} _⦋1⦌) : Ambient.{max u v} _⦋1⦌ :=
  SSet.yonedaEquiv (curry (liftPrism.{u,v} (uncurry (SSet.yonedaEquiv.symm i))))

theorem raisesArrow (i : Ambient.{u} _⦋1⦌) : Raises.{u,v} i (liftArrow.{u,v} i) := by
  intro n a t
  rw [liftArrow,Equiv.symm_apply_apply,uncurry_curry]
  exact ⟨fun _ => rfl,fun _ _ _ _ _ _ => rfl⟩

lemma slice (p : Δ[1] ⟶ Mapping A B) (k : Fin 2) :
    unname ((Mapping A B).δ k (SSet.yonedaEquiv p)) =
      (ρ_ A).inv ≫ (A ◁ (SSet.const (X := 𝟙_ SSet) (stdSimplex.obj₀Equiv.symm k.rev))) ≫
        uncurry p := by
  have h := congrArg SSet.yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm
    (SSet.yonedaEquiv p) k)
  rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply] at h
  have e : stdSimplex.δ k = SSet.const (stdSimplex.obj₀Equiv.symm k.rev) := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact stdSimplex.δ_zero_eq_const
    · exact stdSimplex.δ_one_eq_const
  rw [e,const_comp,yonedaEquiv_const] at h
  rw [← h,unname,← const_comp,uncurry_natural_left]

lemma liftFace (i : Ambient.{u} _⦋1⦌) (k : Fin 2) :
    unname (Ambient.δ k (liftArrow.{u,v} i)) = liftDiagram.{u,v} (unname (Ambient.δ k i)) := by
  have h := slice (SSet.yonedaEquiv.symm i) k
  rw [Equiv.apply_symm_apply] at h
  rw [liftArrow,slice,uncurry_curry,h]
  rfl

lemma liftValue (F : MonoidalDiagram.{u}) (n : ℕ) :
    value (liftDiagram.{u,v} F) n = raise.{u,v}.obj (value F n) := rfl

lemma liftedEdge (e : CatEdge.{u}) :
    edgeFunctor (liftSimplex.{u,v} (n := ⦋1⦌) e) = raise.{u,v}.map (edgeFunctor e) := by
  ext m x
  exact (edgeRun _ m.unop x).trans (congrArg ULift.up (edgeRun e m.unop x.down).symm)

lemma castLift {A' B' : SSet.{u}} (f : A ⟶ B) (s : A = A') (t : B = B') :
    eqToHom (congrArg raise.{u,v}.obj s).symm ≫ raise.{u,v}.map f ≫
      eqToHom (congrArg raise.{u,v}.obj t) =
      raise.{u,v}.map (eqToHom s.symm ≫ f ≫ eqToHom t) := by
  subst A' B'
  simp

lemma liftAction (F : MonoidalDiagram.{u}) {n m : ℕ} (p : Ar n m) :
    act (liftDiagram.{u,v} F) p = raise.{u,v}.map (act F p) := by
  let a := nerve.edgeMk (x := (⟨n⟩ : PointedArity.{u+1})) (y := ⟨m⟩) p
  let b := nerve.edgeMk (x := (⟨n⟩ : PointedArity.{max u v + 1})) (y := ⟨m⟩) p
  have h : b.edge ⋙ changeArity = a.edge := ComposableArrows.ext₁ rfl rfl (by
    erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl)
  have w : (b.map (liftDiagram.{u,v} F)).edge =
      liftSimplex.{u,v} (n := ⦋1⦌) (a.map F).edge :=
    congrArg liftSimplex.{u,v} (congrArg (F.app _) h)
  let s := congrArg underlying (a.map F).src_eq
  let t := congrArg underlying (a.map F).tgt_eq
  refine (catActEq _ _ w (congrArg raise.{u,v}.obj s) (congrArg raise.{u,v}.obj t)).trans ?_
  erw [liftedEdge.{u,v} (a.map F).edge]
  exact castLift (edgeFunctor (a.map F).edge) s t

lemma liftProjection (F : MonoidalDiagram.{u}) (n : ℕ) (j : Fin n) :
    projection (liftDiagram.{u,v} F) n j = raise.{u,v}.map (projection F n j) :=
  liftAction F (pick j)

lemma liftSegalMap (F : MonoidalDiagram.{u}) (n : ℕ) :
    segalMap (liftDiagram.{u,v} F) n =
      raise.{u,v}.map (segalMap F n) ≫ (powerIso.{u,v} (value F 1) n).hom := by
  apply tupleExt
  intro j
  exact liftProjection F n j

lemma liftSegal {i : Ambient.{u} _⦋1⦌} (k : Fin 2) (h : Segal (Ambient.δ k i)) :
    Segal (Ambient.δ k (liftArrow.{u,v} i)) := by
  intro n
  rw [liftFace,liftSegalMap]
  let F := unname (Ambient.δ k i)
  have Q (l : ℕ) : (value F l).Quasicategory :=
    ((F.app (op ⦋0⦌) (nerveEquiv.symm (⟨l⟩ : PointedArity.{u+1}))).ob 0).property
  have := quasiPower (value F 1) n
  exact postIso (raiseCategorical.{u,v} (h n)) _

lemma liftOb (i : Ambient.{u} _⦋1⦌) (k : Fin 2) :
    raise.{u,v}.obj (Ob (Ambient.δ k i)) = Ob (Ambient.δ k (liftArrow.{u,v} i)) := by
  unfold Ob
  rw [liftFace,liftValue]

theorem liftStrong {i : Ambient.{u} _⦋1⦌}
    (h : Segal (Ambient.δ 1 i)) (k : Segal (Ambient.δ 0 i)) :
    ∃ j : Ambient.{max u v} _⦋1⦌, Raises.{u,v} i j ∧ Segal (Ambient.δ 1 j) ∧
      Segal (Ambient.δ 0 j) ∧ raise.{u,v}.obj (Ob (Ambient.δ 1 i)) = Ob (Ambient.δ 1 j) :=
  ⟨liftArrow i,raisesArrow i,liftSegal 1 h,liftSegal 0 k,liftOb i 1⟩

lemma liftInvertible (F : MonoidalDiagram.{u}) {x : Vertex (value F 1)}
    (h : Invertible F x) : Invertible (liftDiagram.{u,v} F) (ULift.up x) := by
  have : (value F 1).Quasicategory :=
    ((F.app (op ⦋0⦌) (nerveEquiv.symm (⟨1⟩ : PointedArity.{u+1}))).ob 0).property
  obtain ⟨y,e,⟨z,hz⟩,w,l,r,t⟩ := h
  refine ⟨ULift.up y,ULift.up e,⟨ULift.up z,?_⟩,ULift.up w,?_,?_,?_⟩
  · have a : unitMap (liftDiagram.{u,v} F) = raise.{u,v}.map (unitMap F) :=
      liftAction F (n := 0) (m := 1) (fun _ => none)
    rw [a]
    exact raiseIso.{u,v} hz
  · rw [liftProjection]
    exact raiseIso.{u,v} l
  · rw [liftProjection]
    exact raiseIso.{u,v} r
  · have a : Monoidal.fold (liftDiagram.{u,v} F) = raise.{u,v}.map (Monoidal.fold F) :=
      liftAction F (total 2)
    rw [a]
    exact raiseIso.{u,v} t

lemma evalPrism (i : Ambient.{u} _⦋1⦌) :
    ev.app _ i = (uncurry (SSet.yonedaEquiv.symm i)).app (op ⦋1⦌)
      ((SSet.const (X := Δ[1]) (Y := nerve PointedArity.{u+1})
        (nerveEquiv.symm ⟨1⟩)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  have h := uncurry_natural_left (SSet.yonedaEquiv.symm i) (𝟙 Ambient.{u})
  rw [Category.comp_id] at h
  rw [h]
  have w : (SSet.yonedaEquiv.symm i).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = i :=
    SSet.yonedaEquiv.apply_symm_apply i
  change _ = (uncurry (𝟙 Ambient.{u})).app _ (_, (SSet.yonedaEquiv.symm i).app _
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  rw [w]
  rfl

lemma liftEval (i : Ambient.{u} _⦋1⦌) :
    ev.app _ (liftArrow.{u,v} i) = liftSimplex.{u,v} (n := ⦋1⦌) (ev.app _ i) := by
  rw [evalPrism,evalPrism,liftArrow,Equiv.symm_apply_apply,uncurry_curry]
  rfl

lemma edgeTransport (e : CatEdge.{u}) (s : (e.ob 0).val = A) (t : (e.ob 1).val = B)
    {X Y : SSet.{max u v}} (f : CatEdge.{max u v}) (h : f = liftSimplex.{u,v} (n := ⦋1⦌) e)
    (l : (f.ob 0).val = X) (r : (f.ob 1).val = Y)
    (a : raise.{u,v}.obj A = X) (b : raise.{u,v}.obj B = Y) (x : Vertex A) :
    (eqToHom l.symm ≫ edgeFunctor f ≫ eqToHom r).app _
        ((eqToHom a).app _ (ULift.up x)) =
      (eqToHom b).app _ (ULift.up ((eqToHom s.symm ≫ edgeFunctor e ≫ eqToHom t).app _ x)) := by
  subst X Y f A B
  erw [liftedEdge.{u,v} e]
  rfl

lemma liftImage (i : Ambient.{u} _⦋1⦌) (T : Vertex (Ob (Ambient.δ 1 i))) :
    Inverse.image (liftArrow.{u,v} i) ((eqToHom (liftOb.{u,v} i 1)).app _ (ULift.up T)) =
      (eqToHom (liftOb.{u,v} i 0)).app _ (ULift.up (Inverse.image i T)) := by
  let e := (Edge.mk' i).map ev
  let f := (Edge.mk' (liftArrow.{u,v} i)).map ev
  exact edgeTransport e.edge ((congrArg underlying e.src_eq).trans (obEq _).symm)
    ((congrArg underlying e.tgt_eq).trans (obEq _).symm)
    f.edge (liftEval i) ((congrArg underlying f.src_eq).trans (obEq _).symm)
    ((congrArg underlying f.tgt_eq).trans (obEq _).symm) (liftOb i 1) (liftOb i 0) T

lemma diagramTransport {F G : MonoidalDiagram.{u}} (e : F = G) (a : value F 1 = value G 1)
    {x : Vertex (value F 1)} (h : Invertible F x) :
    Invertible G ((eqToHom a).app _ x) := by
  subst G
  exact h

lemma liftInverts (i : Ambient.{u} _⦋1⦌) (T : Vertex (Ob (Ambient.δ 1 i)))
    (h : Invertible (unname (Ambient.δ 0 i)) (Inverse.image i T)) :
    Invertible (unname (Ambient.δ 0 (liftArrow.{u,v} i)))
      (Inverse.image (liftArrow.{u,v} i) ((eqToHom (liftOb.{u,v} i 1)).app _ (ULift.up T))) := by
  rw [liftImage]
  exact diagramTransport (liftFace i 0).symm (liftOb i 0) (liftInvertible _ h)

/-- The restriction part of the universal property, with the same full subspace. -/
def HasRestriction (i : Ambient.{u} _⦋1⦌) (T : Vertex (Ob (Ambient.δ 1 i))) : Prop :=
  ∀ G : Vertex Ambient.{u},
    ∃ p : mappingSpace (Ambient.δ 0 i) G ⟶ (invertiblePart _ G T).toSSet,
      Relations.Restriction i G (p ≫ (invertiblePart _ G T).ι)

theorem constructBoth (ambient : Monoidal.Expected.ambient.{u})
    (large : Monoidal.Expected.ambient.{max u v})
    (reflection : Monoidal.Expected.reflection.{u}) (free : Monoidal.Expected.free.{u})
    (A : Vertex SM.{u}) (T : Vertex (Ob A.val)) :
    ∃ (B : Vertex SM.{u}) (i : Edge A B), Construction T i ∧
      let f := i.map inc
      HasRestriction f.edge ((eqToHom (congrArg Ob f.src_eq).symm).app _ T) ∧
      ∃ j : Ambient.{max u v} _⦋1⦌, Raises.{u,v} f.edge j ∧
        Segal (Ambient.δ 1 j) ∧ Segal (Ambient.δ 0 j) ∧
        ∃ h : raise.{u,v}.obj (Ob A.val) = Ob (Ambient.δ 1 j),
          HasRestriction j ((eqToHom h).app _ (ULift.up T)) := by
  obtain ⟨B,i,c⟩ := constructInverse ambient reflection free A T
  have hi := constructionImage ambient reflection c
  obtain ⟨i,rfl,rfl⟩ := i
  let f := inc.app _ i
  have s : Segal (Ambient.δ 1 f) := segalVertex (SM.δ 1 i)
  have t : Segal (Ambient.δ 0 f) := segalVertex (SM.δ 0 i)
  exact ⟨_,_,c,restrictionFactors ambient _ _ hi,liftArrow f,raisesArrow f,
    liftSegal 1 s,liftSegal 0 t,liftOb f 1,restrictionFactors large _ _ (liftInverts f T hi)⟩

end Enlargement

open Enlargement

/-- The extension fibers are taken over the unrestricted mapping space.
The fiber criterion applies to the factor through the full subspace. -/
theorem universalOfExtensions (ambient : Monoidal.Expected.ambient.{u})
    {i : Ambient.{u} _⦋1⦌} {T : Vertex (Ob (Ambient.δ 1 i))}
    (restriction : HasRestriction i T) (extensions : Extensions i T) :
    Inverse.Universal i T := by
  intro G hG
  obtain ⟨p,hp⟩ := restriction G
  have : Ambient.{u}.Quasicategory := ambient.1.choose_spec.1
  have := mappingKan (Ambient.δ 0 i) G
  have := mappingKan (Ambient.δ 1 i) G
  exact ⟨p,hp,MotInverseFiberTest.fiberTest (InvertsAt (G := G) T) p (extensions G hG _ hp)⟩

/-- Use the small extension theorem on the constructed pushout, and
transfer its fibers along the lift of that same coherent arrow. -/
theorem inversion_conditional (small : Inverse.Expected.smallExtensions.{u})
    (large : Inverse.Expected.largeExtensions.{u,v}) : Inverse.Expected.inversion.{u,v} := by
  intro A T
  have ambient := MotMonoidal.ambient.{u}
  have larger := MotMonoidal.ambient.{max u v}
  have reflection := MotMonoidal.reflection.{u}
  obtain ⟨B,i,c,r,j,hj,s,t,e,R⟩ := constructBoth.{u,v} ambient larger reflection MotMonoidal.free A T
  have extensions := small ambient.1.choose_spec.1 (monoidalColimits reflection).1
    choices_conditional T i c
  obtain ⟨i,rfl,rfl⟩ := i
  let f := inc.app _ i
  have src : Segal (Ambient.δ 1 f) := segalVertex (SM.δ 1 i)
  have tgt : Segal (Ambient.δ 0 f) := segalVertex (SM.δ 0 i)
  have lifted := large f src tgt T extensions j hj s t e
  exact ⟨_,_,c,universalOfExtensions ambient r extensions,j,hj,s,t,e,
    universalOfExtensions larger R lifted⟩

end GeoVolumeTwo.MotInverse

end

universe v8_closure_97dbf65d3dacfbba_u0 v8_closure_97dbf65d3dacfbba_u1
theorem _root_.«GeoVolumeTwo».«MotInverse».«choices» : _root_.«GeoVolumeTwo».«Mot».«Inverse».«Expected».«choices».{v8_closure_97dbf65d3dacfbba_u0} :=
  @_root_.«GeoVolumeTwo».«MotInverse».«choices_conditional».{v8_closure_97dbf65d3dacfbba_u0}
theorem _root_.«GeoVolumeTwo».«MotInverse».«inversion» : _root_.«GeoVolumeTwo».«Mot».«Inverse».«Expected».«inversion».{v8_closure_97dbf65d3dacfbba_u0, v8_closure_97dbf65d3dacfbba_u1} :=
  @_root_.«GeoVolumeTwo».«MotInverse».«inversion_conditional».{v8_closure_97dbf65d3dacfbba_u0, v8_closure_97dbf65d3dacfbba_u1} (@_root_.«GeoVolumeTwo».«MotInverseSmallExtensions».«smallExtensions».{v8_closure_97dbf65d3dacfbba_u0}) (@_root_.«GeoVolumeTwo».«MotInverseLargeExtensions».«largeExtensions».{v8_closure_97dbf65d3dacfbba_u0, v8_closure_97dbf65d3dacfbba_u1})
