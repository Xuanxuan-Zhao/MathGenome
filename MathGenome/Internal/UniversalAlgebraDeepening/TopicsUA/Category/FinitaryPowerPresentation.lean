import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.FinitaryPowerPresentation
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryArityNerve
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryMonadToTheory
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FiniteKleisliLawvereTheory
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Yoneda

open CategoryTheory CategoryTheory.Limits Opposite UniversalAlgebra ConcreteCategory
open UniversalAlgebra.FiniteKleisliLawvereTheory

universe w v u v₁ u₁

namespace TopicsUA.FinitaryPowerPresentation

attribute [local instance] Cardinal.fact_isRegular_aleph0

abbrev finiteSets := @Specs.TopicsUA.FinitaryPowerPresentation.finiteSets
abbrev setPower := @Specs.TopicsUA.FinitaryPowerPresentation.setPower
abbrev PreservesPowers := @Specs.TopicsUA.FinitaryPowerPresentation.PreservesPowers

private def finiteSetsFullyFaithful : Functor.FullyFaithful finiteSets.{w} where
  preimage f := fun i => (f (ULift.up i)).down
  map_preimage f := by
    apply ConcreteCategory.hom_ext
    intro i
    cases i
    rfl
  preimage_map _ := rfl

private theorem finiteSetsPresentable (n : FinSetSkeleton) :
    isCardinalPresentable (Type w) Cardinal.aleph0.{w} (finiteSets.{w}.obj n) := by
  change IsCardinalPresentable (Arity n.arity) Cardinal.aleph0.{w}
  rw [AritySkeleton.typesIsCardinalPresentableIff]
  exact Cardinal.mk_lt_aleph0_iff.mpr inferInstance

private theorem finiteSetSkeletonSkeletal : Skeletal FinSetSkeleton := by
  rintro ⟨m⟩ ⟨n⟩ ⟨e⟩
  let f : Fin m ≃ Fin n :=
    ⟨e.hom, e.inv, congrFun e.hom_inv_id, congrFun e.inv_hom_id⟩
  exact congrArg FinSetSkeleton.mk (by simpa using Fintype.card_congr f)

theorem finiteAritySkeleton : Specs.TopicsUA.FinitaryPowerPresentation.finiteAritySkeleton.{w} := by
  let P := isCardinalPresentable (Type w) Cardinal.aleph0.{w}
  let i : FinSetSkeleton ⥤ P.FullSubcategory :=
    P.lift finiteSets finiteSetsPresentable
  let : i.Full := ⟨fun f => ⟨finiteSetsFullyFaithful.preimage f.hom,
    ObjectProperty.hom_ext _ (finiteSetsFullyFaithful.map_preimage f.hom)⟩⟩
  let : i.Faithful := ⟨fun h => finiteSetsFullyFaithful.map_injective
    (congrArg (fun f => f.hom) h)⟩
  let : i.EssSurj := ⟨fun X => by
    have hX : Finite X.obj := Cardinal.mk_lt_aleph0_iff.mp
      ((AritySkeleton.typesIsCardinalPresentableIff Cardinal.aleph0 X.obj).mp X.property)
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.obj
    let e' : finiteSets.{w}.obj ⟨n⟩ ≅ X.obj := ((Equiv.ulift : Arity n ≃ Fin n).trans e.symm).toIso
    exact ⟨⟨n⟩, ⟨P.ι.preimageIso e'⟩⟩⟩
  have : i.IsEquivalence := {}
  let s := AritySkeleton.equivalence (Type w) Cardinal.aleph0
  let e := i.asEquivalence.trans s.symm
  refine ⟨e, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · intro X Y h
    exact finiteSetSkeletonSkeletal ⟨e.functor.preimageIso (eqToIso h)⟩
  · intro X
    exact ⟨e.inverse.obj X, (AritySkeleton.isSkeleton (Type w) Cardinal.aleph0).skel
      ⟨e.counitIso.app X⟩⟩
  · change (i ⋙ s.inverse) ⋙ s.functor ⋙ P.ι ≅ i ⋙ P.ι
    exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft i s.counitIso ≪≫ Functor.rightUnitor i) P.ι

private theorem finiteSetsPreservesColimits (J : Type u) [SmallCategory J] [FinCategory J] :
    PreservesColimitsOfShape J finiteSets.{w} := by
  obtain ⟨e, _, ⟨he⟩⟩ := finiteAritySkeleton.{w}
  have := AritySkeleton.preservesColimitsOfShape (Type w) Cardinal.aleph0 J
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact preservesColimitsOfShape_of_natIso he

private theorem arityLimitsIff {C : Type u} [Category.{v} C]
    {D : Type u₁} [Category.{v₁} D] (F : C ⥤ D) :
    PreservesArityLimits Cardinal.aleph0.{w} F ↔ PreservesFiniteLimits F := by
  constructor
  · intro h
    exact ⟨fun J _ _ => h.of_hasCardinalLT J ((hasCardinalLT_aleph0_iff _).2 inferInstance)⟩
  · intro h J _ hJ
    let : FinCategory J := ((Arrow.finite_iff J).mp ((hasCardinalLT_aleph0_iff _).1 hJ)).some
    infer_instance

private theorem powersOfArityLimits {C : Type u} [Category.{v} C]
    (F : FinSetSkeletonᵒᵖ ⥤ C) (hF : PreservesArityLimits Cardinal.aleph0.{w} F) :
    PreservesPowers F := by
  let := (arityLimitsIff F).mp hF
  intro n
  exact ⟨isLimitOfPreserves F (FinSetSkeleton.powerFanIsLimit n)⟩

private def point {n : FinSetSkeletonᵒᵖ} (i : Fin n.unop.arity) :
    n ⟶ op (FinSetSkeleton.mk 1) :=
  FinSetSkeleton.reverseMap (fun _ => i)

private theorem point_naturality {m n : FinSetSkeletonᵒᵖ} (f : m ⟶ n) (i : Fin n.unop.arity) :
    f ≫ point i = point (f.unop i) := rfl

private theorem coordinatesBijective (F : FinSetSkeletonᵒᵖ ⥤ Type w)
    (h : PreservesPowers F) (n : FinSetSkeletonᵒᵖ) :
    Function.Bijective (fun (x : F.obj n) (i : Fin n.unop.arity) => F.map (point i) x) := by
  have hn := h n.unop.arity
  rw [Types.isLimit_iff] at hn
  have hex (a : Fin n.unop.arity → F.obj (op (FinSetSkeleton.mk 1))) :=
    hn (fun i => a i.as) (by
      intro i j f
      have e : i = j := Discrete.ext (Discrete.eq_of_hom f)
      subst j
      rw [Subsingleton.elim f (𝟙 i)]
      exact congr_hom (CategoryTheory.Functor.map_id ((Discrete.functor
        (fun _ : Fin n.unop.arity => op (FinSetSkeleton.mk 1))) ⋙ F) i) (a i.as))
  constructor
  · intro x y hxy
    obtain ⟨z, _, hz⟩ := hex (fun i => F.map (point i) x)
    exact (hz x (fun _ => rfl)).trans (hz y (fun i => (congrFun hxy i.as).symm)).symm
  · intro a
    obtain ⟨x, hx, _⟩ := hex a
    exact ⟨x, funext fun i => hx (Discrete.mk i)⟩

private noncomputable def coordinatesIso (F : FinSetSkeletonᵒᵖ ⥤ Type w)
    (h : PreservesPowers F) : F ≅ setPower (F.obj (op (FinSetSkeleton.mk 1))) :=
  NatIso.ofComponents
    (fun n => (Equiv.ofBijective _ (coordinatesBijective F h n)).toIso)
    (fun f => by
      apply ConcreteCategory.hom_ext
      intro x
      funext i
      change F.map (point i) (F.map f x) = F.map (point (f.unop i)) x
      exact (congr_hom (F.map_comp f (point i)) x).symm.trans
        (congr_hom (congrArg F.map (point_naturality f i)) x))

theorem coordinateComparison : Specs.TopicsUA.FinitaryPowerPresentation.coordinateComparison.{w} :=
  fun F h => ⟨coordinatesIso F h, fun _ _ => rfl⟩

private def setPowerIso (X : Type w) : finiteSets.{w}.op ⋙ yoneda.obj X ≅ setPower X :=
  NatIso.ofComponents (fun _ => (componentsEquiv (X := X)).symm.toIso)
    (fun _ => rfl)

theorem coordinatePreservesLimits :
    Specs.TopicsUA.FinitaryPowerPresentation.coordinatePreservesLimits.{w} := by
  intro F
  refine ⟨fun h J _ hJ => ?_, powersOfArityLimits F⟩
  let : FinCategory Jᵒᵖ := ((Arrow.finite_iff Jᵒᵖ).mp
    ((hasCardinalLT_aleph0_iff _).mp ((hasCardinalLT_arrow_op_iff J _).mpr hJ))).some
  have := finiteSetsPreservesColimits.{w} Jᵒᵖ
  have := preservesLimitsOfShape_op J finiteSets.{w}
  have : PreservesLimitsOfShape J (finiteSets.{w}.op ⋙ yoneda.obj
      (F.obj (op (FinSetSkeleton.mk 1)))) := inferInstance
  exact preservesLimitsOfShape_of_natIso
    (setPowerIso _ ≪≫ (coordinatesIso F h).symm)

theorem colimitCriterion : Specs.TopicsUA.FinitaryPowerPresentation.colimitCriterion.{w, v, u} := by
  intro B _ j
  constructor
  · intro h
    apply powersOfArityLimits.{w, v, u} j.op
    intro J _ hJ
    have := h Jᵒᵖ ((hasCardinalLT_arrow_op_iff J _).mpr hJ)
    exact preservesLimitsOfShape_op J j
  · intro h J _ hJ
    have : PreservesLimitsOfShape Jᵒᵖ j.op := by
      constructor
      intro K
      constructor
      intro c hc
      refine ⟨yonedaJointlyReflectsLimits _ _ (fun b => ?_)⟩
      let F := j.op ⋙ yoneda.obj b
      have hF : PreservesPowers F := fun n =>
        ⟨isLimitOfPreserves (yoneda.obj b) (h n).some⟩
      have hFlim := (coordinatePreservesLimits.{v} F).mp hF
      have : PreservesLimitsOfShape Jᵒᵖ F := PreservesArityLimits.of_hasCardinalLT hFlim Jᵒᵖ
        ((hasCardinalLT_aleph0_iff _).2 (@Finite.of_equiv _ _ ((hasCardinalLT_aleph0_iff _).mp hJ) (Arrow.opEquiv J).symm))
      exact isLimitOfPreserves F hc
    exact preservesColimitsOfShape_of_op J j


private theorem preservesFiniteProductsOfRestriction
    {B : Type u} [Category.{v} B] (F : FinSetSkeletonᵒᵖ ⥤ B)
    (hF : Function.Surjective F.obj) [PreservesFiniteProducts F]
    (M : B ⥤ Type w) [PreservesFiniteProducts (F ⋙ M)] :
    PreservesFiniteProducts M := by
  constructor
  intro n
  have h (b : Fin n → B) : PreservesLimit (Discrete.functor b) M := by
    let a : Fin n → FinSetSkeletonᵒᵖ := fun i => (hF (b i)).choose
    let e := Fintype.equivFin (Σ i : Fin n, Fin (a i).unop.arity)
    have hc := FinSetSkeleton.sumFanIsLimit a e
    let i : Discrete.functor a ⋙ F ≅ Discrete.functor b :=
      Discrete.natIso (fun x => eqToIso (hF (b x.as)).choose_spec)
    have := preservesLimit_of_preserves_limit_cone (isLimitOfPreserves F hc)
      (isLimitOfPreserves (F ⋙ M) hc)
    exact preservesLimit_of_iso_diagram M i
  exact preservesLimitsOfShape_of_discrete M

theorem modelCriterion : Specs.TopicsUA.FinitaryPowerPresentation.modelCriterion.{w, v, u} := by
  intro B _ j hj hJ M
  have hp : PreservesPowers j.op := (colimitCriterion.{w} j).mp hJ
  have hl : PreservesArityLimits Cardinal.aleph0.{w} j.op := by
    intro J _ hJ'
    have := hJ Jᵒᵖ ((hasCardinalLT_arrow_op_iff J _).mpr hJ')
    exact preservesLimitsOfShape_op J j
  have := (arityLimitsIff _).mp hl
  refine ⟨(coordinatePreservesLimits.{w} _).symm, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := (arityLimitsIff _).mp h
    exact preservesFiniteProductsOfRestriction j.op (fun b => by
      obtain ⟨a, ha⟩ := hj.surjective b.unop
      exact ⟨op a, congrArg op ha⟩) M
  · apply (coordinatePreservesLimits.{w} _).mp
    exact fun n => ⟨isLimitOfPreserves M (hp n).some⟩

open private fanBijectiveOfIsLimit isLimitMapFanEquiv from
  MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LawvereTheory

theorem lawverePresentation :
    Specs.TopicsUA.FinitaryPowerPresentation.lawverePresentation.{w, v, u} := by
  intro B _ j hj hJ
  let D : LawvereTheoryData.{v} :=
    { Hom n m := op (j.obj ⟨n⟩) ⟶ op (j.obj ⟨m⟩)
      id _ := 𝟙 _
      comp f g := f ≫ g
      id_comp _ := Category.id_comp _
      comp_id _ := Category.comp_id _
      assoc _ _ _ := Category.assoc _ _ _
      pure f := j.op.map (FinSetSkeleton.reverseMap f)
      pure_id n := j.op.map_id (op (FinSetSkeleton.mk n))
      pure_comp f g := j.op.map_comp (FinSetSkeleton.reverseMap f) (FinSetSkeleton.reverseMap g) }
  let F : D.Obj ⥤ Bᵒᵖ := { obj X := op (j.obj ⟨X.arity⟩), map f := f }
  have hF : F.IsIso :=
    { bijective_obj := by
        change Function.Bijective (fun X : D.Obj => op (j.obj ⟨X.arity⟩))
        constructor
        · intro X Y h
          exact congrArg (fun x : FinSetSkeleton => (⟨x.arity⟩ : D.Obj))
            (hj.injective (congrArg unop h))
        · intro b
          obtain ⟨a, ha⟩ := hj.surjective b.unop
          exact ⟨⟨a.arity⟩, congrArg op ha⟩
      full := ⟨fun f => ⟨f, rfl⟩⟩
      faithful := ⟨fun h => h⟩ }
  have hcomm : D.J ⋙ F = j.op := rfl
  have hpow : PreservesPowers j.op := (colimitCriterion.{w} j).mp hJ
  have hb (n m : Nat) : Function.Bijective (D.components n m) := by
    have hc : IsLimit ((D.J ⋙ F).mapCone (FinSetSkeleton.powerFan m)) :=
      hcomm.symm ▸ (hpow m).some
    exact fanBijectiveOfIsLimit
      ((isLimitMapFanEquiv D.J (FinSetSkeleton.powerFan m))
        (isLimitOfReflects F hc)) (D.obj n)
  let L : LawvereTheory.{v} := ⟨D, hb⟩
  exact ⟨L, F.asIsomorphism, hcomm⟩

theorem chosenTheoryPresentation :
    Specs.TopicsUA.FinitaryPowerPresentation.chosenTheoryPresentation.{w, v} := by
  intro T
  obtain ⟨a, ha, hi⟩ := finiteAritySkeleton.{w}
  let j := a.functor ⋙ T.j
  have hj : PreservesArityColimits Cardinal.aleph0.{w} j := by
    intro J _ hJ
    have := T.preserves J hJ
    infer_instance
  obtain ⟨L, e, h⟩ := lawverePresentation.{w} j (T.bijective.comp ha) hj
  exact ⟨a, L, e, ha, hi, h⟩

theorem lawvereColimitCriterion :
    Specs.TopicsUA.FinitaryPowerPresentation.lawvereColimitCriterion.{w, v} := by
  intro L
  constructor
  · exact ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg
      (fun x : L.Objᵒᵖ => FinSetSkeleton.mk x.unop.arity) h,
      fun x => ⟨⟨x.unop.arity⟩, rfl⟩⟩
  · apply (colimitCriterion.{w} L.J.rightOp).mpr
    intro n
    let e : L.J ≅ L.J.rightOp.op ⋙ unopUnop _ := Iso.refl _
    have : PreservesLimit (Discrete.functor (fun _ : Fin n => op (FinSetSkeleton.mk 1)))
        (L.J.rightOp.op ⋙ unopUnop _) := preservesLimit_of_natIso _ e
    exact ⟨isLimitOfReflects (unopUnop _) (isLimitOfPreserves
      (L.J.rightOp.op ⋙ unopUnop _) (FinSetSkeleton.powerFanIsLimit n))⟩

theorem lawvereZero : Specs.TopicsUA.FinitaryPowerPresentation.lawvereZero.{w, v, u} := by
  intro B _ j h
  exact ⟨((isLimitEquivIsTerminalOfIsEmpty Bᵒᵖ _).toFun) ((colimitCriterion.{w} j).mp h 0).some⟩

theorem lawvereMorphisms :
    Specs.TopicsUA.FinitaryPowerPresentation.lawvereMorphisms.{v, u} := by
  intro B₁ _ B₂ _ j k L K e d he hd H
  change _ ↔ ∃! Q : L.Morphism K, Q.toFunctor = _
  rw [← LawvereTheory.Morphism.strictFunctor_iff]
  have h : L.J ⋙ (e.functor ⋙ H.op ⋙ d.inverse) = (j ⋙ H).op ⋙ d.inverse := by
    rw [← Functor.assoc, ← Functor.assoc, he]
    rfl
  rw [h]
  constructor
  · intro h
    rw [h, ← hd, Functor.assoc, ← d.unit_eq, Functor.comp_id]
  · intro h
    have hop : (j ⋙ H).op = k.op := by
      apply d.symm.comp_functor_injective
      change _ ⋙ d.inverse = _ ⋙ d.inverse
      exact h.trans (by rw [← hd, Functor.assoc, ← d.unit_eq, Functor.comp_id])
    exact congrArg Functor.unop hop


theorem lawvereModels : Specs.TopicsUA.FinitaryPowerPresentation.lawvereModels.{w, v, u} := by
  intro A _ a B _ j L e he
  let E := e.toEquivalence.congrLeft (E := Type w)
  let P := OrdinaryTheory.isModel Cardinal.aleph0.{w} j
  let Q := L.modelProperty.{v, w}
  have hQ (M : Bᵒᵖ ⥤ Type w) :
      Q (E.inverse.obj M) ↔ P M := by
    change PreservesFiniteProducts (e.functor ⋙ M) ↔
      PreservesArityLimits Cardinal.aleph0.{w} (j.op ⋙ M)
    let S := a.op
    let W := j.op ⋙ M
    have hcomm : L.J ⋙ (e.functor ⋙ M) = S.functor ⋙ W := by
      rw [← Functor.assoc, he]
      rfl
    constructor
    · intro h
      have hp : PreservesPowers (L.J ⋙ (e.functor ⋙ M)) := fun n =>
        ⟨isLimitOfPreserves _ (FinSetSkeleton.powerFanIsLimit n)⟩
      rw [hcomm] at hp
      have := (arityLimitsIff _).mp ((coordinatePreservesLimits.{w} _).mp hp)
      have : PreservesFiniteLimits (S.inverse ⋙ S.functor ⋙ W) := inferInstance
      exact (arityLimitsIff _).mpr (preservesFiniteLimits_of_natIso (S.invFunIdAssoc W))
    · intro h
      have := (arityLimitsIff _).mp h
      have : PreservesFiniteLimits (S.functor ⋙ W) := inferInstance
      rw [← hcomm] at this
      exact preservesFiniteProductsOfRestriction L.J
        (fun X => ⟨op (FinSetSkeleton.mk X.arity), rfl⟩) (e.functor ⋙ M)
  let F := Q.lift (P.ι ⋙ E.inverse) (fun M => (hQ M.obj).mpr M.property)
  have : F.EssSurj := ⟨fun M => by
    let N := E.functor.obj M.obj
    have hN : Q (E.inverse.obj N) := by
      change PreservesFiniteProducts (E.inverse.obj N)
      exact ⟨fun n => by
        have : PreservesFiniteProducts M.obj := M.property
        exact preservesLimitsOfShape_of_natIso (show M.obj ≅ E.inverse.obj N from E.unitIso.app M.obj)⟩
    exact ⟨⟨N, (hQ N).mp hN⟩, ⟨ObjectProperty.isoMk _ (E.unitIso.app M.obj).symm⟩⟩⟩
  have : F.IsEquivalence :=
    { full := inferInstance
      faithful := inferInstance }
  exact ⟨F.asEquivalence, rfl⟩

theorem finitaryMonadCriterion :
    Specs.TopicsUA.FinitaryPowerPresentation.finitaryMonadCriterion.{w} := by
  intro T
  constructor
  · intro h
    constructor
    intro J _ hJ
    have : IsCardinalFiltered J Cardinal.aleph0.{w} :=
      (isCardinalFiltered_aleph0_iff J).mpr hJ
    exact h.preservesColimitOfShape J
  · intro h
    constructor
    intro J _ hJ
    have : IsFiltered J := (isCardinalFiltered_aleph0_iff J).mp hJ
    have : PreservesFilteredColimits T.toFunctor := h
    exact PreservesFilteredColimitsOfSize.preserves_filtered_colimits (F := T.toFunctor) J

theorem finiteKleisliPresentation :
    Specs.TopicsUA.FinitaryPowerPresentation.finiteKleisliPresentation.{w} := by
  intro T
  refine ⟨(kleisliFunctor T).asIsomorphism, ?_, (fun _ => rfl), (fun _ => HEq.rfl)⟩
  apply Functor.hext (fun _ => rfl)
  intro X Y f
  apply heq_of_eq
  apply Quiver.Hom.unop_inj
  exact kleisliHomEquiv_pure T f.unop

open Specs.UniversalAlgebra.FinitaryMonadModelEquivalence (IsComparison)
open Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms (toTheoryHom)

theorem finiteKleisliSemantics :
    Specs.TopicsUA.FinitaryPowerPresentation.finiteKleisliSemantics.{w} := by
  intro T e he
  refine ⟨he.forward_overSet, ?_, ?_, ?_⟩
  · intro A n m f
    exact he.arrows A f
  · intro A B g n
    exact he.morphisms g n
  · intro U p A n m f x
    apply ConcreteCategory.hom_ext
    intro i
    change A.a (p.app A.A (T.map x (f i.down))) =
      A.a (U.map x (p.app (Arity n) (f i.down)))
    exact congrArg (fun y => A.a y) (congr_hom (p.toNatTrans.naturality x) (f i.down))

section FreeArities

set_option backward.isDefEq.respectTransparency false

open OrdinaryMonadTheory (FreeArity pureArity homEquiv homEquiv_id homEquiv_pure homEquiv_comp)
open Specs.TopicsUA.OrdinaryMonadTheory (AlgebraModelFormula ChangeFormula nerveEquiv)
open Specs.TopicsUA.FinitaryPowerPresentation (FreeArityComparison)
open Specs.UniversalAlgebra.FiniteKleisliLawvereTheory (ofMonad)

private abbrev SetArities := AritySkeleton (Type w) Cardinal.aleph0.{w}
private noncomputable abbrev setInclusion := AritySkeleton.inclusion (Type w) Cardinal.aleph0.{w}
private noncomputable abbrev setNerve := Specs.TopicsUA.AritySkeleton.nerveValue (Type w) Cardinal.aleph0.{w}

local notation "A₀" => SetArities
local notation "i₀" => setInclusion
local notation "N₀" => setNerve
local notation "mk" => FinSetSkeleton.mk

variable {a : FinSetSkeleton ≌ A₀} (α : a.functor ⋙ i₀ ≅ finiteSets.{w})
  (T : Monad (Type w))

/-- Bundle the operation tuple and transport both ends of the Kleisli map. -/
private noncomputable def finiteFreeHomEquiv (n m : Nat) :
    (ofMonad T).Hom n m ≃
      @Quiver.Hom (FreeArity i₀ T) (OrdinaryMonadTheory.freeArityCategory i₀ T).toQuiver
        (a.functor.obj (mk m)) (a.functor.obj (mk n)) :=
  componentsEquiv.trans <|
    ((α.app (mk m)).symm.homCongr (T.toFunctor.mapIso (α.app (mk n)).symm)).trans
      (homEquiv i₀ T (a.functor.obj (mk m)) (a.functor.obj (mk n))).symm

private theorem finiteFreeHomEquiv_apply {n m : Nat} (f : (ofMonad T).Hom n m) :
    homEquiv i₀ T _ _ (finiteFreeHomEquiv α T n m f) =
      α.hom.app (mk m) ≫ componentsEquiv f ≫ T.map (α.inv.app (mk n)) :=
  Equiv.apply_symm_apply _ _

private noncomputable def finiteFreeFunctor : (ofMonad T).Obj ⥤ (FreeArity i₀ T)ᵒᵖ where
  obj X := op (a.functor.obj (mk X.arity))
  map {X Y} f := (finiteFreeHomEquiv α T X.arity Y.arity f).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    apply (homEquiv i₀ T _ _).injective
    change homEquiv i₀ T _ _ (finiteFreeHomEquiv α T X.arity X.arity (𝟙 X)) =
      homEquiv i₀ T (a.functor.obj (mk X.arity)) _ (𝟙 _)
    rw [finiteFreeHomEquiv_apply, homEquiv_id]
    change α.hom.app (mk X.arity) ≫ T.η.app (Arity X.arity) ≫ T.map (α.inv.app (mk X.arity)) = _
    rw [← T.unit_naturality, Iso.hom_inv_id_app_assoc]
    rfl
  map_comp {X Y Z} f g := by
    apply Quiver.Hom.unop_inj
    apply (homEquiv i₀ T _ _).injective
    change homEquiv i₀ T _ _ (finiteFreeHomEquiv α T X.arity Z.arity (f ≫ g)) =
      homEquiv i₀ T _ _ (finiteFreeHomEquiv α T Y.arity Z.arity g ≫
        finiteFreeHomEquiv α T X.arity Y.arity f)
    rw [homEquiv_comp, finiteFreeHomEquiv_apply, finiteFreeHomEquiv_apply, finiteFreeHomEquiv_apply]
    change α.hom.app (mk Z.arity) ≫ (componentsEquiv g ≫ T.map (componentsEquiv f) ≫
      T.μ.app (Arity X.arity)) ≫ T.map (α.inv.app (mk X.arity)) = _
    simp only [Functor.map_comp, Category.assoc, ← T.mu_naturality]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]
    rfl

private theorem finiteFreeFunctor_pure :
    (ofMonad T).J ⋙ finiteFreeFunctor α T = a.functor.op ⋙ (pureArity i₀ T).op := by
  apply Functor.hext (fun X => by rcases X.unop with ⟨n⟩; rfl)
  intro X Y f
  rcases X with ⟨⟨n⟩⟩
  rcases Y with ⟨⟨m⟩⟩
  apply heq_of_eq
  apply Quiver.Hom.unop_inj
  apply (homEquiv i₀ T _ _).injective
  change homEquiv i₀ T _ _ (finiteFreeHomEquiv α T n m ((ofMonad T).pure f.unop)) =
    homEquiv i₀ T _ _ ((pureArity i₀ T).map (a.functor.map f.unop))
  rw [finiteFreeHomEquiv_apply, homEquiv_pure]
  change α.hom.app (mk m) ≫ (finiteSets.map f.unop ≫ T.η.app (Arity n)) ≫
    T.map (α.inv.app (mk n)) = _
  simp only [Category.assoc, ← T.unit_naturality]
  have h := α.hom.naturality_assoc f.unop (α.inv.app (mk n) ≫ T.η.app ((i₀).obj (a.functor.obj (mk n))))
  simpa only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_app_assoc] using! h.symm

theorem finiteFreeArityComparison : Specs.TopicsUA.FinitaryPowerPresentation.finiteFreeArityComparison.{w} := by
  intro a α ha T
  let F := finiteFreeFunctor α T
  have hF : F.IsIso :=
    { bijective_obj :=
        ⟨fun X Y h => congrArg (ofMonad T).obj (congrArg FinSetSkeleton.arity
          (ha.injective (congrArg unop h))),
          fun Y => by
            obtain ⟨X, hX⟩ := ha.surjective Y.unop
            exact ⟨(ofMonad T).obj X.arity, congrArg op hX⟩⟩
      full := ⟨fun {X Y} f => ⟨(finiteFreeHomEquiv α T X.arity Y.arity).symm f.unop, by
        apply Quiver.Hom.unop_inj
        exact Equiv.apply_symm_apply _ _⟩⟩
      faithful := ⟨fun h => (finiteFreeHomEquiv α T _ _).injective (congrArg Quiver.Hom.unop h)⟩ }
  refine ⟨⟨F.asIsomorphism, fun _ => rfl, finiteFreeFunctor_pure α T, ?_⟩⟩
  intro n m f
  change homEquiv i₀ T _ _ (𝟙 _ ≫ finiteFreeHomEquiv α T n m f ≫ 𝟙 _) =
    α.hom.app (mk m) ≫ componentsEquiv f ≫ T.map (α.inv.app (mk n))
  simpa only [Category.id_comp, Category.comp_id] using finiteFreeHomEquiv_apply α T f

variable {α T}

private noncomputable def labelledArrow (c : FreeArityComparison a α T) {n m : Nat}
    (f : (ofMonad T).Hom n m) :
    (op (a.functor.obj (mk n)) : (FreeArity i₀ T)ᵒᵖ) ⟶ op (a.functor.obj (mk m)) :=
  eqToHom (c.label n).symm ≫
    c.theory.functor.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj m) f ≫
    eqToHom (c.label m)

private theorem labelledArrow_coordinates (c : FreeArityComparison a α T) {n m : Nat}
    (f : (ofMonad T).Hom n m) :
    homEquiv i₀ T _ _ (labelledArrow c f).unop =
      α.hom.app (mk m) ≫ componentsEquiv f ≫ T.map (α.inv.app (mk n)) := by
  simpa only [labelledArrow, unop_comp, eqToHom_unop, Category.assoc] using! c.arrow f

private theorem map_labelledArrow (c : FreeArityComparison a α T) {n m : Nat}
    (f : (ofMonad T).Hom n m) (Q : (FreeArity i₀ T)ᵒᵖ ⥤ Type w) :
    Q.map (c.theory.functor.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj m) f) ≫
        Q.map (eqToHom (c.label m)) =
      Q.map (eqToHom (c.label n)) ≫ Q.map (labelledArrow c f) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  simp only [labelledArrow, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

section Models

open Specs.UniversalAlgebra.LawvereModelCoordinates (chosenPower chosenPowerEquiv)
open Specs.UniversalAlgebra.ReconstructFinitaryMonadAction (MonadModel)

variable {M : T.Algebra ⥤ (FreeArity i₀ T)ᵒᵖ ⥤ Type w}
  (ρ : M ⋙ OrdinaryTheory.restriction (pureArity i₀ T) ≅ T.forget ⋙ N₀)

private noncomputable def modelCoordinates (X : T.Algebra) (n : Nat) :
    (M.obj X).obj (op (a.functor.obj (mk n))) ≃ (Arity n ⟶ X.A) :=
  (((ρ.app X).app (op (a.functor.obj (mk n)))).toEquiv.trans
    (nerveEquiv (Type w) Cardinal.aleph0 X.A (a.functor.obj (mk n)))).trans
      ((α.app (mk n)).homCongr (Iso.refl X.A))

private theorem modelCoordinates_apply (X : T.Algebra) (n : Nat)
    (z : (M.obj X).obj (op (a.functor.obj (mk n)))) :
    modelCoordinates (α := α) ρ X n z =
      α.inv.app (mk n) ≫ nerveEquiv (Type w) Cardinal.aleph0 X.A (a.functor.obj (mk n))
        ((ρ.hom.app X).app (op (a.functor.obj (mk n))) z) := by
  unfold modelCoordinates
  change (_ ≫ _ ≫ 𝟙 X.A) = _
  rw [Category.comp_id]
  rfl

private theorem modelCoordinates_arrow (c : FreeArityComparison a α T)
    (hM : AlgebraModelFormula M ρ) (X : T.Algebra) {n m : Nat}
    (f : (ofMonad T).Hom n m) (z : (M.obj X).obj (op (a.functor.obj (mk n)))) :
    modelCoordinates (α := α) ρ X m ((M.obj X).map (labelledArrow c f) z) =
      componentsEquiv f ≫ T.map (modelCoordinates (α := α) ρ X n z) ≫ X.a := by
  rw [modelCoordinates_apply, modelCoordinates_apply]
  have h := hM X (a.functor.obj (mk m)) (a.functor.obj (mk n)) (labelledArrow c f).unop z
  change nerveEquiv (Type w) Cardinal.aleph0 X.A (a.functor.obj (mk m))
    ((ρ.hom.app X).app (op (a.functor.obj (mk m))) ((M.obj X).map (labelledArrow c f) z)) =
      homEquiv i₀ T _ _ (labelledArrow c f).unop ≫
        T.map (nerveEquiv (Type w) Cardinal.aleph0 X.A (a.functor.obj (mk n))
          ((ρ.hom.app X).app (op (a.functor.obj (mk n))) z)) ≫ X.a at h
  rw [h, labelledArrow_coordinates]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]

private theorem modelCoordinates_map {X Y : T.Algebra} (g : X ⟶ Y) (n : Nat)
    (z : (M.obj X).obj (op (a.functor.obj (mk n)))) :
    modelCoordinates (α := α) ρ Y n ((M.map g).app (op (a.functor.obj (mk n))) z) =
      modelCoordinates (α := α) ρ X n z ≫ g.f := by
  have h := types_congr_hom (NatTrans.congr_app (ρ.hom.naturality g)
    (op (a.functor.obj (mk n)))) z
  change (ρ.hom.app Y).app (op (a.functor.obj (mk n)))
      ((M.map g).app (op (a.functor.obj (mk n))) z) =
    (((N₀).map g.f).app (op (a.functor.obj (mk n))))
      ((ρ.hom.app X).app (op (a.functor.obj (mk n))) z) at h
  have hn : nerveEquiv (Type w) Cardinal.aleph0 Y.A (a.functor.obj (mk n))
      (((N₀).map g.f).app (op (a.functor.obj (mk n)))
        ((ρ.hom.app X).app (op (a.functor.obj (mk n))) z)) =
    nerveEquiv (Type w) Cardinal.aleph0 X.A (a.functor.obj (mk n))
      ((ρ.hom.app X).app (op (a.functor.obj (mk n))) z) ≫ g.f :=
    AritySkeleton.nerveHomEquiv_map_app (Type w) Cardinal.aleph0 g.f _ _
  simp only [modelCoordinates_apply, h, hn, Category.assoc]

private theorem normalizePowerMap {X Y X' Y' : Type w} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hx : X = X') (hy : Y = Y') (h : HEq f g) :
    f ≫ eqToHom hy = eqToHom hx ≫ g := by
  cases hx
  cases hy
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using eq_of_heq h

private noncomputable def modelPowerComponent (c : FreeArityComparison a α T)
    {e : T.Algebra ≌ MonadModel T} (he : IsComparison e) (X : T.Algebra) (n : Nat) :
    (M.obj X).obj (c.theory.functor.obj ((ofMonad T).obj n)) ≅
      (e.functor.obj X).obj.obj ((ofMonad T).obj n) :=
  (M.obj X).mapIso (eqToIso (c.label n)) ≪≫
    (((modelCoordinates (α := α) ρ X n).trans componentsEquiv.symm).trans
      (chosenPowerEquiv X.A n)).toIso ≪≫ eqToIso (he.powers X n).symm

private theorem modelPowerComponent_hom (c : FreeArityComparison a α T)
    {e : T.Algebra ≌ MonadModel T} (he : IsComparison e) (X : T.Algebra) (n : Nat)
    (z : (M.obj X).obj (c.theory.functor.obj ((ofMonad T).obj n))) :
    ((modelPowerComponent ρ c he X n).hom ≫ eqToHom (he.powers X n)) z =
      chosenPowerEquiv X.A n (componentsEquiv.symm (modelCoordinates (α := α) ρ X n
        ((M.obj X).map (eqToHom (c.label n)) z))) := by
  simp only [modelPowerComponent, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, types_comp_apply]
  rfl

private theorem modelPowerComponent_arrow (c : FreeArityComparison a α T)
    (hM : AlgebraModelFormula M ρ) {e : T.Algebra ≌ MonadModel T} (he : IsComparison e)
    (X : T.Algebra) {n m : Nat} (f : (ofMonad T).Hom n m) :
    (M.obj X).map (c.theory.functor.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj m) f) ≫
        (modelPowerComponent ρ c he X m).hom =
      (modelPowerComponent ρ c he X n).hom ≫ (e.functor.obj X).obj.map f := by
  have hcore := normalizePowerMap (he.powers X n) (he.powers X m)
    ((finiteKleisliSemantics T e he).2.1 X n m f)
  apply (cancel_mono (eqToHom (he.powers X m))).mp
  simp only [Category.assoc]
  rw [hcore, ← Category.assoc (modelPowerComponent ρ c he X n).hom]
  apply ConcreteCategory.hom_ext
  intro z
  rw [types_comp_apply _ ((modelPowerComponent ρ c he X m).hom ≫ eqToHom (he.powers X m)),
    types_comp_apply ((modelPowerComponent ρ c he X n).hom ≫ eqToHom (he.powers X n)) _,
    modelPowerComponent_hom, modelPowerComponent_hom]
  have hlabel := types_congr_hom (map_labelledArrow c f (M.obj X)) z
  simp only [types_comp_apply] at hlabel
  rw [hlabel, modelCoordinates_arrow ρ c hM]
  let u := modelCoordinates (α := α) ρ X n ((M.obj X).map (eqToHom (c.label n)) z)
  change chosenPowerEquiv X.A m (componentsEquiv.symm (componentsEquiv f ≫ T.map u ≫ X.a)) =
    chosenPowerEquiv X.A m (componentsEquiv.symm (componentsEquiv f ≫ T.map
      (componentsEquiv ((chosenPowerEquiv X.A n).symm (chosenPowerEquiv X.A n (componentsEquiv.symm u)))) ≫ X.a))
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem modelPowerComponent_map (c : FreeArityComparison a α T)
    {e : T.Algebra ≌ MonadModel T} (he : IsComparison e)
    {X Y : T.Algebra} (g : X ⟶ Y) (n : Nat) :
    (M.map g).app (c.theory.functor.obj ((ofMonad T).obj n)) ≫
        (modelPowerComponent ρ c he Y n).hom =
      (modelPowerComponent ρ c he X n).hom ≫ (e.functor.map g).hom.app ((ofMonad T).obj n) := by
  have hcore := normalizePowerMap (he.powers X n) (he.powers Y n)
    ((finiteKleisliSemantics T e he).2.2.1 g n)
  apply (cancel_mono (eqToHom (he.powers Y n))).mp
  simp only [Category.assoc]
  rw [hcore, ← Category.assoc (modelPowerComponent ρ c he X n).hom]
  apply ConcreteCategory.hom_ext
  intro z
  rw [types_comp_apply _ ((modelPowerComponent ρ c he Y n).hom ≫ eqToHom (he.powers Y n)),
    types_comp_apply ((modelPowerComponent ρ c he X n).hom ≫ eqToHom (he.powers X n)) _,
    modelPowerComponent_hom, modelPowerComponent_hom]
  have hlabel := types_congr_hom ((M.map g).naturality (eqToHom (c.label n))) z
  simp only [types_comp_apply] at hlabel
  rw [← hlabel, modelCoordinates_map ρ]
  let u := modelCoordinates (α := α) ρ X n ((M.obj X).map (eqToHom (c.label n)) z)
  change chosenPowerEquiv Y.A n (componentsEquiv.symm (u ≫ g.f)) =
    chosenPowerEquiv Y.A n (componentsEquiv.symm
      (componentsEquiv ((chosenPowerEquiv X.A n).symm (chosenPowerEquiv X.A n (componentsEquiv.symm u))) ≫ g.f))
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem finiteFreeArityModels : Specs.TopicsUA.FinitaryPowerPresentation.finiteFreeArityModels.{w} := by
  intro a α T c M ρ hM e he
  let β : M ⋙ (Functor.whiskeringLeft _ _ (Type w)).obj c.theory.functor ≅
      e.functor ⋙ (ofMonad T).modelProperty.ι :=
    NatIso.ofComponents
      (fun X => NatIso.ofComponents (fun n => modelPowerComponent ρ c he X n.arity) (by
        intro n m f
        rcases n with ⟨n⟩
        rcases m with ⟨m⟩
        exact modelPowerComponent_arrow ρ c hM he X f))
      (by
        intro X Y g
        apply NatTrans.ext
        funext n
        rcases n with ⟨n⟩
        exact modelPowerComponent_map ρ c he g n)
  refine ⟨β, fun X n z => ?_⟩
  change ((modelPowerComponent ρ c he X n).hom ≫ eqToHom (he.powers X n)) z = _
  rw [modelPowerComponent_hom, modelCoordinates_apply]

end Models

section Change

variable {U : Monad (Type w)}
  (F : FreeArity i₀ T ⥤ FreeArity i₀ U) (comm : pureArity i₀ T ⋙ F = pureArity i₀ U)

private theorem change_labelledArrow (cT : FreeArityComparison a α T)
    (cU : FreeArityComparison a α U) (p : T ⟶ U) (hF : ChangeFormula p F comm)
    {n m : Nat} (f : (ofMonad T).Hom n m) :
    eqToHom (Functor.congr_obj comm (a.functor.obj (mk m))).symm ≫
        F.map (labelledArrow cT f).unop ≫ eqToHom (Functor.congr_obj comm (a.functor.obj (mk n))) =
      (labelledArrow cU ((toTheoryHom p).map f)).unop := by
  apply (homEquiv i₀ U (a.functor.obj (mk m)) (a.functor.obj (mk n))).injective
  have h := hF (a.functor.obj (mk m)) (a.functor.obj (mk n)) (labelledArrow cT f).unop
  change homEquiv i₀ U (a.functor.obj (mk m)) (a.functor.obj (mk n)) _ =
    homEquiv i₀ T _ _ (labelledArrow cT f).unop ≫ p.app ((i₀).obj (a.functor.obj (mk n))) at h
  rw [h, labelledArrow_coordinates, labelledArrow_coordinates]
  have hmap : componentsEquiv ((toTheoryHom p).map f) =
      componentsEquiv f ≫ p.app (Arity n) := rfl
  rw [hmap]
  have hn : T.map (α.inv.app (mk n)) ≫ p.app ((i₀).obj (a.functor.obj (mk n))) =
      p.app (Arity n) ≫ U.map (α.inv.app (mk n)) :=
    p.toNatTrans.naturality (α.inv.app (mk n))
  simp only [Category.assoc, hn]

private theorem heq_relabel {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    (f : X ⟶ Y) (hx : X = X') (hy : Y = Y') :
    HEq f (eqToHom hx.symm ≫ f ≫ eqToHom hy) := by
  cases hx
  cases hy
  simp

theorem finiteFreeArityChange : Specs.TopicsUA.FinitaryPowerPresentation.finiteFreeArityChange.{w} := by
  intro a α T U cT cU p F comm hF
  let L := cT.theory.functor ⋙ F.op
  let R := Specs.UniversalAlgebra.LawvereTheory.toFunctor (toTheoryHom p) ⋙ cU.theory.functor
  let l (n : Nat) : L.obj ((ofMonad T).obj n) =
      (op (a.functor.obj (mk n)) : (FreeArity i₀ U)ᵒᵖ) :=
    (congrArg F.op.obj (cT.label n)).trans (congrArg op (Functor.congr_obj comm (a.functor.obj (mk n))))
  change L = R
  apply Functor.hext (fun X => (l X.arity).trans (cU.label X.arity).symm)
  intro X Y f
  rcases X with ⟨n⟩
  rcases Y with ⟨m⟩
  have hleft := heq_relabel (L.map f) (l n) (l m)
  have hright : HEq (R.map f) (labelledArrow cU ((toTheoryHom p).map f)) :=
    heq_relabel (R.map f) (cU.label n) (cU.label m)
  refine hleft.trans (HEq.trans ?_ hright.symm)
  apply heq_of_eq
  apply Quiver.Hom.unop_inj
  have h := change_labelledArrow F comm cT cU p hF f
  simpa only [l, L, Functor.comp_map, Functor.op_map, unop_comp, eqToHom_unop, labelledArrow,
    Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using! h

end Change

end FreeArities

end TopicsUA.FinitaryPowerPresentation
