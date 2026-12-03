import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.LocalizationRelativeInclusion
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

universe u u' v'

namespace KTheoryFoundations.BoundedComplexes

open Specs.LocalizationRelativeInclusion (inclusionOfAcyclic)
open Specs.RelativeFlags (IsExactDiagram Relative Quotient
  ExtensionClosed PointwiseConflation constantActive constantDiagram stageObject stageMap)
open Specs.RelativeFlagFibers (WaldhausenCat VerticalFibers)
open Specs.ComplexCylinder (acyclicObjects)
open Waldhausen.SConstructionSpec (Ar normalizeZeros exactComposite normalize_isExact)
open RelativeFlagFibers (relativeModels verticalConstruction verticalEquivalence HasExactInverse)
open RelativeFlags (exactWaldhausen waldhausen_exact_of_exact relativeExact quotientExact
  relativeBiproducts quotientBiproducts)

open private acyclic_of_iso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes
open private normalizationNaturalIso pointwise_iff from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags
open private exact_chooseZero constantFiberMap_weak from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlagFibers

set_option backward.isDefEq.respectTransparency false

local notation "WaldhausenExact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

section DiagramFunctors

variable {C D J : Type*} [Category* C] [Category* D] [Category* J]
  [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  {B : ExactStructure C} {T : ExactStructure D} {F : C ⥤ D}

private theorem map_exactDiagram (hF : B.IsExactFunctor T F) {n : ℕ} {X : Ar n ⥤ C}
    (hX : IsExactDiagram B X) : IsExactDiagram T (X ⋙ F) := by
  let := hF.additive
  refine ⟨fun j => F.map_isZero (hX.1 j), ?_⟩
  intro a b c hab hbc
  obtain ⟨w, hw⟩ := hX.2 a b c hab hbc
  exact ⟨((ShortComplex.mk _ _ w).map F).zero, hF.map_conflation hw⟩

private def postcompose {P : ObjectProperty (J ⥤ C)} {Q : ObjectProperty (J ⥤ D)}
    (F : C ⥤ D) (h : ∀ X, P X → Q (X ⋙ F)) : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ (Functor.whiskeringRight J C D).obj F) (fun X => h X.obj X.property)

private theorem postcompose_exact
    {P : ObjectProperty (J ⥤ C)} {Q : ObjectProperty (J ⥤ D)}
    [HasFiniteBiproducts P.FullSubcategory] [HasFiniteBiproducts Q.FullSubcategory]
    (B' : ExactStructure P.FullSubcategory) (T' : ExactStructure Q.FullSubcategory)
    (hB : ∀ S, B'.IsConflation S ↔ PointwiseConflation B S)
    (hT : ∀ S, T'.IsConflation S ↔ PointwiseConflation T S)
    (hF : B.IsExactFunctor T F) (h : ∀ X, P X → Q (X ⋙ F)) :
    B'.IsExactFunctor T' (postcompose F h) := by
  let := hF.additive
  refine ⟨⟨?_⟩, ?_⟩
  · intro X Y f g
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    exact F.map_add
  · intro S hS
    apply (hT _).2
    intro p
    obtain ⟨w, hw⟩ := (hB S).1 hS p
    exact ⟨((ShortComplex.mk _ _ w).map F).zero, hF.map_conflation hw⟩

private theorem postcompose_constant_zero (F : C ⥤ D) (hz : F.obj 0 = 0) :
    (Functor.const J).obj (0 : C) ⋙ F = (Functor.const J).obj (0 : D) := by
  refine CategoryTheory.Functor.ext (fun _ => hz) fun _ _ _ => ?_
  change F.map (𝟙 (0 : C)) = eqToHom hz ≫ 𝟙 (0 : D) ≫ eqToHom hz.symm
  simp only [F.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

private theorem functor_eq_of_forget {C D : Type*} [Category* C] [Category* D]
    {P : ObjectProperty D} {F G : C ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) :
    F = G := by
  let e (X : C) : F.obj X = G.obj X :=
    ObjectProperty.FullSubcategory.ext (Functor.congr_obj h X)
  refine CategoryTheory.Functor.ext e fun X Y f => ?_
  apply ObjectProperty.hom_ext
  change P.ι.map (F.map f) = P.ι.map (eqToHom (e X) ≫ G.map f ≫ eqToHom (e Y).symm)
  rw [P.ι.map_comp, P.ι.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

private theorem constantDiagram_naturality (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hz : F.obj 0 = 0) (n : ℕ) :
    constantDiagram n ⋙ (Functor.whiskeringRight (Ar (n + 1)) C D).obj F =
      F ⋙ constantDiagram n := by
  let e (X : C) (b : Bool) : F.obj (stageObject X b) = stageObject (F.obj X) b :=
    match b with
    | false => hz
    | true => rfl
  have he {X Y : C} (f : X ⟶ Y) (a b : Bool) :
      F.map (stageMap f a b) =
        eqToHom (e X a) ≫ stageMap (F.map f) a b ≫ eqToHom (e Y b).symm := by
    cases a <;> cases b <;> simp [stageMap]
  have h (X : C) :
      (constantDiagram n).obj X ⋙ F = (constantDiagram n).obj (F.obj X) := by
    refine CategoryTheory.Functor.ext (fun p => e X (constantActive p)) fun p q f => ?_
    change F.map (stageMap (𝟙 X) (constantActive p) (constantActive q)) =
      eqToHom (e X (constantActive p)) ≫
        stageMap (𝟙 (F.obj X)) (constantActive p) (constantActive q) ≫
        eqToHom (e X (constantActive q)).symm
    simpa only [F.map_id] using he (𝟙 X) (constantActive p) (constantActive q)
  refine CategoryTheory.Functor.ext h fun X Y f => ?_
  apply NatTrans.ext
  funext p
  simp only [Functor.comp_map, NatTrans.comp_app, eqToHom_app]
  exact he f (constantActive p) (constantActive p)

end DiagramFunctors

section AcyclicDiagrams

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructure E} {i : E ⥤ A}
  [i.Additive] [HasFiniteBiproducts (BoundedAcyclic i)] [HasFiniteBiproducts (Bounded i)]

private instance : (inclusionOfAcyclic i).Additive where
  map_add := rfl

omit [HasFiniteBiproducts (BoundedAcyclic i)] [HasFiniteBiproducts (Bounded i)] in
private theorem acyclic_zero (acyclic : Bool) :
    acyclicObjects i acyclic (0 : Complexes i none acyclic) :=
  HomologicalComplex.acyclic_of_isZero _ ((inclusion i none acyclic).map_isZero (isZero_zero _))

variable (B₀ : ExactStructure (BoundedAcyclic i)) (B₁ : ExactStructure (Bounded i))
  (hB₀ : B₀.IsConflation = conflations D) (hB₁ : B₁.IsConflation = conflations D)

include hB₀ hB₁ in
private theorem inclusion_exact :
    B₀.IsExactFunctor B₁ (inclusionOfAcyclic i) := by
  refine ⟨inferInstance, fun {S} hS => ?_⟩
  rw [hB₀] at hS
  rw [hB₁]
  exact hS

private abbrev normalizedInclusion : BoundedAcyclic i ⥤ Bounded i :=
  inclusionOfAcyclic i ⋙ normalizeZeros (exactWaldhausen B₁)

private def inclusionIso : inclusionOfAcyclic i ≅ normalizedInclusion B₁ :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (normalizationNaturalIso (exactWaldhausen B₁))

include hB₀ hB₁ in
private theorem normalizedInclusion_exact :
    B₀.IsExactFunctor B₁ (normalizedInclusion B₁) := by
  let := Functor.additive_of_iso (inclusionIso B₁)
  refine ⟨inferInstance, fun {S} hs => ?_⟩
  exact B₁.conflation_of_iso (S.mapNatIso (inclusionIso B₁))
    ((inclusion_exact B₀ B₁ hB₀ hB₁).map_conflation hs)

omit [HasFiniteBiproducts (BoundedAcyclic i)] in
private theorem normalizedInclusion_zero : (normalizedInclusion B₁).obj 0 = 0 :=
  ite_eq_left ((inclusionOfAcyclic i).map_isZero (isZero_zero _))

omit [HasFiniteBiproducts E] [HasFiniteBiproducts (BoundedAcyclic i)]
  [HasFiniteBiproducts (Bounded i)] in
private theorem inclusion_acyclic (X : BoundedAcyclic i) :
    acyclicObjects i false ((inclusionOfAcyclic i).obj X) :=
  X.property.2 rfl

omit [HasFiniteBiproducts E] [HasFiniteBiproducts (BoundedAcyclic i)] in
private theorem normalizedInclusion_acyclic (X : BoundedAcyclic i) :
    acyclicObjects i false ((normalizedInclusion B₁).obj X) :=
  acyclic_of_iso ((inclusion i none false).mapIso ((inclusionIso B₁).app X)) (inclusion_acyclic X)

private def relativeInclusion (n : ℕ) :
    Relative B₀ (acyclicObjects i true) n ⥤ Relative B₁ (acyclicObjects i false) n :=
  postcompose (normalizedInclusion B₁) (fun _ hX =>
    ⟨map_exactDiagram (normalizedInclusion_exact B₀ B₁ hB₀ hB₁) hX.1,
      fun _ _ => normalizedInclusion_acyclic B₁ _⟩)

private def quotientInclusion (n : ℕ) :
    Quotient B₀ (acyclicObjects i true) n ⥤ Quotient B₁ (acyclicObjects i false) n :=
  postcompose (normalizedInclusion B₁) (fun _ hX =>
    ⟨map_exactDiagram (normalizedInclusion_exact B₀ B₁ hB₀ hB₁) hX.1,
      fun _ => normalizedInclusion_acyclic B₁ _⟩)

private def rawQuotientInclusion (n : ℕ) :
    Quotient B₀ (acyclicObjects i true) n ⥤ Quotient B₁ (acyclicObjects i false) n :=
  postcompose (inclusionOfAcyclic i) (fun _ hX =>
    ⟨map_exactDiagram (inclusion_exact B₀ B₁ hB₀ hB₁) hX.1,
      fun _ => inclusion_acyclic _⟩)

private def quotientInclusionIso (n : ℕ) :
    rawQuotientInclusion B₀ B₁ hB₀ hB₁ n ≅ quotientInclusion B₀ B₁ hB₀ hB₁ n :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (Functor.isoWhiskerLeft X.obj (inclusionIso B₁)))
    (fun {_ _} f => by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext p
      exact (inclusionIso B₁).hom.naturality (f.hom.app p))

include hB₀ hB₁ in
private theorem reflects_exactDiagram {n : ℕ} {X : Ar n ⥤ BoundedAcyclic i}
    (hX : IsExactDiagram B₁ (X ⋙ inclusionOfAcyclic i)) :
    IsExactDiagram B₀ X := by
  refine ⟨fun j => IsZero.of_full_of_faithful_of_isZero (inclusionOfAcyclic i) _ (hX.1 j), ?_⟩
  intro a b c hab hbc
  obtain ⟨w, hw⟩ := hX.2 a b c hab hbc
  refine ⟨(inclusionOfAcyclic i).map_injective ?_, ?_⟩
  · rw [Functor.map_comp, Functor.map_zero]
    exact w
  · rw [hB₁] at hw
    rw [hB₀]
    exact hw

private def liftAcyclicDiagram {J : Type*} [Category* J] (X : J ⥤ Bounded i)
    (hX : ∀ j, acyclicObjects i false (X.obj j)) : J ⥤ BoundedAcyclic i where
  obj j := ⟨(X.obj j).obj, (X.obj j).property.1, fun _ => hX j⟩
  map f := ⟨(X.map f).hom⟩
  map_id j := ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) (X.map_id j))
  map_comp f g := ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) (X.map_comp f g))

private def liftAcyclicQuotient (n : ℕ) :
    Quotient B₁ (acyclicObjects i false) n ⥤ Quotient B₀ (acyclicObjects i true) n where
  obj X := ⟨liftAcyclicDiagram X.obj X.property.2,
    reflects_exactDiagram B₀ B₁ hB₀ hB₁ X.property.1, fun p => X.property.2 p⟩
  map f := ⟨{
    app j := ⟨(f.hom.app j).hom⟩
    naturality _ _ α := ObjectProperty.hom_ext _
      (congrArg (fun f => f.hom) (f.hom.naturality α)) }⟩

variable (ext₀ : ExtensionClosed B₀ (acyclicObjects i true))
  (ext₁ : ExtensionClosed B₁ (acyclicObjects i false))
  (zero₀ : acyclicObjects i true (0 : BoundedAcyclic i))
  (zero₁ : acyclicObjects i false (0 : Bounded i))

local notation "R₀" => relativeModels B₀ (acyclicObjects i true) ext₀ zero₀
local notation "R₁" => relativeModels B₁ (acyclicObjects i false) ext₁ zero₁

private def ambientMap : WaldhausenCat.of (R₀).ambient ⟶ WaldhausenCat.of (R₁).ambient :=
  ⟨normalizedInclusion B₁, waldhausen_exact_of_exact (normalizedInclusion_exact B₀ B₁ hB₀ hB₁),
    normalizedInclusion_zero B₁⟩

private def relativeMap (n : ℕ) :
    WaldhausenCat.of ((R₀).source n) ⟶ WaldhausenCat.of ((R₁).source n) := by
  letI := relativeBiproducts B₀ _ n ext₀ zero₀
  letI := relativeBiproducts B₁ _ n ext₁ zero₁
  have hF : (relativeExact B₀ _ n ext₀ zero₀).IsExactFunctor
      (relativeExact B₁ _ n ext₁ zero₁) (relativeInclusion B₀ B₁ hB₀ hB₁ n) :=
    postcompose_exact _ _ (pointwise_iff B₀ _) (pointwise_iff B₁ _)
      (normalizedInclusion_exact B₀ B₁ hB₀ hB₁) _
  refine ⟨relativeInclusion B₀ B₁ hB₀ hB₁ n,
    exact_chooseZero (waldhausen_exact_of_exact hF) _ _ _ _, ?_⟩
  apply ObjectProperty.FullSubcategory.ext
  change ((R₀).source n).zero.obj ⋙ normalizedInclusion B₁ = ((R₁).source n).zero.obj
  rw [((R₀).source_model n).1, ((R₁).source_model n).1]
  exact postcompose_constant_zero _ (normalizedInclusion_zero B₁)

private def quotientMap (n : ℕ) :
    WaldhausenCat.of ((R₀).target n) ⟶ WaldhausenCat.of ((R₁).target n) := by
  letI := quotientBiproducts B₀ _ n ext₀ zero₀
  letI := quotientBiproducts B₁ _ n ext₁ zero₁
  have hF : (quotientExact B₀ _ n ext₀ zero₀).IsExactFunctor
      (quotientExact B₁ _ n ext₁ zero₁) (quotientInclusion B₀ B₁ hB₀ hB₁ n) :=
    postcompose_exact _ _ (pointwise_iff B₀ _) (pointwise_iff B₁ _)
      (normalizedInclusion_exact B₀ B₁ hB₀ hB₁) _
  refine ⟨quotientInclusion B₀ B₁ hB₀ hB₁ n,
    exact_chooseZero (waldhausen_exact_of_exact hF) _ _ _ _, ?_⟩
  apply ObjectProperty.FullSubcategory.ext
  change ((R₀).target n).zero.obj ⋙ normalizedInclusion B₁ = ((R₁).target n).zero.obj
  rw [((R₀).target_model n).1, ((R₁).target_model n).1]
  exact postcompose_constant_zero _ (normalizedInclusion_zero B₁)

private theorem liftAcyclicQuotient_exact (n : ℕ) :
    WaldhausenExact ((R₁).target n) ((R₀).target n) (liftAcyclicQuotient B₀ B₁ hB₀ hB₁ n) := by
  let := quotientBiproducts B₀ _ n ext₀ zero₀
  let := quotientBiproducts B₁ _ n ext₁ zero₁
  have hG : (quotientExact B₁ _ n ext₁ zero₁).IsExactFunctor
      (quotientExact B₀ _ n ext₀ zero₀) (liftAcyclicQuotient B₀ B₁ hB₀ hB₁ n) := by
    refine ⟨⟨fun {_ _} _ _ => rfl⟩, ?_⟩
    intro S hS p
    have hp := hS p
    change B₁.IsConflation _ at hp
    change B₀.IsConflation _
    rw [hB₁] at hp
    rw [hB₀]
    exact hp
  exact exact_chooseZero (waldhausen_exact_of_exact hG) _ _ _ _

private theorem quotientMap_hasExactInverse (n : ℕ) :
    HasExactInverse (quotientMap B₀ B₁ hB₀ hB₁ ext₀ ext₁ zero₀ zero₁ n) := by
  let W := (R₀).target n
  let G := liftAcyclicQuotient B₀ B₁ hB₀ hB₁ n
  have hG := liftAcyclicQuotient_exact B₀ B₁ hB₀ hB₁ ext₀ ext₁ zero₀ zero₁ n
  let g : WaldhausenCat.of ((R₁).target n) ⟶ WaldhausenCat.of W :=
    ⟨G ⋙ normalizeZeros W, exactComposite hG (normalize_isExact W), ite_eq_left hG.1⟩
  let e := quotientInclusionIso B₀ B₁ hB₀ hB₁ n
  let d : G ≅ g.val := (Functor.rightUnitor G).symm ≪≫
    Functor.isoWhiskerLeft G (normalizationNaturalIso W)
  exact ⟨g,
    ⟨Functor.isoWhiskerRight e.symm g.val ≪≫ Functor.isoWhiskerLeft _ d.symm ≪≫ Iso.refl _⟩,
    ⟨Functor.isoWhiskerRight d.symm _ ≪≫ Functor.isoWhiskerLeft G e.symm ≪≫ Iso.refl _⟩⟩

private def relativeTransformation : (R₀).relative ⟶ (R₁).relative where
  app n := relativeMap B₀ B₁ hB₀ hB₁ ext₀ ext₁ zero₀ zero₁ n.unop.len
  naturality _ _ _ := Subtype.ext (by rfl)

private def quotientTransformation : (R₀).quotients ⟶ (R₁).quotients where
  app n := quotientMap B₀ B₁ hB₀ hB₁ ext₀ ext₁ zero₀ zero₁ n.unop.len
  naturality _ _ _ := Subtype.ext (by rfl)

private theorem constants_commute (n : SimplexCategoryᵒᵖ) :
    (R₀).constants.app n ≫ (relativeTransformation B₀ B₁ hB₀ hB₁ ext₀ ext₁ zero₀ zero₁).app n =
      ambientMap B₀ B₁ hB₀ hB₁ ext₀ ext₁ zero₀ zero₁ ≫ (R₁).constants.app n := by
  let := (normalizedInclusion_exact B₀ B₁ hB₀ hB₁).additive
  apply Subtype.ext
  apply functor_eq_of_forget
  change constantDiagram n.unop.len ⋙
      (Functor.whiskeringRight _ _ _).obj (normalizedInclusion B₁) =
    normalizedInclusion B₁ ⋙ constantDiagram n.unop.len
  exact constantDiagram_naturality _ (normalizedInclusion_zero B₁) _

end AcyclicDiagrams

private theorem oneVerticalFibers {V : Type u} [Category.{u} V] [Preadditive V]
    [HasFiniteBiproducts V] (B : ExactStructure V) (U : ObjectProperty V)
    (hU : ExtensionClosed B U) (hz : U (0 : V)) :
    VerticalFibers (relativeModels B U hU hz) verticalConstruction 1 := by
  apply RelativeFlagFibers.verticalFibers_of_constantComparison _ _ 0
  intro n
  exact constantFiberMap_weak B U hU hz 1 n (RelativeFlagFibers.oneVerticalProduct B U hU hz
    Waldhausen.quotientFunctorExact Waldhausen.realizedFlagAdditivity n)

/-- The acyclic inclusion gives compatible relative and quotient diagrams, with
the two constant-flag fibers over equivalent quotient bases. -/
theorem localizationRelativeInclusion : Specs.LocalizationRelativeInclusion.Statement.{u, u', v'} := by
  intro E _ _ _ A _ _ D i h
  let := h.additive
  let := h.full
  let := h.faithful
  let := hasFiniteBiproducts (window := none) (acyclic := true) h
  let := hasFiniteBiproducts (window := none) (acyclic := false) h
  let B₀ := exactStructure (window := none) (acyclic := true) h
  let B₁ := exactStructure (window := none) (acyclic := false) h
  have ext₀ : ExtensionClosed B₀ (acyclicObjects i true) :=
    fun {S} _ _ _ => S.X₂.property.2 rfl
  have ext₁ : ExtensionClosed B₁ (acyclicObjects i false) :=
    fun {S} hS h₁ h₃ => acyclic_of_conflation h S hS h₁ h₃
  have zero₀ := acyclic_zero (i := i) true
  have zero₁ := acyclic_zero (i := i) false
  refine ⟨ext₀, ext₁, zero₀, zero₁, ambientMap B₀ B₁ rfl rfl ext₀ ext₁ zero₀ zero₁,
    relativeTransformation B₀ B₁ rfl rfl ext₀ ext₁ zero₀ zero₁,
    quotientTransformation B₀ B₁ rfl rfl ext₀ ext₁ zero₀ zero₁,
    rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · ext n : 1
    exact Subtype.ext (by rfl)
  · exact constants_commute B₀ B₁ rfl rfl ext₀ ext₁ zero₀ zero₁
  · intro n
    exact verticalEquivalence verticalConstruction 1 _
      (quotientMap_hasExactInverse B₀ B₁ rfl rfl ext₀ ext₁ zero₀ zero₁ n.unop.len)
  · exact oneVerticalFibers B₀ _ ext₀ zero₀
  · exact oneVerticalFibers B₁ _ ext₁ zero₁

end KTheoryFoundations.BoundedComplexes
