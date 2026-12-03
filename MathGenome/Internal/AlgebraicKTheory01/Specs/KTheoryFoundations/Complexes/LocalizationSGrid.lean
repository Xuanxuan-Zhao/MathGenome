import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.LocalizationCylinderNerves
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.RelativeFlagFibers

/-! Comparison of the first vertical S-constructions with the localization grids. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology

universe u u' v'

namespace KTheoryFoundations.Specs.LocalizationSGrid

open RelativeFlagFibers RelativeFlags LocalizationCylinderNerves ComplexCylinder TopologyModelSpec
open TopologyBisimplicialSpec (rows iteratedRealization simplicialSpaceRealization)
open Waldhausen (WaldhausenStructure)
open Waldhausen.SConstructionSpec
open BoundedComplexes

abbrev verticalStages (L : VerticalConstruction.{u}) :
    WaldhausenCat.{u} ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u,u} :=
  L.simplicial ⋙ (Functor.whiskeringRight _ _ _).obj weakCategory

abbrev actualRelativeRows {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
    {B : ExactStructureData V} {U : ObjectProperty V}
    (L : VerticalConstruction.{u}) (M : RelativeModels B U) : Degrees ⥤ Cat.{u,u} :=
  Functor.uncurry.obj (M.relative ⋙ verticalStages L)

abbrev repeatRows (G : SimplexCategoryᵒᵖ ⥤ Cat.{u,u}) : Degrees ⥤ Cat.{u,u} :=
  CategoryTheory.Prod.snd _ _ ⋙ G

abbrev repeatRowsMap {G H : SimplexCategoryᵒᵖ ⥤ Cat.{u,u}} (f : G ⟶ H) :
    repeatRows G ⟶ repeatRows H :=
  Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) f

abbrev stageNerve (G : SimplexCategoryᵒᵖ ⥤ Cat.{u,u}) : SSet.{u} :=
  bisimplicialDiagonal.obj (Functor.uncurry.obj (G ⋙ nerveFunctor))

abbrev stageNerveMap {G H : SimplexCategoryᵒᵖ ⥤ Cat.{u,u}} (f : G ⟶ H) :
    stageNerve G ⟶ stageNerve H :=
  bisimplicialDiagonal.map (Functor.uncurry.map (Functor.whiskerRight f nerveFunctor))

def actualConstants {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
    {B : ExactStructureData V} {U : ObjectProperty V}
    (L : VerticalConstruction.{u}) (M : RelativeModels B U) :
    repeatRows ((verticalStages L).obj (WaldhausenCat.of M.ambient)) ⟶
      actualRelativeRows L M :=
  Functor.uncurry.map (Functor.whiskerRight M.constants (verticalStages L))

section ActualRows

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
    {B : ExactStructureData V} {U : ObjectProperty V}
    (L : VerticalConstruction.{u}) (M : RelativeModels B U)

private theorem actualRelativeUncurry :
    nerveOfRows.{u,u} (actualRelativeRows L M) = Functor.uncurry.obj (M.relative ⋙ L.nerve 1) := by
  let R := M.relative ⋙ verticalStages L
  apply CategoryTheory.Functor.hext (fun _ => rfl)
  intro p q f
  apply heq_of_eq
  let h := ((R.map f.1).app p.2)
  let k := ((R.obj q.1).map f.2)
  let Z := ((R.obj q.1).obj q.2 : Cat.{u,u})
  change ((nerveFunctor.map (h ≫ k)).app p.2) ≫ (nerveFunctor.obj Z).map f.2 =
    (nerveFunctor.map h).app p.2 ≫
      ((nerveFunctor.map k).app p.2 ≫ (nerveFunctor.obj Z).map f.2)
  rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- The grid comparison starts from the actual simplicial diagram of first
vertical S-nerves. The isomorphism is the identity on the underlying simplices. -/
def actualRelativeRowsIso :
    rows.obj (nerveOfRows.{u,u} (actualRelativeRows L M)) ≅ M.relative ⋙ L.nerve 1 :=
  rows.mapIso (eqToIso (actualRelativeUncurry L M)) ≪≫
    (CategoryTheory.Functor.currying.unitIso.app _).symm

@[simp]
theorem actualRelativeRowsIso_hom (j n : SimplexCategoryᵒᵖ) :
    ((actualRelativeRowsIso L M).hom.app j).app n = 𝟙 _ := by
  simp only [actualRelativeRowsIso, Iso.trans_hom, NatTrans.comp_app, CategoryTheory.Functor.mapIso_hom,
    eqToIso.hom, eqToHom_map, eqToHom_app]
  rfl

theorem actualRelativeRowsIso_natural
    {V' : Type u} [Category.{u} V'] [Preadditive V'] [HasFiniteBiproducts V']
    {B' : ExactStructureData V'} {U' : ObjectProperty V'}
    (M' : RelativeModels B' U') (fr : M.relative ⟶ M'.relative) :
    rows.map (nerveOfRowsMap (Functor.uncurry.map (Functor.whiskerRight fr (verticalStages L)))) ≫
        (actualRelativeRowsIso L M').hom =
      (actualRelativeRowsIso L M).hom ≫ Functor.whiskerRight fr (L.nerve 1) := by
  apply NatTrans.ext
  funext j
  apply NatTrans.ext
  funext n
  simp only [NatTrans.comp_app, actualRelativeRowsIso_hom]
  rfl

/-- Realize the actual simplicial space of first vertical S-realizations, using
the ordinary coend for the horizontal realization. -/
def actualRelativeRealized (f : actualRelativeRows L M ⟶ relativeRows B U) :
    simplicialSpaceRealization.obj (M.relative ⋙ L.space 1) ⟶
      iteratedRealization.obj (relativeNerve B U) :=
  simplicialSpaceRealization.map
    (Functor.whiskerRight (actualRelativeRowsIso L M).inv realization) ≫
      iteratedRealization.map (nerveOfRowsMap f)

end ActualRows

section Comparison

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  {B : ExactStructureData V} {U : ObjectProperty V}
  {L : VerticalConstruction.{u}} {M : RelativeModels B U} {W : WaldhausenStructure V}


structure GridComparison (L : VerticalConstruction.{u}) (M : RelativeModels B U)
    (W : WaldhausenStructure V) where
  relative : actualRelativeRows L M ⟶ relativeRows B U
  iso : (verticalStages L).obj (WaldhausenCat.of M.ambient) ⟶
    noStringsDiagram B (MorphismProperty.isomorphisms V) 1
  weak : (verticalStages L).obj (WaldhausenCat.of W) ⟶ noStringsDiagram B W.weakEquivalences 1
  relative_entries (p : Degrees) (X : (actualRelativeRows L M).obj p)
      (a : Ar (p.1.unop.len + 1)) (t : GridIndex (verticalDegree p.2.unop.len) 0) :
    (((relative.app p).toFunctor.obj X).obj.obj.obj a).obj.obj t =
      (X.obj.obj.obj (t.snd 0)).obj.obj a
  iso_entries (n : SimplexCategoryᵒᵖ)
      (X : ((verticalStages L).obj (WaldhausenCat.of M.ambient)).obj n)
      (t : GridIndex (verticalDegree n.unop.len) 0) :
    ((iso.app n).toFunctor.obj X).obj.obj.obj t = X.obj.obj.obj (t.snd 0)
  weak_entries (n : SimplexCategoryᵒᵖ)
      (X : ((verticalStages L).obj (WaldhausenCat.of W)).obj n)
      (t : GridIndex (verticalDegree n.unop.len) 0) :
    ((weak.app n).toFunctor.obj X).obj.obj.obj t = X.obj.obj.obj (t.snd 0)
  relative_equivalence : ∀ p, (relative.app p).toFunctor.IsEquivalence
  iso_equivalence : ∀ n, (iso.app n).toFunctor.IsEquivalence
  weak_equivalence : ∀ n, (weak.app n).toFunctor.IsEquivalence
  relative_diagonal : IsWeakEquivalence (bisimplicialRealization.map (nerveOfRowsMap relative)).hom
  relative_realized : IsWeakEquivalence (actualRelativeRealized L M relative).hom
  iso_realized : IsWeakEquivalence (realization.map (stageNerveMap iso)).hom
  weak_realized : IsWeakEquivalence (realization.map (stageNerveMap weak)).hom

def GridComparison.Constants (Q : GridComparison L M W) (P : Comparison B U W) : Prop :=
  actualConstants L M ≫ Q.relative = repeatRowsMap Q.iso ≫ P.constantRows

def GridComparison.Change (Q : GridComparison L M W) : Prop :=
  ∃ (f : WaldhausenCat.of M.ambient ⟶ WaldhausenCat.of W), f.val = 𝟭 V ∧
    stageNerveMap Q.iso ≫ enlarge B W =
      stageNerveMap ((verticalStages L).map f) ≫ stageNerveMap Q.weak

variable {V' : Type u} [Category.{u} V'] [Preadditive V'] [HasFiniteBiproducts V']
  {B' : ExactStructureData V'} {U' : ObjectProperty V'} {M' : RelativeModels B' U'}
  {W' : WaldhausenStructure V'}

/-- Compatibility with any strict exact entrywise map, including the bounded
acyclic inclusion postcomposed with normalization to the target zero. -/
def GridComparison.Natural (Q : GridComparison L M W) (Q' : GridComparison L M' W')
    (F : Entrywise B U W B' U' W') : Prop :=
  ∀ (fv : WaldhausenCat.of M.ambient ⟶ WaldhausenCat.of M'.ambient)
    (fw : WaldhausenCat.of W ⟶ WaldhausenCat.of W')
    (fr : M.relative ⟶ M'.relative),
    fv.val = F.functor → fw.val = F.functor →
    (∀ n, (fr.app n).val ⋙ (show ObjectProperty (Ar (n.unop.len + 1) ⥤ V') from IsRelativeDiagram B' U').ι =
      (show ObjectProperty (Ar (n.unop.len + 1) ⥤ V) from IsRelativeDiagram B U).ι ⋙ (Functor.whiskeringRight _ _ _).obj F.functor) →
    Q.relative ≫ F.relativeRows =
      Functor.uncurry.map (Functor.whiskerRight fr (verticalStages L)) ≫ Q'.relative ∧
    stageNerveMap Q.iso ≫ (let f := diagonalMap (nerveOfRowsMap F.isoRows); f) =
      stageNerveMap ((verticalStages L).map fv) ≫ stageNerveMap Q'.iso ∧
    stageNerveMap Q.weak ≫ (diagonalMap F.weakNerve :
      bisimplicialDiagonal.obj (weakNerve B W.weakEquivalences) ⟶
        bisimplicialDiagonal.obj (weakNerve B' W'.weakEquivalences)) =
      stageNerveMap ((verticalStages L).map fw) ≫ stageNerveMap Q'.weak

end Comparison

abbrev BoundedGridFamily (L : VerticalConstruction.{u}) :=
  ∀ {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) (a : Bool),
    letI := h.additive
    ∀ [HasFiniteBiproducts (Complexes i none a)]
      (B : ExactStructureData (Complexes i none a)), B.IsConflation = conflations D →
      ∀ (M : RelativeModels B (acyclicObjects i a))
        (W : WaldhausenStructure (Complexes i none a)), W.weakEquivalences = w →
        W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg B.IsConflation f) →
        W.zero = M.ambient.zero → GridComparison L M W

/-- The actual relative rows and ambient first S-nerves compare naturally to
their grid models, with the specified constants and change of weak equivalences. -/
def Statement : Prop :=
  ∀ (L : VerticalConstruction.{u}), ∃ Q : BoundedGridFamily.{u,u',v'} L,
    ∀ {E E' : Type u} [Category.{u} E] [Category.{u} E'] [Preadditive E] [Preadditive E']
      [HasFiniteBiproducts E] [HasFiniteBiproducts E']
      {A A' : Type u'} [Category.{v'} A] [Category.{v'} A'] [Abelian A] [Abelian A']
      {D : ExactStructureData E} {D' : ExactStructureData E'}
      {i : E ⥤ A} {i' : E' ⥤ A'} (h : Embedding D i) (h' : Embedding D' i') (a a' : Bool),
      letI := h.additive
      letI := h'.additive
      ∀ [HasFiniteBiproducts (Complexes i none a)] [HasFiniteBiproducts (Complexes i' none a')]
        (B : ExactStructureData (Complexes i none a)) (B' : ExactStructureData (Complexes i' none a'))
        (hB : B.IsConflation = conflations D) (hB' : B'.IsConflation = conflations D')
        (M : RelativeModels B (acyclicObjects i a)) (M' : RelativeModels B' (acyclicObjects i' a'))
        (W : WaldhausenStructure (Complexes i none a))
        (W' : WaldhausenStructure (Complexes i' none a'))
        (hW : W.weakEquivalences = w) (hW' : W'.weakEquivalences = w)
        (hc : W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg B.IsConflation f))
        (hc' : W'.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg B'.IsConflation f))
        (hz : W.zero = M.ambient.zero) (hz' : W'.zero = M'.ambient.zero),
        let P := Q h a B hB M W hW hc hz
        let P' := Q h' a' B' hB' M' W' hW' hc' hz'
        (Nonempty (Comparison B (acyclicObjects i a) W)) ∧
          (∀ C : Comparison B (acyclicObjects i a) W, P.Constants C) ∧ P.Change ∧
          ∀ F : Entrywise B (acyclicObjects i a) W B' (acyclicObjects i' a') W',
            P.Natural P' F

end KTheoryFoundations.Specs.LocalizationSGrid
