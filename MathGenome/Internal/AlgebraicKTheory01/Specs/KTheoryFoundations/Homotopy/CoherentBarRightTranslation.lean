import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar

/-! A path model for right translation of the regular left bar module. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.CoherentBarRightTranslationSpec

open ReducedBarSpec
open DerivedBarSegalComparisonSpec (kRealization)
open TopologyModelSpec (IsWeakEquivalence)
open private coarsen from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback

set_option backward.isDefEq.respectTransparency false

open private appendLastVertex includeBeforeLast_natural from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar

/-- The two-entry extension of the base diagram. Horizontal operators fix
the last two vertices. -/
abbrev rightTranslationRows (X : ReducedSimplicialBar.{u}) :
    SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  appendLastVertex.op ⋙ (regularCoherentLeftModule X).rows

/-- Forget the independent factor at the right of the module entry. -/
def rightTranslationInput (X : ReducedSimplicialBar.{u}) :
    rightTranslationRows X ⟶ (regularCoherentLeftModule X).rows where
  app n := X.rows.map (includeBeforeLast (appendLastVertex.obj n.unop)).op
  naturality := by
    intro m n f
    change X.rows.map (appendLastMap (appendLastMap f.unop)).op ≫
        X.rows.map (includeBeforeLast (appendLastVertex.obj n.unop)).op =
      X.rows.map (includeBeforeLast (appendLastVertex.obj m.unop)).op ≫
        X.rows.map (appendLastMap f.unop).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun h ↦ X.rows.map h.op)
      (includeBeforeLast_natural (appendLastMap f.unop)).symm

private abbrev mergeLast (n : SimplexCategory) :
    appendLastVertex.obj n ⟶ appendLastVertex.obj (appendLastVertex.obj n) :=
  appendLastMap (includeBeforeLast n)

/-- Compose the module entry with the factor at its right. -/
def rightTranslationOutput (X : ReducedSimplicialBar.{u}) :
    rightTranslationRows X ⟶ (regularCoherentLeftModule X).rows where
  app n := X.rows.map (mergeLast n.unop).op
  naturality := by
    intro m n f
    change X.rows.map (appendLastMap (appendLastMap f.unop)).op ≫
        X.rows.map (mergeLast n.unop).op =
      X.rows.map (mergeLast m.unop).op ≫ X.rows.map (appendLastMap f.unop).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    have h := congrArg (fun α ↦ appendLastVertex.map α)
      (includeBeforeLast_natural f.unop).symm
    rw [Functor.map_comp, Functor.map_comp] at h
    exact congrArg (fun α ↦ X.rows.map α.op) h

/-- Both legs of the right translation span lie over the same base row. -/
theorem rightTranslation_over (X : ReducedSimplicialBar.{u}) :
    rightTranslationInput X ≫ (regularCoherentLeftModule X).augmentation =
      rightTranslationOutput X ≫ (regularCoherentLeftModule X).augmentation := by
  ext n : 1
  change X.rows.map (includeBeforeLast (appendLastVertex.obj n.unop)).op ≫
      X.rows.map (includeBeforeLast n.unop).op =
    X.rows.map (mergeLast n.unop).op ≫ X.rows.map (includeBeforeLast n.unop).op
  rw [← Functor.map_comp, ← Functor.map_comp]
  have h : includeBeforeLast n.unop ≫ includeBeforeLast (appendLastVertex.obj n.unop) =
      includeBeforeLast n.unop ≫ mergeLast n.unop := by
    ext i : 3
    change (i.castSucc).castSucc =
      (appendLastMap (includeBeforeLast n.unop)).toOrderHom i.castSucc
    rw [appendLastMap_castSucc]
    rfl
  exact congrArg (fun α ↦ X.rows.map α.op) h

private def finalEdge (n : SimplexCategory) :
    ⦋1⦌ ⟶ appendLastVertex.obj (appendLastVertex.obj n) :=
  SimplexCategory.mkOfSucc (Fin.last (n.len + 1))

/-- Read off the independent right factor, which stays fixed under all
horizontal operators. -/
def rightTranslationLabel (X : ReducedSimplicialBar.{u}) :
    rightTranslationRows X ⟶ (Functor.const _).obj (X.rows.obj (op ⦋1⦌)) where
  app n := X.rows.map (finalEdge n.unop).op
  naturality := by
    intro m n f
    change X.rows.map (appendLastMap (appendLastMap f.unop)).op ≫
        X.rows.map (finalEdge n.unop).op =
      X.rows.map (finalEdge m.unop).op ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp]
    have h : finalEdge n.unop ≫ appendLastMap (appendLastMap f.unop) =
        finalEdge m.unop := by
      apply SimplexCategory.Hom.ext_one_left
      · change (appendLastMap (appendLastMap f.unop)).toOrderHom
            (Fin.last (n.unop.len + 1)).castSucc = (Fin.last (m.unop.len + 1)).castSucc
        rw [appendLastMap_castSucc, appendLastMap_last]
      · change (appendLastMap (appendLastMap f.unop)).toOrderHom
            (Fin.last (n.unop.len + 2)) = Fin.last (m.unop.len + 2)
        rw [appendLastMap_last]
    exact congrArg (fun α ↦ X.rows.map α.op) h


abbrev monoidSpace (X : ReducedSimplicialBar.{u}) : TopCat.{u} :=
  (realizedRows X).space.obj (op ⦋1⦌)

abbrev translationLabel (X : ReducedSimplicialBar.{u}) (n : SimplexCategoryᵒᵖ) :
    kRealization.obj ((rightTranslationRows X).obj n) ⟶ monoidSpace X :=
  kRealization.map ((rightTranslationLabel X).app n)

def pointMap {M : TopCat.{u}} (b : M) : TopCat.of PUnit.{u + 1} ⟶ M :=
  TopCat.ofHom (ContinuousMap.const _ b)

/-- Realize the fixed label by its mapping-path pullback in each row. -/
def translationRows (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) : SimplicialSpace.{u} where
  obj n := PathPullbackSpec.space (translationLabel X n) (pointMap b)
  map {m n} f := PathPullbackSpec.map (kRealization.map ((rightTranslationRows X).map f))
    (𝟙 _) (𝟙 _)
    (by
      have h : (rightTranslationRows X).map f ≫ (rightTranslationLabel X).app n =
          (rightTranslationLabel X).app m := by
        have h' := (rightTranslationLabel X).naturality f
        change _ = (rightTranslationLabel X).app m ≫ 𝟙 _ at h'
        simpa only [Category.comp_id] using h'
      rw [Category.comp_id, ← kRealization.map_comp, h])
    (by simp)
  map_id n := by ext x; simp; rfl
  map_comp f g := by ext x; simp only [Functor.map_comp]; rfl

def translationProjection (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    translationRows X b ⟶ rightTranslationRows X ⋙ kRealization where
  app n := @TopCat.ofHom _ _ (translationRows X b |>.obj n).str
    ((rightTranslationRows X ⋙ kRealization).obj n).str
    ⟨fun p ↦ p.val.1, continuous_fst.comp <| continuous_subtype_val.comp <|
      coarsen (PathPullbackSpec.subspace (translationLabel X n) (pointMap b))⟩
  naturality _ _ _ := by ext p; rfl

def translationInput (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    translationRows X b ⟶ (regularCoherentLeftModule X).realizedRows :=
  translationProjection X b ≫ Functor.whiskerRight (rightTranslationInput X) kRealization

def translationOutput (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    translationRows X b ⟶ (regularCoherentLeftModule X).realizedRows :=
  translationProjection X b ≫ Functor.whiskerRight (rightTranslationOutput X) kRealization

def translationAugmentation (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    translationRows X b ⟶ (realizedRows X).space :=
  translationInput X b ≫ (regularCoherentLeftModule X).realizedAugmentation

def translationOver : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (b : monoidSpace X),
    translationOutput X b ≫ (regularCoherentLeftModule X).realizedAugmentation =
      translationAugmentation X b

def translationInputWeakEquivalence : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X → ∀ (b : monoidSpace X) (n : SimplexCategoryᵒᵖ),
    IsWeakEquivalence ((translationInput X b).app n).hom

/-- The module chart uses the augmentation and the last horizontal vertex. -/
def translationSpineChart (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) (n : ℕ) :
    (translationRows X b).obj (op ⦋n⦌) ⟶
      kProd (realizedBarPower X n) ((translationRows X b).obj (op ⦋0⦌)) :=
  let P := translationRows X b
  let a := (translationAugmentation X b).app (op ⦋n⦌) ≫ realizedBarSegalMap X n
  let v := P.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
  @TopCat.ofHom _ _ (P.obj _).str (kProd _ _).str
    ⟨fun x ↦ (a x, v x), by
      let : CompactlyGeneratedSpace (P.obj (op ⦋n⦌)) :=
        kification_cg (PathPullbackSpec.subspace (translationLabel X _) (pointMap b))
      apply continuous_into_kification (A := P.obj (op ⦋n⦌))
        (B := TopCat.of (realizedBarPower X n × P.obj (op ⦋0⦌)))
      exact a.hom.continuous.prodMk v.hom.continuous⟩

def translationSegal : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X → ∀ (b : monoidSpace X) (n : ℕ),
    IsWeakEquivalence (translationSpineChart X b n).hom

def translationZeroFaces : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (b : monoidSpace X),
    let p := (translationProjection X b).app (op ⦋0⦌)
    (translationInput X b).app (op ⦋0⦌) =
      p ≫ kRealization.map (X.rows.map (SimplexCategory.δ (2 : Fin 3)).op) ∧
    (translationOutput X b).app (op ⦋0⦌) =
      p ≫ kRealization.map (X.rows.map (SimplexCategory.δ (1 : Fin 3)).op) ∧
    Nonempty (ContinuousMap.Homotopy
      (p ≫ kRealization.map (X.rows.map (SimplexCategory.δ (0 : Fin 3)).op)).hom
      (ContinuousMap.const _ b))

private def ordinaryRealizationComparison : kRealization.{u} ⟶ SSet.toTop.{u} where
  app A := kifyForget.app (SSet.toTop.obj A)
  naturality _ _ f := kifyForget.naturality (SSet.toTop.map f)

/-- Forget the kification before applying the unit of the realization adjunction. -/
private def ordinaryProjection (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    translationRows X b ⟶ rightTranslationRows X ⋙ SSet.toTop :=
  translationProjection X b ≫ Functor.whiskerLeft (rightTranslationRows X) ordinaryRealizationComparison

/-- A simplicial presentation over the original bar, obtained by keeping the
original simplex in the twice-shifted row and singularizing its path data. -/
def simplicialTranslationRows (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  pullback (Functor.whiskerLeft (rightTranslationRows X) sSetTopAdj.unit)
    (Functor.whiskerRight (ordinaryProjection X b) TopCat.toSSet)

def simplicialProjection (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    simplicialTranslationRows X b ⟶ rightTranslationRows X :=
  pullback.fst _ _

def simplicialTranslation (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    BarModuleDiagram X .left where
  rows := simplicialTranslationRows X b
  augmentation := simplicialProjection X b ≫ rightTranslationInput X ≫
    (regularCoherentLeftModule X).augmentation

def simplicialInput (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    (simplicialTranslation X b).Hom (regularCoherentLeftModule X) (𝟙 X.rows) where
  map := simplicialProjection X b ≫ rightTranslationInput X
  over := by rw [Category.assoc, Category.comp_id]; rfl

def simplicialOutput (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    (simplicialTranslation X b).Hom (regularCoherentLeftModule X) (𝟙 X.rows) where
  map := simplicialProjection X b ≫ rightTranslationOutput X
  over := by
    rw [Category.assoc, Category.comp_id]
    exact congrArg (fun f ↦ simplicialProjection X b ≫ f) (rightTranslation_over X).symm

private def singularProjection (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    simplicialTranslationRows X b ⟶ translationRows X b ⋙ TopCat.toSSet :=
  pullback.snd (Functor.whiskerLeft (rightTranslationRows X) sSetTopAdj.unit)
    (Functor.whiskerRight (ordinaryProjection X b) TopCat.toSSet)

/-- Evaluate the singular path data after realization. -/
def simplicialComparison (X : ReducedSimplicialBar.{u}) (b : monoidSpace X) :
    (simplicialTranslation X b).realizedRows ⟶ translationRows X b :=
  Functor.whiskerLeft _ ordinaryRealizationComparison ≫
    Functor.whiskerRight (singularProjection X b) SSet.toTop ≫
    Functor.whiskerLeft _ sSetTopAdj.counit

def simplicialComparisonProjection : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (b : monoidSpace X),
    simplicialComparison X b ≫ translationProjection X b =
      Functor.whiskerRight (simplicialProjection X b) kRealization

def simplicialZeroFaces : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (b : monoidSpace X),
    let p := kRealization.map ((simplicialProjection X b).app (op ⦋0⦌))
    (simplicialInput X b).realizedMap.app (op ⦋0⦌) =
      p ≫ kRealization.map (X.rows.map (SimplexCategory.δ (2 : Fin 3)).op) ∧
    (simplicialOutput X b).realizedMap.app (op ⦋0⦌) =
      p ≫ kRealization.map (X.rows.map (SimplexCategory.δ (1 : Fin 3)).op) ∧
    Nonempty (ContinuousMap.Homotopy
      (p ≫ kRealization.map (X.rows.map (SimplexCategory.δ (0 : Fin 3)).op)).hom
      (ContinuousMap.const _ b))

def simplicialComparisonWeakEquivalence : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X →
    ∀ (b : monoidSpace X) (n : SimplexCategoryᵒᵖ),
      IsWeakEquivalence ((simplicialComparison X b).app n).hom

def simplicialInputWeakEquivalence : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X → ∀ (b : monoidSpace X) (n : SimplexCategoryᵒᵖ),
    IsWeakEquivalence (SSet.toTop.map ((simplicialInput X b).map.app n)).hom

def simplicialSegal : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X → ∀ (b : monoidSpace X), (simplicialTranslation X b).IsSegal

open Lean in
def simplicialTranslationType := type_of% (@simplicialTranslation)
open Lean in
def simplicialProjectionType := type_of% (@simplicialProjection)
open Lean in
def simplicialInputType := type_of% (@simplicialInput)
open Lean in
def simplicialOutputType := type_of% (@simplicialOutput)
open Lean in
def simplicialComparisonType := type_of% (@simplicialComparison)

open Lean in
def translationSpineChartType := type_of% (@translationSpineChart)
open Lean in
def translationRowsType := type_of% (@translationRows)
open Lean in
def translationProjectionType := type_of% (@translationProjection)
open Lean in
def translationInputType := type_of% (@translationInput)
open Lean in
def translationOutputType := type_of% (@translationOutput)
open Lean in
def translationAugmentationType := type_of% (@translationAugmentation)

end KTheoryFoundations.CoherentBarRightTranslationSpec
