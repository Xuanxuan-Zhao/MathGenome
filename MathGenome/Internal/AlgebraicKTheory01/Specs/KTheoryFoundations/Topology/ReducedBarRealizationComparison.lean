import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BarDelooping
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.LoopSpaceCW

/-! Pointed realization and comparison of reduced bars. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open P202Specs.Topology
open scoped Simplicial Topology

universe u v

namespace KTheoryFoundations.ReducedBarRealizationComparisonSpec

open TopologyModelSpec ReducedBarSpec
open DerivedBarSegalComparisonSpec (simplicialPower powerProjection topologicalPower)

/-- The diagonal of the bisimplicial set whose outer simplicial diagram is the bar. -/
abbrev barDiagonal (X : ReducedSimplicialBar.{u}) : SSet.{u} :=
  bisimplicialDiagonal.obj (Functor.uncurry.obj X.rows)

/-- The unique vertex in the reduced diagonal. -/
def diagonalVertex (X : ReducedSimplicialBar.{u}) : (barDiagonal X) _⦋0⦌ :=
  (X.zeroUnique (op ⦋0⦌)).default

def barDiagonalType := type_of% (@barDiagonal)
def diagonalVertexType := type_of% (@diagonalVertex)

/-- A diagonal simplex uses the same barycentric coordinate in both directions. -/
def DiagonalBarCharts (X : ReducedSimplicialBar.{u})
    (e : realization.obj (barDiagonal X) ≅ realize (realizedRows X).space) : Prop :=
  ∀ (n : SimplexCategory) (a : (barDiagonal X).obj (op n)) (t : simplex.obj n),
    e.hom (simplexMap a t) =
      characteristic (realizedRows X).space n
        (simplexMap (X := X.rows.obj (op n)) a t, t)

def diagonalBarComparison : Prop :=
  ∀ X : ReducedSimplicialBar.{u},
    ∃ e : realization.obj (barDiagonal X) ≅ realize (realizedRows X).space,
      DiagonalBarCharts X e ∧ e.hom (vertex (diagonalVertex X)) = basepoint (realizedRows X)

/-- Naturality is for the actual diagonal and coend maps of the same row map. -/
def diagonalBarComparison_natural : Prop :=
  ∀ {X Y : ReducedSimplicialBar.{u}} (f : X.rows ⟶ Y.rows)
    {e : realization.obj (barDiagonal X) ≅ realize (realizedRows X).space}
    {j : realization.obj (barDiagonal Y) ≅ realize (realizedRows Y).space},
    DiagonalBarCharts X e → DiagonalBarCharts Y j →
    realization.map (bisimplicialDiagonal.map (Functor.uncurry.map f)) ≫ j.hom =
      e.hom ≫ realizeMap (realizedRowsMap f)

/-- The compact-open completion has a CW model with a marked zero-cell. -/
def barLoopCW : Prop :=
  ∀ X : ReducedSimplicialBar.{u},
    ∃ (W : Type u) (t : TopologicalSpace W) (c : @P202.Cellular.CWStructure W t) (w : W),
      letI : TopologicalSpace W := t
      letI : P202.Cellular.CWStructure W := c
      (∃ b : P202.Cellular.Cell W 0, w ∈ P202.Cellular.openCell W 0 b) ∧
        Nonempty (BasedHomotopyEquiv (loopBasepoint (basepoint (realizedRows X))) w)

def barLoopWhitehead : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) {W : Type v} [TopologicalSpace W]
    [P202.Cellular.CWStructure W] (f : C(W, groupCompletion (realizedRows X))),
    IsWeakEquivalence f → HasHomotopyInverse f

def barLoopMap_hasHomotopyInverse : Prop :=
  ∀ {X Y : ReducedSimplicialBar.{u}}
    (f : C(groupCompletion (realizedRows X), groupCompletion (realizedRows Y))),
    IsWeakEquivalence f → HasHomotopyInverse f

def completionMap_of_rowEquivalences : Prop :=
  ∀ {X Y : ReducedSimplicialBar.{u}} (f : X.rows ⟶ Y.rows),
    (∀ n, IsWeakEquivalence ((realizedRowsMap f).app n).hom) →
    IsWeakEquivalence (completionMap (realizedRowsMap f)).map ∧
      HasHomotopyInverse (completionMap (realizedRowsMap f)).map

abbrev classifyingModel (C : Type u) [SmallCategory C] : TopCat.{u} :=
  kification (classifyingSpace.obj (Cat.of C))

abbrev classifyingModelMap {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) : classifyingModel C ⟶ classifyingModel D :=
  kifyFunctor.map (classifyingSpace.map F.toCatHom)

def classifyingModelHomotopy : Prop :=
  ∀ {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (_η : F ⟶ G),
    (classifyingModelMap F).hom.Homotopic (classifyingModelMap G).hom

def monoidalClassifyingUnit_hasHomotopyInverse : Prop :=
  ∀ (C : Type u) [SmallCategory C] [MonoidalCategory C],
    BarDeloopingSpec.IsGrouplike (monoidalCategoryBar C) →
      HasHomotopyInverse (monoidalClassifyingUnit C)

def monoidalClassifyingUnit_natural : Prop :=
  ∀ {C D : Type u} [SmallCategory C] [SmallCategory D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal],
    ((completionMap (monoidalCategorySpaceMap F)).map.comp (monoidalClassifyingUnit C)).Homotopic
      ((monoidalClassifyingUnit D).comp (classifyingModelMap F).hom)

def compareMonoidalClassifyingSpaces : Prop :=
  ∀ {C D : Type u} [SmallCategory C] [SmallCategory D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal],
    BarDeloopingSpec.IsGrouplike (monoidalCategoryBar D) →
    IsWeakEquivalence (completionMap (monoidalCategorySpaceMap F)).map →
    HasHomotopyInverse (monoidalClassifyingUnit D) ∧
    ∃ q : C(groupCompletion (monoidalCategorySpace C), classifyingModel D),
      HasHomotopyInverse q ∧
      ((monoidalClassifyingUnit D).comp q).Homotopic (completionMap (monoidalCategorySpaceMap F)).map ∧
      (q.comp (monoidalClassifyingUnit C)).Homotopic (classifyingModelMap F).hom

/-- A simplex in the nerve of a finite power is a tuple of simplices. -/
def nervePowerIso (C : Type u) [SmallCategory C] (n : ℕ) :
    nerve (Fin n → C) ≅ simplicialPower (nerve C) n :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun a i ↦ a ⋙ Pi.eval (fun _ : Fin n ↦ C) i
        invFun := Functor.pi'
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
    (by intro d d' α; rfl)

def nervePowerIsoType := type_of% (@nervePowerIso)

def nervePowerIso_projection : Prop :=
  ∀ (C : Type u) [SmallCategory C] (n : ℕ) (i : Fin n),
    (nervePowerIso C n).hom ≫ powerProjection (nerve C) i =
      nerveMap (Pi.eval (fun _ : Fin n ↦ C) i)

open CartesianMonoidalCategory

/-- The binary product comparison projects the simplex in each factor. -/
def nerveProductIso (C D : Type u) [SmallCategory C] [SmallCategory D] :
    nerve (C × D) ≅ nerve C ⊗ nerve D :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun a ↦ (a ⋙ CategoryTheory.Prod.fst C D, a ⋙ CategoryTheory.Prod.snd C D)
        invFun := fun p ↦ p.1.prod' p.2
        left_inv := fun f ↦ by cases f; rfl
        right_inv := by rintro ⟨f, g⟩; rfl })
    (by intro d d' α; rfl)

def nerveProductIsoType := type_of% (@nerveProductIso)

def classifyingPowerComparison : Prop :=
  ∀ (C : Type u) [SmallCategory C] (n : ℕ),
    ∃ e : classifyingModel (Fin n → C) ≅ topologicalPower (classifyingModel C) n,
      ∀ x i, e.hom x i = classifyingModelMap (Pi.eval (fun _ : Fin n ↦ C) i) x

def classifyingProductComparison : Prop :=
  ∀ (C D : Type u) [SmallCategory C] [SmallCategory D],
    ∃ e : classifyingModel (C × D) ≅ kProd (classifyingModel C) (classifyingModel D),
      ∀ x, e.hom x = (classifyingModelMap (CategoryTheory.Prod.fst C D) x,
        classifyingModelMap (CategoryTheory.Prod.snd C D) x)

end KTheoryFoundations.ReducedBarRealizationComparisonSpec
