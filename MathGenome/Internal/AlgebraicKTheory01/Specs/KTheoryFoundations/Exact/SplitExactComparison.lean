import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedIntervalContractibility
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedFiberEquivalence
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationGroupCompletion
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! The space comparison for a small split exact category. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Topology ZeroObject

universe u

namespace KTheoryFoundations.Specs.SplitExactComparison

open C07 C04 MarkedIntervals IntervalProjection StabilizedIntervals StabilizedFiber
open TopologyModelSpec P202Specs.Topology

attribute [local instance] C03.categoryValue hasBinaryBiproducts_of_finite_biproducts
  preservesBinaryBiproducts_of_preservesBiproducts PreservesBinaryBiproducts.preserves

abbrev BFractions (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :=
  classifyingSpace.obj (Cat.of (Fractions E))

abbrev BMarked {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) :=
  classifyingSpace.obj (Cat.of (StabilizedMarked A))

abbrev fractionZero {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :
    BFractions E :=
  classifyingVertex (pair (0 : E) 0)

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

/-- Realizing a strictly constant composite gives the constant-path comparison
from the strict fiber. -/
def constantPathComparison {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (p : C(Y, Z)) (f : C(X, Y)) (z : Z)
    (h : ∀ x, p (f x) = z) : C(X, HomotopyFiber p z) :=
  ⟨fun x => ⟨(f x, ContinuousMap.const _ z), (h x).symm, rfl⟩,
    (f.continuous.prodMk continuous_const).subtype_mk _⟩

variable {A : ExactStructureData E}

/-- The two maps into the same path homotopy fiber specify the comparison.
The split functor is corrected at zero by an isomorphism in the strict fiber. -/
structure Comparison (h : ExtensionBase.IsSplit A) where
  quotient : Marked A ⥤ QuillenObject A
  projection : StabilizedMarked A ⥤ QuillenObject A
  projects : Projects A quotient
  stabilizes : Stabilizes A quotient projection
  pointedProjection : BasedMap (classifyingVertex (markedZero A)) (zeroVertex A)
  projection_formula : pointedProjection.map = (classifyingSpace.map projection.toCatHom).hom
  split : Fractions E ⥤ StabilizedFixed A 0
  isSplit : IsSplitExtensionFunctor h 0 split
  fixedFiber : stabilizedFixedForget A 0 ⋙ projection =
    (Functor.const (StabilizedFixed A 0)).obj (⟨0⟩ : QuillenObject A)
  strict : Fractions E ⥤ projection.Fiber (⟨0⟩ : QuillenObject A)
  strict_iso : Nonempty ((split ⋙ Functor.Fiber.inducedFunctor fixedFiber) ≅ strict)
  toTotal : C(BFractions E, BMarked A)
  total_formula : toTotal =
    (classifyingSpace.map (strict ⋙ Functor.Fiber.fiberInclusion).toCatHom).hom
  over_zero : ∀ x, pointedProjection.map (toTotal x) = zeroVertex A
  total_point : toTotal fractionZero = classifyingVertex (markedZero A)
  toLoops : BasedMap (fractionZero (E := E)) (KBasepoint A)
  toLoops_inverse : HasHomotopyInverse toLoops.map
  fiber_weak : IsWeakEquivalence
    (constantPathComparison pointedProjection.map toTotal (zeroVertex A) over_zero)
  loops_inverse : HasHomotopyInverse (loopsToFiber pointedProjection).map
  comparison : ((loopsToFiber pointedProjection).map.comp toLoops.map).Homotopic
    (constantPathComparison pointedProjection.map toTotal (zeroVertex A) over_zero)

/-- The map of fractions induced by an additive functor applies it to the two
slots and the common summand, using its canonical biproduct isomorphism. -/
def IsFractionMap {D : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    (F : E ⥤ D) [F.Additive] (G : Fractions E ⥤ Fractions D) : Prop :=
  ∃ ho : ∀ X, G.obj X = ⟨fun i => F.obj (X.obj i)⟩,
    ∀ {X Y : Fractions E} (f : Slots.Rep X Y),
      eqToHom (ho X).symm ≫ G.map (Slots.arrow f) ≫ eqToHom (ho Y) =
        Slots.arrow ⟨F.obj f.summand, fun i =>
          (F.mapBiprod f.summand (X.obj i)).symm ≪≫ F.mapIso (f.leg i)⟩

open StabilizationGroupCompletionSpec ReducedBarSpec MonoidalCategory in
open ReducedBarRealizationComparisonSpec (classifyingModel) in
/-- The completion data with the target and inclusion expressed using the
ordinary geometric realization. -/
def GroupCompletion (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :
    Prop :=
  ∃ (M : MonoidalCategory (Core E)) (N : MonoidalCategory (Fractions E)),
    M.toMonoidalCategoryStruct = coreSumStruct ∧
    N.toMonoidalCategoryStruct = sumStruct ∧
    letI := M
    letI := N
    ∃ F : (inclusion (E := E)).CoreMonoidal,
      F.εIso ≍ (inclusionUnit (E := E)) ∧
      (∀ X Y, F.μIso X Y ≍ inclusionTensor X Y) ∧
      letI := F.toMonoidal
      let X := monoidalCategorySpace (Core E)
      let d := monoidalClassifyingUnit (Fractions E)
      ∃ (j : classifyingModel (Core E) ≃ₜ classifyingSpace.obj (Cat.of (Core E)))
        (e : classifyingModel (Fractions E) ≃ₜ BFractions E)
        (q : C(groupCompletion X, BFractions E)),
        (∀ x, j x = x) ∧ (∀ x, e x = x) ∧
        HasHomotopyInverse d ∧
        HasHomotopyInverse q ∧
        (d.comp ((e.symm : C(BFractions E, classifyingModel (Fractions E))).comp q)).Homotopic
          (completionMap (monoidalCategorySpaceMap (inclusion (E := E)))).map ∧
        (q.comp (monoidalClassifyingUnit (Core E))).Homotopic
          ((classifyingSpace.map (inclusion (E := E)).toCatHom).hom.comp j)

/-- The actual loop–fraction comparison, natural up to homotopy for exact
functors with their point-corrected Q-actions and canonical fraction maps. -/
def splitExactComparison : Prop :=
  ∃ (C : ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
        (A : ExactStructureData E) (h : ExtensionBase.IsSplit A), Comparison h)
    (Q : ∀ {E D : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
        [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
        {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D}
        (hF : C01.isExactFunctorValue A B F), ExactMaps hF),
    (∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
      (A : ExactStructureData E) (_ : ExtensionBase.IsSplit A), GroupCompletion E) ∧
    ∀ {E D : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
      [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
      {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D}
      (hA : ExtensionBase.IsSplit A) (hB : ExtensionBase.IsSplit B)
      (hF : C01.isExactFunctorValue A B F),
      letI : F.Additive := hF.choose
      ∃ G : Fractions E ⥤ Fractions D, IsFractionMap F G ∧
        ((Q hF).space.map.comp (C A hA).toLoops.map).Homotopic
          ((C B hB).toLoops.map.comp (classifyingSpace.map G.toCatHom).hom)

end KTheoryFoundations.Specs.SplitExactComparison
