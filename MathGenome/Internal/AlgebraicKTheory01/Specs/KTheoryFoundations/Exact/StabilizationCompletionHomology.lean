import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationGammaModel

/-! The comparison of the two homology localizations in C07. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open P202Specs.Topology (HasHomotopyInverse)
open scoped Simplicial DirectSum

universe u

namespace KTheoryFoundations.StabilizationCompletionHomologySpec

open Specs.C07 TopologyModelSpec ReducedBarSpec
open GroupCompletionHomologySpec StabilizationGammaModelSpec
open ReducedBarRealizationComparisonSpec (nervePowerIso)
open DerivedBarSegalComparisonSpec (powerProjection)

/-- The group completion theorem's localization data at a single Γ-space. -/
def HomologyLocalizationAt (S : CommutativeMonoidalSpace.{u}) : Prop :=
  ∃ (r : DirectSum.GRing (H (monoidSpace S)))
    (s : DirectSum.GRing (H (completedSpace S))),
    IsSourcePontryagin S r ∧ IsLoopPontryagin S s ∧
    letI := r
    letI := s
    ∃ f : (⨁ n : ℕ, H (monoidSpace S) n) →+* (⨁ n : ℕ, H (completedSpace S) n),
      (∀ (n : ℕ) (a : H (monoidSpace S) n),
        f (DirectSum.of (H (monoidSpace S)) n a) =
          DirectSum.of (H (completedSpace S)) n (Hmap (completion S) n a)) ∧
      IsCentralLocalization (componentDenominators S) f

/-- The loop of the bar of the prescribed inclusion induces an integral homology
isomorphism when the fraction bar deloops the space of fractions. -/
def inclusionLoopMap_homology_isIso : Prop :=
  ∀ (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (M : MonoidalCategory (Core E)) (N : MonoidalCategory (Fractions E)),
    M.toMonoidalCategoryStruct = coreSumStruct →
    N.toMonoidalCategoryStruct = sumStruct →
    letI := M
    letI := N
    ∀ (F : (inclusion (E := E)).CoreMonoidal),
      F.εIso ≍ (inclusionUnit (E := E)) →
      (∀ X Y, F.μIso X Y ≍ inclusionTensor X Y) →
      letI := F.toMonoidal
      ∀ (G : GammaCategories E) (S : CommutativeMonoidalSpace.{u}) (_R : IntervalComparison G),
        S.diagram = G.diagram →
        (∀ (A : FinitePointed) (n : ℕ) (e : A.obj ≃ Option (Fin n))
          (he : e A.obj.point = none),
          (eval (E := E) e he).IsEquivalence ∧
          projectionTuple G e he ⋙ Functor.pi (fun _ : Fin n ↦ oneEval (E := E)) = eval e he ∧
          gammaSegalMap G.diagram e he =
            nerveMap (projectionTuple G e he) ≫ (nervePowerIso _ n).hom ∧
          (∀ i : Fin n, gammaSegalMap G.diagram e he ≫
            powerProjection (G.diagram.obj (circleLevel ⦋1⦌)) i =
            nerveMap (G.push (selectPoint (enumeratedPoint e he i).val
              (enumeratedPoint e he i).property)))) →
        HomologyLocalizationAt S →
        HasHomotopyInverse (monoidalClassifyingUnit (Fractions E)) →
        ∀ n : ℤ, IsIso ((integralHomology n).map
          (TopCat.ofHom (completionMap (monoidalCategorySpaceMap (inclusion (E := E)))).map))

end KTheoryFoundations.StabilizationCompletionHomologySpec
