import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionSpecialization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SpecializationCycleTransport
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RationalEquivalenceByFibres

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.HorizontalCycleSpecialization

open ProperIntersectionSpecialization
open AssociativityOfProperIntersections (cycleSupport)
open SpecializationCycleTransport (closedCyclePoint)
open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType chowAddCommGroup)

noncomputable section

def cyclePointEmbeddingType :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (r : ℤ),
    CyclePoint X r ↪ CyclePoint Y r

/-- The map on dimension-graded generators is induced by the closed immersion. -/
def cyclePointEmbedding : cyclePointEmbeddingType.{u} := @closedCyclePoint

/-- The map of products with the parameter line induced by the map of bases. -/
def totalSpaceMap {k : Type u} [Field k] {P X : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) (i : X ⟶ P) :
    totalSpace (i ≫ p) ⟶ totalSpace p :=
  pullback.map (i ≫ p) (parameterProjection k) p (parameterProjection k)
    i (𝟙 _) (𝟙 _) (by simp) (by simp)

instance {k : Type u} [Field k] {P X : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) (i : X ⟶ P) [IsClosedImmersion i] :
    IsClosedImmersion (totalSpaceMap p i) := by
  let q := parameterProjection k
  have h : IsPullback (totalSpaceMap p i) (pullback.fst (i ≫ p) q) (pullback.fst p q) i := by
    apply IsPullback.of_right _ _ (IsPullback.of_hasPullback p q).flip
    · simpa [totalSpaceMap, q] using (IsPullback.of_hasPullback (i ≫ p) q).flip
    · simp [totalSpaceMap, q]
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip inferInstance

def reducedClosureIsoType : Prop :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (z : X),
    ∃ e : reducedClosure z ≅ reducedClosure (i z),
      e.hom ≫ reducedClosureι (i z) = reducedClosureι z ≫ i

/-- The lift preserves component coefficients and every rational fibre cycle. -/
def liftHorizontalCycleType : Prop :=
  ∀ {k : Type u} [Field k] {P X : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (i : X ⟶ P) [IsClosedImmersion i] (r : ℤ)
    (η : Cycles (totalSpace p) r),
    Horizontal p η → cycleSupport η ⊆ Set.range (constantFamilyι p i) →
    letI : IsNoetherian P := noetherianOfFiniteType p
    letI : IsNoetherian X := noetherianOfFiniteType (i ≫ p)
    ∃ γ : Cycles (totalSpace (i ≫ p)) r,
      Horizontal (i ≫ p) γ ∧
      γ.embDomain (cyclePointEmbedding (totalSpaceMap p i) r) = η ∧
      totalSpaceMap p i '' cycleSupport γ ⊆ cycleSupport η ∧
      ∀ a : ParameterPoint k,
        properPush i (r - 1) (fiberCycle (i ≫ p) γ a) = fiberCycle p η a

/-- The cuts at two distinct rational points have the same class on the base. -/
def horizontalFibresChowType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (r : ℤ) (γ : Cycles (totalSpace p) r), Horizontal p γ →
    ∀ a b : ParameterPoint k, a ≠ b →
    letI : IsNoetherian X := noetherianOfFiniteType p
    QuotientAddGroup.mk' (RationalEquivalence X (r - 1)) (fiberCycle p γ a) =
      QuotientAddGroup.mk' (RationalEquivalence X (r - 1)) (fiberCycle p γ b)

end
end Specs.SchemeFoundations.HorizontalCycleSpecialization
