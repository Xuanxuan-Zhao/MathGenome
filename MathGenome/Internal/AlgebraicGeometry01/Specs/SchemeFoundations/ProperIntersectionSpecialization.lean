import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AssociativityOfProperIntersections
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveMorphismCalculus

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ProperIntersectionSpecialization

open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)
open _root_.SchemeFoundations.ChowCycleSpecs

noncomputable section

variable {k : Type u} [Field k]

/-- The P06 parameter line over the ground field. -/
abbrev parameterLine (k : Type u) [Field k] :=
  (projectiveSpace (Spec (.of k)) 1).left

abbrev parameterProjection (k : Type u) [Field k] :
    parameterLine k ⟶ Spec (.of k) :=
  (projectiveSpace (Spec (.of k)) 1).hom

abbrev ParameterPoint (k : Type u) [Field k] :=
  {a : Spec (.of k) ⟶ parameterLine k // a ≫ parameterProjection k = 𝟙 _}

abbrev totalSpace {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) :=
  pullback p (parameterProjection k)

abbrev projection {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) :
    totalSpace p ⟶ parameterLine k :=
  pullback.snd p (parameterProjection k)

variable {P Z : Scheme.{u}} (p : P ⟶ Spec (.of k))

/-- The closed copy of the ambient variety above a rational parameter. -/
def fiberInclusion (a : ParameterPoint k) : P ⟶ totalSpace p :=
  pullback.lift (𝟙 P) (p ≫ a.val) (by simp [a.property])

lemma fiberInclusion_isPullback (a : ParameterPoint k) :
    IsPullback (fiberInclusion p a) p (projection p) a.val := by
  apply IsPullback.flip
  apply IsPullback.of_bot
    (t := (IsPullback.of_hasPullback p (parameterProjection k)).flip)
  · simpa [fiberInclusion, Category.assoc, a.property] using IsPullback.id_vert p
  · simp [fiberInclusion]

instance (a : ParameterPoint k) : IsClosedImmersion (fiberInclusion p a) := by
  have : IsClosedImmersion a.val :=
    isClosedImmersion_of_comp_eq_id (parameterProjection k) a.val a.property
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (fiberInclusion_isPullback p a).flip inferInstance

/-- The base change of the family to the specified rational point. -/
abbrev familyFiber (i : Z ⟶ totalSpace p) (a : ParameterPoint k) :=
  pullback (i ≫ projection p) a.val

/-- The family fibre as a closed subscheme of the ambient variety. -/
def familyFiberι (i : Z ⟶ totalSpace p) (a : ParameterPoint k) :
    familyFiber p i a ⟶ P :=
  pullback.fst (i ≫ projection p) a.val ≫ i ≫ pullback.fst p (parameterProjection k)

lemma familyFiber_isPullback (i : Z ⟶ totalSpace p) (a : ParameterPoint k) :
    IsPullback (pullback.fst (i ≫ projection p) a.val) (familyFiberι p i a)
      i (fiberInclusion p a) := by
  have hs : familyFiberι p i a ≫ p = pullback.snd (i ≫ projection p) a.val := by
    simp only [familyFiberι, Category.assoc, pullback.condition]
    rw [← Category.assoc i, ← Category.assoc, pullback.condition]
    simp [a.property]
  apply IsPullback.of_bot (t := fiberInclusion_isPullback p a)
  · rw [hs]
    exact IsPullback.of_hasPullback (i ≫ projection p) a.val
  · apply pullback.hom_ext
    · simp [familyFiberι, fiberInclusion]
    · simp only [Category.assoc, fiberInclusion, pullback.lift_snd]
      rw [← Category.assoc (familyFiberι p i a), hs]
      exact pullback.condition

instance (i : Z ⟶ totalSpace p) [IsClosedImmersion i] (a : ParameterPoint k) :
    IsClosedImmersion (familyFiberι p i a) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (familyFiber_isPullback p i a) inferInstance

/-- The inverse image of a closed subscheme under the first projection. -/
abbrev constantFamilyι {V : Scheme.{u}} (v : V ⟶ P) :
    pullback (pullback.fst p (parameterProjection k)) v ⟶ totalSpace p :=
  pullback.fst _ _

/-- Every integral component with nonzero coefficient dominates the parameter line. -/
def Horizontal {r : ℤ} (c : Cycles (totalSpace p) r) : Prop :=
  ∀ x ∈ c.support, IsDominant (reducedClosureι x.1 ≫ projection p)

/-- Cut every component by the actual scheme-theoretic fibre, with its
generic local lengths, and view the resulting cycle on the ambient variety. -/
def fiberCycle [IsNoetherian P] {r : ℤ} (c : Cycles (totalSpace p) r)
    (a : ParameterPoint k) : Cycles P (r - 1) :=
  c.sum fun x m ↦ m • closedCycle (r - 1) (familyFiberι p (reducedClosureι x.1) a)

/-- Proper intersections with an integral family specialize at both rational
parameters to the Tor products with the corresponding fundamental cycles. -/
def specializationType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P A V : Scheme.{u}}
    [IsIntegral P] [IsIntegral A] [IsIntegral V]
    (p : P ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ (i : A ⟶ totalSpace p) [IsClosedImmersion i]
      (v : V ⟶ P) [IsClosedImmersion v],
    IsDominant (i ≫ projection p) →
    ∀ (a b : ParameterPoint k), a ≠ b →
    ∀ (n dV dA : ℕ),
    topologicalKrullDim P = (n : WithBot ℕ∞) →
    topologicalKrullDim V = (dV : WithBot ℕ∞) →
    topologicalKrullDim A = (dA : WithBot ℕ∞) →
    let e : ℤ := (dV : ℤ) + (dA - 1 : ℤ) - n
    ProperIn (IntersectionSupport v (familyFiberι p i a)) e →
    ProperIn (IntersectionSupport v (familyFiberι p i b)) e →
    ∃ inst : IsNoetherian P,
      letI := inst
      ∃ c : Cycles (totalSpace p) ((dV : ℤ) + (dA - 1 : ℤ) - n + 1),
        Horizontal p c ∧ cycleSupport c ⊆ IntersectionSupport (constantFamilyι p v) i ∧
        toCycle (fiberCycle p c a) =
          toCycle (cycleProduct n (closedCycle dV v)
            (closedCycle ((dA : ℤ) - 1) (familyFiberι p i a))) ∧
        toCycle (fiberCycle p c b) =
          toCycle (cycleProduct n (closedCycle dV v)
            (closedCycle ((dA : ℤ) - 1) (familyFiberι p i b)))

end
end Specs.SchemeFoundations.ProperIntersectionSpecialization
