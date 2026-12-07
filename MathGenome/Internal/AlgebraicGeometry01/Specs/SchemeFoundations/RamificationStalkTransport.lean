import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialRamification

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open SchemeFoundations.LineBundleSpecs (StalkRing)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.RelativeDifferentialRamification
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentials)

namespace Specs.SchemeFoundations.RamificationStalkTransport

universe u

/-- At a closed fixed point, the ramification index and the intrinsic
differential cokernel can be computed in an algebraic model of the stalk. -/
def fixedPointOrders : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ X) (q : X ⟶ Spec (.of k)) [IsFinite f] [Smooth q],
    f ≫ q = q → ClassicallyProjective q → topologicalKrullDim X = 1 →
    Nonconstant f → Separable f →
    ∀ (x : X), IsClosed ({x} : Set X) → ∀ (h : f x = x),
      letI := pointAlgebra q x
      ∀ {A : Type u} [CommRing A] [IsLocalRing A] [Algebra k A]
        (i : StalkRing x ≃ₐ[k] A) (g : A →ₐ[k] A),
        let τ := (X.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom
        (∀ r : StalkRing x, i (f.stalkMap x (τ r)) = g (i r)) →
        ∀ (t : A), Ideal.span {t} = maximalIdeal A →
          ∀ (s : Ω[A⁄k] ≃ₗ[A] A), s (KaehlerDifferential.D k A t) = 1 →
            let v : StalkRing (f x) := τ (i.symm t)
            Ideal.span {v} = maximalIdeal (StalkRing (f x)) ∧
            Ring.ord (StalkRing x) (f.stalkMap x v) = Ring.ord A (g t) ∧
            ∃ df : (Scheme.Modules.pullback f).obj (relativeDifferentials q) ⟶
                relativeDifferentials (f ≫ q),
              IsDifferential f q df ∧ StalkComparison f q df x ∧
              coefficient df x =
                Module.length A (Ω[A⁄k] ⧸ Submodule.span A {KaehlerDifferential.D k A (g t)})

end Specs.SchemeFoundations.RamificationStalkTransport
