import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.TraceDualityForLineBundles
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.LineBundleSpecs (unit)
open scoped AlgebraicGeometry ZeroObject

universe u

namespace Specs.SchemeFoundations.CurveRiemannRoch

open TraceDualityForLineBundles (IsProjectiveOver globalOne)
open SmoothProjectiveDuality (HSheaf)
open RelativeDifferentialSheaf (relativeDifferentialForms)

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The degree of a Cartier divisor, using the orders of representatives of
its stalk classes and the degrees of the residue fields. -/
def cartierDegree (p : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
    [IsLocallyNoetherian X] (D : CartierDiv X) : ℤ :=
  ∑ᶠ x : X, p.residueDegree x • Scheme.ord (D.toMul.val ⟨x, trivial⟩).out.val x

/-- The genus is the dimension of the first cohomology of the structure sheaf. -/
abbrev genus (p : X ⟶ Spec (CommRingCat.of k)) : ℕ :=
  Module.finrank k (HSheaf p (unit X) 1)

/-- The dimension of the global sections of the divisor line bundle. -/
abbrev h0 (p : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] (D : CartierDiv X) : ℕ :=
  Module.finrank k (HSheaf p (associatedModule D) 0)

/-- The structure sheaf has only scalar global sections. Cohomology of
quasi-coherent modules vanishes above degree one. For every canonical
divisor, the canonical degree and divisor Riemann–Roch identities hold. -/
def RiemannRochStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p],
    IsProjectiveOver p → topologicalKrullDim X = 1 →
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    (∃ e : k ≃ₗ[k] HSheaf p (unit X) 0, e 1 = globalOne p) ∧
    (∀ (F : X.Modules), F.IsQuasicoherent → ∀ q : ℕ, 2 ≤ q → IsZero (HSheaf p F q)) ∧
    ∀ (K : CartierDiv X), Nonempty (associatedModule K ≅ relativeDifferentialForms p 1) →
      cartierDegree p K = 2 * (genus p : ℤ) - 2 ∧
      ∀ D : CartierDiv X,
        (h0 p D : ℤ) - (h0 p (K - D) : ℤ) = cartierDegree p D + 1 - (genus p : ℤ)

end Specs.SchemeFoundations.CurveRiemannRoch
