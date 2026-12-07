import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.CanonicalIdealPowerTwistSpecs

open LineBundleSpecs

/-- Cancellation of the ideal line power with the induced equation on local sections. -/
def CompatibleTwist : Prop :=
  ∀ {X : Scheme.{u}} (J W M : X.Modules) (n : ℕ),
    IsLineBundle J →
    ∀ (F : W ≅ tensor (tensorPower J n) M)
      (power : ∀ {N : X.Modules} {U : X.Opens}, Γ(N, U) → (j : ℕ) →
        Γ(tensorPower N j, U)),
      (∀ (N : X.Modules) (U : X.Opens) (s : Γ(N, U)), power s 0 = (1 : Γ(X, U))) →
      (∀ (N : X.Modules) (U : X.Opens) (s : Γ(N, U)) (j : ℕ),
        power s (j + 1) = tensorSection (tensorPower N j) N U (power s j) s) →
      ∃ t : M ≅ tensor W (tensorPower (dual J) n),
        ∀ (U : X.Opens) (a : Γ(J, U)) (b : Γ(dual J, U)) (m : Γ(M, U)) (w : Γ(W, U))
          (ev : tensor (dual J) J ⟶ unit X),
          IsEvaluation J (unit X) ev →
          ev.app U (tensorSection (dual J) J U b a) = (1 : Γ(X, U)) →
          F.hom.app U w = tensorSection (tensorPower J n) M U (power a n) m →
          t.hom.app U m = tensorSection W (tensorPower (dual J) n) U w (power b n)

end SchemeFoundations.CanonicalIdealPowerTwistSpecs
