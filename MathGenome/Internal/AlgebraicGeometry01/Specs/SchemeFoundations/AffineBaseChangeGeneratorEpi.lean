import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineBaseChangeTensorSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.AffineBaseChangeGeneratorEpi

open Specs.SchemeFoundations.AffineBaseChangeTensorSections (baseSection)

/-- An additive generating family of base scalars gives a sheaf epimorphism
from the corresponding copies of the module, after an epimorphic quotient
of its pullback. -/
def GeneratorEpi : Prop :=
  ∀ {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    {f : X ⟶ Spec A} {p : Y ⟶ X} {g : Y ⟶ Spec B} {φ : A ⟶ B},
    IsPullback p g f (Spec.map φ) →
    ∀ {F : X.Modules} {G : Y.Modules}, F.IsQuasicoherent → G.IsQuasicoherent →
    ∀ (r : (Scheme.Modules.pullback p).obj F ⟶ G) [Epi r]
      (J : ℕ → Type u) (b : (m : ℕ) → J m → B),
      AddSubgroup.closure (Set.range (fun i : Sigma J => b i.1 i.2)) = ⊤ →
      ∀ (j : (m : ℕ) → J m → (F ⟶ (pushforward p).obj G)),
        (∀ (m : ℕ) (a : J m) {U : X.Opens}, IsAffineOpen U → ∀ x : Γ(F, U),
          (j m a).app U x =
            baseSection g (p ⁻¹ᵁ U) (b m a) •
              r.app (p ⁻¹ᵁ U)
                (((pullbackPushforwardAdjunction p).unit.app F).app U x)) →
        Epi (Sigma.desc (fun m => Sigma.desc (j m)))

end Specs.SchemeFoundations.AffineBaseChangeGeneratorEpi
