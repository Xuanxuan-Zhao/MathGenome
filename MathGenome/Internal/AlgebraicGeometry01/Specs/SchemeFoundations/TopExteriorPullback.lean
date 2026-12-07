import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalDifferentialSequence
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.ConormalDifferentialSequence
open Specs.SchemeFoundations.RelativeDifferentialSheaf

universe u

namespace Specs.SchemeFoundations.TopExteriorPullback

/-- Pullback of the top exterior power, with its action on wedges of sections. -/
def Comparison : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (n : ℕ),
    IsLocallyFreeOfRank M n →
    ∃ e : (Scheme.Modules.pullback f).obj (exteriorPower M n) ≅
        exteriorPower ((Scheme.Modules.pullback f).obj M) n,
      ∀ (U : Y.Opens) (v : Fin n → Γ(M, U)),
        e.hom.app (f ⁻¹ᵁ U) (pullSection f (exteriorPower M n) U (exteriorProduct M n U v)) =
          exteriorProduct ((Scheme.Modules.pullback f).obj M) n (f ⁻¹ᵁ U)
            (fun j ↦ pullSection f M U (v j))

/-- The differential sheaf of projective n-space over a field has rank n. -/
def ProjectiveDifferentialsRank : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    IsLocallyFreeOfRank
      (relativeDifferentials (RelativeProjectiveSpace.projectiveSpace (Spec (CommRingCat.of k)) n).hom) n

end Specs.SchemeFoundations.TopExteriorPullback
