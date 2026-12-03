import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.MatrixCornerEquivalence

/-! The induced isomorphism on projective Grothendieck groups. -/

namespace KTheoryFoundations.Specs.Morita

open CategoryTheory
open MatrixCorner (MatrixRing)

universe uR uS vR vS

/-- The given isomorphism on `KZero` sends each projective class to its image class
under the given equivalence of right module categories. -/
def IsInduced {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    (e : RightModuleCat.{uR, max uR vR} R ≌ RightModuleCat.{uS, max uS vS} S)
    (φ : KZero R ≃+ KZero S) : Prop :=
  ∀ (P : FiniteProjective.{uR, max uR vR} R) (Q : FiniteProjective.{uS, max uS vS} S),
    Nonempty (e.functor.obj P.obj ≅ Q.obj) → φ (KZero.of P) = KZero.of Q

/-- A Morita equivalence induces an isomorphism on projective Grothendieck groups,
characterized by its action on projective classes. -/
def InducesKZeroEquivalence : Prop :=
  ∀ {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    (e : RightModuleCat.{uR, max uR vR} R ≌ RightModuleCat.{uS, max uS vS} S),
    ∃! φ : KZero R ≃+ KZero S, IsInduced e φ

/-- The isomorphism induced by the first corner sends the rank-one free class of
the matrix ring to the class of the free column module over the base ring. -/
def MatrixKZeroEquivalence : Prop :=
  ∀ (R : Type uR) [Ring R] (n : ℕ) [NeZero n],
    ∃ φ : KZero (MatrixRing R n) ≃+ KZero R,
      IsInduced (MatrixCorner.equivalence.{uR,uR} R n) φ ∧
        φ (KZero.freeClass (MatrixRing R n)) = KZero.of (freeColumns R n)

end KTheoryFoundations.Specs.Morita
