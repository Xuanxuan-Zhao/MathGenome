import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding

namespace TopicsUA.CSP.ClassPinScopeReachWordsSpec

open FrameEncodingSpec (frameWord writeList)
open FiniteDecisionSpec (Frame componentRoots)
open TimeModelSpec (Word unary pairWords polyTime)

universe u

/-- Enumerate the roots of the used-variable scope components in the reference order. -/
def ComponentRootsWords : Prop :=
  ∃ roots : Word → Word, polyTime id id roots ∧
    ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
      (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w),
      roots (frameWord number S) = writeList unary ((componentRoots S).map S.vars.idxOf)

/-- In the original variable numbering, list the entire component of the selected vertex. -/
def ReachedScopeWords : Prop :=
  ∃ reach : Word → Word, polyTime id id reach ∧
    ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
      (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable),
      reach (pairWords (frameWord number S) (unary (S.vars.idxOf x))) =
        writeList unary (((Affine.LearningSpec.reachedScope S.tables x).sort (· ≤ ·)).map S.vars.idxOf)

end TopicsUA.CSP.ClassPinScopeReachWordsSpec
