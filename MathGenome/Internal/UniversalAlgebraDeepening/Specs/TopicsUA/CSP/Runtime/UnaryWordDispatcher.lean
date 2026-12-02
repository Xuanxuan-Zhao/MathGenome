import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.UnaryWordDispatcherSpec

open TimeModelSpec (Word readUnary polyTime)

/-- Select a branch by the first unary tag and pass it the entire input word. -/
def dispatch (tags : List Nat) (branch : Fin tags.length → Word → Word) (w : Word) : Word :=
  match readUnary w with
  | none => []
  | some (tag, _) =>
    match tags.finIdxOf? tag with
    | none => []
    | some i => branch i w

/-- A fixed list of independently certified branches admits a single polynomial-time
finite-alphabet machine, also on inputs with no listed, terminated unary tag. -/
def DispatchTime : Prop :=
  ∀ (tags : List Nat), tags.Nodup →
    ∀ (branch : Fin tags.length → Word → Word),
      (∀ i, polyTime id id (branch i)) →
      polyTime id id (dispatch tags branch)

end TopicsUA.CSP.UnaryWordDispatcherSpec
