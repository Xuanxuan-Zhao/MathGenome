import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding

namespace TopicsUA.CSP.ConsistencyTableWordsSpec

open FiniteDecisionSpec
open FrameEncodingSpec (frameReply frameWord writeList)
open TimeModelSpec (Word polyTime separatePair unary)
open scoped BigOperators

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Encode a domain mask in the original frame's value order. -/
def maskTokens (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {x : S.Variable} (C : Finset (S.D x)) : List Nat :=
  ((S.values x).filter (· ∈ C)).map fun a => (number a.val).val

def capsWord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) : Word :=
  writeList (writeList unary) (S.vars.map fun x => maskTokens number S (C x))

def capInput (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) : Word :=
  capsWord number S C ++ frameWord number S

def capAtInput (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) : Word :=
  unary (S.vars.idxOf x) ++ writeList unary (maskTokens number S C) ++ frameWord number S

def pinAtInput (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (a : S.D x) : Word :=
  unary (S.vars.idxOf x) ++ unary (number a.val).val ++ frameWord number S

/-- The first field carries the closure bit, the tuple charge and the full mask.
The second field carries the optional raw frame. -/
def capOutput (mask : Word) (closed : Bool) (tuples : Nat) (raw : Option Word) : Word :=
  separatePair (closed :: (unary tuples ++ mask), frameReply raw)

def capResult (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) : Word :=
  capOutput (capsWord number S C)
    (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))))
    (∑ x, (C x).card ^ m) ((S.cap C).map (frameWord number))

/-- The absent tag represents a failed properness or nonemptiness test.
A proper, nonempty mask reports closure even if closure fails. -/
def capAtResult (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) : Word :=
  if C.Nonempty ∧ C ⊂ Finset.univ then
    true :: capOutput (capsWord number S (fun y => if e : x = y then e ▸ C else Finset.univ))
      (decide (Frame.operationClosed (w := w) (Frame.eraseSubtype C))) (C.card ^ m)
      ((capAt S x C).map (frameWord number))
  else []

def pinAtResult (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (a : S.D x) : Word :=
  let C : ∀ y, Finset (S.D y) := fun y => if e : x = y then {e ▸ a} else Finset.univ
  capOutput (capsWord number S C)
    (decide (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype (C y))))
    (∑ y, (C y).card ^ m) ((pinAt S x a).map (frameWord number))

/-- The false priority searches binary absorbers and centers. The true
priority searches PC choices, using the same original variable order. -/
def nonlinearPinResult (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (pc : Bool) : Word :=
  frameReply ((nonlinearPin data S pc).map fun p =>
    unary (S.vars.idxOf p.1) ++ writeList unary (maskTokens number S p.2))

def AllWeakenedTime : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat),
    ∃ run : Word → Word, polyTime id id run ∧
      ∀ S : Frame.{u,0} w, arityBounded k S →
        run (frameWord number S) = frameWord number (allWeakened S)

def CapTime : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat),
    ∃ run : Word → Word, polyTime id id run ∧
      ∀ (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)), arityBounded k S →
        run (capInput number S C) = capResult number S C

def CapAtTime : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat),
    ∃ run : Word → Word, polyTime id id run ∧
      ∀ (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)), arityBounded k S →
        run (capAtInput number S x C) = capAtResult number S x C

def PinAtTime : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat),
    ∃ run : Word → Word, polyTime id id run ∧
      ∀ (S : Frame.{u,0} w) (x : S.Variable) (a : S.D x), arityBounded k S →
        run (pinAtInput number S x a) = pinAtResult number S x a

def NonlinearPinTime : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) (k : Nat) (pc : Bool),
    ∃ run : Word → Word, polyTime id id run ∧
      ∀ S : Frame.{u,0} w, arityBounded k S →
        run (frameWord number S) = nonlinearPinResult data number S pc

end TopicsUA.CSP.ConsistencyTableWordsSpec
