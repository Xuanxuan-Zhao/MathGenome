import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.TimeCompositionSpec

open TimeModelSpec

def OutputLength : Prop :=
  ∀ {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β},
    polyTime ea eb f → ∃ q : Polynomial Nat, ∀ a, (eb (f a)).length ≤ q.eval (ea a).length

def Composition : Prop :=
  ∀ {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → β} {g : β → γ}, polyTime ea eb f → polyTime eb ec g →
    polyTime ea ec (g ∘ f)

def Identity : Prop := ∀ {α : Type} (ea : α → Word), polyTime ea ea id

def ReductionTransitivity : Prop :=
  ∀ {A B C : Language}, manyOneReduction A B → manyOneReduction B C → manyOneReduction A C

def PullbackP : Prop :=
  ∀ {A B : Language}, manyOneReduction A B → inP B → inP A

def TransferNPHard : Prop :=
  ∀ {A B : Language}, manyOneReduction A B → npHard A → npHard B

namespace Scan

open Turing.TM2

variable {K Λ σ : Type} {Γ : K → Type}

/-- An execution reaching a particular configuration within the indicated step bound. -/
def Runs [DecidableEq K] (program : Λ → Stmt Γ Λ σ)
    (a b : Cfg Γ Λ σ) (time : Nat) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (step program) a (some b) time)

/-- Pop one symbol, test it in the finite control, and either push a translated symbol onto
the destination and repeat, or consume the delimiter (if present) and exit. -/
def prefixStmt (source target : K) (again done : Λ)
    (remember : Option (Γ source) → σ) (read : σ → Option (Γ source))
    (keep : Γ source → Bool) (emit : Option (Γ source) → Γ target)
    (finish : σ → σ) : Stmt Γ Λ σ :=
  .pop source (fun _ b => remember b)
    (.branch (fun v => (read v).any keep)
      (.push target (emit ∘ read) (.goto fun _ => again))
      (.load finish (.goto fun _ => done)))

/-- The consumed prefix is transferred in reverse order. All other stacks are preserved,
and each symbol of the prefix costs one step, followed by the stopping step. -/
def PrefixRun : Prop :=
  ∀ {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (program : Λ → Stmt Γ Λ σ) (source target : K) (again done : Λ)
    (remember : Option (Γ source) → σ) (read : σ → Option (Γ source))
    (keep : Γ source → Bool) (emit : Option (Γ source) → Γ target)
    (finish : σ → σ) (S : ∀ k, List (Γ k)) (p rest : List (Γ source)) (v : σ),
    source ≠ target → (∀ b, read (remember b) = b) →
    program again = prefixStmt source target again done remember read keep emit finish →
    S source = p ++ rest → (∀ b ∈ p, keep b = true) → rest.head?.any keep = false →
    Runs program ⟨some again, v, S⟩
      ⟨some done, finish (remember rest.head?),
        Function.update (Function.update S source rest.tail) target
          (p.reverse.map (emit ∘ some) ++ S target)⟩ (p.length + 1)

/-- Use the length of a stack as a unary index. For each index symbol, remove one
symbol of the row, then peek at the selected entry (or report an empty row). -/
def lookupStmt (counter row : K) (again done : Λ)
    (count : σ → Option (Γ counter) → σ) (hasCount : σ → Bool)
    (remember : Option (Γ row) → σ) : Stmt Γ Λ σ :=
  .pop counter count
    (.branch hasCount
      (.pop row (fun v _ => v) (.goto fun _ => again))
      (.peek row (fun _ b => remember b) (.goto fun _ => done)))

/-- A unary lookup costs one step per index symbol plus a final peek. It consumes
the index and the skipped prefix, preserving the suffix and all other stacks. -/
def LookupRun : Prop :=
  ∀ {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (program : Λ → Stmt Γ Λ σ) (counter row : K) (again done : Λ)
    (count : σ → Option (Γ counter) → σ) (hasCount : σ → Bool)
    (remember : Option (Γ row) → σ) (S : ∀ k, List (Γ k)) (v : σ),
    counter ≠ row → (∀ u b, hasCount (count u b) = b.isSome) →
    program again = lookupStmt counter row again done count hasCount remember →
    Runs program ⟨some again, v, S⟩
      ⟨some done, remember ((S row).drop (S counter).length).head?,
        Function.update (Function.update S counter []) row
          ((S row).drop (S counter).length)⟩ ((S counter).length + 1)

/-- The second pass of a copy restores the source and writes the same symbols to the
destination. The first pass uses `prefixStmt` to reverse the source onto the scratch stack. -/
def copyBackStmt {α : Type} [Inhabited α] (scratch source target : K) (again done : Λ)
    (remember : Option α → σ) (read : σ → Option α) : Stmt (fun _ : K => α) Λ σ :=
  .pop scratch (fun _ b => remember b)
    (.branch (fun v => (read v).isSome)
      (.push source (fun v => (read v).getD default)
        (.push target (fun v => (read v).getD default) (.goto fun _ => again)))
      (.goto fun _ => done))

/-- Copying prepends the source word to the destination, preserves the source, and
leaves the scratch stack empty. Both traversals are charged. -/
def CopyRun : Prop :=
  ∀ {K Λ σ α : Type} [DecidableEq K] [Inhabited α]
    (program : Λ → Stmt (fun _ : K => α) Λ σ)
    (source scratch target : K) (start again done : Λ)
    (remember : Option α → σ) (read : σ → Option α) (S : K → List α) (v : σ),
    source ≠ scratch → source ≠ target → scratch ≠ target →
    (∀ b, read (remember b) = b) → S scratch = [] →
    program start = prefixStmt source scratch start again remember read (fun _ => true)
      (fun b => b.getD default) id →
    program again = copyBackStmt scratch source target again done remember read →
    Runs program ⟨some start, v, S⟩
      ⟨some done, remember none, Function.update S target (S source ++ S target)⟩
      ((S source).length + 1 + ((S source).length + 1))

/-- Scan a unary field in the CSP encoding. The stopping register records whether
the separator was found, including when the word is empty or consists only of true bits. -/
def UnaryReadRun : Prop :=
  ∀ {K Λ σ : Type} [DecidableEq K] (program : Λ → Stmt (fun _ : K => Bool) Λ σ)
    (source counter : K) (again done : Λ) (remember : Option Bool → σ)
    (read : σ → Option Bool) (finish : σ → σ) (S : K → Word) (v : σ),
    source ≠ counter → (∀ b, read (remember b) = b) →
    program again = prefixStmt source counter again done remember read id (fun _ => true) finish →
    let w := S source
    let final : Cfg (fun _ : K => Bool) Λ σ :=
      match readUnary w with
      | some (n, tail) =>
        ⟨some done, finish (remember (some false)), Function.update
          (Function.update S source tail) counter (List.replicate n true ++ S counter)⟩
      | none =>
        ⟨some done, finish (remember none), Function.update
          (Function.update S source []) counter (List.replicate w.length true ++ S counter)⟩
    Runs program ⟨some again, v, S⟩ final (w.length + 1)

/-- Emit the CSP unary code for a stack's length. The separator is written first,
then one true bit is prepended for each counter symbol consumed. -/
def UnaryWriteRun : Prop :=
  ∀ {K Λ σ : Type} [DecidableEq K] (program : Λ → Stmt (fun _ : K => Bool) Λ σ)
    (counter target : K) (start again done : Λ) (remember : Option Bool → σ)
    (read : σ → Option Bool) (S : K → Word) (v : σ),
    counter ≠ target → (∀ b, read (remember b) = b) →
    program start = .push target (fun _ => false) (.goto fun _ => again) →
    program again = prefixStmt counter target again done remember read (fun _ => true)
      (fun _ => true) id →
    Runs program ⟨some start, v, S⟩
      ⟨some done, remember none, Function.update (Function.update S counter []) target
        (unary (S counter).length ++ S target)⟩ ((S counter).length + 2)

end Scan
end TopicsUA.CSP.TimeCompositionSpec
