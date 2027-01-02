import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StringCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Pair

namespace PC2D1.FND05.StringCodes.Spec
open PC2D1.FND04 PairData

def pairing : Prop := Pair.Spec.projections ∧ Pair.Spec.reconstruction ∧
  Pair.Spec.primitive ∧ Pair.Spec.recoding ∧ Pair.Spec.evaluation

def boundedOperations : Prop := PRScheme.Spec.tuple_iff ∧ PRScheme.Spec.bounded ∧
  PRScheme.Spec.search ∧ PRScheme.Spec.least

def stringPR : Prop := Primrec₂ cons ∧ Primrec code ∧ Primrec head ∧ Primrec tail ∧
  Primrec₂ tails ∧ Primrec₂ read ∧ Primrec length ∧ Primrec decode ∧
  Primrec₂ (fun u (p : ℕ × ℕ) => replace u p.1 p.2) ∧ Primrec₂ concat

def tabulation : Prop := ∀ {α : Type} [Primcodable α] {b : α → ℕ} {f : α → ℕ → ℕ},
  Primrec b → Primrec₂ f → Primrec (fun x => code ((List.range (b x)).map (f x)))

def inverse : Prop := (∀ l, decode (code l) = l) ∧ (∀ u, code (decode u) = u)

def access : Prop := (∀ l, length (code l) = l.length) ∧
  (∀ l i, read (code l) i = l.getD i 0) ∧ (∀ u, length u ≤ u) ∧
  (∀ u i, length u ≤ i → read u i = 0) ∧ (∀ u, 0 < u → tail u < u)

def edits : Prop := (∀ l i a, replace (code l) i a = code (l.set i a)) ∧
  (∀ u i a, length u ≤ i → replace u i a = u) ∧
  (∀ l r, concat (code l) (code r) = code (l ++ r))

end PC2D1.FND05.StringCodes.Spec
