import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.DefinableExpansion
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FullSecondOrder

namespace PC2D1.FND05.OmittedIterates
open PC2D1.FND04 Arithmetic FullSecondOrder

/-- Restrict unary quantification to the second sort. For a unary relation
its extension is obtained by applying it to the constant one-tuple.
Other arities (unused in B) retain full semantics. -/
def restricted {D : Type} [Nonempty D] [(lang []).Structure D] (F : Set (Set D)) :
    SO → (ℕ → D) → Env D → Prop
  | .fo a, v, _ => a.toFOL.Realize v
  | .app r ts, v, e => e r (fun i => (ts i).realize v)
  | .neg a, v, e => ¬restricted F a v e
  | .imp a b, v, e => restricted F a v e → restricted F b v e
  | .conj a b, v, e => restricted F a v e ∧ restricted F b v e
  | .all x a, v, e => ∀ d : D, restricted F a (Function.update v x d) e
  | .bind r a, v, e => ∀ R : Rel D r, (r.1 = 1 → {x | R (fun _ => x)} ∈ F) →
      restricted F a v (Function.update e r R)

def Expected.omission : Prop :=
  ∃ (D : Type) (hd : Nonempty D) (J : (lang []).Structure D),
    letI := hd
    letI := J
    ∃ (F : Set (Set D)) (h : Nonempty F) (b : D),
      letI := h
      let I := Set.range (iter (D := D))
      TwoSort.Models F TwoSort.ACA ∧
      (∀ v e, restricted F B v e) ∧ Z ∈ I ∧ Set.MapsTo S I I ∧
      b ∉ I ∧ I ∉ F ∧ ∀ (v : ℕ → D) e, ¬ Sat B v e

end PC2D1.FND05.OmittedIterates
