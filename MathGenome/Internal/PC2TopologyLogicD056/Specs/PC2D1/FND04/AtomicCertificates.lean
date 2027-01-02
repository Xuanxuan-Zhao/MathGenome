import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CertificateRules

namespace PC2D1.FND04.AtomicCertificates
open Arithmetic HilbertSyntax ProofCheck PABase Graph C03_03 CertificateRules

/-- The arithmetic sublanguage has the same term and formula codes in every
extension by predicate letters. Assign one input slot per listed variable. -/
def instanceAt (d : Code) (xs : List Nat) (t : Nat → T) (a : F) : F :=
  bracket d (List.ofFn fun i : Fin xs.length => (xs.get i,i)) (fun i => t (xs.get i)) a

def signed (d : Code) (a : F) : Prop :=
  ∀ xs : List Nat, xs.Nodup → (∀ i ∈ a.fv, i ∈ xs) →
    valid (a.imp (instanceAt d xs v a)) ∧
    valid (a.neg.imp (instanceAt d xs v a.neg))

def expected : Prop :=
  ∀ (P : List Nat) (s : Presentation) (d : Code), Verified P s d → containsPA s →
  (∀ (t : T) (xs : List Nat) (z : Nat), xs.Nodup → z ∉ xs →
    (∀ i ∈ t.varFinset, i ∈ xs) →
    valid (instanceAt d (xs ++ [z]) (Function.update v z t) (.equal t (v z)))) ∧
  ∀ a b : T, signed d (.equal a b) ∧ ∀ strict, signed d (comparison strict a b)
end PC2D1.FND04.AtomicCertificates
