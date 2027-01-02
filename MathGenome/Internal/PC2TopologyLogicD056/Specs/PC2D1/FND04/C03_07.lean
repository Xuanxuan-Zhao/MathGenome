import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BoundedCertificates

namespace PC2D1.FND04.C03_07
open Arithmetic HilbertSyntax ProofCheck PABase Graph C03_03 CertificateRules AtomicCertificates

def expected : Prop :=
  ∀ (P : List Nat) (s : Presentation) (d : Code), Verified P s d → containsPA s →
  (∀ a : F, Sigma1 a → ∀ xs : List Nat, xs.Nodup → (∀ i ∈ a.fv, i ∈ xs) →
    valid (a.imp (instanceAt d xs v a))) ∧
  (∀ a : Sentence (lang P), Proves (certified P s.toFlags (tester s.E)) a →
    Derives PA (box d a.val)) ∧
  (∀ a b : Sentence (lang P), Derives PA
    ((box d (a.val.imp b.val)).imp ((box d a.val).imp (box d b.val)))) ∧
  ∀ a : Sentence (lang P), Derives PA ((box d a.val).imp (box d (box d a.val)))

end PC2D1.FND04.C03_07
