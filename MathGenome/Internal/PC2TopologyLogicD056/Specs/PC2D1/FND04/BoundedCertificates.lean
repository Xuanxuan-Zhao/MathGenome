import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.AtomicCertificates

namespace PC2D1.FND04.BoundedCertificates
open Arithmetic ProofCheck PABase C03_03 CertificateRules AtomicCertificates

def expected : Prop :=
  ∀ (P : List Nat) (s : Presentation) (d : Code), Verified P s d → containsPA s →
    ∀ a : F, Delta0 a → signed d a

end PC2D1.FND04.BoundedCertificates
