import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EffectiveSyntax
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Hilbert
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProofCheck

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace PC2D1.FND05.CertificateSearch
open EffectiveSyntax Enumeration
universe u v
variable {L : Language.{u,v}}

def pattern {n} : PropPattern n → ℕ
  | .atom i => node 0 i.val 0
  | .falsum => 0
  | .imp p q => node 1 (pattern p) (pattern q)

def annotate (S : Signature L) {T : L.Theory} (w : L.Sentence → ℕ) :
    ∀ {p}, HilbertTree T p → ℕ
  | _, .premise s _ => node (Nat.pair 0 0) (sent S s) (w s)
  | _, .taut a f _ => node (Nat.pair 1 0) (pattern a)
      (Encodable.encode (List.ofFn fun i => form S (f i)))
  | _, .inst x p t => node (Nat.pair 2 x) (form S p) (term S t)
  | _, .dist x p q _ => node (Nat.pair 3 x) (form S p) (form S q)
  | _, .refl t => node (Nat.pair 4 0) (term S t) 0
  | _, .replace x p s t => node (Nat.pair 5 x) (form S p) (Nat.pair (term S s) (term S t))
  | q, .mp d e => node (Nat.pair 6 (form S q)) (annotate S w d) (annotate S w e)
  | _, .gen x d => node (Nat.pair 7 x) (annotate S w d) 0

def consequences (S : Signature L) (T : L.Theory) :=
  sent S '' {s | T ⊨ᵇ s}

namespace Spec
def certificates : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (T : L.Theory),
  CE (sent S '' T) →
  ∃ (r : FND04.PRScheme 2) (w : L.Sentence → ℕ) (check : ℕ → ℕ),
    (∀ s, s ∈ T ↔ ∃ i, r.eval ![sent S s,i] = 1) ∧
    (∀ s ∈ T, r.eval ![sent S s,w s] = 1) ∧ Computable check ∧
    (∀ {p} (d : HilbertTree T p), check (annotate S w d) = form S p) ∧
    (∀ n, check n ≠ 0 → ∃ p, form S p = check n ∧ Hilbert.Derives T p) ∧
    (∀ p, (∃ n, check n = form S p) ↔ Hilbert.Derives T p) ∧
    (∀ s, (∃ n, check n = sent S s) ↔ T ⊨ᵇ s) ∧
    (∀ (U : FND04.HilbertSyntax.Theory L), T = FND04.Hilbert.translate U →
      ∀ a : FND04.HilbertSyntax.Formula L, (∃ n, check n = form S (FND04.Hilbert.encode a.toFOL)) ↔
        FND04.HilbertSyntax.Derives U a)

def search : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (T : L.Theory),
  CE (sent S '' T) → CE (consequences S T)

open FND04 ProofCheck in
def arithmetic : Prop := ∀ P (T : Presentation), ∃ c : Parts,
  Correct P T.toFlags c ∧ Primrec₂ (tester (V c T.E)) ∧
  ∀ a : Arithmetic.Fm P, (∃ n, tester (V c T.E) n (SyntaxCodes.form a) = 1) ↔
    JointFoundations.FND03.Hilbert.Derives
      (FND04.Hilbert.translate (certified P T.toFlags (tester T.E))) (FND04.Hilbert.encode a.toFOL)
end Spec
end PC2D1.FND05.CertificateSearch
