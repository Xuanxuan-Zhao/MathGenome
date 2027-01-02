import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Presentation

open FirstOrder FirstOrder.Language Encodable
namespace PC2D1.FND05.C04_01
open EffectiveSyntax Presentation Oracle
noncomputable section
universe u v w
variable {L : Language.{u,v}} {I : Type w}

/-- One oracle program for all instances, on the standard codes of inputs. -/
def U (X : I → Set ℕ) {α β : Type} [Primcodable α] [Primcodable β]
    (f : I → α → β) : Prop :=
  ∃ e, ∀ i a, encode (f i a) ∈ phi e (X i) (encode a)

abbrev Args := ℕ × List ℕ
def args {D : Type} (val : D → ℕ) {n} (a : Fin n → D) := List.ofFn (val ∘ a)

def Operations (S : Signature L) (B : Model L) (f : Args → ℕ) (r : Args → Bool) :=
  letI := B.interp
  (∀ {n} (g : L.Functions n) (a : Fin n → B.domain),
    f (S.fn.num g, args Subtype.val a) = (Structure.funMap g a).val) ∧
  (∀ {n} (g : L.Relations n) (a : Fin n → B.domain),
    r (S.rel.num g, args Subtype.val a) = true ↔ Structure.RelMap g a)

def Access (S : Signature L) (X : I → Set ℕ) (B : I → Model L) :=
  ∃ f r, U X f ∧ U X r ∧ ∀ i, Operations S (B i) (f i) (r i)

def Compatible (B : Model L) (E : ℕ × ℕ → Bool) :=
  letI := B.interp
  let R := fun a b : B.domain => E (a.val,b.val) = true
  Equivalence R ∧
  (∀ {n} (g : L.Functions n) (a b : Fin n → B.domain), (∀ i, R (a i) (b i)) →
    R (Structure.funMap g a) (Structure.funMap g b)) ∧
  (∀ {n} (g : L.Relations n) (a b : Fin n → B.domain), (∀ i, R (a i) (b i)) →
    (Structure.RelMap g a ↔ Structure.RelMap g b))

def QuotientModel (B Q : Model L) (E : ℕ × ℕ → Bool) (p : ℕ → ℕ) :=
  letI := B.interp
  (∀ a : B.domain, B.test (p a.val) = true ∧ E (p a.val,a.val) = true ∧
    ∀ b : B.domain, E (b.val,a.val) = true → p a.val ≤ b.val) ∧
  (∀ x, Q.test x = true ↔ B.test x = true ∧ p x = x) ∧
  (∀ a b : B.domain, p a.val = p b.val ↔ E (a.val,b.val) = true) ∧
  ∃ π : B.domain → Q.domain, Function.Surjective π ∧ (∀ a, (π a).val = p a.val) ∧
    (letI := Q.interp
     (∀ {n} (g : L.Functions n) (a : Fin n → B.domain),
       π (Structure.funMap g a) = Structure.funMap g (π ∘ a)) ∧
     (∀ {n} (g : L.Relations n) (a : Fin n → B.domain),
       Structure.RelMap g (π ∘ a) ↔ Structure.RelMap g a))

def isoFn {B A : L.Structure ℕ} (f : Iso B A) : ℕ → ℕ :=
  (@Language.Equiv.toEquiv L ℕ ℕ B A f).toFun

namespace Expected
def diagrams : Prop := ∀ {L : Language.{u,v}} (S : Signature L) {I : Type w}
    (X : I → Set ℕ) (B : I → Model L), U X (fun i => (B i).test) →
    (U X (fun i => answer S (B i)) ↔ Access S X B)

def quotients : Prop := ∀ {L : Language.{u,v}} (S : Signature L) {I : Type w}
    (X : I → Set ℕ) (B : I → Model L) (E : I → ℕ × ℕ → Bool),
    U X (fun i => (B i).test) → Access S X B → U X E → (∀ i, Compatible (B i) (E i)) →
    ∃ Q p, U X p ∧ U X (fun i => (Q i : Model L).test) ∧ Access S X Q ∧
      ∀ i, QuotientModel (B i) (Q i) (E i) (p i)

def ordinary : Prop := ∀ {α β : Type} [Primcodable α] [Primcodable β]
    (f : α → β), U (fun _ : Unit => ∅) (fun _ => f) ↔ Computable f

def categoricity : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ),
  fullComputable S A →
  (uniformlyCategorical S A → relativelyCategorical S A) ∧
  (relativelyCategorical S A → computablyCategorical S A) ∧
  (computablyCategorical S A ↔ ∀ B C, copy B A → copy C A →
    fullComputable S B → fullComputable S C → ∃ f : Iso B C, Computable (isoFn f)) ∧
  (relativelyCategorical S A ↔ ∀ B C, copy B A → copy C A →
    ∃ f : Iso B C, functionReducible (isoFn f) (join (fullAtomic S B) (fullAtomic S C))) ∧
  (uniformlyCategorical S A ↔ ∃ e, ∀ B C, copy B A → copy C A →
    ∃ f : Iso B C, computes e (join (fullAtomic S B) (fullAtomic S C)) (isoFn f)) ∧
  (relativelyCategorical S A ↔ ∀ X B C, copy B A → copy C A →
    turingLE (fullAtomic S B) X → turingLE (fullAtomic S C) X →
    ∃ f : Iso B C, functionReducible (isoFn f) X)
end Expected
end
end PC2D1.FND05.C04_01
