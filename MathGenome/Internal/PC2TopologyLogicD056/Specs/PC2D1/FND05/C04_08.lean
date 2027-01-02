import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RelativeEnumeration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_07
open FirstOrder FirstOrder.Language Encodable
namespace PC2D1.FND05.C04_08
open EffectiveSyntax Oracle C04_07
noncomputable section
universe u v w
variable {L : Language.{u,v}} {M : Type w} {m k : ℕ}

abbrev code {α : Type} [Primcodable α] (x : α) := encode x

def relation (R : (Fin k → M) → Prop) (g : ℕ ≃ M) : Set ℕ :=
  {x | ∃ t : Fin k → ℕ, code t = x ∧ R (g ∘ t)}

/-- Existential syntax in disjunctive normal form, with the disjunction
taken over the list. Each clause binds y₀,...,yₙ₋₁. Its matrix conjoins
pairwise disequalities on the first d slots, equations pᵢ=yᵤᵢ and xⱼ=yᵣⱼ,
and arbitrary signed atoms on y. Negative nonatom codes denote tautologies.
Taking d=0 allows arbitrary repetitions. -/
def Matrix (S : Signature L) (A : L.Structure M) (p : Fin m → M) (x : Fin k → M)
    (d : ℕ) (a : Fin m → ℕ) (r : Fin k → ℕ) (l : Log) (y : ℕ → M) : Prop :=
  letI := A
  Function.Injective (fun i : Fin d => y i.val) ∧
  y ∘ a = p ∧ y ∘ r = x ∧
  ∀ q ∈ l, ∀ b, Atom S q.1 b → (b.Realize y ↔ q.2 = true)

/-- A computable stream with blanks, coding a c.e. list. Only printed
clauses need to be well formed. The bound n makes the assignment finite. -/
def Defines (S : Signature L) (A : L.Structure M) (R : (Fin k → M) → Prop)
    (p : Fin m → M) : Prop :=
  ∃ (print : ℕ → Bool) (n d : ℕ → ℕ) (a : ℕ → Fin m → ℕ)
    (r : ℕ → Fin k → ℕ) (l : ℕ → Log),
    Computable print ∧ Computable n ∧ Computable d ∧ Computable a ∧ Computable r ∧
    Computable l ∧
    (∀ s, print s = true → d s ≤ n s ∧ (∀ i, a s i < n s) ∧ (∀ i, r s i < n s) ∧
      ∀ q ∈ l s, (q.2 = true → ∃ b, Atom S q.1 b) ∧
        ∀ b, Atom S q.1 b → ∀ i ∈ b.freeVarFinset, i < n s) ∧
    ∀ x, R x ↔ ∃ s, print s = true ∧ ∃ y, Matrix S A p x (d s) (a s) (r s) (l s) y

def Works (S : Signature L) (A : L.Structure M) (R : (Fin k → M) → Prop)
    (e : ℕ) (g : ℕ ≃ M) := enumerates e (diagramOf S A g) (relation R g)

def Expected.intrinsic : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) {M : Type w} (A : L.Structure M),
  (ℕ ≃ M) → ∀ {k} (R : (Fin k → M) → Prop),
  ((∀ g, ∃ e, Works S A R e g) ↔ ∃ (m : ℕ) (p : Fin m → M), Defines S A R p) ∧
  ((∃ e, ∀ g, Works S A R e g) ↔ Defines S A R (Fin.elim0 : Fin 0 → M))
/-- A printed formula existentially binds the n slots, with named
parameter and argument positions a and r. Its body is an unrestricted
quantifier-free formula in these slots, with optional distinctness and
literal conjuncts as in Matrix. Taking d=0 and l=[] leaves just the
arbitrary body and the bindings of the named slots. -/
def ExistentialList (S : Signature L) (A : L.Structure M) (R : (Fin k → M) → Prop)
    (p : Fin m → M) : Prop :=
  ∃ (print : ℕ → Bool) (n d : ℕ → ℕ) (a : ℕ → Fin m → ℕ)
    (r : ℕ → Fin k → ℕ) (l : ℕ → Log) (φ : ℕ → L.Formula ℕ),
    Computable print ∧ Computable n ∧ Computable d ∧ Computable a ∧ Computable r ∧
    Computable l ∧ Computable (fun s => form S (φ s)) ∧
    (∀ s, print s = true → (φ s).IsQF ∧ (∀ i ∈ (φ s).freeVarFinset, i < n s) ∧ d s ≤ n s ∧ (∀ i, a s i < n s) ∧ (∀ i, r s i < n s) ∧
      ∀ q ∈ l s, (q.2 = true → ∃ b, Atom S q.1 b) ∧
        ∀ b, Atom S q.1 b → ∀ i ∈ b.freeVarFinset, i < n s) ∧
    ∀ x, R x ↔ ∃ s, print s = true ∧ ∃ y, Matrix S A p x (d s) (a s) (r s) (l s) y ∧
      (letI := A; (φ s).Realize y)

def SourceWorks (S : Signature L) (A : L.Structure M) (R : (Fin k → M) → Prop)
    (e : ℕ) (g : ℕ ≃ M) :=
  enumerates e (diagramOf S A g) (Enumeration.relationCode (fun t => R (g ∘ t)))

def Expected.intrinsicGeneral : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) {M : Type w} (A : L.Structure M),
  (ℕ ≃ M) → ∀ {k} (R : (Fin k → M) → Prop),
  ((∀ g, ∃ e, SourceWorks S A R e g) ↔ ∃ (m : ℕ) (p : Fin m → M), ExistentialList S A R p) ∧
  ((∃ e, ∀ g, SourceWorks S A R e g) ↔ ExistentialList S A R (Fin.elim0 : Fin 0 → M))
end
end PC2D1.FND05.C04_08
