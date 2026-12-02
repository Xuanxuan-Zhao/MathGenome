import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.SetTheory.Cardinal.Finite
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption

/-! Independent specifications for the obstruction and projections in CS15. -/

namespace TopicsUA.CSP.CyclicObstructionSpec

open UniversalAlgebra

universe s u

variable {S : Signature.{s}} {A : Type u} {p m n : ℕ}

/-- The obstruction from the smallest counterexample argument of CS15. -/
structure Obstruction (M : Algebra S A) [Finite A] (R : Set (Fin p → A)) : Prop where
  prime : p.Prime
  card_lt : Nat.card A < p
  idempotent : AbsorptionSpec.idempotentAlgebra M
  nonempty : R.Nonempty
  subuniverse : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R
  rotate_mem : ∀ ⦃a : Fin p → A⦄, a ∈ R → (a ∘ finRotate p) ∈ R
  no_constant : ∀ a : A, (fun _ : Fin p => a) ∉ R
  no_proper_subalgebra :
    ∀ ⦃U : Set A⦄, IsSubuniverse M U → U ≠ Set.univ →
      ∀ ⦃a : Fin p → A⦄, a ∈ R → ¬ ∀ i, a i ∈ U

def obstructionType :=
  ∀ {S : Signature.{s}} {A : Type u} {p : ℕ}, Algebra S A → [Finite A] → Set (Fin p → A) → Prop

def obstruction : obstructionType.{s, u} := @Obstruction

def blockType := ∀ {A : Type u} {p n : ℕ}, Fin p → n ≤ p → (Fin p → A) → Fin n → A

def block : blockType.{u} :=
  fun {_ _ _} k h a i => a (finCycle k (Fin.castLE h i))

def prefixType := ∀ {A : Type u} {p n : ℕ}, Set (Fin p → A) → n ≤ p → Set (Fin n → A)

def prefixSet : prefixType.{u} :=
  fun {_ _ _} R h => {b | ∃ a ∈ R, ∀ i, b i = a (Fin.castLE h i)}

def prefixClosed : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)},
    IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R → ∀ (h : n ≤ p),
      IsSubuniverse (Algebra.pi (fun _ : Fin n => M)) (prefixSet R h)

private theorem prefix_closed : prefixClosed.{s, u} := by
  rintro S A p n M R hR h σ b hb
  classical
  choose a ha hba using hb
  exact ⟨_, hR σ a ha, fun i => congrArg (M.op σ) (funext fun j => hba j i)⟩

def prefixAlgebraType :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)},
    IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R → ∀ (h : n ≤ p), Algebra S (prefixSet R h)

def prefixAlgebra : prefixAlgebraType.{s, u} :=
  fun {_ _ _ _ _ _} hR h => (prefix_closed hR h).algebra

def shiftMem : Prop :=
  ∀ {A : Type u} {p : ℕ} {R : Set (Fin p → A)},
    (∀ ⦃a : Fin p → A⦄, a ∈ R → (a ∘ finRotate p) ∈ R) →
      ∀ (k : Fin p) {a : Fin p → A}, a ∈ R → a ∘ finCycle k ∈ R

def projectedBlock : Prop :=
  ∀ {A : Type u} {p n : ℕ} {R : Set (Fin p → A)},
    (∀ ⦃a : Fin p → A⦄, a ∈ R → (a ∘ finRotate p) ∈ R) → ∀ (h : n ≤ p) (k : Fin p),
      block k h '' R = prefixSet R h

def prefixNonempty : Prop :=
  ∀ {A : Type u} {p n : ℕ} {R : Set (Fin p → A)}, R.Nonempty → ∀ (h : n ≤ p),
    (prefixSet R h).Nonempty

def prefixFull : Prop :=
  ∀ {A : Type u} {p : ℕ} (R : Set (Fin p → A)), prefixSet R (le_refl p) = R

def prefixSubblock : Prop :=
  ∀ {A : Type u} {p m n k : ℕ} {R : Set (Fin p → A)},
    (∀ ⦃a : Fin p → A⦄, a ∈ R → (a ∘ finRotate p) ∈ R) →
    ∀ (hm : m ≤ p) (hkn : k + n ≤ m), 0 < n →
      (fun (a : Fin m → A) (i : Fin n) => a (Fin.castLE hkn (Fin.natAdd k i))) '' prefixSet R hm =
        prefixSet R (by omega : n ≤ p)

def obstructionNonempty : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p : ℕ} {M : Algebra S A}
    {R : Set (Fin p → A)} [Finite A], Obstruction M R → Nonempty A

def coordinateSurjective : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p : ℕ} {M : Algebra S A}
    {R : Set (Fin p → A)} [Finite A], Obstruction M R → ∀ i : Fin p,
      Function.Surjective (fun a : R => a.val i)

def prefixCoordinateSurjective : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A}
    {R : Set (Fin p → A)} [Finite A], Obstruction M R → ∀ (h : n ≤ p) (i : Fin n),
      Function.Surjective (fun a : prefixSet R h => a.val i)

def prefixOne : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p : ℕ} {M : Algebra S A}
    {R : Set (Fin p → A)} [Finite A], Obstruction M R → ∀ (h : 1 ≤ p), prefixSet R h = Set.univ

def prefixOneIso : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p : ℕ} {M : Algebra S A}
    {R : Set (Fin p → A)} [Finite A] (hR : Obstruction M R) (h : 1 ≤ p),
      ∃ e : AlgIso (prefixAlgebra hR.subuniverse h) M, ∀ a, e a = a.val 0

def minimalRectangleType :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)},
    IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R → n ≤ p → (Fin n → Set A) → Prop

def minimalRectangle : minimalRectangleType.{s, u} :=
  fun {_ _ _ _ _ R} hR h I =>
    (∀ a : Fin _ → _, (∀ i, a i ∈ I i) → a ∈ prefixSet R h) ∧
      AbsorptionSpec.minimalAbsorber (prefixAlgebra hR h)
        {a | ∀ i, a.val i ∈ I i}

def diagonalInvariantType :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)},
    IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R → n ≤ p → Prop

def diagonalInvariant : diagonalInvariantType.{s, u} :=
  fun {_ _ _ _ M _} hR h =>
    ∃ I : Set _, AbsorptionSpec.minimalAbsorber M I ∧ minimalRectangle hR h (fun _ => I)

def rectangleInvariant : diagonalInvariantType.{s, u} :=
  fun {_ _ _ _ M R} hR h =>
    ∀ I : Fin _ → Set _, (∀ i, AbsorptionSpec.minimalAbsorber M (I i)) →
      (∃ a ∈ prefixSet R h, ∀ i, a i ∈ I i) → minimalRectangle hR h I

def nextPrefixRelationType :=
  ∀ {A : Type u} {p n : ℕ} (R : Set (Fin p → A)) (h : n + 1 ≤ p),
    Set (prefixSet R (Nat.le_trans (Nat.le_succ n) h) × A)

def nextPrefixRelation : nextPrefixRelationType.{u} :=
  fun {_ _ _} R h => {z | ∃ a ∈ prefixSet R h,
    (∀ i : Fin _, a i.castSucc = z.1.val i) ∧ a (Fin.last _) = z.2}

def nextPrefixMemIff : Prop :=
  ∀ {A : Type u} {p n : ℕ} (R : Set (Fin p → A)) (h : n + 1 ≤ p)
    (z : prefixSet R (Nat.le_trans (Nat.le_succ n) h) × A),
      z ∈ nextPrefixRelation R h ↔ Fin.snoc z.1.val z.2 ∈ prefixSet R h

def nextPrefixCompatible : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)}
    (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R) (h : n + 1 ≤ p),
      AbsorptionSpec.compatible (prefixAlgebra hR (Nat.le_trans (Nat.le_succ n) h)) M
        (nextPrefixRelation R h)

def nextPrefixSubdirect : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A}
    {R : Set (Fin p → A)} [Finite A], Obstruction M R → ∀ (h : n + 1 ≤ p),
      AbsorptionSpec.subdirect (nextPrefixRelation R h)

def endpointsType := ∀ {A : Type u} {p n : ℕ}, Set (Fin p → A) → n + 1 ≤ p → Set (A × A)

def endpoints : endpointsType.{u} :=
  fun {_ _ _} R h => {z | ∃ a ∈ prefixSet R h, a 0 = z.1 ∧ a (Fin.last _) = z.2}

def restrictedEndpointsType :=
  ∀ {A : Type u} {p n : ℕ}, Set (Fin p → A) → n + 1 ≤ p → Set A → Set (A × A)

def restrictedEndpoints : restrictedEndpointsType.{u} :=
  fun {_ _ n} R h I => {z | ∃ a ∈ prefixSet R h, a 0 = z.1 ∧ a (Fin.last n) = z.2 ∧
    ∀ i : Fin (n + 1), 0 < i.val → i.val < n → a i ∈ I}

def restrictedEndpointsUniv : Prop :=
  ∀ {A : Type u} {p n : ℕ} (R : Set (Fin p → A)) (h : n + 1 ≤ p),
    restrictedEndpoints R h Set.univ = endpoints R h

def restrictedEndpointsSubset : Prop :=
  ∀ {A : Type u} {p n : ℕ} (R : Set (Fin p → A)) (h : n + 1 ≤ p) (I : Set A),
    restrictedEndpoints R h I ⊆ endpoints R h

def endpointsCompatible : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)},
    IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R → ∀ (h : n + 1 ≤ p),
      AbsorptionSpec.compatible M M (endpoints R h)

def restrictedEndpointsCompatible : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)}
    {I : Set A}, IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R →
      IsSubuniverse M I → ∀ (h : n + 1 ≤ p),
        AbsorptionSpec.compatible M M (restrictedEndpoints R h I)

def endpointsSubdirect : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {p n : ℕ} {M : Algebra S A}
    {R : Set (Fin p → A)} [Finite A], Obstruction M R → ∀ (h : n + 1 ≤ p),
      AbsorptionSpec.subdirect (endpoints R h)

end TopicsUA.CSP.CyclicObstructionSpec
