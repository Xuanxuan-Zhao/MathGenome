import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

/-! Specifications for CS06, the elementary implications of cyclicity. -/

namespace TopicsUA.CSP.CyclicImplicationsSpec

open OperationIdentitiesSpec

universe u

def cyclicImpliesWNU : Prop :=
  ∀ {A : Type u} {n : Nat} {c : (Fin n → A) → A},
    cyclic c → wnu c

def cyclicHasSiggersMinor : Prop :=
  ∀ {A : Type u} {n : Nat} {c : (Fin n → A) → A}, cyclic c →
    ∃ slots : Fin n → Fin 4, siggers (fun args => c (fun i => args (slots i)))

def cloneCyclicImpliesSiggers : Prop :=
  ∀ {A : Type u} (C : ∀ n : Nat, ((Fin n → A) → A) → Prop),
    (∀ {n : Nat} (i : Fin n), C n (fun args => args i)) →
    (∀ {m n : Nat} {f : (Fin m → A) → A} {g : Fin m → (Fin n → A) → A},
      0 < m → 0 < n → C m f → (∀ i, C n (g i)) →
        C n (fun args => f (fun i => g i args))) →
    (∃ (n : Nat) (c : (Fin n → A) → A), C n c ∧ cyclic c) →
    ∃ s : (Fin 4 → A) → A, C 4 s ∧ siggers s

def wnuImpliesTaylor : Prop :=
  ∀ {A : Type u} {n : Nat} {w : (Fin n → A) → A},
    wnu w → taylor w

def siggersImpliesTaylor : Prop :=
  ∀ {A : Type u} {s : (Fin 4 → A) → A},
    siggers s → taylor s

end TopicsUA.CSP.CyclicImplicationsSpec
