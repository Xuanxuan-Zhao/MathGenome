import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.TreeNormalForm
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RelativeEnumeration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_01

namespace PC2D1.FND05.C05_01
open Lightface SequenceTrees Oracle FND04.PairData TreeNormalForm
noncomputable section

abbrev num {m} (a : Numbers m) := tupleT (List.ofFn a)
abbrev real {r} (x : Reals r) := interleave (m := 0) Fin.elim0 x
abbrev Trees (m r : ℕ) := Numbers m → SequenceTrees.Tree (Numbers (r+1))
def projects {m r} (T : Trees m r) : Lightface.Relation m r :=
  fun a x => ∃ w : Baire, rows (Fin.cons w x : Reals (r+1)) ∈ body (T a)
def nodeSet {m r} (T : Trees m r) : Set ℕ :=
  {q | ∃ a s, s ∈ (T a).val ∧ q = StringCodes.code (List.ofFn a ++ flatten s)}
def universal {m r} (z : Base) : Lightface.Relation (m+1) r :=
  fun a x => ∃ w, ∀ s, SequenceTrees.initial (inputs (oracle z) x w) s ∈
    synchronized r (a 0) (num (Fin.tail a))

def RecursiveMap {m r n t} (z : Base) (f : Numbers m → Reals r → Numbers n)
    (g : Numbers m → Reals r → Reals t) : Prop :=
  (∃ e, ∀ a x, num (f a x) ∈ phi e (inputOracle z x) (num a)) ∧
  (∃ e, ∀ a x i, real (g a x) i ∈ phi e (inputOracle z x) (pairT (num a) i))

def hit (z : Base) (e s : ℕ) (x : Baire) : Prop :=
  ∃ i ≤ s, ∃ u : Word ℕ, phiStage e (oracle z) i s = some (StringCodes.code u + 1) ∧
    x ∈ cylinder u
def stageTest (z : Base) : Lightface.Relation 2 1 :=
  fun a x => hit z (a 1) (a 0) (x 0)

namespace Expected
def trees : Prop := ∀ {m r} (z : Base) (P : Lightface.Relation m r),
  Sigma11 z P ↔ ∃ T : Trees m r, RecursiveFamily z T ∧ P = projects T

def path : Prop := ∀ m r, ∃ k : ℕ → ℕ, Primrec k ∧
  ∀ (z : Base) (T : Trees m r) e, computes e (oracle z) (characteristic (nodeSet T)) →
    ∀ (a : Numbers (m+1)) (x : Reals (r+1)),
      characteristic {_i : ℕ | SequenceTrees.initial (rows x) (a 0) ∈ (T (Fin.tail a)).val} 0 ∈
        phi (k e) (inputOracle z x) (num a)

def universality : Prop :=
  (∀ m r (z : Base), Sigma11 z (universal (m := m) (r := r) z) ∧
    ∀ P : Lightface.Relation m r, Sigma11 z P →
      ∃ e, ∀ a x, P a x ↔ universal z (Fin.cons e a) x) ∧
  ∃ k : ℕ → ℕ, Primrec k ∧ ∀ {m r} (z : Base) (Q : Lightface.Relation m (r+1)),
    (Arithmetic z Q → ∃ p n, Compiled k z Q p n) ∧
    ∀ p n, Compiled k z Q p n → ∀ a (x : Reals r),
      (∃ y : Baire, Q a (Fin.cons y x)) ↔ universal z (Fin.cons p a) x

def numbers : Prop := ∀ {m r} (z : Base) (P : Lightface.Relation (m+1) r),
  (Sigma11 z P →
    Sigma11 (m := m) (r := r) z (fun a x => ∃ j, P (Fin.cons j a) x) ∧
    Sigma11 (m := m) (r := r) z (fun a x => ∀ j, P (Fin.cons j a) x)) ∧
  (Pi11 z P →
    Pi11 (m := m) (r := r) z (fun a x => ∃ j, P (Fin.cons j a) x) ∧
    Pi11 (m := m) (r := r) z (fun a x => ∀ j, P (Fin.cons j a) x))

def finite : Prop := ∀ {m r} (z : Base) (P Q : Lightface.Relation m r),
  Sigma11 z P → Sigma11 z Q →
    Sigma11 (m := m) (r := r) z (fun a x => P a x ∧ Q a x) ∧
    Sigma11 (m := m) (r := r) z (fun a x => P a x ∨ Q a x)
def projection : Prop := ∀ {m r} (z : Base) (P : Lightface.Relation m (r+1)), Sigma11 z P →
  Sigma11 (m := m) (r := r) z (fun a x => ∃ y : Baire, P a (Fin.cons y x))
def preimage : Prop := ∀ {m r n t} (z : Base) (f : Numbers m → Reals r → Numbers n)
    (g : Numbers m → Reals r → Reals t), RecursiveMap z f g →
    ∀ P : Lightface.Relation n t,
    (Sigma11 z P → Sigma11 (m := m) (r := r) z (fun a x => P (f a x) (g a x))) ∧
    (Pi11 z P → Pi11 (m := m) (r := r) z (fun a x => P (f a x) (g a x)))

def streams : Prop := ∀ A : Set ℕ,
  (Enumeration.CE A ↔ ∃ f, Enumeration.Enumerates f A) ∧
  (Enumeration.CE A ↔ enumerable A ∅) ∧
  ∀ X, enumerable A X ↔ ∃ e, RelativeEnumeration.domain e X = A

def opens : Prop := ∀ z,
  RecursiveTest z (stageTest z) ∧
  (∀ W : Set (Word ℕ), ∀ e, enumerates e (oracle z) (StringCodes.code '' W) →
    ∀ x, ((∃ u ∈ W, x ∈ cylinder u) ↔ ∃ s, hit z e s x) ∧
      (¬ (∃ u ∈ W, x ∈ cylinder u) ↔ ∀ s, ¬ hit z e s x)) ∧
  ∀ U, EffectivelyOpen z U →
    Arithmetic (m := 0) (r := 1) z (fun _ x => x 0 ∈ U) ∧
    Arithmetic (m := 0) (r := 1) z (fun _ x => x 0 ∉ U)
end Expected
end
end PC2D1.FND05.C05_01
