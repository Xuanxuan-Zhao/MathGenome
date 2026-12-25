import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_BinaryModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Transducers

namespace Specs.JointGeometry.DenseReadWord

open BinaryModel Transducers

/-- One extra mark makes the code for index zero distinguishable from a free stack. -/
def indexCode (i : ℕ) : Bits := List.replicate (i + 1) true

/-- The occupied slots form an initial segment of the bank. -/
def storedIndices {k : ℕ} (r : Registers k) (bank : List (Fin k)) (indices : List ℕ) : Prop :=
  indices.length ≤ bank.length ∧
    bank.map r.stack = indices.map indexCode ++ List.replicate (bank.length - indices.length) []

/-- Expand each record in its original position, including records for the same index. -/
def occurrences {n : ℕ} (w : WordData n) : List (Fin n) :=
  w.flatMap fun (i, e) => List.replicate e i

def IndexCodeType := ℕ → Bits
def StoredIndicesType := ∀ {k : ℕ}, Registers k → List (Fin k) → List ℕ → Prop
def OccurrencesType := ∀ {n : ℕ}, WordData n → List (Fin n)
def OccurrencesLength : Prop :=
  ∀ {n : ℕ} (w : WordData n), (occurrences w).length = WordDefs.length w.value

/-- Slots 0, 1, 4, 5 are local work stacks, slot 2 is the shared success flag,
and slot 3 holds the read-only unary index bound. -/
def ReaderContract {k : ℕ} (slots : Fin 6 → Fin k) (counter : Fin k)
    (bank : List (Fin k)) (p : Program k) : Prop :=
  ∃ C : ℕ, ∀ (pre suffix : Bits) (r : Registers k) (n : ℕ),
    0 < n → n ≤ (pre ++ suffix).length → r.head = pre.length →
    r.stack (slots 3) = List.replicate (n - 1) true →
    r.stack (slots 0) = [] → r.stack (slots 1) = [] → r.stack counter = [] →
    r.stack (slots 4) = [] → r.stack (slots 5) = [] →
    (∀ j ∈ bank, r.stack j = []) →
    ∃ z t, p.Executes (pre ++ suffix) r z t ∧ t ≤ C * ((pre ++ suffix).length + 1)^3 ∧
      z.reversed = r.reversed ∧
      (∀ j, j ∉ bank → j ≠ counter → j ≠ slots 0 → j ≠ slots 1 →
        j ≠ slots 2 → j ≠ slots 4 → j ≠ slots 5 → z.stack j = r.stack j) ∧
      (∀ (w : WordData n) (rest : Bits), suffix = encodeWord w ++ rest →
        WordDefs.length w.value ≤ bank.length → (z.view (pre ++ suffix)).2 (slots 2) = some true) ∧
      (z.stack (slots 0) = [] ∧
        if (z.view (pre ++ suffix)).2 (slots 2) == some true then
          ∃ (w : WordData n) (rest : Bits),
            encodeWord w ≠ [] ∧ suffix = encodeWord w ++ rest ∧
            readWord n suffix = some (w, rest) ∧ z.head = (pre ++ encodeWord w).length ∧
            WordDefs.length w.value ≤ bank.length ∧
            storedIndices z bank ((occurrences w).map Fin.val) ∧
            z.stack (slots 1) = [] ∧ z.stack counter = [] ∧
            z.stack (slots 4) = [] ∧ z.stack (slots 5) = []
        else True)

def ReaderExists : Prop :=
  ∀ {k : ℕ} (slots : Fin 6 → Fin k) (counter : Fin k) (bank : List (Fin k)),
    Function.Injective slots → (∀ a, counter ≠ slots a) →
    bank.Nodup → (∀ a, slots a ∉ bank) → counter ∉ bank →
    ∃ p : Program k, ReaderContract slots counter bank p

end Specs.JointGeometry.DenseReadWord
