import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_BinaryModel
import Mathlib.Data.List.Basic

namespace Specs.JointGeometry.ReplacementReduction

open BinaryModel

/-- The exponent sum, including all contributions from repeated indices. -/
def weight {n : ℕ} (w : WordData n) : ℕ :=
  (w.map Prod.snd).sum

def bounded (d : ℕ) (a : ReplacementInput) : Bool :=
  a.rules.all (fun (u, v) => decide (weight u ≤ d ∧ weight v ≤ d)) &&
    decide (weight a.left = 1 ∧ weight a.right = 1)

/-- Numbers are assigned consecutively, in first occurrence order. -/
def letters (a : ReplacementInput) : List (Fin a.arity) :=
  (((a.rules.flatMap fun (u, v) => u ++ v) ++ a.left ++ a.right).filterMap
    fun (i, e) => if e = 0 then none else some i).eraseDups

def renumber {n : ℕ} (alphabet : List (Fin n)) (w : WordData n) :
    WordData alphabet.length :=
  w.filterMap fun (i, e) =>
    if e = 0 then none
    else (alphabet.finIdxOf? i).map fun j => (j, e)

/-- Equal monomials cancel under the value map. -/
def difference {n : ℕ} (u v : WordData n) : PolynomialData n :=
  [(1, u), (-1, v)]

def translate (a : ReplacementInput) : IdealInput :=
  let alphabet := letters a
  ⟨alphabet.length, a.rules.map fun (u, v) => difference (renumber alphabet u) (renumber alphabet v),
    difference (renumber alphabet a.left) (renumber alphabet a.right)⟩

/-- Use the empty string, which is not an ideal input, for rejected encodings. -/
def sparseOutput (d : ℕ) (x : Bits) : Bits :=
  match readReplacement x with
  | some (a, []) =>
      if encodeReplacement a = x ∧ bounded d a then encodeIdeal (translate a) else []
  | _ => []

/-- Enumerate rectangular tuples with digits 0 through n. Digit n is padding. -/
def tuples (n : ℕ) : ℕ → List (List (Fin (n + 1)))
  | 0 => [[]]
  | k + 1 => (List.finRange (n + 1)).flatMap fun i => (tuples n k).map (i :: ·)

/-- Nondecreasing padded tuples represent the monomials of degree at most k.
The last digit is padding and contributes no variable. -/
def denseWords (n k : ℕ) : List (WordData n) :=
  ((tuples n k).filter fun t => decide (t.Pairwise (· ≤ ·))).map fun t =>
    t.filterMap fun i => if h : i.val < n then some (⟨i.val, h⟩, 1) else none

def denseEncode (n : ℕ) (generators : List (List ℚ)) (query : List ℚ) : Bits :=
  encodeNat n ++ encodeList (encodeList encodeRat) generators ++ encodeList encodeRat query

def denseData (n k : ℕ) (cs : List ℚ) : PolynomialData n :=
  cs.zip (denseWords n k)

def denseLanguage (k : ℕ) : Language := fun x =>
  ∃ (n : ℕ) (gs : List (List ℚ)) (q : List ℚ),
    x = denseEncode n gs q ∧
    (∀ g ∈ gs, g.length = (denseWords n k).length) ∧ q.length = (denseWords n k).length ∧
    (denseData n k q).value ∈ Ideal.span {p | p ∈ gs.map (fun g => (denseData n k g).value)}

noncomputable def denseCoefficients {n : ℕ} (k : ℕ) (p : PolynomialData n) : List ℚ :=
  (denseWords n k).map fun w => p.value.coeff w.value

noncomputable def denseOutput (d : ℕ) (x : Bits) : Bits :=
  match readReplacement x with
  | some (a, []) =>
      if encodeReplacement a = x ∧ bounded d a then
        let b := translate a
        denseEncode b.arity (b.generators.map (denseCoefficients (max d 1)))
          (denseCoefficients (max d 1) b.query)
      else []
  | _ => []

def BoundedCorrect : Prop :=
  ∀ (d : ℕ) (a : ReplacementInput), bounded d a = true ↔ a.HasBoundedSides d

def TranslationCorrect : Prop :=
  ∀ a : ReplacementInput, a.Accepts ↔ (translate a).Accepts

def TranslationBounds : Prop :=
  ∀ (d : ℕ) (a : ReplacementInput), a.HasBoundedSides d →
    let b := translate a
    b.arity ≤ (encodeReplacement a).length ∧
    (∀ p ∈ b.generators, ∀ t ∈ p, (t.1 = 1 ∨ t.1 = -1) ∧ weight t.2 ≤ d) ∧
    (∀ t ∈ b.query, (t.1 = 1 ∨ t.1 = -1) ∧ weight t.2 = 1)

def DenseEnumeration : Prop :=
  ∀ n k, ((denseWords n k).map WordData.value).Nodup ∧
    (∀ w : WordDefs.Word (Fin n), w ∈ (denseWords n k).map WordData.value ↔
      WordDefs.length w ≤ k) ∧
    (denseWords n k).length ≤ (n + 1) ^ k

def SparseCorrect : Prop :=
  ∀ d x, boundedReplacementLanguage d x ↔ idealMembershipLanguage (sparseOutput d x)

def DenseCorrect : Prop :=
  ∀ d x, boundedReplacementLanguage d x ↔ denseLanguage (max d 1) (denseOutput d x)

def SparseTime : Prop :=
  ∀ d, PolyTimeComputable (sparseOutput d)

def DenseTime : Prop :=
  ∀ d, PolyTimeComputable (denseOutput d)

def SparseReduction : Prop :=
  ∀ d, PolyTimeManyOne (boundedReplacementLanguage d) idealMembershipLanguage

def DenseReduction : Prop :=
  ∀ d, PolyTimeManyOne (boundedReplacementLanguage d) (denseLanguage (max d 1))

end Specs.JointGeometry.ReplacementReduction
