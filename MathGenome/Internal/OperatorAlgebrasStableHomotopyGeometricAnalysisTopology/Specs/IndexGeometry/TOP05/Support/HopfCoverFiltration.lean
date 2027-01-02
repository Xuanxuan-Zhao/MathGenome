import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfCoverBasis
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries
open HopfRestrictionSpec
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I] {A : Tables p I} {U V : SpaceLetter p I}
def cup (s : ℕ) (x y : List I → ZMod p) (w : List I) :=
  x (w.take s) * y (w.drop s)
def strip (A : Tables p I) (f : I → ZMod p) (i : I) := if i = A.e then 0 else f i
abbrev Co (p : ℕ) (I : Type) := List I → ZMod p
abbrev Space (p : ℕ) (I : Type) := Submodule (ZMod p) (Co p I)
abbrev Pieces (p : ℕ) (I : Type) := ℕ → Space p I

variable (A : Tables p I)
def Invisible : Space p I where
  carrier := {x | ∀ w, A.e ∉ w → x w = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy w hw => by simp [hx w hw, hy w hw]
  smul_mem' := fun a x hx w hw => by simp [hx w hw]
structure Algebra (A : Tables p I) (C : Pieces p I) : Prop where
  degenerate : ∀ s, Invisible A ≤ C s
  length : ∀ s (x : Co p I), x ∈ C s → ∀ w, A.e ∉ w → x w ≠ 0 → w.length = s
  diff : ∀ s (x : Co p I), x ∈ C s → differential A x ∈ C (s+1)
  mul : ∀ s t x y, x ∈ C s → y ∈ C t → cup s x y ∈ C (s+t)
def slots (V : SpaceLetter p I) (x : Co p I) : Prop :=
  ∀ u v : List I, A.e ∉ u → A.e ∉ v → strip A (fun i => x (u ++ i :: v)) ∈ V

def Forms (V : SpaceLetter p I) (s : ℕ) : Space p I where
  carrier := {x | slots A V x ∧ ∀ w, A.e ∉ w → x w ≠ 0 → w.length = s}
  zero_mem' := by
    refine ⟨?_, fun _ _ h => (h rfl).elim⟩
    intro u v _ _
    convert V.zero_mem using 1
    ext i
    simp [strip]
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨?_,?_⟩
    · intro u v hu hv
      convert V.add_mem (hx u v hu hv) (hy u v hu hv) using 1
      ext i; by_cases e : i = A.e <;> simp [strip,e]
    · intro w hn h
      by_cases e : x w = 0
      · exact hy' w hn (by simpa [e] using h)
      exact hx' w hn e
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    refine ⟨?_,fun w hn h => hx' w hn (right_ne_zero_of_mul (show a*x w ≠ 0 from h))⟩
    intro u v hu hv
    convert V.smul_mem a (hx u v hu hv) using 1
    ext i; by_cases e : i = A.e <;> simp [strip,e]

variable {A}
def emptyWord : Co p I
  | [] => 1
  | _ :: _ => 0

def prepend (A : Tables p I) (f : I → ZMod p) (x : Co p I) : Co p I
  | [] => 0
  | i :: w => strip A f i * x w

inductive Pure (G : Generator A U V) : ℕ → ℕ → Co p I → Prop
  | nil (r) : Pure G r 0 emptyWord
  | cons {r n j t x b} (hb : b ∈ U) (hj : j < G.h) (ht : j+t ≤ r)
      (hx : Pure G t n x) :
      Pure G r (n+1) (prepend A (dualProduct A b (power A G.a j)) x)

variable (G : Generator A U V)
def E (r n : ℕ) : Space p I :=
  Invisible A ⊔ Submodule.span (ZMod p) {x | Pure G r n x}

def ord (i : ℕ) := G.h * (i/2) + i%2

def F : ℕ → Pieces p I
  | 0 => fun _ => Invisible A
  | i+1 => E G (ord G i)

def l := if G.h = 2 then 1 else 2

def Seed : Co p I :=
  if G.h = 2 then prepend A G.a emptyWord else
  ∑ j ∈ Finset.range p, if j = 0 then 0 else
    ((Nat.choose p j / p : ℕ) : ZMod p) •
      prepend A (power A G.a j) (prepend A (power A G.a (p-j)) emptyWord)

def cupPower (s : ℕ) (x : Co p I) : ℕ → Co p I
  | 0 => emptyWord
  | n+1 => cup s x (cupPower s x n)

def Principal (z : Co p I) (k : ℕ) : Prop :=
  l G ∣ k ∧ z ∈ E G (ord G k) k ∧
    (0 < k → ∃ y ∈ E G (ord G k) (k-1),
      z - cupPower (l G) (Seed G) (k/l G) - differential A y ∈ E G (ord G k - 1) k)

structure Filtration : Prop where
  base : F G 1 = Forms A U
  bottom : ∀ s, F G 0 s = Invisible A
  mono : Monotone (F G)
  sub : ∀ i, F G i ≤ Forms A V
  exhaustive : ∀ n x, x ∈ Forms A V n → ∃ i, x ∈ F G i n
  diff : ∀ i s x, x ∈ F G i s → differential A x ∈ F G i (s+1)
  mul : ∀ i j s t x y, x ∈ F G (i+1) s → y ∈ F G (j+1) t →
    cup s x y ∈ F G (i+j+1) (s+t)
  rawMono : Monotone (E G)
  rawDiff : ∀ i s x, x ∈ E G i s → differential A x ∈ E G i (s+1)
  rawMul : ∀ i j s t x y, x ∈ E G i s → y ∈ E G j t →
    cup s x y ∈ E G (i+j) (s+t)

def coverFiltrationSpec : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : Tables p I), Hopf A → ∀ U V, Extension A U V → ∀ G : Generator A U V,
      Algebra A (Forms A U) ∧ Algebra A (Forms A V) ∧ Filtration G

end IndexGeometry.TOP05.HopfSeries
