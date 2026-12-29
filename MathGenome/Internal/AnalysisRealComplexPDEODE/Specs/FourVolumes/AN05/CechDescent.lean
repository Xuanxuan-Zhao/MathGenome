import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LongExact
import Mathlib.Topology.Metrizable.Basic

noncomputable section
open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Cech
open Godement
variable {X : TopCat.{u}}

structure Cover (X : TopCat.{u}) where
  size : ℕ
  sets : Fin size → Opens X
  covers : ∀ x : X, ∃ i, x ∈ sets i

abbrev Idx (U : Cover X) := Fin U.size

structure Refinement (V U : Cover X) where
  idx : Idx V → Idx U
  le : ∀ i, V.sets i ≤ U.sets (idx i)

variable {U V : Cover X} {A B : AbSheaf X}

abbrev Sec (A : AbSheaf X) (W : Opens X) := ↥(A.obj.obj (op W))

def res (A : AbSheaf X) {W T : Opens X} (h : T ≤ W) : Sec A W →+ Sec A T :=
  (A.obj.map (homOfLE h).op).hom

/-- Only evaluations on subopens of the tuple intersection are used. -/
abbrev Raw (U : Cover X) (A : AbSheaf X) :=
  (W : Opens X) → List (Idx U) → Sec A W

def Fits (U : Cover X) (W : Opens X) (l : List (Idx U)) : Prop :=
  ∀ i ∈ l, W ≤ U.sets i

/-- Arity k means cover degree k-1, including the augmentation at k=0.
Naturality identifies entries with sections on the whole intersection. -/
structure Good (k : ℕ) (a : Raw U A) : Prop where
  natural : ∀ W T (h : T ≤ W) l, Fits U W l → res A h (a W l) = a T l
  support : ∀ W l, Fits U W l → l.length ≠ k → a W l = 0
  repeat_zero : ∀ W l, Fits U W l → ¬l.Nodup → a W l = 0
  swap : ∀ W s i j t, Fits U W (s ++ i :: j :: t) →
    a W (s ++ i :: j :: t) = -a W (s ++ j :: i :: t)

def Agree (a b : Raw U A) : Prop := ∀ W l, Fits U W l → a W l = b W l

def boundary {ι G : Type*} [AddCommGroup G] (f : List ι → G) : List ι → G
  | [] => 0
  | i :: l => f l - boundary (fun t => f (i :: t)) l

def δ (a : Raw U A) : Raw U A := fun W => boundary (a W)

def push (f : A ⟶ B) (a : Raw U A) : Raw U B :=
  fun W l => f.hom.app (op W) (a W l)

def pull (r : Refinement V U) (a : Raw U A) : Raw V A :=
  fun W l => a W (l.map r.idx)

def aug (U : Cover X) (c : Sec A ⊤) : Raw U A :=
  fun W l => if l = [] then res A le_top c else 0

def rowType : Prop :=
  ∀ {X : TopCat.{u}} (U : Cover X) (A : AbSheaf X), flabby A →
    (∀ a : Raw U A, Good 0 a → Agree (δ a) 0 → Agree a 0) ∧
    (∀ k (a : Raw U A), Good k a → Good (k+1) (δ a) ∧ Agree (δ (δ a)) 0) ∧
    ∀ k (a : Raw U A), Good (k+1) a → Agree (δ a) 0 →
      ∃ b : Raw U A, Good k b ∧ Agree (δ b) a

abbrev I (A : AbSheaf X) (n : ℕ) := (term (germs X) n).obj A
abbrev d (A : AbSheaf X) (n : ℕ) : I A n ⟶ I A (n+1) :=
  (differential (germs X) n).app A

/-- Descend a resolution-degree n entry of arity k to an A-entry.
At degree zero identify the entry through the germs embedding. -/
def Steps (U : Cover X) (A : AbSheaf X) :
    (n k : ℕ) → Raw U (I A n) → Raw U A → Prop
  | 0, _, c, z => Agree (push ((germs X).app A) z) c
  | n+1, k, c, z => ∃ a : Raw U (I A n), Good k a ∧
      Agree (push (d A n) a) c ∧ Steps U A n (k+1) (δ a) z

def descentType : Prop :=
  ∀ {X : TopCat.{u}} [CompactSpace X] [MetrizableSpace X] (A : AbSheaf X)
    (n : ℕ) (c : Sec (I A (n+1)) ⊤), (d A (n+1)).hom.app (op ⊤) c = 0 →
    ∀ U : Cover X, ∃ V : Cover X, Nonempty (Refinement V U) ∧
      ∃ z : Raw V A, Good (n+2) z ∧ Agree (δ z) 0 ∧
        Steps V A (n+1) 1 (δ (aug V c)) z

def primitiveType : Prop :=
  ∀ {X : TopCat.{u}} (A : AbSheaf X) (n : ℕ) (c : Sec (I A (n+1)) ⊤)
    (U : Cover X) (z : Raw U A), Good (n+2) z →
    Steps U A (n+1) 1 (δ (aug U c)) z →
    ∀ (V : Cover X) (r : Refinement V U) (b : Raw V A),
      Good (n+1) b → Agree (δ b) (pull r z) →
      ∃ t : Sec (I A n) ⊤, (d A n).hom.app (op ⊤) t = c

end FourVolumes.AN05.Cech
