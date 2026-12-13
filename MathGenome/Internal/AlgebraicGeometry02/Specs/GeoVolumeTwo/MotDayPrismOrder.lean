import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayStrongTransitions
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.Graded
open SSet Opposite
variable {X Y : SSet.{v}}
abbrev Rank (X : SSet.{v}) := ∀ n, X.nonDegenerate n → ℕ

variable (r : Rank X)

/-- Ranks may tie on a free face, including a face common to multiple
upper cells. Degenerate faces are tested at their nondegenerate source. -/
def Decreasing : Prop :=
  ∀ n (x : X.nonDegenerate (n+1)) (i : Fin (n+2))
    (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m),
    X.δ i x.val = X.map f.op z.val → r m z ≤ r _ x

def Old (r : Rank X) (k : ℕ) {n : ℕ} (x : X _⦋n⦌) : Prop :=
  ∃ (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) (_ : Epi f) (z : X.nonDegenerate m),
    x = X.map f.op z.val ∧ r m z < k

/-- An upper simplex and the one face it adds along with itself. -/
structure Incidence (r : Rank X) (k : ℕ) {n : ℕ}
    (b : X.nonDegenerate n) (c : X.nonDegenerate (n+1)) (i : Fin (n+2)) : Prop where
  rank : r _ c = k
  face : X.δ i c.val = b.val
  old : ∀ l, l ≠ i → Old r k (X.δ l c.val)

open Mot Mot.Day Transitions
abbrev Prism := (Δ[2] ⊗ base.{v} : SSet.{v+1})

/-- A family of upper cells obtained by appending all inert outputs. -/
structure Fan (r : Rank Prism.{v}) (d : ℕ) {n : ℕ} (b : Prism.nonDegenerate n) where
  cell : Fin (b.val.2.obj (Fin.last n)).size → Prism.nonDegenerate (n+1)
  incident : ∀ o, Incidence r d b (cell o) (Fin.last _)
  exhaustive : ∀ c i, Incidence r d b c i → ∃ o, c = cell o ∧ i = Fin.last _
  finalTime : ∀ o, (cell o).val.1 (Fin.last _) = 2
  projection : ∀ o, base.map (stdSimplex.objEquiv
    (stdSimplex.edge.{v+1} (n+1) (Fin.last n).castSucc (Fin.last _) (Fin.le_last _))).op
      (cell o).val.2 = (nerve.edgeMk (x := (⟨(b.val.2.obj (Fin.last n)).size⟩ : PointedArity.{v+1})) (y := ⟨1⟩) (inert.{v+1} _ o)).edge

/-- The two types of single attachments in dimensions above two. -/
def SingleHorn {n : ℕ} (c : Prism.{v} _⦋n+1⦌) (i : Fin (n+2)) : Prop :=
  (0 < i ∧ i < Fin.last _) ∨
  (i = 0 ∧ c.1 0 = 0 ∧ c.1 (Fin.succ 0) = 1 ∧ c.1 (Fin.last _) = 2 ∧
    base.map (stdSimplex.objEquiv
      (stdSimplex.edge.{v+1} (n+1) 0 (Fin.succ 0) (Fin.zero_le _))).op c.2 =
      (nerve.edgeMk (x := c.2.obj (Fin.succ 0)) (y := c.2.obj (Fin.succ 0)) (some : Fin (c.2.obj (Fin.succ 0)).size → Option (Fin (c.2.obj (Fin.succ 0)).size))).edge ∧
    (c.2.obj (Fin.last _)).size = 1 ∧
    ∀ j, ∃ r, (c.2.map (homOfLE (Fin.le_last (Fin.succ 0)))) j = some r)

/-- Purely combinatorial data on the prism, independent of the target diagram. -/
structure PrismOrder where
  rank : Rank Prism.{v}
  lower : ∀ n, Prism.{v}.nonDegenerate n → Prop
  decreasing : Decreasing rank
  zero : ∀ n b, rank n b = 0 ↔ b.val.1 ∈ Λ[2,0].obj _
  boundary : ∀ n b, lower (n+1) b → ∀ i, Old rank (rank _ b) (Prism.δ i b.val)
  upper : ∀ n c, rank (n+1) c ≠ 0 → ¬ lower _ c →
    ∃ b i, rank n b = rank _ c ∧ lower n b ∧ Incidence rank (rank _ c) b c i
  shape : ∀ n b, rank (n+2) b ≠ 0 → lower _ b →
    Nonempty (Fan rank (rank _ b) b) ∨
    ∃ c i, Incidence rank (rank _ b) b c i ∧
      (∀ c' i', Incidence rank (rank _ b) b c' i' → c' = c ∧ i' = i) ∧ SingleHorn c.val i

def Expected.prismOrder : Prop := Nonempty PrismOrder.{v}
end GeoVolumeTwo.MotDay.Restriction.Graded
