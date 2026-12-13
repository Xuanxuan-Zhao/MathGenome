import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Tropical
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace GeoVolumeTwo.Newton
open Toric Trop
universe u
abbrev M := Exponents 2
abbrev P := Fin 2 → ℝ
def pt (a : M) : P := fun i => a i
def dot (d x : P) := d 0 * x 0 + d 1 * x 1
def valAt (d : P) (a : M) := dot d (pt a)
def rot (a : M) : M := ![-a 1, a 0]
def mins {α : Type} (s : Set α) (g : α → ℝ) :=
  {a | a ∈ s ∧ ∀ b ∈ s, g a ≤ g b}
def face (s : Set M) (d : P) := mins s (valAt d)
def flat (s : Set M) := ∃ d : P, d ≠ 0 ∧ face s d = s
def corner (s : Set M) (a : M) := ∃ d, face s d = {a}
def ends (s : Set M) (a b : M) :=
  a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ ∀ c ∈ s, pt c ∈ segment ℝ (pt a) (pt b)
def side (s : Set M) (a b : M) :=
  ends (face s (pt (rot (b-a)))) a b
/-- A connected directed cycle, specified by incidence. -/
def cyclic (s : Set M) :=
  (∃ a, corner s a) ∧
  (∀ a b, side s a b → corner s a ∧ corner s b) ∧
  (∀ a, corner s a → (∃! b, side s a b) ∧ (∃! b, side s b a)) ∧
  ∀ t : Set M, (∃ a ∈ t, corner s a) → (∀ a b, side s a b → (a ∈ t ↔ b ∈ t)) →
    ∀ a, corner s a → a ∈ t

def primitive (a : M) := ∃ x y : ℤ, x * a 0 + y * a 1 = 1
def spanLine (d : P) := {x : P | ∃ t : ℝ, x = t • d}
variable {K : Type u} [Field K] (v : RealVal K) (f : CoordLaurent K 2)
def liftPt (m : M) : P × ℝ := (pt m, -WithZero.log (v (f.coeff m)))
def hull := convexHull ℝ (liftPt v f '' (f.coeff.support : Set M))
def lower (w : P) := mins (hull v f) (fun p => p.2 + dot w p.1)
def cell (w : P) := convexHull ℝ (pt '' active v f w)
def dual (w : P) := {z | active v f w ⊆ active v f z}

def subdivision : Prop :=
  ∀ {K : Type u} [Field K] (v : RealVal K) (f : CoordLaurent K 2), f ≠ 0 →
    (Set.range (cell v f)).Finite ∧
    (⋃ w, cell v f w) = convexHull ℝ (pt '' (f.coeff.support : Set M)) ∧
    ∀ w, (active v f w).Nonempty ∧
      Prod.fst '' lower v f w = cell v f w ∧
      (∀ d, ∃ z, cell v f z = mins (cell v f w) (dot d)) ∧
      (∀ z, (cell v f w ∩ cell v f z).Nonempty →
        cell v f w ∩ cell v f z = mins (cell v f w) (dot (z-w))) ∧
      (w ∈ tieLocus v f ↔ (cell v f w).Nontrivial) ∧
      (∀ z, cell v f w ⊆ cell v f z ↔ dual v f z ⊆ dual v f w) ∧
      closure {z | active v f z = active v f w} = dual v f w ∧
      ∀ d : P, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
        active v f (w + t • d) = face (active v f w) d

def directions : Prop :=
  ∀ s : Set M, s.Finite → s.Nonempty →
    (flat s → s.Nontrivial → ∃ a b, ends s a b) ∧
    (∀ a b, ends s a b →
      ∃ (r : ℕ) (u : M), 0 < r ∧ primitive u ∧ primitive (rot u) ∧
        b-a = r • u ∧ (∀ d, face s d = s ↔ d ∈ spanLine (pt (rot u)))) ∧
    (¬ flat s → cyclic s ∧
      ∀ d, d ≠ 0 → (face s d).Nontrivial →
        ∃ a b, side s a b ∧ ends (face s d) a b ∧
          ∃ t : ℝ, 0 < t ∧ d = t • pt (rot (b-a)))

def degeneracies : Prop :=
  ∀ {K : Type u} [Field K] (v : RealVal K) (f : CoordLaurent K 2), f ≠ 0 →
    (¬ (f.coeff.support : Set M).Nontrivial → tieLocus v f = ∅) ∧
    (∀ d : P, d ≠ 0 → face (f.coeff.support : Set M) d = (f.coeff.support : Set M) →
      ∀ w ∈ tieLocus v f, dual v f w = {z | z-w ∈ spanLine d}) ∧
    ∀ w, ¬ flat (active v f w) → dual v f w = {w}
end GeoVolumeTwo.Newton
