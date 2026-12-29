import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Manifold
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LongExact
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.Limits

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
universe u
namespace FourVolumes.AN05.Fine
open Godement
variable {X : TopCat.{u}} (R : Rings X)

abbrev res (U : Opens X) := (R.obj.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- A partition in the ring of sections. Subordination, local finiteness and
the sum are tested on open neighborhoods, including for inverse image rings. -/
def Partitions : Prop :=
  ∀ U : X → Opens X, (∀ x, x ∈ U x) →
    ∃ a : ℕ → Scalars R ⊤,
      (∀ i, ∃ V : Opens X, (V = ⊥ ∨ ∃ x, V ≤ U x) ∧
        ∀ x : X, x ∉ V → ∃ W : Opens X, x ∈ W ∧ res R W (a i) = 0) ∧
      ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∃ N : ℕ,
        (∀ i ≥ N, res R W (a i) = 0) ∧
        ∑ i ∈ Finset.range N, res R W (a i) = 1

/-- The action on each open, commuting with restriction. -/
structure Action (B : AbSheaf X) where
  act : ∀ U : Opens X, Scalars R U →+* AddMonoid.End (B.obj.obj (op U))
  natural : ∀ {V U : Opens X} (i : V ⟶ U) (r : Scalars R U) (s : B.obj.obj (op U)),
    B.obj.map i.op (act U r s) = act V (R.obj.map i.op r) (B.obj.map i.op s)

variable {R}
def Linear {B D : AbSheaf X} (a : Action R B) (b : Action R D) (f : B ⟶ D) : Prop :=
  ∀ U r s, f.hom.app (op U) (a.act U r s) = b.act U r (f.hom.app (op U) s)

def Compatible (F : Modules R) : Prop :=
  let e := germs X
  let B := underlying F
  ∃ a : ∀ n, Action R ((stage e n).obj B),
  ∃ b : ∀ n, Action R ((term e n).obj B),
    (∀ (U : Opens X) (r : Scalars R U) (s : Sections F U), (a 0).act U r s = r • s) ∧
    ∀ n, Linear (a n) (b n) (e.app ((stage e n).obj B)) ∧
      Linear (b n) (a (n+1)) ((projection e).app ((stage e n).obj B))

def Result (R : Rings X) : Prop :=
  Partitions R ∧
  (∀ {F G : Modules R} (f : F ⟶ G), modEpi f → Function.Surjective (f.val.app (op ⊤))) ∧
  ∀ F : Modules R, Compatible F ∧ ∀ q : ℕ, IsZero ((H X (q+1)).obj (underlying F))

namespace Expected
def manifold : Prop := ∀ {X : TopCat.{u}} [SecondCountableTopology X] (A : ComplexAtlas X)
  (S : SmoothRingSheaf A), Result S.ring

def compact : Prop := ∀ {X : TopCat.{u}} (A : ComplexAtlas X)
  (S : SmoothRingSheaf A) (K : Set X), IsCompact K →
    Result (inverseImage K S.ring)
end Expected
end FourVolumes.AN05.Fine
