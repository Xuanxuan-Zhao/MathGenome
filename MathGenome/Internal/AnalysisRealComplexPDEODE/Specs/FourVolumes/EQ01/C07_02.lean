import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms
import Mathlib.Analysis.Convex.Basic

namespace FourVolumes.EQ01.C07_02.Spec
open FourVolumes.EQ01.Forms.Spec
universe u

def convexConstraint : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (a : Coupling V V) (M α : ℝ) (_ : HasBound (𝕜 := ℝ) a M)
    (_ : 0 < α) (_ : ∀ x, α * ‖x‖ ^ 2 ≤ a x x)
    (f : V →L[ℝ] ℝ) (K : Set V) (_ : K.Nonempty) (_ : IsClosed K) (_ : Convex ℝ K),
    (∃! u : V, u ∈ K ∧ ∀ v ∈ K, f (v - u) ≤ a u (v - u)) ∧
    ((∀ x y, a x y = a y x) → ∀ u ∈ K,
      ((∀ v ∈ K, f (v - u) ≤ a u (v - u)) ↔
       ∀ v ∈ K, a u u / 2 - f u ≤ a v v / 2 - f v))

/-- Membership in the translate w + Z means v - w ∈ Z. -/
def affineConstraint : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : Coupling V V) (f : V →L[ℝ] ℝ) (K : Set V)
    (w : V) (Z : Submodule ℝ V) (_ : ∀ v, v ∈ K ↔ v - w ∈ Z)
    (u : V), u ∈ K →
      ((∀ v ∈ K, f (v - u) ≤ a u (v - u)) ↔ ∀ z ∈ Z, a u z = f z)

def skewEnergy : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : Coupling V V) (f : V →L[ℝ] ℝ) (_ : ∀ x y, b x y = -b y x)
    (v : V), b v v = 0 ∧ (a + b) v v / 2 - f v = a v v / 2 - f v

end FourVolumes.EQ01.C07_02.Spec
