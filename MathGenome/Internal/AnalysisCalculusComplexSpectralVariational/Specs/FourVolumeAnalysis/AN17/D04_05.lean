import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RegularConvex
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Order.LocalExtr

open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace FourVolumeAnalysis.AN17.D04_05
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)
namespace Specs

def minimum : Prop :=
  ∀ {n : ℕ} (U : Set (V n)) (hU : IsOpen U) (f : V n → EReal) (x : V n),
    f x ≠ ⊥ → f x ≠ ⊤ → x ∈ U → IsLocalMinOn f U x →
      0 ∈ regularSubdiff U hU f x

def inclusion : Prop :=
  ∀ {n : ℕ} (U : Set (V n)) (hU : IsOpen U) (f : V n → EReal) (x : V n),
    regularSubdiff U hU f x ⊆ limitingSubdiff U hU f x

def smooth_add : Prop :=
  ∀ {n : ℕ} (U : Set (V n)) (hU : IsOpen U) (f : V n → EReal) (x : V n),
    ∀ g : V n → ℝ, ContDiffOn ℝ 1 g U →
      regularSubdiff U hU (fun y => f y + ↑(g y)) x =
        (fun p => p + gradient g x) '' regularSubdiff U hU f x ∧
      limitingSubdiff U hU (fun y => f y + ↑(g y)) x =
        (fun p => p + gradient g x) '' limitingSubdiff U hU f x

def normal : Prop :=
  ∀ {n : ℕ} (K : Set (V n)) (x : V n), IsClosed K → x ∈ K →
    regularSubdiff Set.univ isOpen_univ (toEReal ∘ indicator K) x =
      {p | limsup (fun y => (↑(⟪p,y-x⟫ / ‖y-x‖) : EReal))
        (𝓝[K \ {x}] x) ≤ 0}

def isolated : Prop :=
  ∀ {n : ℕ} (K : Set (V n)) (x : V n), IsClosed K → x ∈ K →
    (𝓝[K \ {x}] x) = ⊥ →
    regularSubdiff Set.univ isOpen_univ (toEReal ∘ indicator K) x =
      Set.univ

def convex_normal : Prop :=
  ∀ {n : ℕ} (K : Set (V n)) (x : V n), IsClosed K → x ∈ K →
    Convex ℝ K →
    regularSubdiff Set.univ isOpen_univ (toEReal ∘ indicator K) x =
      {p | ∀ y ∈ K, ⟪p,y-x⟫ ≤ 0}

end Specs
end FourVolumeAnalysis.AN17.D04_05
