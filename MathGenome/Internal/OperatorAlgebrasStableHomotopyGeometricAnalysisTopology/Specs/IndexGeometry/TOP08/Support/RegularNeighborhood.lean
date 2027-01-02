import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomFamilies
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Homotopy.Equiv

noncomputable section
open scoped unitInterval
open Set ContinuousMap
namespace IndexGeometry.TOP08.RegularNeighborhood
universe u

abbrev E (m : ℕ) := Fin m → ℝ

/-- The height is affine on each closed simplex with vertex values zero
on the full subcomplex and one elsewhere, hence the outside weight sum. -/
structure Model (m : ℕ) where
  K : Geometry.SimplicialComplex ℝ (E m)
  finite : K.faces.Finite
  compact : IsCompact K.space
  convex : Convex ℝ K.space
  height : C(E m, ℝ)
  affine : ∀ s ∈ K.faces, ∃ a : E m →ᵃ[ℝ] ℝ, EqOn height a (convexHull ℝ (s : Set (E m)))
  binary : ∀ s ∈ K.faces, ∀ v ∈ s, height v = 0 ∨ height v = 1
  codim : ∀ s ∈ K.faces, (∀ v ∈ s, height v = 0) → s.card + 2 ≤ m
  outer : ∀ x ∈ K.space, x ∉ interior K.space → height x = 1

variable {m : ℕ}

def core (M : Model m) : Set (E m) := {x | x ∈ M.K.space ∧ M.height x = 0}
def cut (M : Model m) (c : ℝ) : Set (E m) := {x | x ∈ M.K.space ∧ M.height x ≤ c}
def level (M : Model m) (c : ℝ) : Set (E m) := {x | x ∈ M.K.space ∧ M.height x = c}

/-- Embedded PL domain with the standard ambient orientation. The graph
condition gives the positively oriented shear chart along d, using the
ambient orientation also for the transverse plane followed by d. -/
def OrientedDomain (M : Model m) (c : ℝ) : Prop :=
  IsCompact (cut M c) ∧ cut M c ⊆ interior M.K.space ∧
  frontier (cut M c) = level M c ∧
  ∀ x ∈ level M c, ∃ d : E m, d ≠ 0 ∧ ∃ U : Set (E m), IsOpen U ∧ x ∈ U ∧
    U ⊆ interior M.K.space ∧ ∀ y ∈ U, ∀ t : ℝ, y + t • d ∈ U →
      M.height (y + t • d) = M.height y + t

def Retracts (A B : Set (E m)) : Prop :=
  B ⊆ A ∧ ∃ H : C(I × A, A), (∀ x, H (0,x) = x) ∧
    (∀ x, (H (1,x)).val ∈ B) ∧ ∀ t x, x.val ∈ B → H (t,x) = x

def rim (j : ℕ) : Set (Fin j → I) := {z | ∃ i, z i = 0 ∨ z i = 1}

/-- Relative disk formulation of 2-connectivity, including dimension zero. -/
def TwoConnected (A B : Set (E m)) : Prop :=
  B ⊆ A ∧ ∀ j : ℕ, j ≤ 2 → ∀ f : C((Fin j → I), A),
    (∀ z ∈ rim j, (f z).val ∈ B) →
    ∃ g : C((Fin j → I), A), (∀ z, (g z).val ∈ B) ∧ f.HomotopicRel g (rim j)

def regularNeighborhood : Prop :=
  ∀ X : TopCat.{u}, ThomFamily.FiniteCW X → ∀ n : ℕ, ∃ k₀ : ℕ,
    ∀ k ≥ k₀, ∃ M : Model (n+k), Nonempty (HomotopyEquiv (core M) X) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        OrientedDomain M c ∧ Retracts (cut M c) (core M) ∧
        Retracts (cut M c \ core M) (level M c) ∧
        Nonempty (HomotopyEquiv (cut M c) X) ∧
        TwoConnected (cut M c) (level M c) ∧
        (ConnectedSpace X → ConnectedSpace (level M c))

end IndexGeometry.TOP08.RegularNeighborhood
