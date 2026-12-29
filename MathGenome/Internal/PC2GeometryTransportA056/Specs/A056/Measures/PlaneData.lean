import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open scoped InnerProductSpace
namespace A056

/-- Unoriented planes with the induced operator norm metric. The rank
condition allows dimension zero and forces m ≤ n. -/
abbrev G (n m : ℕ) :=
  {P : E n →L[ℝ] E n // IsStarProjection P ∧ Module.finrank ℝ P.range = m}

variable {n m : ℕ}

def planeSubspace (V : G n m) : Submodule ℝ (E n) := V.val.range

def perpProj (V : G n m) : E n →L[ℝ] E n := 1 - V.val

/-- Open double cone for positive aperture s, with vertex removed. -/
def X (x : E n) (V : G n m) (s : ℝ) : Set (E n) :=
  {y | y ≠ x ∧ ‖perpProj V (y - x)‖ < s * ‖y - x‖}

namespace PlaneDataSpec

def GType := ℕ → ℕ → Type
def GValue : GType := fun n m =>
  {P : E n →L[ℝ] E n // IsStarProjection P ∧ Module.finrank ℝ P.range = m}

def planeSubspaceType := ∀ {n m : ℕ}, G n m → Submodule ℝ (E n)
def planeSubspaceValue : planeSubspaceType := fun V => V.val.range

def perpProjType := ∀ {n m : ℕ}, G n m → (E n →L[ℝ] E n)
def perpProjValue : perpProjType := fun V => 1 - V.val

def XType := ∀ {n m : ℕ}, E n → G n m → ℝ → Set (E n)
def XValue : XType := fun x V s =>
  {y | y ≠ x ∧ ‖(1 - V.val) (y - x)‖ < s * ‖y - x‖}

def plane_dist : Prop := ∀ {n m : ℕ} (V W : G n m), dist V W = ‖V.val - W.val‖
def plane_projection : Prop := ∀ {n m : ℕ} (V : G n m),
  V.val = (planeSubspace V).starProjection
def plane_perp_projection : Prop := ∀ {n m : ℕ} (V : G n m),
  perpProj V = (planeSubspace V)ᗮ.starProjection
def plane_exists : Prop := ∀ {n m : ℕ} (U : Submodule ℝ (E n)),
  Module.finrank ℝ U = m → ∃ V : G n m, planeSubspace V = U
def plane_dim_le : Prop := ∀ {n m : ℕ}, G n m → m ≤ n

end PlaneDataSpec
end A056
