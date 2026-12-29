import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Coordinates
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

noncomputable section
namespace FourVolumes.AN05

/-- Opposite corners ordered separately along each of the real axes. -/
def Block (m : ℕ) :=
  {p : Cn m × Cn m // ∀ j, (p.1 j).re ≤ (p.2 j).re ∧ (p.1 j).im ≤ (p.2 j).im}

variable {m : ℕ}

def blockSet (Q : Block m) : Set (Cn m) :=
  {z | ∀ j, (z j).re ∈ Set.Icc (Q.val.1 j).re (Q.val.2 j).re ∧
             (z j).im ∈ Set.Icc (Q.val.1 j).im (Q.val.2 j).im}

def blockDim (Q : Block m) : ℕ :=
  ∑ j, ((if (Q.val.1 j).re < (Q.val.2 j).re then 1 else 0) +
        (if (Q.val.1 j).im < (Q.val.2 j).im then 1 else 0))

/-- Closed disks and closed half-planes with arbitrary real normal. -/
def IsPlanarConstraint (S : Set ℂ) : Prop :=
  (∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ S = Metric.closedBall c r) ∨
  (∃ a b t : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ S = {z | a * z.re + b * z.im ≤ t})

def IsPlanarFactor (K : Set ℂ) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧
    ∃ (n : ℕ) (S : Fin n → Set ℂ), (∀ i, IsPlanarConstraint (S i)) ∧ K = ⋂ i, S i

def PlanarBlock (m : ℕ) := Fin m → {K : Set ℂ // IsPlanarFactor K}

def planarBlockSet (Q : PlanarBlock m) : Set (Cn m) :=
  {z | ∀ j, z j ∈ (Q j).val}

/-- The real direction space of the affine span is spanned by point differences. -/
def planarBlockDim (Q : PlanarBlock m) : ℕ :=
  ∑ j, Module.finrank ℝ (vectorSpan ℝ (Q j).val)

namespace Expected
def BlockType := ℕ → Type
def blockSetType := {m : ℕ} → Block m → Set (Cn m)
def blockDimType := {m : ℕ} → Block m → ℕ
def planarPredicateType := Set ℂ → Prop
def planarBlockSetType := {m : ℕ} → PlanarBlock m → Set (Cn m)
def planarBlockDimType := {m : ℕ} → PlanarBlock m → ℕ
end Expected
end FourVolumes.AN05
