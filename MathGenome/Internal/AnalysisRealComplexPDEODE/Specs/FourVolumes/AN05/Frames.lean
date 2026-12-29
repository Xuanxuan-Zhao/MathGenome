import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Branches
import Mathlib.Analysis.Normed.Group.Constructions

open TopologicalSpace
universe u
namespace FourVolumes.AN05

variable {X : TopCat.{u}} (A : ComplexSpace X) {k : ℕ}

/-- The tuple of residue values at x. The entries of f are global sections
of the original structure sheaf, even when X has nilpotents. -/
def HasTupleValue (f : Fin k → Scalars A.ring ⊤) (x : X) (v : Fin k → ℂ) : Prop :=
  ∀ i, VanishesAt A (U := ⊤) (f i - A.scalar ⊤ (v i)) ⟨x, by simp⟩

/-- AN-05, lines 4685–4687. The Pi norm is the maximum modulus, with
value zero for the empty tuple. The frontier is taken in X. -/
def IsFrame (P : Set X) (f : Fin k → Scalars A.ring ⊤) : Prop :=
  IsOpen P ∧ IsCompact (closure P) ∧
  (∀ x ∈ P, ∃ v, HasTupleValue A f x v ∧ ‖v‖ < 1) ∧
  (∀ x ∈ frontier P, ∃ v, HasTupleValue A f x v ∧ ‖v‖ = 1)

def IsFramed (P : Set X) : Prop :=
  ∃ (m : ℕ) (f : Fin m → Scalars A.ring ⊤), IsFrame A P f

namespace Expected
def HasTupleValueType := type_of% (@HasTupleValue.{u})
def IsFrameType := type_of% (@IsFrame.{u})
def IsFramedType := type_of% (@IsFramed.{u})
end Expected
end FourVolumes.AN05
