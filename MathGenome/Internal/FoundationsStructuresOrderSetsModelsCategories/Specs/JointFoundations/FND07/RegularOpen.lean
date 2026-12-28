import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FixedFrame
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Atoms

open TopologicalSpace

namespace JointFoundations.FND07

noncomputable def realOpenNucleus : Nucleus (Opens ℝ) where
  toFun U := Uᶜᶜ
  le_apply' _ := le_compl_compl
  idempotent' U := (compl_compl_compl Uᶜ).le
  map_inf' := compl_compl_inf_distrib

abbrev RealRegularOpen := Set.range realOpenNucleus

namespace Specs

def realOpenNucleus_apply : Prop :=
  ∀ U : Opens ℝ, (realOpenNucleus U : Set ℝ) = interior (closure (U : Set ℝ))

def realRegularOpen_iff : Prop :=
  ∀ U : Opens ℝ, U ∈ Set.range realOpenNucleus ↔
    (U : Set ℝ) = interior (closure (U : Set ℝ))

def realRegularBounds : Prop :=
  ((⊥ : RealRegularOpen).val : Set ℝ) = ∅ ∧
  ((⊤ : RealRegularOpen).val : Set ℝ) = Set.univ ∧
  (⊥ : RealRegularOpen) ≠ ⊤

/-- A complemented frame is a complete Boolean algebra. -/
def realRegularBoolean : Prop :=
  ComplementedLattice RealRegularOpen ∧
  ∀ U : RealRegularOpen, ∃ V : RealRegularOpen,
    (V.val : Set ℝ) = (closure (U.val : Set ℝ))ᶜ ∧ IsCompl U V

def realRegularIntervals : Prop :=
  ∀ U : RealRegularOpen, U ≠ ⊥ →
    ∃ (a x b : ℝ) (V W : RealRegularOpen), a < x ∧ x < b ∧
      (V.val : Set ℝ) = Set.Ioo a x ∧ (W.val : Set ℝ) = Set.Ioo x b ∧
      V ≠ ⊥ ∧ W ≠ ⊥ ∧ V < U ∧ W < U ∧ Disjoint V W

def realRegularAtomless : Prop := ∀ U : RealRegularOpen, ¬ IsAtom U

end Specs
end JointFoundations.FND07
