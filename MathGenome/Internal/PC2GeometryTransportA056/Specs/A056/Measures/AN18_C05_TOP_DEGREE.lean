import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_CURRENTS
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVFromMeasure

open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace A056.TopDegree

variable {n : ℕ} {U : Opens (E n)}

def Integrates (T : Current U n) (u : E n → ℝ) : Prop :=
  ∀ α : TestForm U n, T α = ∫ x in (U : Set (E n)), standardOrientation n (α x) * u x

/-- Each signed multiplicity includes the orientation sign and is zero off
its piece. A.e. measurability permits Lebesgue measurable pieces. -/
def Pieces (T : Current U n) (w : ℕ → E n → ℤ) : Prop :=
  (∀ j, AEStronglyMeasurable (fun x => (w j x : ℝ)) (volume.restrict (U : Set (E n)))) ∧
  (∀ K : Set (E n), IsCompact K → K ⊆ U →
    (∑' j, ∫⁻ x in K, ‖(w j x : ℝ)‖ₑ) < ∞) ∧
  ∀ α : TestForm U n, T α =
    ∑' j, ∫ x in (U : Set (E n)), standardOrientation n (α x) * (w j x : ℝ)

namespace Spec

def density : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (T : Current U n), IsLocallyNormal T →
    ∃ u, IsBVLoc U u ∧ Integrates T u

def constancy : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (T : Current U n) (u : E n → ℝ),
    L1Loc U u → Integrates T u → IsPreconnected (U : Set (E n)) → currentBoundary T = 0 →
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (E n)), u x = c

def integer : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (T : Current U n) (u : E n → ℝ),
    L1Loc U u → Integrates T u → ∀ w, Pieces T w →
    ∀ᵐ x ∂volume.restrict (U : Set (E n)), Summable (fun j => |(w j x : ℝ)|) ∧
      u x = ∑' j, (w j x : ℝ) ∧ ∃ z : ℤ, u x = (z : ℝ)

end Spec
end A056.TopDegree
