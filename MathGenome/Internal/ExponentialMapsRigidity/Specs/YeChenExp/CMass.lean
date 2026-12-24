import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWeightedDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green

open Set MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.CMass

open Geometry CWeightedDef

abbrev greenWeightedMass_type := ℝ → ℝ≥0∞

/-- The mass in Green-height coordinates. -/
noncomputable def greenWeightedMass : greenWeightedMass_type :=
  fun p => ENNReal.ofReal (2 * Real.pi) *
    ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (h ^ p / Real.sinh h ^ 2)

def hyperbolicDistance_eq_ell_green_type : Prop :=
  ∀ {U : Set ℂ} {x z : ℂ}, IsOpen U → IsSimplyConnected U → U ≠ univ →
    x ∈ U → z ∈ U → z ≠ x →
    hyperbolicDistance U x z = ENNReal.ofReal (ell (green U x z).toReal)

def ell_strictAnti_type : Prop := StrictAntiOn ell (Ioi 0)

def ell_involutive_type : Prop :=
  MapsTo ell (Ioi 0) (Ioi 0) ∧ ∀ h > 0, ell (ell h) = h

def greenWeightedArea_map_type : Prop :=
  ∀ {V U : Set ℂ} {y : ℂ} {F : ℂ → ℂ} (p : ℝ),
    IsOpen V → IsSimplyConnected V → V ≠ univ →
    IsOpen U → IsSimplyConnected U → U ≠ univ →
    y ∈ V → D12Complex.IsBiholomorphism V U F →
    Measure.map F (greenWeightedArea V y p) = greenWeightedArea U (F y) p

def greenWeightedArea_mass_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ} (p : ℝ), IsOpen U → IsSimplyConnected U → U ≠ univ →
    x ∈ U → greenWeightedArea U x p U = greenWeightedMass p

def greenWeightedMass_lt_top_type : Prop :=
  ∀ p : ℝ, greenWeightedMass p < ⊤ ↔ 1 < p

def greenWeightedMass_log_divergence_type : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal (c * (-Real.log ε)) ≤
        (∫⁻ h in Ioo ε 1, ENNReal.ofReal (h / Real.sinh h ^ 2)) ∧
      (∫⁻ h in Ioo ε 1, ENNReal.ofReal (h / Real.sinh h ^ 2)) ≤
        ENNReal.ofReal (C * (-Real.log ε))

end Specs.YeChenExp.CMass
