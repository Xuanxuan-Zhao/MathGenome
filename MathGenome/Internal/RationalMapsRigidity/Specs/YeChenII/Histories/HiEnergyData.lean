import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiGreenDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs
import Mathlib.Data.Int.Interval

open Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace YeChenII.HiEnergySpec

open DiskSpec (S sphericalDisk)
open CoverdefsSpec (IsUniformlyThick coveringRadius)
open GreenSpec (sphereChartRegion sphereGreen sphereGreenExtended)
open HiGreenSpec (greenDifference truncatedGreen)
open D12Complex (SphereCoordinate sphereCoordinate)

abbrev IsSmoothlyBoundedDomain_type := Set S → Prop

/-- Near each boundary point, the domain is the negative side of a smooth
real defining function with nonzero real differential at the point. -/
def IsSmoothlyBoundedDomain : IsSmoothlyBoundedDomain_type := fun D =>
  IsOpen D ∧ IsConnected D ∧ ∀ x ∈ frontier D, ∃ c : SphereCoordinate,
    x ∈ (sphereCoordinate c).source ∧
    ∃ (W : Set ℂ) (ρ : ℂ → ℝ),
      IsOpen W ∧ sphereCoordinate c x ∈ W ∧ W ⊆ (sphereCoordinate c).target ∧
      ContDiffOn ℝ ∞ ρ W ∧ ρ (sphereCoordinate c x) = 0 ∧
      fderiv ℝ ρ (sphereCoordinate c x) ≠ 0 ∧
      W ∩ sphereChartRegion c D = {w ∈ W | ρ w < 0}

/-- Raw data for the marked domains in Lemma 13.4. The integer interval is
inclusive and the families are used only on this interval. -/
structure MarkedEnergyData where
  first : ℤ
  last : ℤ
  U : Set S
  D : ℤ → Set S
  V : ℤ → Set S
  z : ℤ → S

abbrev MarkedEnergyData_type := Type

def MarkedEnergyData_value : MarkedEnergyData_type := MarkedEnergyData

namespace MarkedEnergyData

abbrev indices_type := MarkedEnergyData → Finset ℤ

def indices : indices_type := fun d => Finset.Icc d.first d.last

abbrev HasMarkedDomains_type := MarkedEnergyData → Prop

def HasMarkedDomains : HasMarkedDomains_type := fun d =>
  IsOpen d.U ∧ ∀ i ∈ d.indices,
    IsSmoothlyBoundedDomain (d.D i) ∧ d.D i ⊆ d.U ∧
      IsOpen (d.V i) ∧ d.z i ∈ d.D i ∩ d.V i

abbrev Y_type := MarkedEnergyData → ℤ → Set S

def Y : Y_type := fun d i => connectedComponentIn (d.D i ∩ d.V i) (d.z i)

abbrev r_type := MarkedEnergyData → ℤ → ℝ

def r : r_type := fun d i => coveringRadius (d.D i) (d.z i)

abbrev HasThickDomains_type := MarkedEnergyData → Set (Set S) → Prop

/-- The family is a parameter so that later estimates can be uniform over
all marked data with the same geometry. -/
def HasThickDomains : HasThickDomains_type := fun d 𝒰 =>
  IsUniformlyThick 𝒰 ∧ d.U ∈ 𝒰 ∧ ∀ i ∈ d.indices, d.D i ∈ 𝒰 ∧ d.Y i ∈ 𝒰

abbrev HasRadiusComparison_type := MarkedEnergyData → ℝ → ℝ → Prop

def HasRadiusComparison : HasRadiusComparison_type := fun d b b₀ =>
  0 < b ∧ 0 < b₀ ∧ ∀ i ∈ d.indices,
    b * d.r i ≤ coveringRadius (d.Y i) (d.z i) ∧
      coveringRadius (d.Y i) (d.z i) ≤ b₀ * d.r i

abbrev A_type := MarkedEnergyData → ℝ → ℤ → Set S

def A : A_type := fun d α i =>
  sphericalDisk (d.z i) (α * coveringRadius (d.Y i) (d.z i))

abbrev HasCompactInnerBalls_type := MarkedEnergyData → ℝ → Prop

def HasCompactInnerBalls : HasCompactInnerBalls_type := fun d α =>
  0 < α ∧ ∀ i ∈ d.indices, IsCompact (closure (d.A α i)) ∧ closure (d.A α i) ⊆ d.Y i

abbrev HasCutoff_type := MarkedEnergyData → ℤ → Prop

def HasCutoff : HasCutoff_type := fun d q =>
  1 ≤ q ∧ ∀ i ∈ d.indices, ∀ j ∈ d.indices, q ≤ j - i → d.D j ⊆ d.V i

abbrev HasContact_type := MarkedEnergyData → ℝ → ℤ → ℤ → Prop

def HasContact : HasContact_type := fun d α i j =>
  (frontier (d.A α i) ∩ d.D j).Nonempty ∧ (frontier (d.A α j) ∩ d.D i).Nonempty

abbrev contactGaps_type := MarkedEnergyData → ℝ → ℤ → Finset ℤ

def contactGaps : contactGaps_type := fun d α q => by
  classical
  exact (Finset.Ioo 0 q).filter fun k =>
    ∃ i ∈ d.indices, ∃ j ∈ d.indices, j - i = k ∧ d.HasContact α i j

abbrev P_type := MarkedEnergyData → ℝ → ℤ → ℕ

def P : P_type := fun d α q => (d.contactGaps α q).card

abbrev HasAmbientGreenBound_type := MarkedEnergyData → S → ℝ → Prop

/-- The paper also assumes separately that c belongs to U and 0 < γ ≤ 1.
The extended kernel keeps its infinite value on the diagonal. -/
def HasAmbientGreenBound : HasAmbientGreenBound_type := fun d c γ =>
  ∀ i ∈ d.indices, sphereGreenExtended d.U c (d.z i) ≤ ENNReal.ofReal γ

abbrev v_type := MarkedEnergyData → S → ℤ → ℝ

def v : v_type := fun d c i => sphereGreen (d.D i) (d.z i) c

abbrev p_type := MarkedEnergyData → ℤ → S → ℝ

def p : p_type := fun d i => greenDifference (d.D i) (d.Y i) (d.z i)

abbrev hD_type := MarkedEnergyData → ℝ → ℤ → S → ℝ

def hD : hD_type := fun d α i => greenDifference (d.D i) (d.A α i) (d.z i)

abbrev hY_type := MarkedEnergyData → ℝ → ℤ → S → ℝ

def hY : hY_type := fun d α i => greenDifference (d.Y i) (d.A α i) (d.z i)

abbrev g_type := MarkedEnergyData → S → ℝ → S → ℝ

def g : g_type := fun d c γ => truncatedGreen d.U c (4 * γ)

abbrev energySum_type := MarkedEnergyData → S → ℝ

def energySum : energySum_type := fun d c => ∑ i ∈ d.indices, (d.v c i) ^ 2

end MarkedEnergyData
end YeChenII.HiEnergySpec
