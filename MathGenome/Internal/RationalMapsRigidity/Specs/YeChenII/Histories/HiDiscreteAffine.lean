import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Planar
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiHalfplane
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace YeChenII.HiDiscreteAffineSpec

open Set D12Complex

abbrev AffinePermGroup := Subgroup (Equiv.Perm ℂ)

/-- Discreteness at the identity in the slope and intercept coordinates. -/
structure IsDiscreteRealAffineGroupOn (U : Set ℂ) (Γ : AffinePermGroup) : Prop where
  preserves : ∀ g ∈ Γ, MapsTo g U U
  affine : ∀ g ∈ Γ, ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ ∀ z, g z = (a : ℂ) * z + b
  isolated : ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Γ, ∀ (a : ℝ) (b : ℂ),
    (∀ z, g z = (a : ℂ) * z + b) → |a - 1| + ‖b‖ < ε → g = 1

/-- A half-turn has its unique finite fixed point in the domain. -/
def IsInteriorHalfTurn (U : Set ℂ) (g : Equiv.Perm ℂ) : Prop :=
  ∃ p ∈ U, ∀ z, g z = 2 * p - z

def discrete_real_affine_classification_type : Prop :=
  ∀ (U : Set ℂ) (Γ : AffinePermGroup),
    YeChenII.DiskSpec.IsDomain U → IsSimplyConnected U → U ≠ univ →
    IsDiscreteRealAffineGroupOn U Γ →
    Γ = ⊥ ∨
    (∃ s, IsInteriorHalfTurn U s ∧ Γ = Subgroup.zpowers s) ∨
    (∃ t, Γ = Subgroup.zpowers t ∧ Function.Injective (fun n : ℤ => t ^ n) ∧
      ClCentralizerSpec.FixedPointFreeNormalForm U t) ∨
    (∃ t ∈ Γ, ∃ s ∈ Γ, IsInteriorHalfTurn U s ∧ s * t * s = t⁻¹ ∧
      Function.Injective (fun n : ℤ => t ^ n) ∧
      (∀ g ∈ Γ, (∃ n : ℤ, g = t ^ n) ∨ ∃ n : ℤ, g = t ^ n * s) ∧
      (∀ m n : ℤ, t ^ m ≠ t ^ n * s) ∧
      ∃ C Ci, BiholomorphicPair U upperHalfPlane C Ci ∧
        ∃ a r : ℝ, 0 < a ∧ a ≠ 1 ∧ 0 < r ∧
          EqOn (fun z => C (t z)) (fun z => (a : ℂ) * C z) U ∧
          EqOn (fun z => C (s z)) (fun z => -(r : ℂ) / C z) U)

/-- An expanding or contracting slope forces a common center outside the
domain, and log absolute slope embeds the group as a discrete subgroup of ℝ. -/
def discrete_real_affine_common_center_type : Prop :=
  ∀ (U : Set ℂ) (Γ : AffinePermGroup),
    YeChenII.DiskSpec.IsDomain U → IsSimplyConnected U → U ≠ univ →
    IsDiscreteRealAffineGroupOn U Γ →
    (∃ g ∈ Γ, ∃ (a : ℝ) (b : ℂ), |a| ≠ 1 ∧ ∀ z, g z = (a : ℂ) * z + b) →
    ∃ p ∉ U, ∃ L : Γ →* Multiplicative ℝ,
      Function.Injective L ∧ IsDiscrete (Set.range fun g : Γ => (L g).toAdd) ∧
      ∀ g : Γ, ∃ a : ℝ, a ≠ 0 ∧ (L g).toAdd = Real.log |a| ∧
        ∀ z, g.val z = (a : ℂ) * (z - p) + p

end YeChenII.HiDiscreteAffineSpec
