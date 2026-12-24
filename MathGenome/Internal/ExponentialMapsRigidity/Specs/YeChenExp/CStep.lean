import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeightDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLossDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Harmonic

open Set Function D12Complex

namespace Specs.YeChenExp.CStep

open Base Geometry Exp CPuzzleDef CHeightDef CLossDef

/-- A conformal step when the target omits zero. -/
def conformalStep_factor_type : Prop :=
  ∀ {V U : Set ℂ} {F g : ℂ → ℂ} {x : ℂ},
    IsSimplyConnected V → V ≠ univ → IsSimplyConnected U → U ≠ univ →
    x ∈ V → 0 ∉ U → BiholomorphicPair V U F g →
    hyperbolicDeriv V U F x = ‖deriv F x‖ * conformalRadius V x /
      conformalRadius U (F x) ∧
    ‖deriv F x‖ * conformalRadius V x / conformalRadius U (F x) =
      B (green U 0 (F x)).toReal

/-- The target density of a punctured covering step is measured on all of U. -/
def puncturedStep_factor_type : Prop :=
  ∀ {V U : Set ℂ} {F : ℂ → ℂ} {x : ℂ},
    IsSimplyConnected V → V ≠ univ → IsSimplyConnected U → U ≠ univ →
    IsOpen U → x ∈ V → 0 ∈ U → PlaneHolomorphicCover V (U \ {0}) F →
    hyperbolicDeriv V U F x = ‖deriv F x‖ * conformalRadius V x /
      conformalRadius U (F x) ∧
    ‖deriv F x‖ * conformalRadius V x / conformalRadius U (F x) =
      B (green U 0 (F x)).toReal

/-- Equation (7.4) in the two disk coordinates centered at the marks. -/
def lagStep_factor_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i : ℕ} {χs φs χt φt : ℂ → ℂ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i < q →
    IsLagRiemannPair c Γ x q m (i + 1) χs φs →
    IsLagRiemannPair c Γ x q m i χt φt →
    let r := ‖deriv (f c) (lagPoint c x q (i + 1))‖ *
      lagRadius c Γ x q m (i + 1) / lagRadius c Γ x q m i
    hyperbolicDeriv unitDisk unitDisk (lagTransition c (i + 1) i χs φt) 0 = r ∧
      r = B (lagHeight c Γ x q m i).toReal

/-- The same step measured at a mark propagated from a later source disk. -/
def movingLagStep_factor_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m j i : ℕ} {χj φj : ℂ → ℂ} {z : ℂ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i < j → j ≤ q →
    IsLagRiemannPair c Γ x q m j χj φj → z ∈ unitDisk →
    let w := (f c)^[j - (i + 1)] (χj z)
    let V := lagPiece c Γ x q m (i + 1)
    let U := lagPiece c Γ x q m i
    hyperbolicDeriv V U (f c) w =
      ‖deriv (f c) w‖ * conformalRadius V w / conformalRadius U (f c w) ∧
    ‖deriv (f c) w‖ * conformalRadius V w / conformalRadius U (f c w) =
      B (movingLagHeight c Γ x q m j i χj z).toReal

/-- Positive iterates avoid the pole, giving real nonnegative harmonic heights. -/
def movingLagHeight_harmonic_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m j i : ℕ} {χj φj : ℂ → ℂ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i < j → j ≤ q →
    IsLagRiemannPair c Γ x q m j χj φj →
    HarmonicOn unitDisk (fun z => (movingLagHeight c Γ x q m j i χj z).toReal) ∧
      ∀ z ∈ unitDisk, 0 ≤ (movingLagHeight c Γ x q m j i χj z).toReal

end Specs.YeChenExp.CStep
