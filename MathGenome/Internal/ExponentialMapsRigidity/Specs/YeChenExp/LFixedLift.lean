import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBandAvoid
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L213

open Filter Set
open scoped ENNReal Function Topology

namespace Specs.YeChenExp.LFixedLift

open Limits LReturns LComponentData Scales CAnnulusDef CReturnDef CDepthDef
open LInnerKernel LLiftData LLiftNormalization L213

/-- The recorded visit and the modulus restriction through that visit. The
point and the time may both vary with the index. -/
def QualifyingVisit (param : ℂ) (E N : Set ℂ) (r : ℝ) (w : ℂ)
    (η : ℝ) (x : ℂ) (k : ℕ) : Prop :=
  x ∈ E ∧
  ((Exp.f param)^[k]) x / (r : ℂ) ∈ N ∧
  ∀ j ≤ k, ‖((Exp.f param)^[j]) x‖ / r ≥ ‖w‖ - η

/-- The common annulus and first-entry lift in §22, up to the argument
proving that the stretched point preserves the first entry time. -/
def fixed_disk_first_entry_lift_type : Prop :=
  ∀ {param : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {v : ℂ} {Γ E : Set ℂ},
    LComponentData param μ U r d v →
    CPuzzleDef.PuzzleBoundary param Γ →
    LiftLebesgueSet μ E →
    let A := returnComponent param U r d v
    let I : Set ℝ := Ioi 0
    let S := returnStrip I
    ∀ (T : AddSubgroup (SignedTime U)),
      (T : Set (SignedTime U)) = signedReturnTimes param U r A →
    ∀ (P Q : ℂ → ℂ) (β : T →+ ℝ),
      D12Complex.BiholomorphicPair S A P Q →
      Function.Injective β →
      ¬ DiscreteTopology (range β) →
      (∀ t : T, EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism param U r A t) ∘ P)
        (fun Z => Z + (β t : ℂ) * Complex.I) S) →
    ∀ (Z₀ : ℂ) (Xminus X Xplus : ℝ), 0 < Xminus → Xminus < X → X < Xplus →
      Xplus < Z₀.re → X < Xplus - X →
      let w := P Z₀
      let f := Exp.f param
      let chart := fun n Z => (r n : ℂ) * P Z
      ∃ (basis : Module.Basis (Fin 2) ℤ T) (p q : ℕ → ℕ)
        (V W : ℕ → Set ℂ) (center : ℕ → ℂ) (φ ψ : ℕ → ℂ → ℂ)
        (η : ℝ) (N : Set ℂ),
        let a := β (basis 0)
        let b := -β (basis 1)
        let H := fun n => returnHeight (p n) (q n) a b
        let Φ := fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b
        let D := fun y n => annulusInnerDisk (Φ n) y
        let T₀ := fun n => returnTime (p n) (q n)
        (basis 0 : SignedTime U) ∈ positiveReturnTimes param U r A ∧
        (basis 1 : SignedTime U) ∈ positiveReturnTimes param U r A ∧
        signedOfNat U p = (basis 0 : SignedTime U) ∧
        signedOfNat U q = (basis 1 : SignedTime U) ∧
        0 < a ∧ 0 < b ∧ Irrational (a / b) ∧
        Tendsto (fun n => (d n : ℝ) / (T₀ n : ℝ)) (freeFilter U) atTop ∧
        ReturnData U.1 f I chart p q a b ∧
        IsSectionAnnulus U Φ chart f p q a b I X 1 ∧
        0 < η ∧ η < ‖w‖ ∧
        IsOpen N ∧ w ∈ N ∧ IsCompact (closure N) ∧
        closure N ⊆ P '' {Z : ℂ | Xplus < Z.re} ∧
        (∀ᶠ n in freeFilter U,
          (fun z : ℂ => (r n : ℂ) * z) '' closure N ⊆ D Xplus n ∧
          (0 : ℂ) ∉ closure (D X n) ∧
          IsAnnulusRiemannCoordinate (D X n) (center n) (φ n) (ψ n) ∧
          (f^[returnGCD (p n) (q n)]) (center n) = center n ∧
          (∀ z ∈ D X n, (f^[p n]) z = z → z = center n) ∧
          ∀ x k, QualifyingVisit param E N (r n) w η x k →
            (∀ j ≤ k, (f^[j]) x ∉ closure (D Xminus n) \ D Xplus n) ∧
            ∃ s ≤ k, (f^[s]) x ∈ D Xplus n ∧
              IsFirstLiftEntry param (D X n) (r n) (‖w‖ - η) x s ((f^[s]) x)) ∧
        (∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter U, ∀ z ∈ D Xplus n,
          ENNReal.ofReal (Xplus - X - ε) ≤ depth (D X n) (φ n) (H n) z) ∧
        ∀ (x : ℕ → ℂ) (k s : ℕ → ℕ),
          (∀ᶠ n in freeFilter U, QualifyingVisit param E N (r n) w η (x n) (k n) ∧
            IsFirstLiftEntry param (D X n) (r n) (‖w‖ - η) (x n) (s n)
              ((f^[s n]) (x n))) →
          let z := fun n => (f^[s n]) (x n)
          ∃ κ : ℝ≥0∞, ENNReal.ofReal (Xplus - X) ≤ κ ∧
            LiftDepthLimit U.1 (D X) φ H z a b κ ∧
            LiftedStretch U.1 param (D X) φ ψ H x z s T₀

end Specs.YeChenExp.LFixedLift
