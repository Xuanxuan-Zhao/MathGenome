import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L201
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInnerKernel
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBandMargin

open Filter Set
open scoped Function

namespace Specs.YeChenExp.LBandAvoid

open LComponentData Limits LReturns CReturnDef CAnnulusDef LInnerKernel Scales

/-- The closed band is avoided by every orbit segment reaching the chosen
neighborhood with the prescribed lower bound on its modulus. The sections
use one common pair of branches of the two-return annulus. -/
def band_avoidance_type : Prop :=
  ∀ {c μ U r d v}, LComponentData c μ U r d v →
    let A := returnComponent c U r d v
    let I : Set ℝ := Ioi 0
    let S := returnStrip I
    ∀ (T : AddSubgroup (SignedTime U)),
      (T : Set (SignedTime U)) = signedReturnTimes c U r A →
    ∀ (P Q : ℂ → ℂ) (β : T →+ ℝ),
      D12Complex.BiholomorphicPair S A P Q →
      Function.Injective β →
      ¬ DiscreteTopology (range β) →
      (∀ t : T, EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism c U r A t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) S) →
    ∀ (basis : Module.Basis (Fin 2) ℤ T) (p q : ℕ → ℕ),
      (basis 0 : SignedTime U) ∈ positiveReturnTimes c U r A →
      (basis 1 : SignedTime U) ∈ positiveReturnTimes c U r A →
      signedOfNat U p = (basis 0 : SignedTime U) →
      signedOfNat U q = (basis 1 : SignedTime U) →
      0 < β (basis 0) → β (basis 1) < 0 →
      Irrational (β (basis 0) / (-β (basis 1))) →
      Asymp (freeFilter U) (fun n => (p n : ℝ)) (fun n => (q n : ℝ)) →
      (∀ j : ℕ → ℕ, j ∈ effectiveTimes c U r ↔
        Asymptotics.IsBigO (freeFilter U) (fun n => (j n : ℝ))
          (fun n => ((p n + q n : ℕ) : ℝ))) →
      Asymptotics.IsLittleO (freeFilter U) (fun n => ((p n + q n : ℕ) : ℝ))
        (fun n => (d n : ℝ)) →
    ∀ (Z₀ : ℂ) (Xminus X Xplus : ℝ), 0 < Xminus → Xminus < X → X < Xplus →
      Xplus < Z₀.re → X < Xplus - X →
      let w := P Z₀
      let f := Exp.f c
      let chart := fun n z => (r n : ℂ) * P z
      let a := β (basis 0)
      let b := -β (basis 1)
      ∃ (V W : ℕ → Set ℂ) (η : ℝ) (N : Set ℂ),
        let Φ := fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b
        let D := fun y n => annulusInnerDisk (Φ n) y
        IsSectionAnnulus U Φ chart f p q a b I X 1 ∧
        0 < η ∧ η < ‖w‖ ∧
        (∀ u ∈ Icc Xminus Xplus,
          sInf (range fun Y : ℝ => ‖P ((u : ℂ) + (Y : ℂ) * Complex.I)‖)
            < ‖w‖ - 2 * η) ∧
        IsOpen N ∧ w ∈ N ∧ IsCompact (closure N) ∧
        closure N ⊆ P '' {Z : ℂ | Xplus < Z.re} ∧
        ∀ᶠ n in freeFilter U, ∀ (x : ℂ) (k : ℕ),
          (f^[k]) x / (r n : ℂ) ∈ N →
          (∀ j ≤ k, ‖(f^[j]) x‖ / r n ≥ ‖w‖ - η) →
          ∀ i ≤ k, (f^[i]) x ∉ closure (D Xminus n) \ D Xplus n

end Specs.YeChenExp.LBandAvoid
