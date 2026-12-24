import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInnerKernel

open Set Filter D12Complex
open scoped ENNReal

namespace Specs.YeChenExp.L204

open CAnnulusDef CReturnDef Geometry LInnerKernel Limits LReturns Scales

/-- The inner-disk kernel and the unbounded inward end of the return strip. -/
def inward_annulus_kernel_type : Prop :=
  ∀ {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {d p q : ℕ → ℕ}
    {I : Set ℝ} {P : ℂ → ℂ} {a b x σ : ℝ} {v : ℂ} {V W : ℕ → Set ℂ},
    let f := Exp.f c
    let A := returnComponent c U r d v
    let chart := fun n Z => (r n : ℂ) * P Z
    let Φ := fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b
    let D := fun y n => annulusInnerDisk (Φ n) y
    let G := P '' inwardStrip I x σ
    c ≠ 0 → IsScale U r → PositiveTime U d →
    v ∈ identityConvergenceSet c U r d →
    IsBiholomorphism (returnStrip I) A P →
    ReturnData U.1 f I chart p q a b →
    x ∈ I → IsSectionAnnulus U Φ chart f p q a b I x σ →
    (∀ w ∈ G, diskKernel (freeFilter U) (rescaledDisk r (D x)) w = G) ∧
    (∀ x₁ ∈ I, 0 < σ * (x₁ - x) →
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ᶠ n in freeFilter U, ∀ z ∈ closure (D x₁ n),
          z ∈ D x n ∧ (f^[p n]) z ∈ D x n ∧
          hyperbolicDistance (D x n) z ((f^[p n]) z) ≤ C) ∧
        ∀ Z ∈ inwardStrip I x₁ σ,
          hyperbolicDistance (inwardStrip I x σ) Z (Z + (a : ℂ) * Complex.I) ≤ C) ∧
    (∀ M : ℝ, ∃ y ∈ I, M < σ * y) ∧
    (I = Ioi 0 → σ = 1)

end Specs.YeChenExp.L204
