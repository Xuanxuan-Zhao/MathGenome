import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulus

noncomputable section

open Filter Set
open scoped Function

namespace Specs.YeChenExp.CCenter

open CReturnDef CAnnulusDef

/-- The common periodic center of Proposition 4.5. A single choice of annulus
branches on a prescribed interval serves every fixed finite family of sections
in that interval. The starting index may depend on the family. -/
def commonPeriodicCenter_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ},
    ReturnData l f I chart p q a b → IsAnnulusInterval I α γ →
    ∃ U V : ι → Set ℂ,
      ∀ x ∈ Icc α γ, ∀ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc α γ →
        ∀ᶠ i in l.toFilter,
          let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
          ∃ c : ℂ,
            (f^[p i]) c = c ∧ (f^[returnGCD (p i) (q i)]) c = c ∧
            analyticOrderNatAt (fun z => (f^[p i]) z - z) c = 1 ∧
            ∀ t ∈ insert x (↑S : Set ℝ), c ∈ annulusInnerDisk Φ t ∧
              ∀ z ∈ annulusInnerDisk Φ t, (f^[p i]) z = z → z = c

end Specs.YeChenExp.CCenter
