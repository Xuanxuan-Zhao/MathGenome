import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSeams
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Jordan

noncomputable section

open Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.CNesting

open CAnnulusDef CReturnDef

/-- The conclusions for a restriction of the annulus at one index and time. -/
def AnnulusNestingOn {H : ℝ} (Φ : ℝ → AddCircle H → ℂ)
    (F : ℂ → ℂ) (α γ σ : ℝ) : Prop :=
  let Ψ := fun x y => F (Φ x y)
  let D := annulusInnerDisk Φ
  let A := annulusInnerDisk Ψ
  Topology.IsEmbedding (annulusCylinderMap Ψ α γ) ∧
  (∀ x ∈ Icc α γ, ∃ c : JordanSides.RegularJordanLoop,
    ∀ t : ℝ, c.curve (t : JordanSides.ParameterCircle) = Ψ x (↑(H * t))) ∧
  (∀ x ∈ Icc α γ,
    BijOn F (closure (D x)) (closure (A x)) ∧
    F '' D x = A x) ∧
  ∀ s ∈ Icc α γ, ∀ t ∈ Icc α γ, s ≤ t →
    IsAnnulusInwardSign s t D σ ∧ IsAnnulusInwardSign s t A σ ∧
    range (fun z : Ioo s t × AddCircle H => Ψ z.1.val z.2) =
      if σ = 1 then A s \ closure (A t) else A t \ closure (A s)

/-- One choice of return branches and inward sign works for every prescribed compact
interval in the strip. Each interval and iterate cutoff has its own eventual bound.
Since the formula for the annulus uses these same branches throughout the strip,
its restrictions agree on overlaps, and enlarging the interval preserves the sign. -/
def annulusNesting_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ},
    ReturnData l f I chart p q a b →
    ∃ (U V : ι → Set ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ {α γ : ℝ}, IsAnnulusInterval I α γ →
        ∀ C > (0 : ℝ), ∀ᶠ i in l.toFilter,
          ∀ u : ℕ, (u : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
            AnnulusNestingOn (annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b)
              (f^[u]) α γ σ

end Specs.YeChenExp.CNesting
