import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLabelcompact
import Mathlib.Topology.Homeomorph.Lemmas

namespace YeChenII.ParamClosureSpec

open Set Metric
open DiskSpec (S)
open ClParamdefsSpec (ParameterSpace IsHolomorphicMotion)
open ClLabelcompactSpec (labelClosure)

/-- Evaluation on the compact-open family of limiting labels identifies it
with the closure of the original image, at each parameter. -/
def labelClosure_homeomorph_type : Prop :=
  ∀ {n : ℕ} {center base : ParameterSpace n} {R : ℝ} {E : Set S}
    {h : ParameterSpace n → E → S},
    (∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    IsHolomorphicMotion center R base E h →
    ∀ t : ball center R,
      ∃ e : labelClosure (ball center R) h ≃ₜ closure (range (h t)),
        ∀ g : labelClosure (ball center R) h, (e g : S) = g.val t

/-- Lemma 18.4. Uniqueness is on the parameter ball, the domain of the motion. -/
def holomorphicMotion_closure_type : Prop :=
  ∀ {n : ℕ} {center base : ParameterSpace n} {R : ℝ} {E : Set S}
    {h : ParameterSpace n → E → S},
    (∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    IsHolomorphicMotion center R base E h →
    ∃ H : ParameterSpace n → closure E → S,
      IsHolomorphicMotion center R base (closure E) H ∧
      (∀ t ∈ ball center R, ∀ x : E, H t ⟨x.val, subset_closure x.property⟩ = h t x) ∧
      Continuous (fun p : (ball center R) × (closure E) => H p.1 p.2) ∧
      (∀ t ∈ ball center R, range (H t) = closure (range (h t))) ∧
      ∀ G : ParameterSpace n → closure E → S,
        IsHolomorphicMotion center R base (closure E) G →
        (∀ t ∈ ball center R, ∀ x : E, G t ⟨x.val, subset_closure x.property⟩ = h t x) →
        ∀ t ∈ ball center R, G t = H t

end YeChenII.ParamClosureSpec
