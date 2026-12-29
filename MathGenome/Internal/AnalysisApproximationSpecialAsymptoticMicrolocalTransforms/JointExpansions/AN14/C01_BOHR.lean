import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_BOHR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_GAMMA

open Set
namespace JointExpansions.AN14

theorem Gamma_bohrMollerup_properties :
    (∀ x : ℝ, 0 < x → Complex.Gamma x = (Real.Gamma x : ℂ)) ∧
    (∀ x : ℝ, 0 < x → 0 < Real.Gamma x) ∧
    Real.Gamma 1 = 1 ∧
    (∀ x : ℝ, 0 < x → Real.Gamma (x + 1) = x * Real.Gamma x) ∧
    ConvexOn ℝ (Ioi 0) (Real.log ∘ Real.Gamma) :=
  ⟨fun x _ => Gamma_normalization.2.1 x, fun _ hx => Real.Gamma_pos_of_pos hx,
    Real.Gamma_one, fun _ hx => Real.Gamma_add_one hx.ne', Real.convexOn_log_Gamma⟩

theorem Gamma_bohrMollerup_unique (f : ℝ → ℝ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < f x) (hone : f 1 = 1)
    (hrec : ∀ x : ℝ, 0 < x → f (x + 1) = x * f x)
    (hconv : ConvexOn ℝ (Ioi 0) (Real.log ∘ f)) :
    EqOn f Real.Gamma (Ioi 0) :=
  Real.eq_Gamma_of_log_convex hconv (fun {x} => hrec x) (fun {x} => hpos x) hone

end JointExpansions.AN14
