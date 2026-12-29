import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Extrema

noncomputable section
open Real
namespace JointExpansions.AN13.Extrema

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

abbrev activeSet (e : C(K, ℝ)) := AN13.activeSet e
abbrev activeSign (e : C(K, ℝ)) := AN13.activeSign e
abbrev HasCertificate (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V]
    (e : C(K, ℝ)) := AN13.HasCertificate V e
abbrev HasIntervalAlternant {a b : ℝ} (e : C(Set.Icc a b, ℝ)) (m : ℕ) :=
  AN13.HasIntervalAlternant e m
abbrev HasCircleAlternant (e : C(AddCircle (2 * π), ℝ)) (m : ℕ) :=
  AN13.HasCircleAlternant e m

theorem abs_activeSign {e : C(K, ℝ)} (he : 0 < ‖e‖) {x : K}
    (hx : x ∈ activeSet e) : |activeSign e x| = 1 := by
  change |e x| = ‖e‖ at hx
  change |e x / ‖e‖| = 1
  rw [abs_div, hx, abs_of_pos he, div_self he.ne']

/-- Projecting the ordered lifts in a circle alternant preserves distinctness. -/
theorem circleNodes_injective {m : ℕ} {a : ℝ} {t : Fin m → ℝ}
    (ht : StrictMono t) (ha : ∀ j, t j ∈ Set.Ico a (a + 2 * π)) :
    Function.Injective (fun j => (t j : AddCircle (2 * π))) := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  intro i j hij
  exact ht.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (ha i) (ha j)).mp hij)

end JointExpansions.AN13.Extrema
