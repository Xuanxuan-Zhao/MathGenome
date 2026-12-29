import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_EQUATIONS

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve

namespace Realization

-- Use the same canonical objects in every downstream module.
def A := Painleve.A
def B := Painleve.B
def C := Painleve.C
def rhs := Painleve.rhs
def field := Painleve.field
def base := Painleve.base
def exceptional := Painleve.exceptional
def ordinary := Painleve.ordinary
def Datum := Painleve.Datum
def RegularAt := Painleve.RegularAt
def SolvesData := Painleve.SolvesData
def MeromorphicSolutionAt := Painleve.MeromorphicSolutionAt

end Realization

theorem regularToMeromorphic (q : Equation) (p : Parameters) (a : ℂ) (y : ℂ → ℂ)
    (h : RegularAt q p a y) : MeromorphicSolutionAt q p a y :=
  ⟨h.2.self_of_nhds.1.1, h.1.meromorphicAt, h.2.filter_mono nhdsWithin_le_nhds⟩

theorem clearPole (q : Equation) (p : Parameters) (a : ℂ) (y : ℂ → ℂ)
    (h : MeromorphicSolutionAt q p a y) :
    ∃ (n : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g a ∧
      ∀ᶠ x in 𝓝[≠] a, ordinary q x (y x) ∧
        (x-a)^n * deriv (deriv y) x = g x ∧
        (x-a)^n * rhs q p x (y x) (deriv y x) = g x := by
  obtain ⟨n, hn⟩ := h.2.1.deriv.deriv
  refine ⟨n, fun x => (x-a)^n * deriv (deriv y) x, hn, ?_⟩
  filter_upwards [h.2.2] with x hx
  exact ⟨hx.1, rfl, congrArg (fun t => (x-a)^n * t) hx.2.symm⟩

end JointExpansions.AN14.Painleve
