import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.ODEData

/-! Public names for the shared AN-15 closed-interval ODE definitions. -/

namespace JointExpansions.AN15

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev C1OnInterval (a b : ℝ) (v dv : ℝ → E) := ODE.C1OnInterval a b v dv

abbrev SolvesIVP (a b t₀ : ℝ) (F : ℝ → E → E) (x₀ : E) (x : ℝ → E) :=
  ODE.SolvesIVP a b t₀ F x₀ x

abbrev closedTube (T ρ : ℝ) (v : ℝ → E) := ODE.closedTube T ρ v

abbrev residual (F : ℝ → E → E) (v dv : ℝ → E) (t : ℝ) := ODE.residual F v dv t

abbrev initialError (x₀ : E) (v : ℝ → E) := ODE.initialError x₀ v

abbrev uniformErrorLE (a b : ℝ) (x v : ℝ → E) (δ : ℝ) := ODE.uniformErrorLE a b x v δ

abbrev c1ErrorLE (a b : ℝ) (x dx v dv : ℝ → E) (δ : ℝ) :=
  ODE.c1ErrorLE a b x dx v dv δ

theorem C1OnInterval.continuousOn {a b : ℝ} {v dv : ℝ → E}
    (h : C1OnInterval a b v dv) : ContinuousOn v (Set.Icc a b) :=
  fun t ht => (h.2 t ht).continuousWithinAt

end JointExpansions.AN15
