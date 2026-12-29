import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OrdinaryLaplace

noncomputable section
namespace JointExpansions.AN16

def Transforms.InitialIntegrable := JointExpansions.AN16.InitialIntegrable
def Transforms.laplacePartial := JointExpansions.AN16.laplacePartial
def Transforms.HasOrdinaryLaplace := JointExpansions.AN16.HasOrdinaryLaplace
def Transforms.OrdinaryConvergent := JointExpansions.AN16.OrdinaryConvergent
def Transforms.ordinaryLaplace := JointExpansions.AN16.ordinaryLaplace
def Transforms.ordinaryAbscissa := JointExpansions.AN16.ordinaryAbscissa

theorem ordinaryLaplace_eq (f : ℝ → ℂ) (s L : ℂ) (h : HasOrdinaryLaplace f s L) :
    ordinaryLaplace f s = L :=
  h.2.limUnder_eq

theorem OrdinaryConvergent.hasOrdinaryLaplace {f : ℝ → ℂ} {s : ℂ}
    (h : OrdinaryConvergent f s) : HasOrdinaryLaplace f s (ordinaryLaplace f s) := by
  obtain ⟨L, hL⟩ := h
  rwa [ordinaryLaplace_eq f s L hL]

theorem ordinaryAbscissa_of_empty (f : ℝ → ℂ) (h : ∀ s, ¬ OrdinaryConvergent f s) :
    ordinaryAbscissa f = ⊤ := by
  simp [ordinaryAbscissa, h]

end JointExpansions.AN16
