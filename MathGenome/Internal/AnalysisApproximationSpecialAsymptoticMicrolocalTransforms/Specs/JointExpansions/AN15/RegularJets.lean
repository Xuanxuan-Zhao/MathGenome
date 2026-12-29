import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.LinearIVP
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

noncomputable section
namespace JointExpansions.AN15.ODE
open Set
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open in the state and parameter, relative to the given time interval. -/
def RegularField (N : ℕ) (T : ℝ) (F : ℝ → E × ℝ → E) (v₀ : ℝ → E) : Prop :=
  ∃ U : Set (ℝ × E × ℝ), IsOpen U ∧
    (∀ t ∈ Icc 0 T, (t, v₀ t, 0) ∈ U) ∧
    (∀ t ∈ Icc 0 T, ∀ z, (t,z) ∈ U → ContDiffAt ℝ (↑(N+1 : ℕ)) (F t) z) ∧
    ∀ i ≤ N+1, ContinuousOn (fun p => iteratedFDeriv ℝ i (F p.1) p.2)
      (U ∩ (Icc 0 T ×ˢ univ))

def jetSum (v : ℕ → ℝ → E) (m : ℕ) (e t : ℝ) :=
  ∑ i ∈ Finset.range m, e^i • v i t

def jetPath (v : ℕ → ℝ → E) (m : ℕ) (t e : ℝ) := (jetSum v m e t, e)

def jetLinear (F : ℝ → E × ℝ → E) (v₀ : ℝ → E) (t : ℝ) :=
  (fderiv ℝ (F t) (v₀ t, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ)

def jetCoeff (F : ℝ → E × ℝ → E) (v : ℕ → ℝ → E) (m j : ℕ) (t : ℝ) :=
  (j.factorial : ℝ)⁻¹ • iteratedDeriv j (F t ∘ jetPath v m t) 0

variable [FiniteDimensional ℝ E]

def JetSystem (N : ℕ) (T : ℝ) (F : ℝ → E × ℝ → E) (x : ℕ → E)
    (v₀ : ℝ → E) (v : ℕ → ℝ → E) : Prop :=
  v 0 = v₀ ∧ ∀ j, 0 < j → j ≤ N →
    SolvesIVP 0 T 0 (fun t z => jetLinear F v₀ t z + jetCoeff F v j j t) (x j) (v j)

def RegularJets : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : ℕ) {T : ℝ}, 0 < T → ∀ (F : ℝ → E × ℝ → E) (x : ℕ → E) (v₀ : ℝ → E),
    SolvesIVP 0 T 0 (fun t z => F t (z,0)) (x 0) v₀ →
    RegularField N T F v₀ →
    ∃ v, JetSystem N T F x v₀ v ∧
      (∀ w, JetSystem N T F x v₀ w → ∀ j ≤ N, EqOn (w j) (v j) (Icc 0 T)) ∧
      ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ e ∈ Ioc 0 δ,
        ∃ dv, C1OnInterval 0 T (jetSum v (N+1) e) dv ∧
          ∀ t ∈ Icc 0 T, ‖residual (fun s z => F s (z,e)) (jetSum v (N+1) e) dv t‖
            ≤ C * e^(N+1)
end JointExpansions.AN15.ODE
