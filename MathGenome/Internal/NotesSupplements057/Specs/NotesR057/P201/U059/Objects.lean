import MathGenome.Internal.LinearPDE.P201.Common.SobolevScalars
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.DirichletResolvent

/-! R057-P2-01-059. Shared Dirichlet objects for 059–061.
The spaces use the full Sobolev norm and the restricted volume measure.
No nonemptiness or coefficient hypotheses are needed for the notation.
-/
noncomputable section
open P201 P201Specs.Dirichlet P201.Elliptic
namespace Specs.NotesR057.P201.U059

abbrev HℝType := {n : ℕ} → (Ω : Domain n) → Type
abbrev Hℝ : HℝType := fun Ω => Lp ℝ Ω 2

abbrev VℝType := {n : ℕ} → (Ω : Domain n) → Type
abbrev Vℝ : VℝType := fun Ω => H10 ℝ Ω

abbrev JℝType := {n : ℕ} → (Ω : Domain n) → Vℝ Ω →L[ℝ] Hℝ Ω
abbrev Jℝ : JℝType := fun Ω => hZeroUnderlying Ω

abbrev HℂType := {n : ℕ} → (Ω : Domain n) → Type
abbrev Hℂ : HℂType := fun Ω => Lp ℂ Ω 2

abbrev VℂType := {n : ℕ} → (Ω : Domain n) → Type
abbrev Vℂ : VℂType := fun Ω => H10 ℂ Ω

abbrev JℂType := {n : ℕ} → (Ω : Domain n) → Vℂ Ω →L[ℂ] Hℂ Ω
abbrev Jℂ : JℂType := fun Ω => hZeroUnderlying Ω

abbrev reHType := {n : ℕ} → (Ω : Domain n) → Hℂ Ω →L[ℝ] Hℝ Ω
abbrev reH : reHType := fun Ω => Complex.reCLM.compLpL 2 (domainMeasure Ω)

abbrev imHType := {n : ℕ} → (Ω : Domain n) → Hℂ Ω →L[ℝ] Hℝ Ω
abbrev imH : imHType := fun Ω => Complex.imCLM.compLpL 2 (domainMeasure Ω)

abbrev ofRealHType := {n : ℕ} → (Ω : Domain n) → Hℝ Ω →L[ℝ] Hℂ Ω
abbrev ofRealH : ofRealHType := fun Ω => Complex.ofRealCLM.compLpL 2 (domainMeasure Ω)

abbrev pairHType := {n : ℕ} → (Ω : Domain n) → Hℝ Ω → Hℝ Ω → Hℂ Ω
abbrev pairH : pairHType := fun Ω u v => ofRealH Ω u + Complex.I • ofRealH Ω v

abbrev reVType := {n : ℕ} → (Ω : Domain n) → Vℂ Ω →L[ℝ] Vℝ Ω
abbrev reV : reVType := fun Ω => SobolevScalars.mapH10 Complex.reCLM Ω

abbrev imVType := {n : ℕ} → (Ω : Domain n) → Vℂ Ω →L[ℝ] Vℝ Ω
abbrev imV : imVType := fun Ω => SobolevScalars.mapH10 Complex.imCLM Ω

abbrev ofRealVType := {n : ℕ} → (Ω : Domain n) → Vℝ Ω →L[ℝ] Vℂ Ω
abbrev ofRealV : ofRealVType := fun Ω => SobolevScalars.mapH10 Complex.ofRealCLM Ω

abbrev pairVType := {n : ℕ} → (Ω : Domain n) → Vℝ Ω → Vℝ Ω → Vℂ Ω
abbrev pairV : pairVType := fun Ω u v => ofRealV Ω u + Complex.I • ofRealV Ω v

abbrev complexMatrixType := {n : ℕ} → MatrixField n → Space n → Matrix (Fin n) (Fin n) ℂ
abbrev complexMatrix : complexMatrixType := fun A x i j => (A x i j : ℂ)

abbrev BType := {n : ℕ} → (Ω : Domain n) → MatrixField n → Vℂ Ω → Vℂ Ω → ℂ
abbrev B : BType := fun Ω A u v =>
  ellipticEnergyForm Ω (complexMatrix A) u.val v.val

abbrev paperInnerCType := {n : ℕ} → (Ω : Domain n) → Hℂ Ω → Hℂ Ω → ℂ
abbrev paperInnerC : paperInnerCType := fun _Ω x y => paperInner (𝕜 := ℂ) x y

abbrev IsCoefficientFormCType := {n : ℕ} → (Ω : Domain n) → MatrixField n → DenseForm ℂ (Hℂ Ω) → Prop
abbrev IsCoefficientFormC : IsCoefficientFormCType := fun Ω A a =>
  a.domain = (Jℂ Ω).range ∧
    ∀ (u v : Vℂ Ω) (hu : Jℂ Ω u ∈ a.domain) (hv : Jℂ Ω v ∈ a.domain),
      a.form ⟨Jℂ Ω u, hu⟩ ⟨Jℂ Ω v, hv⟩ = B Ω A u v

abbrev LType := {n : ℕ} → (Ω : Domain n) → DenseForm ℂ (Hℂ Ω) → ExpandedFA.Unbounded.Operator ℂ (Hℂ Ω) (Hℂ Ω)
abbrev L : LType := fun _Ω a => a.associatedOperator

abbrev negativeDivergenceCType := {n : ℕ} → (Ω : Domain n) → MatrixField n → Vℂ Ω → Distribution ℂ Ω
abbrev negativeDivergenceC : negativeDivergenceCType := fun {n} Ω A u =>
  -∑ i : Fin n, distributionDerivative ({i} : MultiIndex n)
    (regularDistribution Ω (fun x => ∑ j : Fin n,
      (A x i j : ℂ) * hFirstDerivative u.val j x))

end Specs.NotesR057.P201.U059
