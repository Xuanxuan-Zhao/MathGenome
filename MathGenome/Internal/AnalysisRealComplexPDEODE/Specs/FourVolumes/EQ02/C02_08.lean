import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set Filter Topology
namespace FourVolumes.EQ02

def referenceDependenceType : Prop :=
  ∀ {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set ((ℝ × E) × P)} {f : ℝ → E → P → E}
    {I : Set ℝ} {x : ℝ → E} {s : ℝ} {ξ : E} {p : P},
    IsOpen U → ContinuousOn (fun z : (ℝ × E) × P => f z.1.1 z.1.2 z.2) U →
    IsOpen I → ClassicalIVP (DomainSlice U p) (FieldSlice f p) I x s ξ →
    (∀ J y, ClassicalIVP (DomainSlice U p) (FieldSlice f p) J y s ξ →
      EqOn y x (J ∩ I)) →
    ∀ (S : ℕ → ℝ) (v : ℕ → E) (q : ℕ → P),
    Tendsto S atTop (𝓝 s) → Tendsto v atTop (𝓝 ξ) → Tendsto q atTop (𝓝 p) →
    ∀ (J : ℕ → Set ℝ) (y : ℕ → ℝ → E),
    (∀ j, MaximalClassicalSolution (DomainSlice U (q j)) (FieldSlice f (q j)) (J j) (y j) ∧
      BasedAt (J j) (y j) (S j) (v j)) →
    ∀ K : Set ℝ, IsCompact K → K ⊆ I →
      (∀ᶠ j in atTop, K ⊆ J j) ∧ TendstoUniformlyOn y x atTop K

end FourVolumes.EQ02
