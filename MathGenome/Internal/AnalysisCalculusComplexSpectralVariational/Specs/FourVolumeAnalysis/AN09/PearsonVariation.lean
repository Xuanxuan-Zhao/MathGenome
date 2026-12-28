import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PearsonTail

noncomputable section
open ExpandedFA.Unbounded MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace Real
namespace FourVolumeAnalysis.AN09.PearsonSpec
open WaveSpec SymmetricSpec Specs
universe u v

def variation : Prop :=
  ∀ {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ : Operator ℂ H₀ H₀) (A : Operator ℂ H H) (h₀ : selfAdjoint A₀) (h : selfAdjoint A)
    (J C : H₀ →L[ℂ] H), DuhamelSpec.domainCondition A₀ A J C → MemSchattenValue 1 C →
    ∃ (a : Index C → H₀) (b : Index C → H),
    Orthonormal ℂ a ∧ Orthonormal ℂ b ∧
    (∀ z, HasSum (fun j : Index C => ((singularSeqValue C j : ℂ) * ⟪a j, z⟫_ℂ) • b j) (C z)) ∧
    HasSum (fun j : Index C => singularSeqValue C j) (schattenNormValue 1 C) ∧
    ∀ (x : H₀) (w : ℝ → ℝ), Measurable w → (∀ r, 0 ≤ w r) → MemLp w ∞ volume →
    (realResolutionValue A₀ h₀).diagonalMeasure x =
      volume.withDensity (fun r => ENNReal.ofReal (w r)) →
    let y := fun t : ℝ => waveEvolutionValue A₀ h₀ (-t) x
    let Z := fun t : ℝ => waveEvolutionValue A h t (J (y t))
    let T := tail C a y
    (∀ r, Summable (fun j : Index C =>
      singularSeqValue C j * ∫ t in Set.Ioi r, ‖⟪a j, y t⟫_ℂ‖ ^ 2)) ∧
    (∀ r, T r ≤ 2 * π * lpNorm w ∞ volume * schattenNormValue 1 C) ∧
    Tendsto T atTop (𝓝 0) ∧
    let M := 2 * π * lpNorm w ∞ volume * schattenNormValue 1 C
    (∀ p k : ℝ, let g := fun u : ℝ => ‖⟪Z (k+u), deriv Z (p+u)⟫_ℂ‖
      IntegrableOn g (Set.Ioi 0) ∧
      (∫ u in Set.Ioi 0, g u) ≤ ‖J‖ * Real.sqrt M * Real.sqrt (T p)) ∧
    ∀ q r : ℝ, ‖Z q - Z r‖ ^ 2 ≤
      8 * ‖J‖ * Real.sqrt M * Real.sqrt (T (min q r))

end FourVolumeAnalysis.AN09.PearsonSpec
