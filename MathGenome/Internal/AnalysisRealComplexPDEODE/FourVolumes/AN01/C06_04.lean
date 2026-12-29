import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.EquicontinuousLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C06_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C06_04

open Set Filter SingleVariableAnalysis
open scoped Topology

namespace FourVolumes.AN01

theorem derivative_limit_of_equicontinuous_extensions :
  ∀ (F : ℕ → ℝ → ℝ) (a b x₀ : ℝ) (g : ℕ → Icc a b → ℝ) (E : Set (Icc a b)),
    a < b → x₀ ∈ Icc a b →
    (∀ n, ContinuousOn (F n) (Icc a b)) →
    (∀ n, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (F n) x) →
    (∃ L : ℝ, RealSequenceConverges (fun n => F n x₀) L) →
    (∀ n (x : Icc a b), x.val ∈ Ioo a b → g n x = deriv (F n) x.val) →
    Dense E →
    (∀ x ∈ E, ∃ l : ℝ, Tendsto (fun n => g n x) atTop (𝓝 l)) →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x y : Icc a b),
      |x.val - y.val| < δ → |g n x - g n y| < ε) →
    ∃ f : ℝ → ℝ,
      RealUniformConverges (fun n (x : Icc a b) => F n x) (fun x => f x) ∧
      ContinuousOn f (Icc a b) ∧
      ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧
        RealSequenceConverges (fun n => deriv (F n) x) (deriv f x) := by

  intro F a b x₀ g E hab hx₀ hc hd hbase hext hE hp he
  obtain ⟨u, hu⟩ := uniform_limit_of_equicontinuous_dense hab g E hE hp he
  let G : ℝ → ℝ := fun x => if h : x ∈ Icc a b then u ⟨x, h⟩ else 0
  have hG : RealUniformConverges (fun n (x : Ioo a b) => deriv (F n) x)
      (fun x => G x) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn x => ?_⟩
    have hx : x.val ∈ Icc a b := Ioo_subset_Icc_self x.property
    have h := hN n hn ⟨x.val, hx⟩
    rw [hext n _ x.property] at h
    simpa only [G, dif_pos hx] using h
  obtain ⟨f, hf, hcf, hdf⟩ :=
    uniform_convergence_of_derivatives F G a b x₀ hab hx₀ hc hd hbase hG
  refine ⟨f, hf, hcf, fun x hx => ⟨(hdf x hx).differentiableAt, ?_⟩⟩
  rw [(hdf x hx).deriv]
  intro ε hε
  obtain ⟨N, hN⟩ := hG ε hε
  exact ⟨N, fun n hn => hN n hn ⟨x, hx⟩⟩

end FourVolumes.AN01
