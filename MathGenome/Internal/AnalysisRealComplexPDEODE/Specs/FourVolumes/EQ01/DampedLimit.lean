import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedCutoff

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus Set Filter
open scoped NNReal Topology
namespace FourVolumes.EQ01.DampedLimit.Expected
open DampedData.Expected DampedCutoff
universe u

def limit : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Calculus (H := H)) (ε : ℝ), ε ∈ Ioc (0 : ℝ) 1 →
    ∀ (x : VValue C) (y : H),
    ∃ (u : ℝ → VValue C) (v : ℝ → H) (w : ℝ≥0 → ℝ → VValue C),
      EnergySolutionValue C ε x y u v ∧
      (∀ a b, EnergySolutionValue C ε x y a b → EqOn a u (Ici 0) ∧ EqOn b v (Ici 0)) ∧
      (∀ t ∈ Ici (0 : ℝ), inclusionValue C (u t) =
        C.bounded (fun s => dampedF₀ (ε * s) (t/ε)) (inclusionValue C x) +
        ε • C.bounded (fun s => dampedF₁ (ε * s) (t/ε)) y) ∧
      let q := fun N => orbit C N ε (inclusionValue C x) y
      (∀ N, ContinuousOn (w N) (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ), inclusionValue C (w N t) = (q N t).1 ∧
          HasDerivWithinAt (fun s => inclusionValue C (w N s)) (q N t).2 (Ici 0) t) ∧
      (∀ N, inclusionValue C (w N 0) = P C N (inclusionValue C x)) ∧
      Tendsto (fun N => w N 0) atTop (𝓝 x) ∧
      Tendsto (fun N => P C N y) atTop (𝓝 y) ∧
      ∀ b : ℝ, 0 < b → TendstoUniformlyOn w u atTop (Icc 0 b) ∧
        TendstoUniformlyOn (fun N t => (q N t).2) v atTop (Icc 0 b)

end FourVolumes.EQ01.DampedLimit.Expected
