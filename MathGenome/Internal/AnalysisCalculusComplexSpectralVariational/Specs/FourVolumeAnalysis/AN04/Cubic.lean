import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.TorusCubicBiholomorphism

open Set Filter
open scoped Topology
open D12Complex D12Complex.TorusSurface D12Complex.Surfaces
open D12Complex.CubicFiniteCharts D12Complex.CubicInfinityChart
open D12Complex.TorusCubicLocalMap
open D12Complex.ProjectivePlaneTopology (HomogeneousVector)
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.WeierstrassEquations (g₂ g₃)

namespace Specs.FourVolumeAnalysis.AN04.Cubic

/-- The three partial derivatives in the order Z, X, Y. -/
def smooth (G H : ℂ) : Prop :=
  ∀ v : HomogeneousVector, homogeneousEquation G H v.val = 0 →
    v.val 2 ^ 2 + 2 * G * v.val 1 * v.val 0 + 3 * H * v.val 0 ^ 2 ≠ 0 ∨
    -12 * v.val 1 ^ 2 + G * v.val 0 ^ 2 ≠ 0 ∨
    2 * v.val 2 * v.val 0 ≠ 0

/-- Both ambient coordinates in the Y = 1 patch extend over the pole. -/
def extension (G H : ℂ) (f : ℂ → ℂ) (F : ℂ → Cubic G H) : Prop :=
  ∃ u v : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧
    u 0 = 0 ∧ v 0 = 0 ∧ HasDerivAt u (-1 / 2) 0 ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), u z = f z / deriv f z ∧ v z = 1 / deriv f z) ∧
    Asymptotics.IsBigO (𝓝 (0 : ℂ)) (fun z => u z + z / 2) (fun z => z ^ 5) ∧
    Asymptotics.IsBigO (𝓝 (0 : ℂ)) (fun z => v z + z ^ 3 / 2) (fun z => z ^ 7) ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), (F z).val = infinityPoint (u z) (v z))

/-- The coordinate inverse is the restriction of the same global inverse,
including at the zero class. -/
def identification (a b G H : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ (d : ℝ) (S : RiemannSurface (Torus a b)) (T : RiemannSurface (Cubic G H))
    (h : Torus a b ≃ₜ Cubic G H),
    Separation a b d ∧ S.atlas = quotientAtlas a b d ∧
    (∀ e ∈ T.atlas, IsCubicChart G H e.val) ∧
    (∀ z ∉ lattice a b, (h (projection a b z)).val = affinePoint (f z) (deriv f z)) ∧
    (h 0).val = O ∧ HolomorphicMap S T h ∧ HolomorphicMap T S h.symm ∧
    extension G H f (h ∘ projection a b) ∧
    ∀ t, ∃ r : ℝ, Separation a b r ∧
      ∃ s ∈ quotientAtlas a b r, t ∈ s.val.source ∧
        ∃ e : OpenPartialHomeomorph (Cubic G H) ℂ, IsCubicChart G H e ∧
          ∃ U V : Set ℂ, s.val t ∈ U ∧ U ⊆ s.val.target ∧ V ⊆ e.target ∧
            MapsTo (h ∘ s.val.symm) U e.source ∧
            BiholomorphicPair U V (e ∘ h ∘ s.val.symm) (s.val ∘ h.symm ∘ e.symm)

def projective_cubic : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
    smooth (g₂ a b) (g₃ a b) ∧
    identification a b (g₂ a b) (g₃ a b) (weierstrassP a b)

end Specs.FourVolumeAnalysis.AN04.Cubic
