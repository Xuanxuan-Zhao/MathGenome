import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Cubic
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.PositivePeriods
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.TorusCubicBiholomorphism

open D12Complex D12Complex.TorusSurface
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.WeierstrassEquations (g₂ g₃)
open Specs.FourVolumeAnalysis.AN04.Cubic

namespace FourVolumeAnalysis.AN04.Cubic

private theorem positive (a b : ℂ) (ha : a ≠ 0) (hb : 0 < (b / a).im) :
    smooth (g₂ a b) (g₃ a b) ∧
    identification a b (g₂ a b) (g₃ a b) (weierstrassP a b) := by
  obtain ⟨d, S, T, h, hd, hS, _, _, hT, hh, hf, hi, hlocal⟩ :=
    TorusCubicBiholomorphism.biholomorphism a b ha hb
  obtain ⟨hfinite, hzero, _⟩ := TorusCubicLocalMap.formulas a b ha hb
  exact ⟨TorusCubicBiholomorphism.nonsingular a b ha hb, d, S, T, h, hd, hS, hT,
    fun z hz => (hh _).trans (hfinite z hz), (hh 0).trans hzero, hf, hi,
    TorusCubicBiholomorphism.infinity_bridge a b ha hb h hh, hlocal⟩

-- Express the atlas and map over an arbitrary period submodule so the
-- transport also carries the topology and the dependent chart types.
open Set D12Complex.Surfaces D12Complex.CubicFiniteCharts
open D12Complex.CubicInfinityChart D12Complex.TorusCubicLocalMap

private def sep (L : Submodule ℤ ℂ) (d : ℝ) : Prop :=
  0 < d ∧ ∀ l ∈ L, l ≠ 0 → d ≤ ‖l‖

private def atlasFor (L : Submodule ℤ ℂ) (p : ℂ →+ ℂ ⧸ L.toAddSubgroup) (d : ℝ) :
    Set (ComplexChart (ℂ ⧸ L.toAddSubgroup)) :=
  {e | ∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ r < d / 3 ∧
    e.val.target = Metric.ball z r ∧ EqOn e.val.symm p (Metric.ball z r)}

private def onQuotient (L : Submodule ℤ ℂ) (p : ℂ →+ ℂ ⧸ L.toAddSubgroup) (G H : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ (d : ℝ) (S : RiemannSurface (ℂ ⧸ L.toAddSubgroup)) (T : RiemannSurface (Cubic G H))
    (h : ℂ ⧸ L.toAddSubgroup ≃ₜ Cubic G H),
    sep L d ∧ S.atlas = atlasFor L p d ∧
    (∀ e ∈ T.atlas, IsCubicChart G H e.val) ∧
    (∀ z ∉ L, (h (p z)).val = affinePoint (f z) (deriv f z)) ∧
    (h 0).val = O ∧ HolomorphicMap S T h ∧ HolomorphicMap T S h.symm ∧
    extension G H f (h ∘ p) ∧
    ∀ t, ∃ r : ℝ, sep L r ∧
      ∃ s ∈ atlasFor L p r, t ∈ s.val.source ∧
        ∃ e : OpenPartialHomeomorph (Cubic G H) ℂ, IsCubicChart G H e ∧
          ∃ U V : Set ℂ, s.val t ∈ U ∧ U ⊆ s.val.target ∧ V ⊆ e.target ∧
            MapsTo (h ∘ s.val.symm) U e.source ∧
            BiholomorphicPair U V (e ∘ h ∘ s.val.symm) (s.val ∘ h.symm ∘ e.symm)

theorem projective_cubic : Specs.FourVolumeAnalysis.AN04.Cubic.projective_cubic := by
  intro a b h
  obtain ⟨c, _, ha, hc, he⟩ := PositivePeriods.orient a b h
  have hp := positive a c ha hc
  have sums : g₂ a c = g₂ a b ∧ g₃ a c = g₃ a b ∧ weierstrassP a c = weierstrassP a b := by
    unfold g₂ g₃ weierstrassP Specs.D12Complex.Ch22.WeierstrassSeries.lattice
    unfold TorusSurface.lattice at he
    rw [he]
    exact ⟨rfl, rfl, rfl⟩
  rw [sums.1, sums.2.1, sums.2.2] at hp
  exact ⟨hp.1, (PositivePeriods.quotient_iff a b c he (fun L p =>
    onQuotient L p (g₂ a b) (g₃ a b) (weierstrassP a b))).mp hp.2⟩

end FourVolumeAnalysis.AN04.Cubic
