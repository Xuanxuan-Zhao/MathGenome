import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.GammaRestrict
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_ENVELOPE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_SUBSEQUENCE

open Filter
open scoped Topology ENNReal

namespace FourVolumeAnalysis.AN17
universe u

/-- AN17-C06-SUBSEQUENCE, Theorem 5.8. -/
theorem gammaConverges_iff_subsequence {X : Type u} [MetricSpace X]
    (F : ℕ → X → ℝ≥0∞) (G : X → ℝ≥0∞) :
    GammaConverges F G ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ GammaConverges (F ∘ φ ∘ ψ) G := by
  constructor
  · exact fun h φ hφ => ⟨id, strictMono_id, gammaRestrict h hφ⟩
  intro h x
  constructor
  · intro s hs
    -- Realize the full liminf, which persists under further extraction.
    obtain ⟨φ, hφ, ht⟩ := (MapClusterPt.liminf (f := atTop)
      (u := fun j => F j (s j))).tendsto_subseq
    obtain ⟨ψ, hψ, hg⟩ := h φ hφ
    exact ((hg x).1 (s ∘ φ ∘ ψ) (hs.comp (hφ.comp hψ).tendsto_atTop)).trans
      (ht.comp hψ.tendsto_atTop).liminf_eq.le
  · have hu : gammaUpper F x ≤ G x := by
      refine iSup₂_le fun r hr => ?_
      obtain ⟨φ, hφ, ht⟩ := (MapClusterPt.limsup (f := atTop)
        (u := gammaBallInf F x r)).tendsto_subseq
      obtain ⟨ψ, hψ, hg⟩ := h φ hφ
      -- On the further subsequence the upper envelope is the prescribed limit.
      have he := ((gammaConverges_iff_envelopes _ _).mp hg).2
      refine (ht.comp hψ.tendsto_atTop).limsup_eq.ge.trans ?_
      rw [he]
      exact le_iSup₂ (f := fun r (_ : 0 < r) => limsup (gammaBallInf (F ∘ φ ∘ ψ) x r) atTop) r hr
    obtain ⟨s, hs, he⟩ := gammaUpper_attained F x
    exact ⟨s, hs, he.le.trans hu⟩

end FourVolumeAnalysis.AN17
