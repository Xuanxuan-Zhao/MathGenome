import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_ENVELOPE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_COMPACT
import Mathlib.Topology.Sequences

open Filter Metric TopologicalSpace
open scoped ENNReal Topology

namespace FourVolumeAnalysis.AN17

theorem gammaSubsequenceCompactness {X : Type u} [MetricSpace X] [SeparableSpace X]
    (F : ℕ → X → ℝ≥0∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : X → ℝ≥0∞, GammaConverges (F ∘ φ) G := by
  obtain ⟨B, hB, _, hb⟩ := exists_countable_basis X
  let : Countable B := hB.to_subtype
  -- Compactness in the countable product gives simultaneous convergence.
  let m : ℕ → B → ℝ≥0∞ := fun j U => ⨅ y ∈ U.val, F j y
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq m
  refine ⟨φ, hφ, (exists_gammaLimit_iff _).mpr ?_⟩
  apply le_antisymm (gammaLower_le_upper _)
  intro x
  refine iSup₂_le fun r hr => ?_
  -- Sandwich a basis neighborhood between two balls centered at x.
  obtain ⟨U, hU, hx, hsub⟩ := hb.mem_nhds_iff.mp (ball_mem_nhds x hr)
  obtain ⟨s, hs, hsmall⟩ := Metric.mem_nhds_iff.mp ((hb.isOpen hU).mem_nhds hx)
  let V : B := ⟨U, hU⟩
  have hv : Tendsto (fun j => m (φ j) V) atTop (𝓝 (a V)) := tendsto_pi_nhds.mp ha V
  calc
    limsup (gammaBallInf (F ∘ φ) x r) atTop
        ≤ limsup (fun j => m (φ j) V) atTop := by
          refine limsup_le_limsup ?_
          exact Eventually.of_forall fun j => iInf₂_mono' fun y hy => ⟨y, hsub hy, le_rfl⟩
    _ = liminf (fun j => m (φ j) V) atTop := hv.limsup_eq.trans hv.liminf_eq.symm
    _ ≤ liminf (gammaBallInf (F ∘ φ) x s) atTop := by
          refine liminf_le_liminf ?_
          exact Eventually.of_forall fun j => iInf₂_mono' fun y hy => ⟨y, hsmall hy, le_rfl⟩
    _ ≤ gammaLower (F ∘ φ) x := le_iSup₂ (f := fun t (_ : 0 < t) => liminf (gammaBallInf (F ∘ φ) x t) atTop) s hs

end FourVolumeAnalysis.AN17
