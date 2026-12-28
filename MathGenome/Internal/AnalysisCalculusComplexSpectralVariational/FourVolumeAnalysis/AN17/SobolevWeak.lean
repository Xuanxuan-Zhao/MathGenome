import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SobolevWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Weak
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.Structure
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

open Filter TopologicalSpace VariationalNotes.Sobolev
open scoped Topology
namespace FourVolumeAnalysis.AN17.Sobolev

theorem banach : Spec.Banach := VariationalNotes.Sobolev.banach

/-- Both canonical maps reduce to evaluation of real continuous linear forms. -/
theorem reflexive : Spec.Reflexive := VariationalNotes.Sobolev.reflexive

theorem zero_structure : Spec.ZeroStructure := by
  intro d m Ω p
  have hc : IsClosed (zeroSubmodule Ω m p : Set (W1p Ω m p)) :=
    (smoothSubmodule Ω m p).isClosed_topologicalClosure
  let : CompleteSpace (W1p Ω m p) := banach Ω p
  exact ⟨hc.completeSpace_coe, fun hp =>
    ExpandedFA.PartIV.VectorLpReflexive.closed_subspace_reflexive
      (zeroSubmodule Ω m p) hc (reflexive Ω p hp)⟩

theorem affine_weak_closed : Spec.AffineWeakClosed := by
  intro d m Ω p u₀
  exact (weakClosed_iff _).2 (VariationalNotes.Sobolev.affine_closed Ω p u₀).2

theorem weak_fields : Spec.WeakFields := by
  intro d m Ω p a u ha
  exact ⟨fun f => ha (f.comp (value Ω m p)), fun g => ha (g.comp (gradient Ω m p))⟩

theorem weak_of_value : Spec.WeakOfValue := by
  intro d m Ω p hp a u hb ht
  let : CompleteSpace (W1p Ω m p) := banach Ω p
  apply (weakTendsto_iff (l := atTop) a u).1
  apply tendsto_of_subseq_tendsto
  intro k hk
  have hb' : Bornology.IsBounded (Set.range (a ∘ k)) :=
    hb.subset (Set.range_comp_subset_range _ _)
  obtain ⟨j, hj, v, hv⟩ := weakSubsequence (reflexive Ω p hp) (a ∘ k) hb'
  have h₁ := ((WeakSpace.map (value Ω m p)).continuous.tendsto _).comp hv
  have h₂ := ((toWeakSpaceCLM ℝ (ValueLp Ω m p)).continuous.tendsto
    (value Ω m p u)).comp ((ht.comp hk).comp hj.tendsto_atTop)
  have he : v = u := by
    apply value_injective Ω p
    apply (toWeakSpace ℝ _).injective
    exact tendsto_nhds_unique h₁ h₂
  subst v
  exact ⟨j, hv⟩

theorem weak_zero_iff : Spec.WeakZeroIff := by
  intro d m Ω p a u
  constructor
  · intro h f
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq (zeroSubmodule Ω m p) f
    simpa only [hg] using h g
  · intro h g
    exact h (g.comp (zeroSubmodule Ω m p).subtypeL)

end FourVolumeAnalysis.AN17.Sobolev
