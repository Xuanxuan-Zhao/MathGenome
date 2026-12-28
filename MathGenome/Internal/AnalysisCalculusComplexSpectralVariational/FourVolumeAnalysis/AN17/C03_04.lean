import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C03_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PerturbedSupports
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexAnalysis.DirectionalSupport

open Filter Topology
open VariationalNotes.Ch04.Specs (marginalFunction)
open VariationalNotes.ConvexAnalysis (directional_support)
universe u v
namespace FourVolumeAnalysis.AN17

theorem perturbationSensitivity : Specs.perturbationSensitivity.{u,v} := by
  intro X Y _ _ _ _ _ _ A f g hf hfc hg hgc hqual p hp Φ D S
  obtain ⟨x₀, hx, hgx, hcont⟩ := hqual
  obtain ⟨_, _, hzero, _, _, rep, hv0, hproper, hconv, hlocal, hsup, hopt⟩ :=
    perturbedSupports A f g hf hfc hg hgc x₀ hx hgx hcont p hp
  have optimal (q : Y →L[ℝ] ℝ) : q ∈ S ↔ D q = (p : EReal) := by
    change D q = (⨆ r, D r) ↔ _
    rw [hsup]
  have heq : S = subdifferential (marginalFunction Φ) 0 :=
    Set.ext fun q => (optimal q).trans (hopt q).1
  refine ⟨heq, ?_, ?_⟩
  · intro h
    obtain ⟨hquot, _, hlim, _, _, hmax, _⟩ := directional_support.{v}
    obtain ⟨q, hq, hd, hbound⟩ := hmax (marginalFunction Φ) hproper hconv 0 hlocal h
    rw [heq]
    refine ⟨q, hq, hbound, ?_⟩
    have hfin : marginalFunction Φ 0 < ⊤ := hv0.symm ▸ WithTop.coe_lt_top p
    have ht := hlim (marginalFunction Φ) hproper hconv 0 hfin h
    rw [hd] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t htpos
    rw [hquot _ _ _ hfin t htpos, zero_add, rep, rep]
  · intro q hq y
    rw [hzero, ← EReal.coe_add]
    exact (hopt q).2.mp ((optimal q).mp hq) y

end FourVolumeAnalysis.AN17
