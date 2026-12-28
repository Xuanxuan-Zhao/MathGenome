import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_01
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicLittlePicard

namespace FourVolumeAnalysis.AN04
open D12Complex

theorem entireLittlePicard : Specs.FourVolumeAnalysis.AN04.entireLittlePicard_type := by
  intro f hf hnc
  apply Set.encard_le_one_iff.mpr
  intro a b ha hb
  by_contra hab
  exact hnc (LittlePicard.omits_two_constant f a b hf hab
    (fun z hz => ha ⟨z, hz⟩) (fun z hz => hb ⟨z, hz⟩))

theorem meromorphicLittlePicard :
    Specs.FourVolumeAnalysis.AN04.meromorphicLittlePicard_type := by
  intro F hF hnc
  by_cases h : (Set.range F)ᶜ.encard ≤ 1
  · exact h.trans one_le_two
  obtain ⟨p, q, hp, hq, hpq⟩ := Set.one_lt_encard_iff.mp (lt_of_not_ge h)
  have hsub : (Set.range F)ᶜ ⊆ {p, q} := by
    intro r hr
    by_contra hout
    have hpr : p ≠ r := fun e => hout (Or.inl e.symm)
    have hqr : q ≠ r := fun e => hout (Or.inr e.symm)
    obtain ⟨c, hc⟩ := MeromorphicLittlePicard.scalar_little_picard F p q r hF hpq hpr hqr
      (fun z hz => hp ⟨z, hz⟩) (fun z hz => hq ⟨z, hz⟩) (fun z hz => hr ⟨z, hz⟩)
    exact hnc ⟨sphereFinite c, hc⟩
  exact (Set.encard_mono hsub).trans_eq (Set.encard_pair hpq)

end FourVolumeAnalysis.AN04
