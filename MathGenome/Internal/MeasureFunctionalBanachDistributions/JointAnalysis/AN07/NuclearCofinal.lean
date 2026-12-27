import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearCofinal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearComposition

namespace JointAnalysis.AN07.NuclearCofinal

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {p a b q : Seminorm 𝕜 E}

theorem link_iff (h : p ≤ q) : Spec.Link h ↔ IsNuclearMap (Links.J h) := by
  constructor
  · rintro ⟨H, T, ht, _, hn⟩
    have he : T = Links.J h := Links.J_unique h T ht
    rw [← he]
    exact hn
  · intro hn
    exact ⟨fun s => NullQuotient.existsNormedCopy s, Links.J h, Links.J_j h,
      Links.norm_J_le h, hn⟩

/-- The outer links change the target and source of the nuclear middle link. -/
theorem nuclear_J_mono (ha : p ≤ a) (h : a ≤ b) (hb : b ≤ q)
    (hn : IsNuclearMap (Links.J h)) :
    IsNuclearMap (Links.J ((ha.trans h).trans hb)) := by
  have hc := hn.comp (Links.J hb) (Links.J ha)
  rw [Links.J_comp, Links.J_comp] at hc
  exact hc

theorem monotoneLink : Spec.MonotoneLink := by
  intro 𝕜 E _ _ _ p a b q ha h hb hn
  exact (link_iff _).mpr (nuclear_J_mono ha h hb ((link_iff h).mp hn))

theorem cofinal : Spec.Cofinal := by
  intro 𝕜 E _ _ _ _ _ _ _ _ _ _ S _ hcof hlinks
  apply (isNuclearSpace_iff 𝕜 E).mpr
  intro p hp
  obtain ⟨a, ha, hpa⟩ := hcof p hp
  obtain ⟨q, hq, h, hn⟩ := hlinks a ha
  exact ⟨q, hq, hpa.trans h, nuclear_J_mono hpa h (le_refl q) ((link_iff h).mp hn)⟩

end JointAnalysis.AN07.NuclearCofinal
