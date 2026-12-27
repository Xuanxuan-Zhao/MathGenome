import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C04_02
import Mathlib.Analysis.LocallyConvex.Separation

namespace JointAnalysis.AN07.C04_02

theorem openSeparation : C04_02Spec.OpenSeparation := by
  intro 𝕜 E _ _ _ _ _ _ h A B ha hb hA hB ho hd
  let := h.1
  let := h.2
  let := IsScalarTower.continuousSMul (M := ℝ) (α := E) 𝕜
  obtain ⟨u, r, hu, hv⟩ := geometric_hahn_banach_open hA ho hB hd
  have upper : r ∈ upperBounds (u '' A) := by
    rintro _ ⟨a, ha', rfl⟩
    exact (hu a ha').le
  have lower : r ∈ lowerBounds (u '' B) := by
    rintro _ ⟨b, hb', rfl⟩
    exact hv b hb'
  have hi := le_csInf (hb.image u) lower
  refine ⟨u, u.extendRCLike, ?_, fun x => by simp, ⟨r, upper⟩, ⟨r, lower⟩,
    (csSup_le (ha.image u) upper).trans hi, fun a h' => (hu a h').trans_le hi⟩
  obtain ⟨a, ha'⟩ := ha
  obtain ⟨b, hb'⟩ := hb
  intro hz
  have hlt := (hu a ha').trans_le (hv b hb')
  simp [hz] at hlt

theorem compactClosedSeparation : C04_02Spec.CompactClosedSeparation := by
  intro 𝕜 E _ _ _ _ _ _ _ h K C hk hc hK hC hcompact hclosed hd
  let := h.1.1
  let := h.1.2
  let := h.2
  let := IsScalarTower.continuousSMul (M := ℝ) (α := E) 𝕜
  obtain ⟨u, r, s, hu, hrs, hv⟩ :=
    geometric_hahn_banach_compact_closed hK hcompact hC hclosed hd
  have lower : s ∈ lowerBounds (u '' C) := by
    rintro _ ⟨c, hc', rfl⟩
    exact (hv c hc').le
  obtain ⟨m, hm⟩ := (hcompact.image u.continuous).exists_isGreatest (hk.image u)
  obtain ⟨k, hk', he⟩ := hm.1
  have hlt : m < s := he ▸ (hu k hk').trans hrs
  refine ⟨u, u.extendRCLike, ?_, fun x => by simp, ⟨s, lower⟩, m, hm,
    hlt.trans_le (le_csInf (hc.image u) lower)⟩
  obtain ⟨c, hc'⟩ := hc
  intro hz
  have hne := ((hu k hk').trans hrs).trans (hv c hc')
  simp [hz] at hne

end JointAnalysis.AN07.C04_02
