import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.TermReverse
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylCase
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtDiskCase

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowLocal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCylCase
open Filter Set
open scoped Topology

namespace YeChenII

open CoefficientSpec (SphereRegularPatch)
open FlowLocalSpec
open LimitSpec (FreeUltrafilter freeFilter TendstoLocallyUniformlyOn)
open RtShiftSpec
open RtTwoSpec (AffineReturnMap fixedReturnFilter)

private theorem localLimit_mono {l l' : Filter ℕ} (hle : l' ≤ l)
    {domains : ℕ → Set ℂ} {maps : ℕ → ℂ → ℂ} {U : Set ℂ} {g : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn l dist domains maps U g) :
    TendstoLocallyUniformlyOn l' dist domains maps U g :=
  ⟨fun K hk hku => hle (h.1 K hk hku),
    fun K hk hku ε hε => hle (h.2 K hk hku ε hε)⟩

private theorem termReverseAlongUltrafilter
    (disk : flowLocalDisk_type.{0})
    (cylinder : flowLocalFixedCylinder_type)
    (cylCase : RtCylCaseSpec.rtCylCase_type)
    {d : ℕ} (f : RatdefsSpec.Rat d) (μ : CoefficientSpec.SphereCoefficient univ)
    (u : FreeUltrafilter) (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ)
    (v : ℂ) (R₁ : ℝ)
    (setup : SmallReturnHypotheses (freeFilter u) f μ x ℓ h η v)
    (separation : SmallReturnSeparation (freeFilter u) f x ℓ h) (hR₁ : 0 < R₁) :
    LocalTranslations (freeFilter u) (fun _ => f.val) x ℓ v R₁ := by
  obtain ⟨⟨hd, hfield⟩, hinfty, shift, hpatch⟩ := setup
  have hh : ∀ n, 1 ≤ h n := shift.2.2.2.1
  obtain ⟨g, hg, hlim⟩ := largestDiskUltralimit f hd hinfty x ℓ h η v u hh shift
  by_cases heq : EqOn g id DiskSpec.unitDisk
  · obtain ⟨c, hc⟩ := exists_finite_critical f hd
    let F : AffineReturnMap := ⟨d, hd, f, c, hinfty, hc⟩
    have hid : TendstoLocallyUniformlyOn (freeFilter u) dist
        (fun n => smallReturnAffineDomain f (h n) (x n)
          (RtRadiusDefSpec.iterateUnivalenceRadius f (h n) hd hinfty (hh n) (x n) : ℂ))
        (fun n => largestDiskReturn f (h n) hd hinfty (hh n) (x n)) DiskSpec.unitDisk id :=
      ⟨hlim.1, fun K hK hKU ε hε =>
        (hlim.2 K hK hKU ε hε).mono fun n hn z hz => by
          simpa only [heq (hKU hz)] using hn z hz⟩
    obtain ⟨r, C, mStar, hinput, _, _, _, hmicro⟩ :=
      cylCase F (some u) x ℓ h η v hh shift separation hid
    exact cylinder F (some u) r C η mStar x ℓ _ v R₁ hinput hmicro hR₁
  · obtain ⟨m, c, hm, hc, hexp⟩ := nonlinearReturnExpansion g hg heq
    obtain ⟨α, _, _, _, _, _, _, hinput, hmicro⟩ :=
      nonidentityReturnDiskUltrafilter u f hd hinfty μ x ℓ h η v hh
        hfield shift hpatch g m c hg hlim hm hc hexp
    exact @disk ℕ (freeFilter u) u.val.neBot (fun _ => f.val) h _ _ η x ℓ _ v R₁
      hinput hmicro hR₁

/-- Conditional derivation of Proposition 8.2 from the two fixed-map flow
constructions and the cylinder input in the identity branch. -/
theorem termReverse_conditional
    (disk : flowLocalDisk_type.{0})
    (cylinder : flowLocalFixedCylinder_type)
    (cylCase : RtCylCaseSpec.rtCylCase_type) : TermReverseSpec.termReverse_type := by
  intro d f μ u x ℓ h η v R₁
  cases u with
  | some u =>
      exact termReverseAlongUltrafilter disk cylinder cylCase f μ u x ℓ h η v R₁
  | none =>
      intro _ setup separation hR₁
      let u : FreeUltrafilter := ⟨hyperfilter ℕ, Nat.hyperfilter_le_atTop⟩
      have hle : freeFilter u ≤ fixedReturnFilter none := u.property
      obtain ⟨hfield, hinfty, shift, D, hD, hpatch⟩ := setup
      obtain ⟨hbounded, hnz, hscale, htime, hpos, hη, hv, hconv⟩ := shift
      obtain ⟨hball, hcharts, ν, hreg, hcontain, hL1⟩ := hpatch
      have setup' : SmallReturnHypotheses (freeFilter u) f μ x ℓ h η v :=
        ⟨hfield, hinfty,
          ⟨⟨hle hbounded.1, hbounded.2.mono hle⟩, hnz, hscale.mono_left hle,
            htime, hpos, hη.mono_left hle, hv, localLimit_mono hle hconv⟩,
          D, hD, hball, hle hcharts, ν, hreg,
          fun K hK hKD => hle (hcontain K hK hKD),
          fun K hK hKD => by
            obtain ⟨hint, hint', hlim⟩ := hL1 K hK hKD
            exact ⟨hint, hle hint', hlim.mono_left hle⟩⟩
      have sep' : SmallReturnSeparation (freeFilter u) f x ℓ h :=
        fun M hM => hle (separation M hM)
      obtain ⟨c, j, l', hl', hne, hpos, hconv⟩ :=
        termReverseAlongUltrafilter disk cylinder cylCase f μ u x ℓ h η v R₁ setup' sep' hR₁
      exact ⟨c, j, l', hl'.trans hle, hne, hpos, hconv⟩

end YeChenII

theorem _root_.«YeChenII».«termReverse» : _root_.«YeChenII».«TermReverseSpec».«termReverse_type» :=
  @_root_.«YeChenII».«termReverse_conditional» (@_root_.«YeChenII».«flowLocalDisk».{0}) (@_root_.«YeChenII».«flowLocalFixedCylinder») (@_root_.«YeChenII».«rtCylCase»)
