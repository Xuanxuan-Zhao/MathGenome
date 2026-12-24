import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M164TailDerivative
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCutoffBound
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MFiniteDisks
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLateDerivatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M164FiniteDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRescale

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCutoffBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFiniteDisks
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLateDerivatives
open Filter Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M164TailDerivative (source_cap_tail_derivative_type)
open Specs.YeChenExp.MCutoffBound (cutoff_bound_type)
open Specs.YeChenExp.MFiniteDisks (source_cap_finite_disks_type)
open Specs.YeChenExp.MLateDerivatives (source_cap_late_derivatives_type)

/-- The first cutoff works along the entire shortened tail of the supplied ray. -/
theorem source_cap_tail_derivative_conditional
    (hcutoff : cutoff_bound_type)
    (hdisks : source_cap_finite_disks_type)
    (hlate : source_cap_late_derivatives_type) :
    source_cap_tail_derivative_type := by
  intro c μ Γ U r m H G₀ hcap ξ₀ hξ₀ s hs hs' E hG₀ huni hdis I ρ₀ hI hsec ξ hξ hmod hq
  have hhist := hcap.1
  have hΓ := hhist.2.1
  have hscale := hhist.2.2.1
  have hrec := hhist.1.2
  obtain ⟨κ, hκ, hdisks⟩ := hdisks
  obtain ⟨ρ₁, hρ₁, cStar, hcStar, d, hd, _, hfinite⟩ :=
    hdisks c μ Γ U r m H G₀ hcap ξ₀ hξ₀ s hs hs' hG₀ huni hdis
      ξ (hI hξ) ρ₀ hsec.2.1 hsec.2.2.1 hmod hq
  obtain ⟨A, C, hA, hC, hbound⟩ := hcutoff c μ Γ hhist.1 hΓ
  obtain ⟨θ, hθ, hsmall⟩ := source_derivative_ge_half_of_finite_disks (κ d) (hκ d hd)
  obtain ⟨hqcut, hlate⟩ := hlate c μ Γ U r m H G₀ hcap

  -- Choose the first cutoff from the uniform radius bound, before fixing a point.
  have hthreshold : 0 < θ * cStar / (A * C) := by positivity
  obtain ⟨δ, hδreal, hδsmall⟩ := exists_rat_btwn hthreshold
  have hδ : (0 : ℚ) < δ := by exact_mod_cast hδreal
  let a := Specs.YeChenExp.MRescale.cutoffTime c r (δ : ℝ)
  let L := Specs.YeChenExp.Limits.freeFilter U
  let : NeBot L := U.1.neBot
  have ha :
      ∀ᶠ n in L, 1 ≤ a n ∧
        Specs.YeChenExp.CPuzzleDef.centralRadius c Γ (m + a n) / (cStar * r n) ≤ θ := by
    filter_upwards [hbound U r hscale (δ : ℝ) hδreal] with n hn
    obtain ⟨h1, hR, hb⟩ := hn
    refine ⟨h1, (div_le_iff₀ (mul_pos hcStar (hscale.1 n))).2 ?_⟩
    calc
      _ ≤ A * (Specs.YeChenExp.Exp.b c (a n)).toReal := hR m
      _ ≤ A * (C * (δ : ℝ) * r n) := mul_le_mul_of_nonneg_left hb hA.le
      _ = ((δ : ℝ) * (A * C)) * r n := by ring
      _ ≤ (θ * cStar) * r n :=
        mul_le_mul_of_nonneg_right ((lt_div_iff₀ (mul_pos hA hC)).mp hδsmall).le
          (hscale.1 n).le
      _ = _ := by ring
  have heff (b : ℝ) (hb : 0 < b) :
      Specs.YeChenExp.MRescale.cutoffTime c r b ∈
        Specs.YeChenExp.Scales.effectiveTimes c U r :=
    ⟨b, hb, Eventually.of_forall fun n =>
      (cutoffTime_isGreatest c r b n hrec (hscale.1 n) hb).1⟩
  have haq : ∀ᶠ n in L, 1 ≤ a n ∧ a n ≤ H.q n := by
    filter_upwards [ha, hqcut δ hδ] with n hn hlt using ⟨hn.1, hlt.le⟩

  refine ⟨δ, hδ, ρ₁, hρ₁, heff (δ : ℝ) hδreal, haq, ?_⟩
  intro ρ hρ
  let z := (ρ : ℂ) * ξ
  have hz : z ∈ Specs.YeChenExp.Base.unitDisk :=
    (hsec.2.2.2 ξ hξ ρ ⟨hρ₁.1.trans hρ.1, hρ.2⟩).1

  -- The later cutoff may depend on the point.
  have hpoint := hlate.tendsto_at hz
  have hnear : ∀ᶠ b in 𝓝[>] (0 : ℚ), b ∈ Ioo (0 : ℚ) δ := Ioo_mem_nhdsGT hδ
  obtain ⟨δ', hδ'mem, hδ'close⟩ :=
    (hnear.and (hpoint.eventually (eventually_gt_nhds (show (3 : ℝ) / 4 < 1 by norm_num)))).exists
  have hδ'pos : (0 : ℝ) < (δ' : ℝ) := by exact_mod_cast hδ'mem.1
  have hδ'le : (δ' : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ'mem.2.le
  let l := Specs.YeChenExp.MRescale.cutoffTime c r (δ' : ℝ)
  have hal (n : ℕ) : a n ≤ l n := by
    apply (le_cutoffTime_iff c r (δ' : ℝ) n (a n) hrec (hscale.1 n) hδ'pos).2
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδ'le (hscale.1 n).le)).trans
      ((cutoffTime_isGreatest c r (δ : ℝ) n hrec (hscale.1 n) hδreal).1)
  have hlq := hqcut δ' hδ'mem.1
  have hlpos : ∀ᶠ n in L, 1 ≤ l n ∧ l n ≤ H.q n := by
    filter_upwards [ha, hlq] with n h₁ h₂ using ⟨h₁.1.trans (hal n), h₂.le⟩
  have hlt := (tendsto_sourceHyperbolicDeriv c μ Γ U r m H hhist l hlpos z hz).eventually
    (eventually_gt_nhds hδ'close)
  apply ge_of_tendsto (tendsto_sourceHyperbolicDeriv c μ Γ U r m H hhist a haq z hz)
  obtain ⟨_, _, hdisksAtPoint⟩ := hfinite ρ hρ
  filter_upwards [hhist.2.2.2.1, ha, hlq, hlt, hdisksAtPoint l (heff (δ' : ℝ) hδ'pos)]
    with n hn ha' hlq' hlt' hdisk
  obtain ⟨hmod', hdis', hball⟩ := hdisk
  exact hsmall c Γ r H n m (a n) (l n) cStar z
    (Specs.YeChenExp.Geometry.hyperbolicBall Specs.YeChenExp.Base.unitDisk z (ENNReal.ofReal d))
    hΓ hrec hn.2.1 hn.2.2 hz (hscale.1 n) hcStar ha'.1 (hal n) hlq'.le
    ha'.2 hmod' hdis' hball hlt'

end YeChenExp

theorem _root_.«YeChenExp».«source_cap_tail_derivative» : _root_.«Specs».«YeChenExp».«M164TailDerivative».«source_cap_tail_derivative_type» :=
  @_root_.«YeChenExp».«source_cap_tail_derivative_conditional» (@_root_.«YeChenExp».«cutoff_bound») (@_root_.«YeChenExp».«source_cap_finite_disks») (@_root_.«YeChenExp».«source_cap_late_derivatives»)
