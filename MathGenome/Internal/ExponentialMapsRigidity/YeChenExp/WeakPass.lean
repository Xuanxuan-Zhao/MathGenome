import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakPass
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereTopology

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff

namespace YeChenExp

abbrev WeakL2ConvergesOn := @Specs.YeChenExp.WeakPass.WeakL2ConvergesOn
abbrev SphericallyUniformly := @Specs.YeChenExp.WeakPass.SphericallyUniformly

open Specs.YeChenExp.WeakPass
open private locallyL2_locallyIntegrable continuousOn_memLp_top fderiv_apply_zero_off from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates

private theorem pairing_inner {μ : Measure ℂ} {f g : ℂ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ z, f z * g z ∂μ =
      inner ℂ ((hg.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap).toLp _)
        (hf.toLp f) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,
    (hg.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap).coeFn_toLp] with z h1 h2
  rw [h1, h2, RCLike.inner_apply]
  simp

private theorem memLp_on_open {U : Set ℂ}
    (hK : IsCompact (closure U)) {f : ℂ → ℂ} (hf : ContinuousOn f (closure U)) :
    MemLp f 2 (planeArea.restrict U) := by
  let : IsFiniteMeasure (planeArea.restrict (closure U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact ((continuousOn_memLp_top hK hf).mono_exponent (by simp)).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

private theorem local_of_memLp {U : Set ℂ} {f : ℂ → ℂ}
    (hf : MemLp f 2 (planeArea.restrict U)) : LocallyL2On U f :=
  fun _ _ hKU => hf.mono_measure (Measure.restrict_mono hKU le_rfl)

private theorem uniform_pairing {ι : Type} {l : Filter ι} {U : Set ℂ}
    {F : ι → ℂ → ℂ} {h φ : ℂ → ℂ} (hU : IsOpen U) (hK : IsCompact (closure U))
    (hh : ContinuousOn h (closure U)) (hφ : Continuous φ)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) (planeArea.restrict U))
    (ht : TendstoUniformlyOn F h l U) :
    Tendsto (fun i => ∫ z in U, F i z * φ z ∂planeArea) l
      (𝓝 (∫ z in U, h z * φ z ∂planeArea)) := by
  let μ := planeArea.restrict U
  have hμ : μ Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hK.measure_lt_top
  let : IsFiniteMeasure μ := ⟨hμ⟩
  have hφ2 := memLp_on_open hK hφ.continuousOn
  have hh2 := memLp_on_open hK hh
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  let M := max B 1
  have hMb : ∀ z ∈ U, ‖φ z‖ ≤ M :=
    fun z hz => (hB z (subset_closure hz)).trans (le_max_left _ _)
  have htv := Metric.tendstoUniformlyOn_iff.mp ht
  apply tendsto_iff_enorm_sub_tendsto_zero.mpr
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ :=
    ENNReal.exists_nnreal_pos_mul_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ.ne) hε.ne'
  filter_upwards [hF, htv η (by exact_mod_cast hη)] with i hi hi'
  have hboundF (z : ℂ) (hz : z ∈ U) : ‖F i z - h z‖ ≤ (η : ℝ) := by
    simpa [dist_eq_norm, norm_sub_rev] using (hi' z hz).le
  have hdiff : MemLp (fun z => F i z - h z) 2 μ :=
    MemLp.of_bound (hi.sub hh2.aestronglyMeasurable) _
      (ae_restrict_of_forall_mem hU.measurableSet hboundF)
  have hFi : MemLp (F i) 2 μ := by
    convert hdiff.add hh2 using 1
    ext z
    exact (sub_add_cancel (F i z) (h z)).symm
  have hleft : Integrable (fun z => F i z * φ z) μ := hFi.integrable_mul hφ2
  have hright : Integrable (fun z => h z * φ z) μ := hh2.integrable_mul hφ2
  rw [← integral_sub hleft hright]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hbound : ∀ᵐ z ∂μ, ‖F i z * φ z - h z * φ z‖ₑ ≤ ENNReal.ofReal ((η : ℝ) * M) :=
    ae_restrict_of_forall_mem hU.measurableSet fun z hz => by
      rw [← sub_mul, ← ofReal_norm, norm_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul (hboundF z hz) (hMb z hz) (norm_nonneg _) η.coe_nonneg)
  calc
    _ ≤ ∫⁻ _ : ℂ, ENNReal.ofReal ((η : ℝ) * M) ∂μ := lintegral_mono_ae hbound
    _ ≤ ε := by
      rw [lintegral_const, ENNReal.ofReal_mul η.coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_assoc]
      exact hηε.le

private theorem weak_partial_limit {ι : Type} {l : Filter ι} [l.NeBot]
    {U : Set ℂ} {F : ι → ℂ → ℂ} {h : ℂ → ℂ} {D : ι → ℂ → ℂ}
    (e : ℂ) (hU : IsOpen U) (hK : IsCompact (closure U)) (hh : ContinuousOn h (closure U))
    (ht : TendstoUniformlyOn F h l U)
    (hD : ∀ᶠ i in l, HasWeakPartialOn U e (F i) (D i))
    (C : ℝ≥0) (hC : ∀ᶠ i in l, eLpNorm (D i) 2 (planeArea.restrict U) ≤ C) :
    ∃ d, HasWeakPartialOn U e h d ∧ WeakL2ConvergesOn l U D d := by
  classical
  let μ := planeArea.restrict U
  let L := Lp ℂ 2 μ
  -- Use the Hilbert-space identification with the dual for weak-star compactness.
  let R := InnerProductSpace.toDual ℂ L
  let v (i : ι) : L := if hi : MemLp (D i) 2 μ then hi.toLp (D i) else 0
  let g (i : ι) : WeakDual ℂ L := (R (v i)).toWeakDual
  have hm : ∀ᶠ i in l, MemLp (D i) 2 μ := by
    filter_upwards [hD, hC] with i hi hc
    exact hc.trans_lt ENNReal.coe_lt_top
  have hv : ∀ᶠ i in l, v i =ᵐ[μ] D i := by
    filter_upwards [hm] with i hi
    simpa [v, dite_eq_left hi] using hi.coeFn_toLp
  have hb : ∀ᶠ i in l, g i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (C : ℝ) := by
    filter_upwards [hm, hC] with i hi hc
    change dist (R (v i)) 0 ≤ (C : ℝ)
    rw [dist_zero_right, R.norm_map]
    rw [show v i = hi.toLp (D i) by simp [v, hi], Lp.norm_toLp]
    exact ENNReal.toReal_le_coe_of_le_coe hc
  have hcompact := WeakDual.isCompact_closedBall (0 : StrongDual ℂ L) (C : ℝ)
  obtain ⟨a, ha, hac⟩ := hcompact.exists_mapClusterPt (le_principal_iff.mpr hb)
  let u (b : WeakDual ℂ L) : L := R.symm b.toStrongDual
  have hp {l' : Filter ι} (hl' : l' ≤ l) {b : WeakDual ℂ L}
      (hg : Tendsto g l' (𝓝 b)) {φ : ℂ → ℂ} (hφ : MemLp φ 2 μ) :
      Tendsto (fun i => ∫ z, D i z * φ z ∂μ) l' (𝓝 (∫ z, u b z * φ z ∂μ)) := by
    let p : L := (hφ.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap).toLp _
    have heval := ((WeakDual.eval_continuous p).tendsto b).comp hg
    have hconj := (Complex.continuous_conj.tendsto (b p)).comp heval
    have hpair (t : L) : ∫ z, t z * φ z ∂μ = inner ℂ p t := by
      rw [pairing_inner (Lp.memLp t) hφ]
      congr 1
      apply Lp.ext
      exact (Lp.memLp t).coeFn_toLp
    have hlim : star (b p) = ∫ z, u b z * φ z ∂μ := by
      rw [hpair, ← inner_conj_symm]
      congr 1
      change b.toStrongDual p = inner ℂ (R.symm b.toStrongDual) p
      rw [← InnerProductSpace.toDual_apply_apply, R.apply_symm_apply]
    change Tendsto (fun i => star (g i p)) l' (𝓝 (star (b p))) at hconj
    rw [hlim] at hconj
    refine hconj.congr' ?_
    filter_upwards [hv.filter_mono hl'] with i hi
    change star ((R (v i)) p) = _
    rw [InnerProductSpace.toDual_apply_apply]
    change (starRingEnd ℂ) (inner ℂ (v i) p) = _
    rw [inner_conj_symm, ← hpair]
    exact integral_congr_ae (hi.mono fun z hz => congrArg (fun w => w * φ z) hz)
  have hweak (b : WeakDual ℂ L) (hc : MapClusterPt b l g) :
      HasWeakPartialOn U e h (u b) := by
    obtain ⟨v', hv'l, hv'g⟩ := mapClusterPt_iff_ultrafilter.mp hc
    have hh2 := memLp_on_open hK hh
    refine ⟨hU, locallyL2_locallyIntegrable hU (local_of_memLp hh2),
      locallyL2_locallyIntegrable hU (local_of_memLp (Lp.memLp (u b))), ?_⟩
    intro φ hφ
    have hφ2 := memLp_on_open hK hφ.1.continuous.continuousOn
    have hφ' : Continuous (fun z => fderiv ℝ φ z e) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ := hD.mono fun i hi =>
      hi.2.1.aestronglyMeasurable
    have ht' := (uniform_pairing hU hK hh hφ' hF ht).neg.mono_left hv'l
    have heq := (hD.filter_mono hv'l).mono fun i hi => hi.2.2.2 φ hφ
    exact tendsto_nhds_unique (hp hv'l hv'g hφ2) (ht'.congr' (heq.mono fun _ hi => hi.symm))
  have hwa := hweak a hac
  -- The weak derivative determines every cluster point by uniqueness of distributions.
  have hgt : Tendsto g l (𝓝 a) :=
    hcompact.tendsto_nhds_of_unique_mapClusterPt hb fun b _ hb' => by
      have hwb := hweak b hb'
      have heq : u b = u a := Lp.ext (Mollify.ae_eq_of_tests hU hwb.2.2.1 hwa.2.2.1
        (fun φ hφ hcmp hsub => (hwb.2.2.2 φ ⟨hφ, hcmp, hsub⟩).trans
          (hwa.2.2.2 φ ⟨hφ, hcmp, hsub⟩).symm))
      exact WeakDual.toStrongDual.injective (R.symm.injective heq)
  exact ⟨u a, hwa, (Lp.memLp (u a)), hm, fun φ hφ => hp le_rfl hgt hφ⟩

theorem weak_gradient_limit : weak_gradient_limit_type := by
  intro ι l _ U F h dx dy hU hK hh ht hD hb
  obtain ⟨C, hC⟩ := hb
  obtain ⟨x, hx, hwx⟩ := weak_partial_limit 1 hU hK hh ht
    (hD.mono fun _ hi => hi.2.2.2.1) C (hC.mono fun _ hi => hi.1)
  obtain ⟨y, hy, hwy⟩ := weak_partial_limit Complex.I hU hK hh ht
    (hD.mono fun _ hi => hi.2.2.2.2) C (hC.mono fun _ hi => hi.2)
  exact ⟨x, y, ⟨local_of_memLp (memLp_on_open hK hh), local_of_memLp hwx.1,
    local_of_memLp hwy.1, hx, hy⟩, hwx, hwy⟩

private theorem pairing_bound {μ : Measure ℂ} {f g : ℂ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ z, f z * g z ∂μ‖ₑ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have hgc := hg.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  rw [pairing_inner hf hg]
  refine (enorm_inner_le_enorm _ _).trans_eq ?_
  rw [Lp.enorm_toLp, Lp.enorm_toLp, mul_comm]
  congr 1
  exact eLpNorm_congr_norm_ae hgc.aestronglyMeasurable hg.aestronglyMeasurable
    (Eventually.of_forall fun z => Complex.norm_conj (g z))

private theorem variable_coefficient_pairing {ι : Type} {l : Filter ι} {U : Set ℂ}
    {v β : ι → ℂ → ℂ} {w b φ : ℂ → ℂ} (hw : WeakL2ConvergesOn l U v w)
    {C : ℝ≥0} (hC : ∀ᶠ i in l, eLpNorm (v i) 2 (planeArea.restrict U) ≤ C)
    (hb : MemLp b ⊤ (planeArea.restrict U)) (hφ : MemLp φ ⊤ (planeArea.restrict U))
    (hφ2 : MemLp φ 2 (planeArea.restrict U))
    (hβ : ∀ᶠ i in l, MemLp (fun z => β i z - b z) 2 (planeArea.restrict U))
    (ht : Tendsto (fun i => eLpNorm (fun z => β i z - b z) 2 (planeArea.restrict U)) l (𝓝 0)) :
    Tendsto (fun i => ∫ z in U, β i z * (v i z * φ z) ∂planeArea) l
      (𝓝 (∫ z in U, b z * (w z * φ z) ∂planeArea)) := by
  let μ := planeArea.restrict U
  have htest : MemLp (b * φ) 2 μ := hb.mul hφ2
  have hf := hw.2.2 (b * φ) htest
  simp only [Pi.mul_apply] at hf
  have hf' : Tendsto (fun i => ∫ z, b z * (v i z * φ z) ∂μ) l
      (𝓝 (∫ z, b z * (w z * φ z) ∂μ)) := by
    simpa only [mul_left_comm] using hf
  -- Bound the coefficient error by Cauchy–Schwarz against the uniformly bounded columns.
  have hsmall : Tendsto (fun i => ∫ z, (β i z - b z) * (v i z * φ z) ∂μ) l (𝓝 0) := by
    apply tendsto_iff_enorm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have hu : Tendsto (fun i => eLpNorm (fun z => β i z - b z) 2 μ *
        ((C : ℝ≥0∞) * eLpNorm φ ⊤ μ)) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const ht (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hφ.eLpNorm_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hw.2.1, hC, hβ] with i hi hiC hiβ
    refine (pairing_bound hiβ (show MemLp (v i * φ) 2 μ from hi.mul hφ)).trans ?_
    apply mul_le_mul_right
    have hprod : eLpNorm (fun z => v i z * φ z) 2 μ ≤ eLpNorm (v i) 2 μ * eLpNorm φ ⊤ μ := by
      simpa only [ENNReal.coe_one, one_mul] using
        (eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := ⊤) (r := 2)
          (fun x y : ℂ => x * y) 1 continuous_mul hi.aestronglyMeasurable
          hφ.aestronglyMeasurable (Eventually.of_forall fun _ => by rw [nnnorm_mul, one_mul]))
    exact hprod.trans (mul_le_mul_left hiC _)
  have hsum := hsmall.add hf'
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hw.2.1, hβ] with i hi hiβ
  have hp : MemLp (v i * φ) 2 μ := hi.mul hφ
  have hp' : MemLp (b * φ) 2 μ := htest
  have ha : Integrable (fun z => (β i z - b z) * (v i z * φ z)) μ :=
    hiβ.integrable_mul hp
  have hb' : Integrable (fun z => b z * (v i z * φ z)) μ := by
    convert hi.integrable_mul hp' using 1
    ext z
    simp only [Pi.mul_apply]
    ring
  change (∫ z, (β i z - b z) * (v i z * φ z) ∂μ) + (∫ z, b z * (v i z * φ z) ∂μ) = _
  rw [← integral_add ha hb']
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by dsimp; rw [sub_mul, sub_add_cancel]

theorem weak_beltrami_limit : weak_beltrami_limit_type := by
  intro ι l _ U dx dy β x y b k hU hx hy hC hb hbk hβ ht heq
  let μ := planeArea.restrict U
  have hbTop : MemLp b ⊤ μ := memLp_top_of_bound hb.aestronglyMeasurable k hbk
  obtain ⟨C, hC⟩ := hC
  have hmem (p q : ℂ → ℂ) (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
      MemLp (fun z => p z + Complex.I * q z) 2 μ ∧
      MemLp (fun z => b z * (p z - Complex.I * q z)) 2 μ :=
    ⟨hp.add (hq.const_mul _), hbTop.mul (hp.sub (hq.const_mul _))⟩
  obtain ⟨hleft, hright⟩ := hmem x y hx.1 hy.1
  have hout : (fun z => x z + Complex.I * y z) =ᵐ[μ]
      (fun z => b z * (x z - Complex.I * y z)) := by
    apply Mollify.ae_eq_of_tests hU
      (locallyL2_locallyIntegrable hU (local_of_memLp hleft))
      (locallyL2_locallyIntegrable hU (local_of_memLp hright))
    intro φ hφ hc _
    have hφTop : MemLp φ ⊤ μ := hφ.continuous.memLp_of_hasCompactSupport hc
    have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hc
    have tx := hx.2.2 φ hφ2
    have ty := hy.2.2 φ hφ2
    have bx := variable_coefficient_pairing hx (hC.mono fun _ hi => hi.1) hbTop hφTop hφ2 hβ ht
    have by' := variable_coefficient_pairing hy (hC.mono fun _ hi => hi.2) hbTop hφTop hφ2 hβ ht
    have tl := tx.add (tendsto_const_nhds (x := Complex.I) |>.mul ty)
    have tr := bx.sub (tendsto_const_nhds (x := Complex.I) |>.mul by')
    have same : (fun i => (∫ z in U, dx i z * φ z ∂planeArea) +
        Complex.I * (∫ z in U, dy i z * φ z ∂planeArea)) =ᶠ[l]
        (fun i => (∫ z in U, β i z * (dx i z * φ z) ∂planeArea) -
        Complex.I * (∫ z in U, β i z * (dy i z * φ z) ∂planeArea)) := by
      filter_upwards [heq, hx.2.1, hy.2.1, hβ] with i hi hix hiy hiβ
      have hibx : Integrable (fun z => β i z * (dx i z * φ z)) μ := by
        have h1 : Integrable (fun z => (β i z - b z) * (dx i z * φ z)) μ :=
          hiβ.integrable_mul (show MemLp (dx i * φ) 2 μ from hix.mul hφTop)
        have h2 : Integrable (fun z => b z * (dx i z * φ z)) μ := by
          convert hix.integrable_mul
            (show MemLp (b * φ) 2 μ from hbTop.mul hφ2) using 1
          ext z
          simp only [Pi.mul_apply]
          ring
        convert h1.add h2 using 1
        ext z
        simp only [Pi.add_apply, ← add_mul, sub_add_cancel]
      have hiby : Integrable (fun z => β i z * (dy i z * φ z)) μ := by
        have h1 : Integrable (fun z => (β i z - b z) * (dy i z * φ z)) μ :=
          hiβ.integrable_mul (show MemLp (dy i * φ) 2 μ from hiy.mul hφTop)
        have h2 : Integrable (fun z => b z * (dy i z * φ z)) μ := by
          convert hiy.integrable_mul
            (show MemLp (b * φ) 2 μ from hbTop.mul hφ2) using 1
          ext z
          simp only [Pi.mul_apply]
          ring
        convert h1.add h2 using 1
        ext z
        simp only [Pi.add_apply, ← add_mul, sub_add_cancel]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (show Integrable (fun z => dx i z * φ z) μ from hix.integrable_mul hφ2)
          ((show Integrable (fun z => dy i z * φ z) μ from hiy.integrable_mul hφ2).const_mul _),
        ← integral_sub hibx (hiby.const_mul _)]
      apply integral_congr_ae
      filter_upwards [hi] with z hz
      simp only [Specs.YeChenExp.WeakData.wirtinger,
        Specs.YeChenExp.WeakData.wirtingerBar] at hz
      linear_combination (2 * φ z) * hz
    have hl := tendsto_nhds_unique (tl.congr' same) tr
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (show Integrable (fun z => x z * φ z) μ from hx.1.integrable_mul hφ2)
        ((show Integrable (fun z => y z * φ z) μ from hy.1.integrable_mul hφ2).const_mul _)] at hl
    let ψ := b * φ
    have hψ : MemLp ψ 2 μ := hbTop.mul hφ2
    have hbx : Integrable (fun z => b z * (x z * φ z)) μ := by
      convert hx.1.integrable_mul hψ using 1
      ext z
      simp only [ψ, Pi.mul_apply]
      ring
    have hby : Integrable (fun z => b z * (y z * φ z)) μ := by
      convert hy.1.integrable_mul hψ using 1
      ext z
      simp only [ψ, Pi.mul_apply]
      ring
    rw [← integral_sub hbx (hby.const_mul _)] at hl
    convert hl using 1 <;> apply integral_congr_ae <;>
      exact Eventually.of_forall fun z => by dsimp; ring
  filter_upwards [hout] with z hz
  change (x z + Complex.I * y z) / 2 = b z * ((x z - Complex.I * y z) / 2)
  rw [← mul_div_assoc, hz]

private theorem chart_source_open (c : SphereChart) : IsOpen (sphereChart c).source := by
  cases c
  · exact D12Complex.finiteChart_homeomorph.1
  · exact D12Complex.infinityChart_homeomorph.1

private theorem chart_target_univ (c : SphereChart) : (sphereChart c).target = univ := by
  cases c <;> rfl

private theorem chart_continuous (c : SphereChart) :
    ContinuousOn (sphereChart c) (sphereChart c).source := by
  cases c
  · exact D12Complex.continuousOn_finiteCoordinate
  · exact D12Complex.continuousOn_infinityCoordinate

private theorem chart_symm_continuous (c : SphereChart) : Continuous (sphereChart c).symm := by
  cases c
  · exact D12Complex.continuous_sphereFinite
  · exact D12Complex.continuous_infinityParametrization

private theorem chart_domain_open {h : Sphere → Sphere} (hh : Continuous h) (c d : SphereChart) :
    IsOpen (chartMapDomain h c d) := by
  change IsOpen ((sphereChart c).target ∩ (sphereChart c).symm ⁻¹' (h ⁻¹' (sphereChart d).source))
  rw [chart_target_univ, univ_inter, ← preimage_comp]
  exact (chart_source_open d).preimage (hh.comp (chart_symm_continuous c))

private theorem chart_map_continuous {h : Sphere → Sphere} (hh : Continuous h) (c d : SphereChart) :
    ContinuousOn (chartMap h c d) (chartMapDomain h c d) :=
  (chart_continuous d).comp (hh.comp (chart_symm_continuous c)).continuousOn fun _ hz => hz.2

private theorem chart_uniform_limit {ι : Type} {l : Filter ι}
    {H : ι → Sphere → Sphere} {h : Sphere → Sphere}
    (hh : Continuous h) (hlim : SphericallyUniformly l H h)
    (c d : SphereChart) {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ chartMapDomain h c d) :
    (∀ᶠ i in l, K ⊆ chartMapDomain (H i) c d) ∧
      TendstoUniformlyOn (fun i => chartMap (H i) c d) (chartMap h c d) l K ∧
    (∃ B : ℝ, ∀ᶠ i in l, ∀ z ∈ K, ‖chartMap (H i) c d z‖ ≤ B) := by
  have hchart := chart_continuous d
  have hopen := chart_source_open d
  have hparam := chart_symm_continuous c
  obtain ⟨m, hm, hd, hcompact, _⟩ := chordal_metric
  let : MetricSpace Sphere := m
  let : UniformSpace Sphere := m.toUniformSpace
  let : TopologicalSpace Sphere := m.toUniformSpace.toTopologicalSpace
  let : CompactSpace Sphere := hcompact
  have hh' : @Continuous Sphere Sphere m.toUniformSpace.toTopologicalSpace
      m.toUniformSpace.toTopologicalSpace h := by rw [hm]; exact hh
  have hp' : @Continuous ℂ Sphere _ m.toUniformSpace.toTopologicalSpace
      (sphereChart c).symm := by rw [hm]; exact hparam
  have ho' : @IsOpen Sphere m.toUniformSpace.toTopologicalSpace (sphereChart d).source := by
    rw [hm]
    exact hopen
  have hc' : @ContinuousOn Sphere ℂ m.toUniformSpace.toTopologicalSpace _
      (sphereChart d) (sphereChart d).source := by rw [hm]; exact hchart
  let F := h ∘ (sphereChart c).symm
  -- A closed thickening of the limit image stays inside the target chart.
  let L := F '' K
  have hL : IsCompact L := hK.image (hh'.comp hp')
  have hLd : L ⊆ (sphereChart d).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2
  obtain ⟨δ, hδ, hδsub⟩ := hL.exists_cthickening_subset_open ho' hLd
  let W := Metric.cthickening δ L
  have hW : IsCompact W := Metric.isClosed_cthickening.isCompact
  have hLW : L ⊆ W := Metric.self_subset_cthickening L
  have hHW : ∀ᶠ i in l, MapsTo (H i ∘ (sphereChart c).symm) K W := by
    filter_upwards [hlim δ hδ] with i hi z hz
    apply Metric.thickening_subset_cthickening δ L
    exact Metric.mem_thickening_iff.mpr ⟨F z, mem_image_of_mem F hz,
      by rw [hd]; exact hi _⟩
  refine ⟨hHW.mono (fun i hi z hz => ⟨(hsub hz).1, hδsub (hi hz)⟩), ?_, ?_⟩
  · have hu := hW.uniformContinuousOn_of_continuous (hc'.mono hδsub)
    apply UniformContinuousOn.comp_tendstoUniformlyOn_eventually hHW
      (fun z hz => hLW (mem_image_of_mem F hz)) hu
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim ε hε] with i hi z hz
    rw [dist_comm, hd]
    exact hi _
  · obtain ⟨B, hB⟩ := hW.exists_bound_of_continuousOn (hc'.mono hδsub)
    exact ⟨B, hHW.mono fun i hi z hz => hB _ (hi hz)⟩

private theorem weak_partial_mono {U V : Set ℂ} {f g : ℂ → ℂ} {e : ℂ}
    (hU : IsOpen U) (hUV : U ⊆ V) (hg : HasWeakPartialOn V e f g) :
    HasWeakPartialOn U e f g := by
  refine ⟨hU, hg.2.1.mono_set hUV, hg.2.2.1.mono_set hUV, ?_⟩
  intro φ hφ
  have hleft : (∫ z in V, g z * φ z ∂planeArea) = ∫ z in U, g z * φ z ∂planeArea :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hg.1.measurableSet hUV fun z hz => by
      rw [show φ z = 0 from Function.notMem_support.mp
        (fun h => hz.2 (hφ.2.2 (subset_tsupport _ h))), mul_zero]
  have hright : (∫ z in V, f z * fderiv ℝ φ z e ∂planeArea) =
      ∫ z in U, f z * fderiv ℝ φ z e ∂planeArea :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hg.1.measurableSet hUV fun z hz => by
      rw [fderiv_apply_zero_off (fun h => hz.2 (hφ.2.2 h)) e, mul_zero]
  rw [← hleft, ← hright]
  exact hg.2.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUV⟩

private theorem weak_gradient_mono {U V : Set ℂ} {f x y : ℂ → ℂ}
    (hU : IsOpen U) (hUV : U ⊆ V) (h : HasWeakGradientOn V f x y) :
    HasWeakGradientOn U f x y :=
  ⟨fun K hK hKU => h.1 K hK (hKU.trans hUV),
    fun K hK hKU => h.2.1 K hK (hKU.trans hUV),
    fun K hK hKU => h.2.2.1 K hK (hKU.trans hUV),
    weak_partial_mono hU hUV h.2.2.2.1, weak_partial_mono hU hUV h.2.2.2.2⟩

private theorem weak_partial_unique {U : Set ℂ} {e : ℂ} {f x y : ℂ → ℂ}
    (hx : HasWeakPartialOn U e f x) (hy : HasWeakPartialOn U e f y) :
    x =ᵐ[planeArea.restrict U] y :=
  Mollify.ae_eq_of_tests hx.1 hx.2.2.1 hy.2.2.1 fun φ hs hc hsub =>
    (hx.2.2.2 φ ⟨hs, hc, hsub⟩).trans (hy.2.2.2 φ ⟨hs, hc, hsub⟩).symm

private theorem open_exhaustion {U : Set ℂ} (hU : IsOpen U) :
    ∃ V : ℕ → Set ℂ, Monotone V ∧ (⋃ n, V n) = U ∧
      ∀ n, IsOpen (V n) ∧ IsCompact (closure (V n)) ∧ closure (V n) ⊆ U := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let V (n : ℕ) : Set ℂ := Subtype.val '' interior (K n)
  have hmono : Monotone V := fun m n hmn => image_mono (interior_mono (K.subset hmn))
  have hcover : (⋃ n, V n) = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, w, _, rfl⟩ := mem_iUnion.mp hz
      exact w.property
    · intro hz
      obtain ⟨n, hn⟩ := K.exists_mem ⟨z, hz⟩
      exact mem_iUnion.mpr ⟨n + 1, ⟨⟨z, hz⟩, K.subset_interior_succ n hn, rfl⟩⟩
  refine ⟨V, hmono, hcover, fun n => ?_⟩
  have hA := (K.isCompact n).image continuous_subtype_val
  have hs : closure (V n) ⊆ Subtype.val '' K n :=
    closure_minimal (image_mono interior_subset) hA.isClosed
  exact ⟨hU.isOpenMap_subtype_val _ isOpen_interior, hA.of_isClosed_subset isClosed_closure hs,
    hs.trans (by rintro _ ⟨w, _, rfl⟩; exact w.property)⟩

private theorem glue_ae {V : ℕ → Set ℂ} (_hV : Monotone V)
    (ho : ∀ n, IsOpen (V n)) {g : ℕ → ℂ → ℂ}
    (hg : ∀ m n, m ≤ n → g m =ᵐ[planeArea.restrict (V m)] g n) :
    ∃ f : ℂ → ℂ, ∀ n, f =ᵐ[planeArea.restrict (V n)] g n := by
  classical
  let f (z : ℂ) := if hz : ∃ n, z ∈ V n then g (Nat.find hz) z else 0
  refine ⟨f, fun n => ?_⟩
  have h (m : ℕ) : ∀ᵐ z ∂planeArea.restrict (V n), z ∈ V m → g m z = g n z := by
    by_cases hmn : m ≤ n
    · have h' := (ae_restrict_iff' (ho m).measurableSet).mp (hg m n hmn)
      exact ae_restrict_of_ae h'
    · exact (hg n m (le_of_not_ge hmn)).mono fun _ he _ => he.symm
  filter_upwards [ae_all_iff.mpr h, ae_restrict_mem (ho n).measurableSet] with z hz hzn
  have ht : ∃ m, z ∈ V m := ⟨n, hzn⟩
  simp only [f, dite_eq_left ht]
  exact hz _ (Nat.find_spec ht)

private theorem weak_partial_glue {U : Set ℂ} (hU : IsOpen U)
    {V : ℕ → Set ℂ} (hV : Monotone V) (ho : ∀ n, IsOpen (V n)) (hcov : (⋃ n, V n) = U)
    {f x : ℂ → ℂ} {dx : ℕ → ℂ → ℂ} {e : ℂ}
    (hf : LocallyL2On U f) (hx : LocallyL2On U x)
    (hd : ∀ n, HasWeakPartialOn (V n) e f (dx n))
    (he : ∀ n, x =ᵐ[planeArea.restrict (V n)] dx n) :
    HasWeakPartialOn U e f x := by
  refine ⟨hU, locallyL2_locallyIntegrable hU hf, locallyL2_locallyIntegrable hU hx, ?_⟩
  intro φ hφ
  obtain ⟨n, hn⟩ := hφ.2.1.elim_directed_cover V ho (hcov ▸ hφ.2.2) hV.directed_le
  have hnU : V n ⊆ U := hcov ▸ subset_iUnion V n
  have hleft : (∫ z in U, x z * φ z ∂planeArea) = ∫ z in V n, dx n z * φ z ∂planeArea := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hnU
      (fun z hz => by
        rw [show φ z = 0 from Function.notMem_support.mp
          (fun h => hz.2 (hn (subset_tsupport _ h))), mul_zero])]
    exact integral_congr_ae ((he n).mono fun z hz => congrArg (fun v => v * φ z) hz)
  have hright : (∫ z in U, f z * fderiv ℝ φ z e ∂planeArea) =
      ∫ z in V n, f z * fderiv ℝ φ z e ∂planeArea :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hnU fun z hz => by
      rw [fderiv_apply_zero_off (fun h => hz.2 (hn h)) e, mul_zero]
  rw [hleft, hright]
  exact (hd n).2.2.2 φ ⟨hφ.1, hφ.2.1, hn⟩

private theorem beltrami_glue {U : Set ℂ} {f b : ℂ → ℂ} (hU : IsOpen U)
    (hlocal : ∀ V : Set ℂ, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      SolvesBeltramiOn V f b) : SolvesBeltramiOn U f b := by
  obtain ⟨V, hm, hcov, hV⟩ := open_exhaustion hU
  have ho n := (hV n).1
  choose dx dy hg heq using fun n => hlocal (V n) (ho n) (hV n).2.1 (hV n).2.2
  obtain ⟨x, hx⟩ := glue_ae hm ho (fun m n hmn =>
    weak_partial_unique (hg m).2.2.2.1 (weak_partial_mono (ho m) (hm hmn) (hg n).2.2.2.1))
  obtain ⟨y, hy⟩ := glue_ae hm ho (fun m n hmn =>
    weak_partial_unique (hg m).2.2.2.2 (weak_partial_mono (ho m) (hm hmn) (hg n).2.2.2.2))
  have getV (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) : ∃ n, K ⊆ V n :=
    hK.elim_directed_cover V ho (hcov ▸ hKU) hm.directed_le
  have hf : LocallyL2On U f := by
    intro K hK hKU
    obtain ⟨n, hn⟩ := getV K hK hKU
    exact (hg n).1 K hK hn
  have hx2 : LocallyL2On U x := by
    intro K hK hKU
    obtain ⟨n, hn⟩ := getV K hK hKU
    exact (memLp_congr_ae ((hx n).filter_mono (ae_mono (Measure.restrict_mono hn le_rfl)))).mpr
      ((hg n).2.1 K hK hn)
  have hy2 : LocallyL2On U y := by
    intro K hK hKU
    obtain ⟨n, hn⟩ := getV K hK hKU
    exact (memLp_congr_ae ((hy n).filter_mono (ae_mono (Measure.restrict_mono hn le_rfl)))).mpr
      ((hg n).2.2.1 K hK hn)
  refine ⟨x, y, ⟨hf, hx2, hy2,
    weak_partial_glue hU hm ho hcov hf hx2 (fun n => (hg n).2.2.2.1) hx,
    weak_partial_glue hU hm ho hcov hf hy2 (fun n => (hg n).2.2.2.2) hy⟩, ?_⟩
  rw [← hcov, ae_restrict_iUnion_iff]
  intro n
  filter_upwards [hx n, hy n, heq n] with z hzx hzy hz
  simpa only [hzx, hzy] using hz


open private wirtinger_mul_left wirtingerBar_mul_left
  wirtinger_source wirtingerBar_source from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
open private ae_ne_zero inv_quasiMeasurePreserving density_measurable density_pos
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea

private theorem weak_partial_congr_fun {U : Set ℂ} {f g x : ℂ → ℂ} {e : ℂ}
    (he : EqOn f g U) (hx : HasWeakPartialOn U e f x) :
    HasWeakPartialOn U e g x := by
  have hae := ae_restrict_of_forall_mem (μ := planeArea) hx.1.measurableSet he
  refine ⟨hx.1, hx.2.1.congr hae, hx.2.2.1, ?_⟩
  intro φ hφ
  rw [← integral_congr_ae (hae.mono fun z hz => congrArg (fun v => v * fderiv ℝ φ z e) hz)]
  exact hx.2.2.2 φ hφ

private theorem inv_smooth : ContDiffOn ℝ ∞ (fun z : ℂ => z⁻¹) ({0}ᶜ : Set ℂ) := by
  exact contDiffOn_id.inv fun z hz => hz

private theorem inv_fderiv {z v : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fun w : ℂ => w⁻¹) z v = reciprocalDerivative z * v := by
  rw [((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  exact mul_comm v _

private def chartEnergy (H : Sphere → Sphere)
    (x y : SphereChart → SphereChart → ℂ → ℂ) (c d : SphereChart) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (sphericalHilbertSchmidtSq z (chartMap H c d z)
    (wirtinger (x c d z) (y c d z)) (wirtingerBar (x c d z) (y c d z)))

private theorem finite_target_energy_overlap {H : Sphere → Sphere} (hH : Continuous H)
    {x y : SphereChart → SphereChart → ℂ → ℂ}
    (hg : ∀ c d, HasWeakGradientOn (chartMapDomain H c d) (chartMap H c d) (x c d) (y c d))
    (c : SphereChart) :
    ∀ᵐ z ∂planeArea.restrict (chartMapDomain H c .finite ∩ chartMapDomain H c .reciprocal),
      chartEnergy H x y c .reciprocal z = chartEnergy H x y c .finite z := by
  let V := chartMapDomain H c .finite ∩ chartMapDomain H c .reciprocal
  have hV : IsOpen V := (chart_domain_open hH c .finite).inter (chart_domain_open hH c .reciprocal)
  let u := chartMap H c .finite
  let w := chartMap H c .reciprocal
  have hd (z : ℂ) (hz : z ∈ V) : u z ≠ 0 ∧ w z = (u z)⁻¹ := by
    let p := H ((sphereChart c).symm z)
    have hF : p ∈ D12Complex.finiteChart.source := hz.1.2
    have hR : p ∈ D12Complex.infinityChart.source := hz.2.2
    have hval := D12Complex.finiteChart.left_inv hF
    have hne : u z ≠ 0 := by
      intro he
      apply hR
      change p = D12Complex.sphereFinite 0
      rw [← hval]
      exact congrArg D12Complex.finiteChart.symm he
    refine ⟨hne, ?_⟩
    change D12Complex.infinityChart p = _
    rw [← hval]
    exact D12Complex.infinityChart_finiteChart_transition (u z) hne
  have hs : MapsTo u V ({0}ᶜ : Set ℂ) := fun z hz => (hd z hz).1
  have hchain := WeakCoordinates.weak_target_chain (isClosed_singleton.isOpen_compl : IsOpen ({0}ᶜ : Set ℂ))
    inv_smooth hs ((chart_map_continuous hH c .finite).mono inter_subset_left)
    (weak_gradient_mono hV inter_subset_left (hg c .finite))
  have hw := weak_gradient_mono hV inter_subset_right (hg c .reciprocal)
  have he : EqOn ((fun z : ℂ => z⁻¹) ∘ u) w V := fun z hz => (hd z hz).2.symm
  have ex := weak_partial_unique hw.2.2.2.1 (weak_partial_congr_fun he hchain.2.2.2.1)
  have ey := weak_partial_unique hw.2.2.2.2 (weak_partial_congr_fun he hchain.2.2.2.2)
  filter_upwards [ae_restrict_mem hV.measurableSet, ex, ey] with z hz hzx hzy
  change x c .reciprocal z = fderiv ℝ (fun w : ℂ => w⁻¹) (u z) (x c .finite z) at hzx
  change y c .reciprocal z = fderiv ℝ (fun w : ℂ => w⁻¹) (u z) (y c .finite z) at hzy
  obtain ⟨hne, heq⟩ := hd z hz
  rw [inv_fderiv hne] at hzx hzy
  change ENNReal.ofReal (sphericalHilbertSchmidtSq z (w z) _ _) = _
  unfold chartEnergy at *
  rw [hzx, hzy, heq, wirtinger_mul_left, wirtingerBar_mul_left]
  exact congrArg ENNReal.ofReal (sphericalHilbertSchmidtSq_target_inv z (u z)
    (wirtinger (x c .finite z) (y c .finite z)) (wirtingerBar (x c .finite z) (y c .finite z)) hne)

private def invOn (V : Set ℂ) (hV : IsOpen V) (h0 : V ⊆ ({0}ᶜ : Set ℂ)) :
    OpenPartialHomeomorph ℂ ℂ where
  toFun := fun z => z⁻¹
  invFun := fun z => z⁻¹
  source := V
  target := {z | z ≠ 0 ∧ z⁻¹ ∈ V}
  map_source' := fun z hz => ⟨inv_ne_zero (h0 hz), by simpa using hz⟩
  map_target' := fun _ hz => hz.2
  left_inv' := fun z _ => inv_inv z
  right_inv' := fun z _ => inv_inv z
  open_source := hV
  open_target := inv_smooth.continuousOn.isOpen_inter_preimage
    isClosed_singleton.isOpen_compl hV
  continuousOn_toFun := inv_smooth.continuousOn.mono h0
  continuousOn_invFun := inv_smooth.continuousOn.mono fun _ hz => hz.1

private theorem reciprocal_source_energy_overlap {H : Sphere → Sphere} (hH : Continuous H)
    {x y : SphereChart → SphereChart → ℂ → ℂ}
    (hg : ∀ c d, HasWeakGradientOn (chartMapDomain H c d) (chartMap H c d) (x c d) (y c d))
    (d : SphereChart) :
    ∀ᵐ z ∂planeArea.restrict (chartMapDomain H .reciprocal d),
      chartEnergy H x y .reciprocal d z = chartEnergy H x y .finite d z⁻¹ := by
  let V := chartMapDomain H .reciprocal d ∩ ({0}ᶜ : Set ℂ)
  have hV : IsOpen V := (chart_domain_open hH .reciprocal d).inter isClosed_singleton.isOpen_compl
  let g := invOn V hV inter_subset_right
  have gh (z : ℂ) (hz : z ≠ 0) :
      (sphereChart .reciprocal).symm z = (sphereChart .finite).symm z⁻¹ :=
    D12Complex.infinityParametrization_ne_zero z hz
  have hs : g.target ⊆ chartMapDomain H .finite d := by
    intro w hw
    have hw' : w⁻¹ ∈ V := hw.2
    have hne : w⁻¹ ≠ 0 := hw'.2
    refine ⟨by rw [chart_target_univ]; trivial, ?_⟩
    have hh := hw'.1.2
    rwa [mem_preimage, gh w⁻¹ hne, inv_inv] at hh
  have ht : ContDiffOn ℝ ∞ g g.source := inv_smooth.mono inter_subset_right
  have ht' : ContDiffOn ℝ ∞ g.symm g.target := inv_smooth.mono fun _ hz => hz.1
  have hchain := WeakCoordinates.weak_source_chain g ht ht' ((chart_map_continuous hH .finite d).mono hs)
    (weak_gradient_mono g.open_target hs (hg .finite d))
  have hrec := weak_gradient_mono hV inter_subset_left (hg .reciprocal d)
  have he : EqOn (chartMap H .finite d ∘ g) (chartMap H .reciprocal d) V := by
    intro z hz
    change sphereChart d (H ((sphereChart .finite).symm z⁻¹)) =
      sphereChart d (H ((sphereChart .reciprocal).symm z))
    rw [gh z hz.2]
  have ex := weak_partial_unique hrec.2.2.2.1 (weak_partial_congr_fun he hchain.2.2.2.1)
  have ey := weak_partial_unique hrec.2.2.2.2 (weak_partial_congr_fun he hchain.2.2.2.2)
  have hset : V =ᵐ[planeArea] chartMapDomain H .reciprocal d := by
    filter_upwards [ae_ne_zero] with z hz
    exact propext ⟨And.left, fun h => ⟨h, hz⟩⟩
  apply ae_restrict_of_ae_eq_of_ae_restrict hset
  filter_upwards [ae_restrict_mem hV.measurableSet, ex, ey] with z hz hzx hzy
  have hz0 : z ≠ 0 := hz.2
  change x .reciprocal d z = WeakCoordinates.columns (x .finite d z⁻¹) (y .finite d z⁻¹)
    (fderiv ℝ (fun w : ℂ => w⁻¹) z 1) at hzx
  change y .reciprocal d z = WeakCoordinates.columns (x .finite d z⁻¹) (y .finite d z⁻¹)
    (fderiv ℝ (fun w : ℂ => w⁻¹) z Complex.I) at hzy
  rw [inv_fderiv hz0] at hzx hzy
  rw [mul_one] at hzx
  have hw : chartMap H .reciprocal d z = chartMap H .finite d z⁻¹ := (he hz).symm
  unfold chartEnergy
  rw [hw, hzx, hzy, wirtinger_source, wirtingerBar_source]
  have hinv := sphericalHilbertSchmidtSq_source_inv z⁻¹ (chartMap H .finite d z⁻¹)
    (wirtinger (x .finite d z⁻¹) (y .finite d z⁻¹))
    (wirtingerBar (x .finite d z⁻¹) (y .finite d z⁻¹)) (inv_ne_zero hz0)
  rw [inv_inv] at hinv
  exact congrArg ENNReal.ofReal hinv


private theorem chart_param_embedding (c : SphereChart) :
    MeasurableEmbedding (sphereChart c).symm := by
  have he : ∃ e : PartialHomeomorph Sphere ℂ, e.toPartialEquiv = sphereChart c := by
    cases c
    · exact D12Complex.finiteChart_homeomorph.2.2
    · exact D12Complex.infinityChart_homeomorph.2.2
  obtain ⟨e, he⟩ := he
  let g : OpenPartialHomeomorph Sphere ℂ :=
    ⟨e, he ▸ chart_source_open c, he ▸ (by rw [chart_target_univ]; exact isOpen_univ)⟩
  have ht : g.symm.source = univ := congrArg PartialEquiv.target he |>.trans (chart_target_univ c)
  have hm := (g.symm.isOpenEmbedding ht).measurableEmbedding
  change MeasurableEmbedding e.toPartialEquiv.symm at hm
  rwa [he] at hm

private theorem sphere_area_chart_image (c : SphereChart) (s : Set ℂ) :
    sphericalArea ((sphereChart c).symm '' s) = ∫⁻ z in s, sphericalAreaDensity z ∂planeArea := by
  cases c
  · exact sphericalArea_finite s
  · exact sphericalArea_reciprocal s

private theorem sphere_area_chart_restrict (c : SphereChart) (A : Set ℂ) :
    sphericalArea.restrict ((sphereChart c).symm '' A) =
      ((planeArea.withDensity sphericalAreaDensity).restrict A).map (sphereChart c).symm := by
  let p : ℂ → Sphere := (sphereChart c).symm
  have hp := chart_param_embedding c
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs, hp.map_apply, Measure.restrict_apply (hp.measurable hs)]
  change sphericalArea (s ∩ p '' A) = _
  have heq : s ∩ p '' A = p '' (p ⁻¹' s ∩ A) := by
    rw [image_preimage_inter]
  rw [heq, sphere_area_chart_image c, withDensity_apply']

private def selectedChart (H : Sphere → Sphere) (p : Sphere) : SphereChart := by
  classical
  exact if H p = D12Complex.sphereInfty then .reciprocal else .finite

private def canonicalEnergyDensity (H : Sphere → Sphere)
    (x y : SphereChart → SphereChart → ℂ → ℂ) (p : Sphere) : ℝ≥0∞ :=
  chartEnergy H x y .finite (selectedChart H p) (D12Complex.finiteCoordinate p)

private theorem energy_eq_density {H : Sphere → Sphere}
    {x y : SphereChart → SphereChart → ℂ → ℂ} :
    sphericalDirichletEnergy H x y =
      ∫⁻ p in D12Complex.finiteChart.source, canonicalEnergyDensity H x y p ∂sphericalArea := by
  classical
  unfold sphericalDirichletEnergy Specs.YeChenExp.WeakData.sphericalDirichletEnergy
  apply setLIntegral_congr_fun (chart_source_open .finite).measurableSet
  intro p hp
  have hleft := D12Complex.finiteChart.left_inv hp
  unfold canonicalEnergyDensity chartEnergy selectedChart
  change ENNReal.ofReal (sphericalHilbertSchmidtSq (D12Complex.finiteCoordinate p)
    (sphereChart (if H p = D12Complex.sphereInfty then .reciprocal else .finite) (H p)) _ _) =
    ENNReal.ofReal (sphericalHilbertSchmidtSq (D12Complex.finiteCoordinate p)
    (sphereChart (if H p = D12Complex.sphereInfty then .reciprocal else .finite)
      (H (D12Complex.finiteChart.symm (D12Complex.finiteChart p)))) _ _)
  rw [hleft]
  split_ifs <;> rfl

private theorem finite_chart_selected {H : Sphere → Sphere} (hH : Continuous H)
    {x y : SphereChart → SphereChart → ℂ → ℂ}
    (hg : ∀ c d, HasWeakGradientOn (chartMapDomain H c d) (chartMap H c d) (x c d) (y c d))
    (d : SphereChart) :
    ∀ᵐ z ∂planeArea, z ∈ chartMapDomain H .finite d →
      chartEnergy H x y .finite d z = canonicalEnergyDensity H x y (D12Complex.sphereFinite z) := by
  have hV := (chart_domain_open hH .finite .finite).inter (chart_domain_open hH .finite .reciprocal)
  have hover := (ae_restrict_iff' hV.measurableSet).mp (finite_target_energy_overlap hH hg .finite)
  filter_upwards [hover] with z hz hd
  unfold canonicalEnergyDensity
  rw [D12Complex.finiteCoordinate_sphereFinite]
  cases d
  · have hne : H (D12Complex.sphereFinite z) ≠ D12Complex.sphereInfty := hd.2
    simp [selectedChart, hne]
  · by_cases he : H (D12Complex.sphereFinite z) = D12Complex.sphereInfty
    · simp [selectedChart, he]
    · have hf : z ∈ chartMapDomain H .finite .finite := ⟨hd.1, he⟩
      simpa only [selectedChart, ite_eq_right he] using hz ⟨hf, hd⟩

private theorem chart_selected {H : Sphere → Sphere} (hH : Continuous H)
    {x y : SphereChart → SphereChart → ℂ → ℂ}
    (hg : ∀ c d, HasWeakGradientOn (chartMapDomain H c d) (chartMap H c d) (x c d) (y c d))
    (c d : SphereChart) :
    ∀ᵐ z ∂planeArea.restrict (chartMapDomain H c d),
      chartEnergy H x y c d z = canonicalEnergyDensity H x y ((sphereChart c).symm z) := by
  cases c
  · exact (ae_restrict_iff' (chart_domain_open hH .finite d).measurableSet).mpr
      (finite_chart_selected hH hg d)
  · have hsel := inv_quasiMeasurePreserving.ae (finite_chart_selected hH hg d)
    filter_upwards [ae_restrict_mem (chart_domain_open hH .reciprocal d).measurableSet,
      ae_restrict_of_ae ae_ne_zero, ae_restrict_of_ae hsel,
      reciprocal_source_energy_overlap hH hg d] with z hz hz0 hs hr
    have hparam : (sphereChart .reciprocal).symm z = D12Complex.sphereFinite z⁻¹ :=
      D12Complex.infinityParametrization_ne_zero z hz0
    have hzf : z⁻¹ ∈ chartMapDomain H .finite d := by
      refine ⟨by rw [chart_target_univ]; trivial, ?_⟩
      have hh := hz.2
      rwa [mem_preimage, hparam] at hh
    rw [hparam, hr]
    exact hs hzf

private theorem chart_energy_bound {H : Sphere → Sphere} (hH : Continuous H)
    {x y : SphereChart → SphereChart → ℂ → ℂ}
    (hg : ∀ c d, HasWeakGradientOn (chartMapDomain H c d) (chartMap H c d) (x c d) (y c d))
    {c d : SphereChart} {U : Set ℂ} (hU : MeasurableSet U) (hsub : U ⊆ chartMapDomain H c d) :
    ∫⁻ z in U, sphericalAreaDensity z * chartEnergy H x y c d z ∂planeArea ≤
      sphericalDirichletEnergy H x y := by
  -- The reciprocal origin represents infinity and is a null source point.
  let A := U ∩ ({0}ᶜ : Set ℂ)
  have hA : MeasurableSet A := hU.inter (measurableSet_singleton (0 : ℂ)).compl
  have hset : A =ᵐ[planeArea] U := by
    filter_upwards [ae_ne_zero] with z hz
    exact propext ⟨And.left, fun h => ⟨h, hz⟩⟩
  let p : ℂ → Sphere := (sphereChart c).symm
  have himg : p '' A ⊆ D12Complex.finiteChart.source := by
    rintro _ ⟨z, hz, rfl⟩
    cases c
    · exact D12Complex.finiteChart.map_target (by simp [D12Complex.finiteChart])
    · change D12Complex.infinityParametrization z ∈ D12Complex.finiteChart.source
      rw [D12Complex.infinityParametrization_ne_zero z hz.2]
      exact D12Complex.finiteChart.map_target (by simp [D12Complex.finiteChart])
  have hAsub : A ⊆ chartMapDomain H c d := inter_subset_left.trans hsub
  have hAe := (chart_selected hH hg c d).filter_mono
    (ae_mono (Measure.restrict_mono hAsub le_rfl))
  rw [← Measure.restrict_congr_set hset]
  calc
    _ = ∫⁻ z in A, sphericalAreaDensity z * canonicalEnergyDensity H x y (p z) ∂planeArea :=
      lintegral_congr_ae (hAe.mono fun _ h => congrArg (fun q => sphericalAreaDensity _ * q) h)
    _ = ∫⁻ z in A, canonicalEnergyDensity H x y (p z) ∂(planeArea.withDensity sphericalAreaDensity) :=
      (setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ density_measurable _
        hA (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).symm
    _ = ∫⁻ s in p '' A, canonicalEnergyDensity H x y s ∂sphericalArea := by
      rw [sphere_area_chart_restrict c A, (chart_param_embedding c).lintegral_map]
    _ ≤ sphericalDirichletEnergy H x y := energy_eq_density ▸ lintegral_mono_set himg

private theorem chart_density_mul {H : Sphere → Sphere}
    {x y : SphereChart → SphereChart → ℂ → ℂ} (c d : SphereChart) (z : ℂ) :
    sphericalAreaDensity z * chartEnergy H x y c d z =
      ENNReal.ofReal (sphericalScale (chartMap H c d z) ^ 2 *
        (‖x c d z‖ ^ 2 + ‖y c d z‖ ^ 2)) := by
  unfold chartEnergy
  rw [sphericalHilbertSchmidtSq_columns]
  change ENNReal.ofReal (sphericalScale z ^ 2) * _ = _
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have hn : sphericalScale z ≠ 0 := by
    unfold sphericalScale Specs.YeChenExp.WeakData.sphericalScale
    positivity
  field_simp

private theorem eLpNorm_chart_le {H : Sphere → Sphere} (hH : Continuous H)
    {x y : SphereChart → SphereChart → ℂ → ℂ}
    (hg : ∀ c d, HasWeakGradientOn (chartMapDomain H c d) (chartMap H c d) (x c d) (y c d))
    {c d : SphereChart} {U : Set ℂ} (hU : IsOpen U) (hK : IsCompact (closure U))
    (hs : closure U ⊆ chartMapDomain H c d)
    {B : ℝ} (hB : ∀ z ∈ U, ‖chartMap H c d z‖ ≤ B)
    {E : ℝ≥0∞} (hE : sphericalDirichletEnergy H x y ≤ E) :
    eLpNorm (x c d) 2 (planeArea.restrict U) ≤
        (ENNReal.ofReal ((1 + (max B 0) ^ 2) ^ 2) * E) ^ (1 / 2 : ℝ) ∧
      eLpNorm (y c d) 2 (planeArea.restrict U) ≤
        (ENNReal.ofReal ((1 + (max B 0) ^ 2) ^ 2) * E) ^ (1 / 2 : ℝ) := by
  let D := ENNReal.ofReal ((1 + (max B 0) ^ 2) ^ 2)
  have hgrad := hg c d
  have henergy := (chart_energy_bound hH hg hU.measurableSet (subset_closure.trans hs)).trans hE
  have estimate (v : ℂ → ℂ) (hv : MemLp v 2 (planeArea.restrict (closure U)))
      (hcol : ∀ z, ‖v z‖ ^ 2 ≤ ‖x c d z‖ ^ 2 + ‖y c d z‖ ^ 2) :
      eLpNorm v 2 (planeArea.restrict U) ≤ (D * E) ^ (1 / 2 : ℝ) := by
    have hv' := hv.mono_measure (Measure.restrict_mono subset_closure le_rfl)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hv'.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow ?_ (by positivity : 0 ≤ (1 / 2 : ℝ))
    calc
      _ ≤ ∫⁻ z in U, D * (sphericalAreaDensity z * chartEnergy H x y c d z) ∂planeArea := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
        rw [chart_density_mul, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg]
        · unfold D
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hscale : (1 + ‖chartMap H c d z‖ ^ 2) ≤ 1 + (max B 0) ^ 2 := by
            gcongr
            exact (hB z hz).trans (le_max_left _ _)
          have hpos : 0 < 1 + ‖chartMap H c d z‖ ^ 2 := by positivity
          have hsq : 1 ≤ (1 + (max B 0) ^ 2) ^ 2 * sphericalScale (chartMap H c d z) ^ 2 := by
            unfold sphericalScale Specs.YeChenExp.WeakData.sphericalScale
            rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (sq_pos_of_pos hpos), one_mul]
            gcongr
          rw [Real.rpow_two]
          apply (hcol z).trans
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (by positivity) hsq
        · exact norm_nonneg _
        · norm_num
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right henergy _
  exact ⟨estimate _ (hgrad.2.1 _ hK hs) (fun _ => le_add_of_nonneg_right (sq_nonneg _)),
    estimate _ (hgrad.2.2.1 _ hK hs) (fun _ => le_add_of_nonneg_left (sq_nonneg _))⟩

theorem spherical_chart_bounds : spherical_chart_bounds_type := by
  intro ι l _ H h x y E hh hlim hE hdata c d U hU hK hs
  obtain ⟨hcontain, hconv, B, hB⟩ := chart_uniform_limit hh hlim c d hK hs
  refine ⟨hcontain, hconv, ?_⟩
  let D := (ENNReal.ofReal ((1 + (max B 0) ^ 2) ^ 2) * E) ^ (1 / 2 : ℝ)
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne)
  refine ⟨D.toNNReal, ?_⟩
  filter_upwards [hcontain, hB, hdata] with i hi hib hd
  rw [ENNReal.coe_toNNReal hD]
  exact eLpNorm_chart_le hd.1 hd.2.1 hU hK hi
    (fun z hz => hib z (subset_closure hz)) hd.2.2

theorem weak_sphere_beltrami_limit : weak_sphere_beltrami_limit_type := by
  intro ι l _ _ H h dx dy E β b k hcont hlim hE hdata _ hβ hb hk hkb ht c d
  apply beltrami_glue (chart_domain_open hcont c d)
  intro U hU hK hsub
  obtain ⟨hsub', hulim, hbound⟩ := spherical_chart_bounds hcont hlim hE
    (hdata.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩) c d U hU hK hsub
  have hgrad : ∀ᶠ i in l, HasWeakGradientOn U (chartMap (H i) c d) (dx i c d) (dy i c d) := by
    filter_upwards [hdata, hsub'] with i hi hs
    exact weak_gradient_mono hU (subset_closure.trans hs) (hi.2.1 c d)
  obtain ⟨x, y, hg, hx, hy⟩ := weak_gradient_limit hU hK ((chart_map_continuous hcont c d).mono hsub)
    (hulim.mono subset_closure) hgrad hbound
  have hβ' (i : ι) := beltrami_chart_locallyL2 c (β i) k (hβ i) (hk i)
    (closure U) hK (subset_univ _)
  have hb' := beltrami_chart_locallyL2 c b k hb hkb (closure U) hK (subset_univ _)
  have ht' := beltrami_tendsto_localL2 l β b k hβ hb hk hkb ht c (closure U) hK
  have hres : planeArea.restrict U ≤ planeArea.restrict (closure U) :=
    Measure.restrict_mono subset_closure le_rfl
  refine ⟨x, y, hg, weak_beltrami_limit hU hx hy hbound
    ((beltrami_chart_measurable c b).mpr hb |>.mono_measure Measure.restrict_le_self)
    (((beltrami_chart_bound c b k).mpr hkb).filter_mono (ae_mono Measure.restrict_le_self))
    (Eventually.of_forall fun i => ((hβ' i).sub hb').mono_measure hres)
    ?_ ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hres)
  · filter_upwards [hdata, hsub'] with i hi hs
    exact (hi.2.2.2 c d).filter_mono (ae_mono (Measure.restrict_mono (subset_closure.trans hs) le_rfl))


open private finite_inclusion_quasiMeasurePreserving from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea

/-- A common essential bound passes to a limit in spherical measure. -/
theorem beltrami_bound_of_tendstoInMeasure {ι : Type} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated]
    {β : ι → SphereBeltramiCoefficient} {b : SphereBeltramiCoefficient} {k : ℝ}
    (hk : ∀ i, BeltramiBound (β i) k)
    (ht : TendstoInMeasure sphericalArea (fun i p => β i (D12Complex.finiteCoordinate p)) l
      (fun p => b (D12Complex.finiteCoordinate p))) : BeltramiBound b k := by
  obtain ⟨s, _, hs⟩ := ht.exists_seq_tendsto_ae'
  have hpt : ∀ᵐ z ∂planeArea, Tendsto (fun n => β (s n) z) atTop (𝓝 (b z)) := by
    simpa only [D12Complex.finiteCoordinate_sphereFinite] using
      finite_inclusion_quasiMeasurePreserving.ae hs
  filter_upwards [hpt, ae_all_iff.mpr (fun n : ℕ => hk (s n))] with z hz hb
  exact le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hz) hb

end YeChenExp
