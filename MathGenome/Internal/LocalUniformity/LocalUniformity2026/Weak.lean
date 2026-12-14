import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Weak
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeakEndMeans
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeakInfinityEnd
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace LocalUniformity.Eisenstein.Weak

open Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff
open Complex
attribute [local instance] ZEnergySpec.torusBorel
open ZQuotientSpec ZEnergySpec ZSeriesSpec ZContinuationSpec WeakSpec
open KubSpec (Group)
open ZEnergyCuspMeasureSpec (heightVolume cuspMap)
open ZContinuationCutoffSpec (heightForcing)

noncomputable section
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] ZEnergySpec.orbitBorel

set_option maxHeartbeats 1200000

local instance orbitBorelSpace (H : Subgroup Group) : BorelSpace (OrbitSpace H) := ⟨rfl⟩

private theorem critical_mem : criticalParameter ∈ continuationDomain := by
  norm_num [criticalParameter, CuspSpec.continuationDomain, ZZetaSpec.halfPlane]

private theorem three_mem_convergence : (3 : ℂ) ∈ convergenceDomain := by
  change (2 : ℝ) < (3 : ℂ).re
  norm_num

private theorem eigenvalue_conj : star (1 + eigenvalue criticalParameter) =
    1 + eigenvalue criticalParameter := by
  simp [criticalParameter, eigenvalue, ZContinuationCutoffSpec.eigenvalue]

private theorem eventually_eigenvalue_ne :
    ∀ᶠ z in 𝓝[≠] criticalParameter, eigenvalue z ≠ eigenvalue criticalParameter := by
  have h₂ : 2 - criticalParameter ≠ criticalParameter := by
    norm_num [criticalParameter]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (isOpen_compl_singleton.mem_nhds h₂.symm : {2 - criticalParameter}ᶜ ∈ 𝓝 criticalParameter)]
    with z hz hother heq
  have hz' : z ≠ criticalParameter := hz
  have hother' : z ≠ 2 - criticalParameter := hother
  have hprod : (z - criticalParameter) * (z - (2 - criticalParameter)) = 0 := by
    calc
      _ = eigenvalue criticalParameter - eigenvalue z := by
        unfold eigenvalue ZContinuationCutoffSpec.eigenvalue
        ring
      _ = 0 := by rw [heq, sub_self]
  exact (mul_ne_zero (sub_ne_zero.mpr hz') (sub_ne_zero.mpr hother')) hprod


/-- A meromorphic germ at most simply singular has a residue in the
energy norm (or any complex normed space in which the germ takes values). -/
theorem exists_residue_of_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} (hF : MeromorphicAt F criticalParameter)
    (horder : -(1 : WithTop ℤ) ≤ meromorphicOrderAt F criticalParameter) :
    ∃ r, HasResidue F r := by
  have ha : AnalyticAt ℂ (fun z => z - criticalParameter) criticalParameter := by fun_prop
  apply (tendsto_nhds_iff_meromorphicOrderAt_nonneg (ha.meromorphicAt.smul hF)).mpr
  rw [meromorphicOrderAt_smul ha.meromorphicAt hF, meromorphicOrderAt_id_sub_const]
  calc
    0 = (1 : WithTop ℤ) + (-1) := by decide
    _ ≤ _ := by simpa [add_comm] using (add_le_add_left horder 1)

private def l2Test {H : Subgroup Group} {d : VolumeFrame H} (v : EnergySpace d) :
    ScalarL2 d →L[ℂ] ℂ :=
  innerSL ℂ (scalarMap d v)

private def energyTest {H : Subgroup Group} {d : VolumeFrame H} (v : EnergySpace d) :
    EnergySpace d →L[ℂ] ℂ :=
  (innerSL ℂ v.val).comp (energySubmodule d).subtypeL

/-- Taking the leading coefficient in the meromorphic weak equation is
valid against every energy test. -/
theorem weak_equation_of_scaled_limit {H : Subgroup Group} {d : VolumeFrame H}
    {U : ℂ → EnergySpace d} {B : ℂ → ScalarL2 d} {q : ℂ → ℂ}
    {h : EnergySpace d} {b : ScalarL2 d}
    (hU : Tendsto (fun z => q z • U z) (𝓝[≠] criticalParameter) (𝓝 h))
    (hB : Tendsto (fun z => q z • B z) (𝓝[≠] criticalParameter) (𝓝 b))
    (hweak : ∀ v, ∀ᶠ z in 𝓝[≠] criticalParameter, WeakEquation z (U z) v (B z)) :
    ∀ v, WeakEquation criticalParameter h v b := by
  intro v
  let A := energyTest v
  let L := (l2Test v).comp (scalarMap d)
  let R := l2Test v
  have he : Tendsto (fun z => 1 + eigenvalue z) (𝓝[≠] criticalParameter)
      (𝓝 (1 + eigenvalue criticalParameter)) := by
    have hc : Continuous (fun z => 1 + eigenvalue z) := by
      unfold eigenvalue ZContinuationCutoffSpec.eigenvalue
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleft := ((A.continuous.tendsto _).comp hU).sub
    (he.mul ((L.continuous.tendsto _).comp hU))
  have hright := (R.continuous.tendsto _).comp hB
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [hweak v] with z hz
  change R (q z • B z) = A (q z • U z) - (1 + eigenvalue z) * L (q z • U z)
  simp only [map_smul, smul_eq_mul]
  change q z * l2Pair (B z) (scalarMap d v) =
    q z * energyPair (U z) v - (1 + eigenvalue z) *
      (q z * l2Pair (scalarMap d (U z)) (scalarMap d v))
  unfold WeakEquation at hz
  rw [← hz]
  ring

/-- The two weak equations force the pairing with the putative nonzero
leading coefficient to vanish on a punctured neighborhood. -/
theorem leading_coefficient_eq_zero {H : Subgroup Group} {d : VolumeFrame H}
    {U : ℂ → EnergySpace d} {B : ℂ → ScalarL2 d} {q : ℂ → ℂ}
    {h : EnergySpace d} (hinj : Function.Injective (scalarMap d))
    (hU : Tendsto (fun z => q z • U z) (𝓝[≠] criticalParameter) (𝓝 h))
    (heig : ∀ v, WeakEquation criticalParameter h v 0)
    (hweak : ∀ᶠ z in 𝓝[≠] criticalParameter, WeakEquation z (U z) h (B z))
    (horth : ∀ᶠ z in 𝓝[≠] criticalParameter, l2Pair (B z) (scalarMap d h) = 0) :
    h = 0 := by
  let L := (l2Test h).comp (scalarMap d)
  have hzero : ∀ᶠ z in 𝓝[≠] criticalParameter, L (q z • U z) = 0 := by
    filter_upwards [hweak, horth, eventually_eigenvalue_ne] with z hz ho hne
    have he := heig (U z)
    unfold WeakEquation at hz he
    rw [ho, sub_eq_zero] at hz
    simp only [l2Pair, inner_zero_right, sub_eq_zero] at he
    have hc := congrArg (star : ℂ → ℂ) he
    simp only [energyPair, star_mul', eigenvalue_conj] at hc
    rw [show star ⟪(U z).val, h.val⟫_ℂ = ⟪h.val, (U z).val⟫_ℂ from
      inner_conj_symm h.val (U z).val,
      show star ⟪scalarMap d (U z), scalarMap d h⟫_ℂ =
        ⟪scalarMap d h, scalarMap d (U z)⟫_ℂ from
      inner_conj_symm (scalarMap d h) (scalarMap d (U z))] at hc
    have hprod : (eigenvalue criticalParameter - eigenvalue z) *
        l2Pair (scalarMap d (U z)) (scalarMap d h) = 0 := by
      rw [sub_mul]
      have hc' : energyPair (U z) h = (1 + eigenvalue criticalParameter) *
          l2Pair (scalarMap d (U z)) (scalarMap d h) := hc
      linear_combination hc'.symm + hz
    have hzL : L (U z) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne.symm)
    rw [map_smul, hzL, smul_zero]
  have hL : L h = 0 := tendsto_nhds_unique
    ((L.continuous.tendsto h).comp hU) (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hzero))
  apply hinj
  rw [map_zero]
  exact inner_self_eq_zero.mp hL

/-- The meromorphic Hilbert-space argument, once orthogonality of the
annular source to the full weak eigenfunctions has been established. -/
theorem order_bound_of_orthogonality {H : Subgroup Group} {d : VolumeFrame H}
    {S : Submodule ℂ (EnergySpace d)} {U : ℂ → S} {B : ℂ → ScalarL2 d} {n : ℕ}
    (hinj : Function.Injective (scalarMap d))
    (hU : MeromorphicAt U criticalParameter) (hB : MeromorphicAt B criticalParameter)
    (horder : -(n : ℤ) ≤ meromorphicOrderAt B criticalParameter)
    (hweak : ∀ v, ∀ᶠ z in 𝓝[≠] criticalParameter, WeakEquation z (U z).val v (B z))
    (horth : ∀ h : S, (∀ v, WeakEquation criticalParameter h.val v 0) →
      ∀ᶠ z in 𝓝[≠] criticalParameter, l2Pair (B z) (scalarMap d h.val) = 0) :
    -(n : ℤ) ≤ meromorphicOrderAt U criticalParameter := by
  by_contra! hlt
  have hfinite : meromorphicOrderAt U criticalParameter ≠ ⊤ := ne_top_of_lt hlt
  lift meromorphicOrderAt U criticalParameter to ℤ using hfinite with m hm
  let q := fun z : ℂ => (z - criticalParameter) ^ (-m)
  have hsub : AnalyticAt ℂ (fun z => z - criticalParameter) criticalParameter := by fun_prop
  have hq : MeromorphicAt q criticalParameter := hsub.meromorphicAt.zpow _
  have hqorder : meromorphicOrderAt q criticalParameter = (-m : ℤ) :=
    meromorphicOrderAt_zpow_id_sub_const
  have hscaledU : meromorphicOrderAt (q • U) criticalParameter = 0 := by
    rw [meromorphicOrderAt_smul hq hU, hqorder, ← hm, ← WithTop.coe_add, neg_add_cancel]
    rfl
  obtain ⟨h, hne, hh⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero
    (hq.smul hU) hscaledU
  have hscaledB : 0 < meromorphicOrderAt (q • B) criticalParameter := by
    rw [meromorphicOrderAt_smul hq hB, hqorder]
    have hI : m < -(n : ℤ) := WithTop.coe_lt_coe.mp hlt
    have hpos : 0 < -m + -(n : ℤ) := by omega
    have hle := add_le_add_left horder ((-m : ℤ) : WithTop ℤ)
    have hle' : ((-m + -(n : ℤ) : ℤ) : WithTop ℤ) ≤
        ((-m : ℤ) : WithTop ℤ) + meromorphicOrderAt B criticalParameter := by
      change ((-(n : ℤ) : ℤ) : WithTop ℤ) + ((-m : ℤ) : WithTop ℤ) ≤ _ at hle
      simpa only [WithTop.coe_add, add_comm] using hle
    exact lt_of_lt_of_le (WithTop.coe_pos.mpr hpos) hle'
  have hb₀ := tendsto_zero_of_meromorphicOrderAt_pos hscaledB
  have hh' : Tendsto (fun z => q z • (U z).val) (𝓝[≠] criticalParameter) (𝓝 h.val) :=
    (S.subtypeL.continuous.tendsto h).comp hh
  have he := weak_equation_of_scaled_limit hh' hb₀ hweak
  exact hne (Subtype.ext (leading_coefficient_eq_zero hinj hh' he (hweak h.val) (horth h he)))

private theorem tendsto_zero_of_order_lt_scale {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E} {k : ℤ}
    (hF : MeromorphicAt F criticalParameter)
    (hk : ((-k : ℤ) : WithTop ℤ) < meromorphicOrderAt F criticalParameter) :
    Tendsto (fun z => (z - criticalParameter) ^ k • F z)
      (𝓝[≠] criticalParameter) (𝓝 0) := by
  have ha : AnalyticAt ℂ (fun z => z - criticalParameter) criticalParameter := by fun_prop
  apply tendsto_zero_of_meromorphicOrderAt_pos
  let q := fun z : ℂ => (z - criticalParameter) ^ k
  change 0 < meromorphicOrderAt (q • F) criticalParameter
  have hq : MeromorphicAt q criticalParameter := ha.meromorphicAt.zpow k
  rw [meromorphicOrderAt_smul hq hF,
    show meromorphicOrderAt q criticalParameter = (k : WithTop ℤ) from
      meromorphicOrderAt_zpow_id_sub_const]
  cases hval : meromorphicOrderAt F criticalParameter with
  | top => simp
  | coe j =>
    have hj : -k < j := WithTop.coe_lt_coe.mp (hval ▸ hk)
    rw [← WithTop.coe_add]
    exact WithTop.coe_pos.mpr (by omega)

/-- A bound on a meromorphic energy germ can be checked by ruling out
a nonzero limit of each scaling above the proposed pole order. -/
private theorem order_bound_of_scaled_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E} {n : ℕ}
    (hF : MeromorphicAt F criticalParameter)
    (hzero : ∀ (k : ℤ), (n : ℤ) < k → ∀ r : E,
      Tendsto (fun z => (z - criticalParameter) ^ k • F z)
        (𝓝[≠] criticalParameter) (𝓝 r) → r = 0) :
    -(n : ℤ) ≤ meromorphicOrderAt F criticalParameter := by
  by_contra! hlt
  have hfinite : meromorphicOrderAt F criticalParameter ≠ ⊤ := ne_top_of_lt hlt
  lift meromorphicOrderAt F criticalParameter to ℤ using hfinite with m hm
  let q := fun z : ℂ => (z - criticalParameter) ^ (-m)
  have ha : AnalyticAt ℂ (fun z => z - criticalParameter) criticalParameter := by fun_prop
  have hq : MeromorphicAt q criticalParameter := ha.meromorphicAt.zpow _
  have hscaled : meromorphicOrderAt (q • F) criticalParameter = 0 := by
    rw [meromorphicOrderAt_smul hq hF, show meromorphicOrderAt q criticalParameter =
      ((-m : ℤ) : WithTop ℤ) from meromorphicOrderAt_zpow_id_sub_const,
      ← hm, ← WithTop.coe_add, neg_add_cancel]
    rfl
  obtain ⟨r, hr, ht⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero (hq.smul hF) hscaled
  have hI : m < -(n : ℤ) := WithTop.coe_lt_coe.mp hlt
  exact hr (hzero (-m) (by omega) r ht)

private theorem lp_limit_represented {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F U : ℂ → Lp ℂ 2 μ} {f u : Lp ℂ 2 μ} {w : ℂ → X → ℂ} {χ v : X → ℂ}
    (hF : Tendsto F (𝓝[≠] criticalParameter) (𝓝 f))
    (hU : Tendsto U (𝓝[≠] criticalParameter) (𝓝 u))
    (hrep : ∀ᶠ z in 𝓝[≠] criticalParameter, ∀ᵐ x ∂μ,
      F z x = χ x * (U z x + w z x))
    (hw : ∀ x, Tendsto (fun z => w z x) (𝓝[≠] criticalParameter) (𝓝 (v x))) :
    ∀ᵐ x ∂μ, f x = χ x * (u x + v x) := by
  obtain ⟨p, hp, hpF⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae'
  obtain ⟨q, hq, hqU⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hU.comp hp)).exists_seq_tendsto_ae'
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hp.comp hq).eventually hrep)
  have hmem : ∀ᵐ x ∂μ, ∀ j : ℕ, F (p (q (j + N))) x =
      χ x * (U (p (q (j + N))) x + w (p (q (j + N))) x) :=
    ae_all_iff.mpr fun j => hN (j + N) (by omega)
  filter_upwards [hpF, hqU, hmem] with x hx hy hxy
  have hh := tendsto_add_atTop_nat N
  have hleft := hx.comp (hq.comp hh)
  have hright := (tendsto_const_nhds (x := χ x)).mul
    ((hy.comp hh).add ((hw x).comp (hp.comp (hq.comp hh))))
  exact tendsto_nhds_unique hleft (hright.congr fun j => (hxy j).symm)

private theorem lp_limit_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F U : ℂ → Lp ℂ 2 μ} {f : Lp ℂ 2 μ} {w : ℂ → X → ℂ} {χ : X → ℂ}
    (hF : Tendsto F (𝓝[≠] criticalParameter) (𝓝 f))
    (hU : Tendsto U (𝓝[≠] criticalParameter) (𝓝 0))
    (hrep : ∀ᶠ z in 𝓝[≠] criticalParameter, ∀ᵐ x ∂μ,
      F z x = χ x * (U z x + w z x))
    (hw : ∀ x, Tendsto (fun z => w z x) (𝓝[≠] criticalParameter) (𝓝 0)) :
    f = 0 := by
  have h := lp_limit_represented hF hU hrep hw
  apply Lp.ext
  filter_upwards [h, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with x hx hz
  rw [hz, Pi.zero_apply]
  simpa only [hz, Pi.zero_apply, add_zero, mul_zero] using hx

/-- The scalar residue of a localized continuation is the localization
of the sum of the remainder residue and the cutoff profile residue. -/
theorem localized_residue_representation {H : Subgroup Group} {d : VolumeFrame H}
    {S : Submodule ℂ (EnergySpace d)} {U : ℂ → S} {rU : S}
    {F : ℂ → EnergySpace d} {rF : EnergySpace d}
    {V₀ : ℂ → OrbitSpace H → ℂ} {χ W : OrbitSpace H → ℂ}
    (hU : HasResidue U rU) (hF : HasResidue F rF)
    (hV : ∀ x, Tendsto (fun z => (z - criticalParameter) * V₀ z x)
      (𝓝[≠] criticalParameter) (𝓝 (W x)))
    (hrep : ∀ᶠ z in 𝓝[≠] criticalParameter,
      Represents (F z) (fun x => χ x * (scalarMap d (U z).val x + V₀ z x))) :
    Represents rF (fun x => χ x * (scalarMap d rU.val x + W x)) := by
  let L := (scalarMap d).comp S.subtypeL
  have hFt : Tendsto (fun z => (z - criticalParameter) • scalarMap d (F z))
      (𝓝[≠] criticalParameter) (𝓝 (scalarMap d rF)) := by
    simpa only [Function.comp_def, map_smul] using
      ((scalarMap d).continuous.tendsto rF).comp hF
  have hUt : Tendsto (fun z => (z - criticalParameter) • scalarMap d (U z).val)
      (𝓝[≠] criticalParameter) (𝓝 (scalarMap d rU.val)) := by
    simpa only [Function.comp_def, map_smul, L, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] using (L.continuous.tendsto rU).comp hU
  apply lp_limit_represented (χ := χ) hFt hUt ?_ hV
  filter_upwards [hrep] with z hz
  filter_upwards [hz, Lp.coeFn_smul (z - criticalParameter) (scalarMap d (F z)),
    Lp.coeFn_smul (z - criticalParameter) (scalarMap d (U z).val)] with x hx hfx hux
  rw [hfx, hux]
  change (z - criticalParameter) * scalarMap d (F z) x =
    χ x * ((z - criticalParameter) * scalarMap d (U z).val x + (z - criticalParameter) * V₀ z x)
  rw [hx]
  ring

/-- Multiplication by a localization does not increase the pole order,
which can be checked in the injective scalar component. -/
theorem localized_order_bound {H : Subgroup Group} {d : VolumeFrame H}
    {S : Submodule ℂ (EnergySpace d)} {U : ℂ → S}
    {F : ℂ → EnergySpace d} {V₀ : ℂ → OrbitSpace H → ℂ} {χ : OrbitSpace H → ℂ}
    {n : ℕ} (hinj : Function.Injective (scalarMap d))
    (hF : MeromorphicAt F criticalParameter) (hU : MeromorphicAt U criticalParameter)
    (hUorder : -(n : ℤ) ≤ meromorphicOrderAt U criticalParameter)
    (hV : ∀ x, MeromorphicAt (fun z => V₀ z x) criticalParameter)
    (hVorder : CutoffPoleBound V₀ n)
    (hrep : ∀ᶠ z in 𝓝[≠] criticalParameter,
      Represents (F z) (fun x => χ x * (scalarMap d (U z).val x + V₀ z x))) :
    -(n : ℤ) ≤ meromorphicOrderAt F criticalParameter := by
  apply order_bound_of_scaled_zero hF
  intro k hk r hr
  have hk' : ((-k : ℤ) : WithTop ℤ) < -(n : ℤ) :=
    WithTop.coe_lt_coe.mpr (neg_lt_neg hk)
  have hu := tendsto_zero_of_order_lt_scale hU (hk'.trans_le hUorder)
  let L := (scalarMap d).comp S.subtypeL
  let q := fun z : ℂ => (z - criticalParameter) ^ k
  have hFu := ((scalarMap d).continuous.tendsto r).comp hr
  have hUu := (L.continuous.tendsto 0).comp hu
  have hf : Tendsto (fun z => q z • scalarMap d (F z))
      (𝓝[≠] criticalParameter) (𝓝 (scalarMap d r)) := by
    simpa only [Function.comp_def, map_smul, q] using hFu
  have hu' : Tendsto (fun z => q z • scalarMap d (U z).val)
      (𝓝[≠] criticalParameter) (𝓝 0) := by
    simpa only [Function.comp_def, map_smul, map_zero, L, q, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] using hUu
  have hw (x : OrbitSpace H) : Tendsto (fun z => q z * V₀ z x)
      (𝓝[≠] criticalParameter) (𝓝 0) :=
    tendsto_zero_of_order_lt_scale (hV x) (hk'.trans_le (hVorder x))
  apply hinj
  rw [map_zero]
  refine lp_limit_eq_zero (χ := χ) hf hu' ?_ hw
  filter_upwards [hrep] with z hz
  filter_upwards [hz, Lp.coeFn_smul (q z) (scalarMap d (F z)),
    Lp.coeFn_smul (q z) (scalarMap d (U z).val)] with x hx hfx hux
  rw [hfx, hux]
  change q z * scalarMap d (F z) x =
    χ x * (q z * scalarMap d (U z).val x + q z * V₀ z x)
  rw [hx]
  ring

private theorem convergence_subset : convergenceDomain ⊆ continuationDomain := by
  intro s hs
  change 2 < s.re at hs
  change (7 / 6 : ℝ) < s.re
  linarith

private theorem cutoff_pole_bound {H : Subgroup Group} {m : Integer} {T : ℝ}
    {d : VolumeFrame H} {e : Ends H m T} {ν π a V₀ B}
    (hT : 2 ≤ T) (hcut : cutoffData d e ν π a V₀ B)
    (n : ℕ) (hreg : n = 0 → ∀ g, ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A continuationDomain ∧
      ∀ s ∈ convergenceDomain, A s = combinationMean ν π a g 1 s) :
    ∀ x, MeromorphicAt (fun z => V₀ z x) criticalParameter ∧
      -(n : ℤ) ≤ meromorphicOrderAt (fun z => V₀ z x) criticalParameter := by
  obtain ⟨χ, b, hb, _, hprofile⟩ := hcut
  have hopen : IsOpen continuationDomain := isOpen_lt continuous_const Complex.continuous_re
  have hnear : ∀ᶠ z in 𝓝[≠] criticalParameter, z ∈ continuationDomain :=
    mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds critical_mem)
  intro x
  by_cases hx : x ∈ tail e T
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨p, hp, q, hq, rfl⟩ := hi
    let y : Set.Ioi T := ⟨p.val 2, hp⟩
    let w : ℂ ⧸ (e.endAt i).lattice := QuotientAddGroup.mk (Hyperbolic.horizontal p.val)
    have hxy := (e.endAt i).coord_lift p hp q hq
    have hy : 0 < (y : ℝ) := lt_of_le_of_lt (by linarith) y.property
    have hbase := Complex.ofReal_mem_slitPlane.mpr hy
    let A := fun z : ℂ => (χ i y : ℂ) * meanLeading ν π a (e.endAt i).representative *
      (y.val : ℂ) ^ z
    let D := fun z : ℂ => (χ i y : ℂ) * b i z * (y.val : ℂ) ^ (2 - z)
    have hA : AnalyticAt ℂ A criticalParameter :=
      analyticAt_const.mul (analyticAt_const.cpow analyticAt_id hbase)
    have hD : AnalyticAt ℂ D criticalParameter :=
      (analyticAt_const.mul ((hb i).2.1 _ critical_mem)).mul
        (analyticAt_const.cpow (by fun_prop) hbase)
    let P := fun z : ℂ => (z - criticalParameter) * A z + D z
    have hP : AnalyticAt ℂ P criticalParameter :=
      ((analyticAt_id.sub analyticAt_const).mul hA).add hD
    have hagree : (fun z => V₀ z (project H q)) =ᶠ[𝓝[≠] criticalParameter]
        (fun z => (z - criticalParameter) ^ (-1 : ℤ) * P z) := by
      filter_upwards [hnear, self_mem_nhdsWithin] with z hz hn
      have hnz : z - criticalParameter ≠ 0 := sub_ne_zero.mpr hn
      rw [← hxy, (hprofile z hz hn).1 i w y, zpow_neg_one]
      dsimp [P, A, D]
      field_simp
    have hsub : AnalyticAt ℂ (fun z => z - criticalParameter) criticalParameter := by fun_prop
    let q : ℂ → ℂ := fun z => (z - criticalParameter) ^ (-1 : ℤ)
    have hq : MeromorphicAt q criticalParameter := hsub.meromorphicAt.zpow _
    refine ⟨(hq.mul hP.meromorphicAt).congr hagree.symm, ?_⟩
    rw [meromorphicOrderAt_congr hagree]
    change _ ≤ meromorphicOrderAt (q * P) criticalParameter
    have hqorder : meromorphicOrderAt q criticalParameter = (-1 : WithTop ℤ) :=
      meromorphicOrderAt_zpow_id_sub_const (n := -1)
    rw [meromorphicOrderAt_mul hq hP.meromorphicAt, hqorder]
    by_cases hn : n = 0
    · obtain ⟨N, hN, hNval⟩ := hreg hn (e.endAt i).representative
      let D₁ := fun z => (z - criticalParameter) *
        (N z - meanLeading ν π a (e.endAt i).representative)
      have hD₁ : AnalyticOnNhd ℂ D₁ continuationDomain := fun z hz =>
        (analyticAt_id.sub analyticAt_const).mul ((hN z hz).sub analyticAt_const)
      have hopen' : IsOpen convergenceDomain := isOpen_lt continuous_const Complex.continuous_re
      have hD₁b : D₁ =ᶠ[𝓝 (3 : ℂ)] b i := by
        filter_upwards [hopen'.mem_nhds three_mem_convergence] with z hz
        have hz' : z ≠ criticalParameter := by
          intro hz'
          subst z
          change (2 : ℝ) < criticalParameter.re at hz
          norm_num [criticalParameter] at hz
        dsimp [D₁]
        rw [hNval z hz, (hb i).2.2 1 one_pos z hz]
        simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, add_sub_cancel_left]
        exact mul_div_cancel₀ _ (sub_ne_zero.mpr hz')
      have heq := hD₁.eqOn_of_preconnected_of_eventuallyEq (hb i).2.1
        (convex_halfSpace_re_gt (7 / 6)).isPreconnected
        (convergence_subset three_mem_convergence) hD₁b critical_mem
      have hbzero : b i criticalParameter = 0 := by
        simpa [D₁] using heq.symm
      have hPzero : P criticalParameter = 0 := by simp [P, D, hbzero]
      have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos hP.meromorphicAt).mp
        (hPzero ▸ hP.continuousAt.continuousWithinAt.tendsto)
      have hge : (1 : WithTop ℤ) ≤ meromorphicOrderAt P criticalParameter := by
        cases hval : meromorphicOrderAt P criticalParameter with
        | top => exact le_top
        | coe k =>
          have hk : (0 : ℤ) < k := WithTop.coe_lt_coe.mp (hval ▸ hpos)
          exact WithTop.coe_le_coe.mpr (by omega)
      simpa [hn, add_comm] using add_le_add_left hge (-1 : WithTop ℤ)
    · have hnZ : -(n : ℤ) ≤ (-1 : ℤ) := by omega
      have hlo : (-(n : ℤ) : WithTop ℤ) ≤ -1 := WithTop.coe_le_coe.mpr hnZ
      exact hlo.trans (by
        simpa [add_comm] using add_le_add_left hP.meromorphicOrderAt_nonneg (-1 : WithTop ℤ))
  · have hzero : (fun z => V₀ z x) =ᶠ[𝓝[≠] criticalParameter] 0 := by
      filter_upwards [hnear, self_mem_nhdsWithin] with z hz hn
      exact (hprofile z hz hn).2.1 x hx
    refine ⟨(MeromorphicAt.const 0 _).congr hzero.symm, ?_⟩
    rw [meromorphicOrderAt_congr hzero, meromorphicOrderAt_eq_top_iff.mpr]
    · exact le_top
    · exact Eventually.of_forall (fun _ => rfl)


/-- The denominator in the cusp profile bounds its pointwise pole order by one. -/
theorem cutoff_has_at_most_simple_pole {H : Subgroup Group} {m : Integer} {T : ℝ}
    {d : VolumeFrame H} {e : Ends H m T} {ν π a V₀ B}
    (hT : 2 ≤ T) (hcut : cutoffData d e ν π a V₀ B) :
    CutoffPoleBound V₀ 1 :=
  fun x => (cutoff_pole_bound hT hcut 1 (by omega) x).2

/-- Regularity of the means at height one forces cancellation of the
singular coefficient at every height of each end. -/
theorem cutoff_regular_of_regular_means {H : Subgroup Group} {m : Integer} {T : ℝ}
    {d : VolumeFrame H} {e : Ends H m T} {ν π a V₀ B}
    (hT : 2 ≤ T) (hcut : cutoffData d e ν π a V₀ B)
    (hreg : ∀ g, ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A continuationDomain ∧
      ∀ s ∈ convergenceDomain, A s = combinationMean ν π a g 1 s) :
    CutoffPoleBound V₀ 0 :=
  fun x => (cutoff_pole_bound hT hcut 0 (fun _ => hreg) x).2

/-- The continued cutoff profile is pointwise meromorphic, including
outside the ends where the profile is zero. -/
theorem cutoff_pointwise_meromorphic {H : Subgroup Group} {m : Integer} {T : ℝ}
    {d : VolumeFrame H} {e : Ends H m T} {ν π a V₀ B}
    (hT : 2 ≤ T) (hcut : cutoffData d e ν π a V₀ B) (x : OrbitSpace H) :
    MeromorphicAt (fun z => V₀ z x) criticalParameter :=
  (cutoff_pole_bound hT hcut 1 (by omega) x).1

theorem cutoff_residue_profile {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : Ends H m T} {d : VolumeFrame H} {ν π a V₀ B}
    (hT : 2 ≤ T) (hcut : cutoffData d e ν π a V₀ B) :
    ∃ (W : OrbitSpace H → ℂ) (χ : Fin e.count → ℝ → ℝ) (b : Fin e.count → ℂ → ℂ),
      (∀ x, Tendsto (fun z => (z - criticalParameter) * V₀ z x)
        (𝓝[≠] criticalParameter) (𝓝 (W x))) ∧
      (∀ i, IsHeightCutoff T (χ i) ∧ AnalyticOnNhd ℂ (b i) continuationDomain ∧
        ∀ y > 0, ∀ s ∈ convergenceDomain,
          combinationMean ν π a (e.endAt i).representative y s =
            meanLeading ν π a (e.endAt i).representative * (y : ℂ) ^ s +
              (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s)) ∧
      (∀ i z (y : Set.Ioi T), W ((e.endAt i).coord (z, y)).val =
        (χ i y : ℂ) * b i criticalParameter * (y.val : ℂ) ^ (2 - criticalParameter)) := by
  classical
  obtain ⟨χ, b, hχb, _, hp⟩ := hcut
  have ho : IsOpen continuationDomain := isOpen_lt continuous_const Complex.continuous_re
  have hnear : ∀ᶠ z in 𝓝[≠] criticalParameter, z ∈ continuationDomain ∧ z ≠ criticalParameter :=
    (show ∀ᶠ z in 𝓝[≠] criticalParameter, z ∈ continuationDomain from
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds critical_mem)).and self_mem_nhdsWithin
  have hlim (i : Fin e.count) (z : ℂ ⧸ (e.endAt i).lattice) (y : Set.Ioi T) :
      Tendsto (fun s => (s - criticalParameter) * V₀ s ((e.endAt i).coord (z, y)).val)
        (𝓝[≠] criticalParameter)
        (𝓝 ((χ i y : ℂ) * b i criticalParameter * (y.val : ℂ) ^ (2 - criticalParameter))) := by
    have hy : 0 < y.val := (show 0 ≤ T by linarith).trans_lt y.property
    have hb := Complex.ofReal_mem_slitPlane.mpr hy
    let C := meanLeading ν π a (e.endAt i).representative
    let P : ℂ → ℂ := fun s =>
      (χ i y : ℂ) * ((s - criticalParameter) * C * (y.val : ℂ)^s +
        b i s * (y.val : ℂ)^(2 - s))
    have hP : AnalyticAt ℂ P criticalParameter := analyticAt_const.mul
      ((((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul
        (analyticAt_const.cpow analyticAt_id hb)).add
          (((hχb i).2.1 _ critical_mem).mul
            (analyticAt_const.cpow (analyticAt_const.sub analyticAt_id) hb)))
    have hPval : P criticalParameter =
        (χ i y : ℂ) * b i criticalParameter * (y.val : ℂ) ^ (2 - criticalParameter) := by
      simp [P, mul_assoc]
    rw [← hPval]
    apply hP.continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [hnear] with s hs
    rw [(hp s hs.1 hs.2).1 i z y]
    dsimp [P, C]
    field_simp [sub_ne_zero.mpr hs.2]
  have hex (x : OrbitSpace H) :
      ∃ w, Tendsto (fun z => (z - criticalParameter) * V₀ z x)
        (𝓝[≠] criticalParameter) (𝓝 w) := by
    by_cases hx : x ∈ tail e T
    · obtain ⟨i, p, hpt, q, hq, rfl⟩ := Set.mem_iUnion.mp hx
      rw [← (e.endAt i).coord_lift p hpt q hq]
      exact ⟨_, hlim i _ _⟩
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hnear] with s hs
      rw [(hp s hs.1 hs.2).2.1 x hx, mul_zero]
  choose W hW using hex
  exact ⟨W, χ, b, hW, hχb, fun i z y => tendsto_nhds_unique (hW _) (hlim i z y)⟩

/-- On an end with the identity representative the regularized cutoff
numerator is nonzero for the base series. -/
theorem base_cutoff_numerator_nonzero {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : Ends H m T} {ν π} {b : Fin e.count → ℂ → ℂ}
    (hb : ∀ i, AnalyticOnNhd ℂ (b i) continuationDomain)
    (hmean : ∀ i, ∀ y > 0, ∀ s ∈ convergenceDomain,
      combinationMean ν π ![1, 0, 0] (e.endAt i).representative y s =
        meanLeading ν π ![1, 0, 0] (e.endAt i).representative * (y : ℂ) ^ s +
          (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s))
    (i : Fin e.count) (hi : (e.endAt i).representative = 1) :
    b i criticalParameter ≠ 0 := by
  obtain ⟨N, ⟨hN, hNval⟩, hNZ⟩ := Cusp.nonzero_residue_at_infinity ν 1 one_pos
  let C := meanLeading ν π ![1, 0, 0] 1
  let P : ℂ → ℂ := fun s => (s - criticalParameter) * C + b i s
  have hP : AnalyticOnNhd ℂ P continuationDomain := fun s hs =>
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).add (hb i s hs)
  have ho : IsOpen convergenceDomain := isOpen_lt continuous_const Complex.continuous_re
  have heq : N =ᶠ[𝓝 (3 : ℂ)] P := by
    filter_upwards [ho.mem_nhds three_mem_convergence] with s hs
    have hs' : 2 < s.re := hs
    have hs₀ : s - criticalParameter ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      subst s
      norm_num [criticalParameter] at hs'
    have h := hmean i 1 one_pos s hs
    rw [hi] at h
    simp [combinationMean, ZContinuationInitialEnergySpec.combinationMean] at h
    rw [hNval s hs', h]
    dsimp [P, C]
    rw [mul_add, mul_div_cancel₀ _ hs₀]
  have hcritical := hN.eqOn_of_preconnected_of_eventuallyEq hP
    (convex_halfSpace_re_gt (7 / 6)).isPreconnected
    (convergence_subset three_mem_convergence) heq critical_mem
  have hPne : P criticalParameter ≠ 0 := by rwa [← hcritical]
  simpa [P] using hPne

private theorem cutoff_numerator_zero {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : Ends H m T} {ν π a} {V₀ : ℂ → OrbitSpace H → ℂ}
    {χ : Fin e.count → ℝ → ℝ} {b : Fin e.count → ℂ → ℂ}
    (hT : 2 ≤ T) (hχ : ∀ i, IsHeightCutoff T (χ i))
    (hb : ∀ i, AnalyticAt ℂ (b i) criticalParameter)
    (hprofile : ∀ s ∈ continuationDomain, s ≠ criticalParameter →
      ∀ i z (y : Set.Ioi T), V₀ s ((e.endAt i).coord (z, y)).val =
        (χ i y : ℂ) *
          (meanLeading ν π a (e.endAt i).representative * (y.val : ℂ) ^ s +
            (b i s / (s - criticalParameter)) * (y.val : ℂ) ^ (2 - s)))
    (hreg : CutoffPoleBound V₀ 0) : ∀ i, b i criticalParameter = 0 := by
  intro i
  let y : Set.Ioi T := ⟨2 * T, by
    change T < 2 * T
    linarith⟩
  let x : OrbitSpace H := ((e.endAt i).coord (0, y)).val
  have hy : (0 : ℝ) < y := by dsimp [y]; linarith
  have hcut : χ i y = 1 := (hχ i).2.2.2 _ le_rfl
  have hybase := Complex.ofReal_mem_slitPlane.mpr hy
  let A : ℂ → ℂ := fun s => (s - criticalParameter) *
    (meanLeading ν π a (e.endAt i).representative * (y.val : ℂ) ^ s) +
    b i s * (y.val : ℂ) ^ (2 - s)
  have hA : AnalyticAt ℂ A criticalParameter :=
    ((analyticAt_id.sub analyticAt_const).mul
      (analyticAt_const.mul (analyticAt_const.cpow analyticAt_id hybase))).add
        ((hb i).mul (analyticAt_const.cpow (by fun_prop) hybase))
  have ho : IsOpen continuationDomain := isOpen_lt continuous_const Complex.continuous_re
  have heq : (fun s => (s - criticalParameter) * V₀ s x) =ᶠ[𝓝[≠] criticalParameter] A := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds critical_mem),
      self_mem_nhdsWithin] with s hs hn
    have hd : s - criticalParameter ≠ 0 := sub_ne_zero.mpr hn
    change (s - criticalParameter) * V₀ s ((e.endAt i).coord (0, y)).val = A s
    rw [hprofile s hs hn, hcut, Complex.ofReal_one, one_mul]
    dsimp [A]
    field_simp
  let F := fun s => V₀ s x
  have hF : MeromorphicAt F criticalParameter := by
    have hd : AnalyticAt ℂ (fun s => s - criticalParameter) criticalParameter := by fun_prop
    apply (hA.meromorphicAt.div hd.meromorphicAt).congr
    filter_upwards [heq, self_mem_nhdsWithin] with s hs hn
    change A s / (s - criticalParameter) = V₀ s x
    rw [← hs, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]
  have ht : Tendsto (fun s => (s - criticalParameter) * V₀ s x)
      (𝓝[≠] criticalParameter) (𝓝 0) := by
    have hord : (0 : WithTop ℤ) ≤ meromorphicOrderAt F criticalParameter := by
      simpa [F] using hreg x
    simpa only [F, zpow_one, smul_eq_mul] using tendsto_zero_of_order_lt_scale (k := 1)
      hF ((by decide : ((-1 : ℤ) : WithTop ℤ) < 0).trans_le hord)
  have hz : A criticalParameter = 0 := tendsto_nhds_unique
    hA.continuousAt.continuousWithinAt.tendsto (ht.congr' heq)
  have hprod : b i criticalParameter * (y.val : ℂ) ^ (2 - criticalParameter) = 0 := by
    simpa [A] using hz
  exact (mul_eq_zero.mp hprod).resolve_right
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))

private theorem lp_order_of_pointwise {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : ℂ → Lp ℂ 2 μ} {b : ℂ → X → ℂ} {n : ℕ}
    (hB : MeromorphicAt B criticalParameter)
    (hrep : ∀ᶠ z in 𝓝[≠] criticalParameter, ∀ᵐ x ∂μ, B z x = b z x)
    (hb : ∀ x, MeromorphicAt (fun z => b z x) criticalParameter)
    (hbord : ∀ x, -(n : ℤ) ≤ meromorphicOrderAt (fun z => b z x) criticalParameter) :
    -(n : ℤ) ≤ meromorphicOrderAt B criticalParameter := by
  apply order_bound_of_scaled_zero hB
  intro k hk r hr
  let q := fun z : ℂ => (z - criticalParameter) ^ k
  refine lp_limit_eq_zero (χ := fun _ => 1) (U := fun _ => 0)
    (w := fun z x => q z * b z x) hr tendsto_const_nhds ?_ ?_
  · filter_upwards [hrep] with z hz
    filter_upwards [hz, Lp.coeFn_smul (q z) (B z),
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with x hx hBx hzero
    rw [hBx, Pi.smul_apply, hx, hzero]
    simp [smul_eq_mul]
  · intro x
    exact tendsto_zero_of_order_lt_scale (hb x) (lt_of_lt_of_le
      (WithTop.coe_lt_coe.mpr (neg_lt_neg hk)) (hbord x))

open private cutoff_profile_pointwise laplacian_congr_eventually
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationCutoff

private theorem analytic_height_forcing (χ : ℝ → ℝ) {y : ℝ} (hy : 0 < y)
    {r : ℂ → ℂ} {s : ℂ} (hr : AnalyticAt ℂ r s) :
    AnalyticAt ℂ (fun z => heightForcing χ (r z) y) s := by
  unfold heightForcing
  exact (analyticAt_const.add (((analyticAt_const.mul hr).sub analyticAt_const).mul
    analyticAt_const |>.mul analyticAt_const)).mul
    (analyticAt_const.cpow hr (Complex.ofReal_mem_slitPlane.mpr hy))

private theorem annular_value {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : Ends H m T} {ν π a} {V₀ : ℂ → OrbitSpace H → ℂ}
    {χ : Fin e.count → ℝ → ℝ} {b : Fin e.count → ℂ → ℂ}
    {s : ℂ} {Bₛ : OrbitSpace H → ℂ}
    (hcharts : QuotientCharts H) {i : Fin e.count} (hχ : IsHeightCutoff T (χ i))
    (hprofile : ∀ z (y : Set.Ioi T), V₀ s ((e.endAt i).coord (z, y)).val =
      (χ i y : ℂ) * (meanLeading ν π a (e.endAt i).representative * (y.val : ℂ) ^ s +
        (b i s / (s - criticalParameter)) * (y.val : ℂ) ^ (2 - s)))
    (hsource : ∀ p : Upper, Bₛ (project H p) =
      -(Hyperbolic.laplacian (liftScalar (V₀ s)) p.val - eigenvalue s * V₀ s (project H p)))
    (z : ℂ ⧸ (e.endAt i).lattice) (y : Set.Ioi T) :
    Bₛ ((e.endAt i).coord (z, y)).val =
      meanLeading ν π a (e.endAt i).representative * heightForcing (χ i) s y.val +
        (b i s / (s - criticalParameter)) * heightForcing (χ i) (2 - s) y.val := by
  let E := e.endAt i
  let c := meanLeading ν π a E.representative
  let D := b i s / (s - criticalParameter)
  let f (t : ℝ) := (χ i t : ℂ) * (c * (t : ℂ) ^ s + D * (t : ℂ) ^ (2 - s))
  let F := ZContinuationCutoff.endHeightFunction E f
  have hv (w : ℂ ⧸ E.lattice) (t : Set.Ioi T) :
      V₀ s (E.coord (w, t)).val = F (E.coord (w, t)).val := by
    dsimp only [F]
    rw [ZContinuationCutoff.endHeightFunction_coord]
    exact hprofile w t
  obtain ⟨q, hq⟩ := Quot.exists_rep (E.coord (z, y)).val
  change project H q = (E.coord (z, y)).val at hq
  let R : Set Upper := project H ⁻¹' cuspRegion H E.representative T
  have hR : IsOpen R := E.open_region.preimage continuous_quot_mk
  have hqR : q ∈ R := by
    change project H q ∈ cuspRegion H E.representative T
    rw [hq]
    exact (E.coord (z, y)).property
  have hu : IsOpen Hyperbolic.upper := isOpen_lt continuous_const (continuous_apply 2)
  have heq : liftScalar (V₀ s) =ᶠ[𝓝 q.val] liftScalar F := by
    filter_upwards [(hu.isOpenMap_subtype_val R hR).mem_nhds ⟨q, hqR, rfl⟩] with x hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨⟨w, t⟩, ht⟩ := E.coord.surjective ⟨project H p, hp⟩
    have ht' : (E.coord (w, t)).val = project H p := congrArg Subtype.val ht
    simp only [liftScalar, dite_eq_left p.property, ← ht']
    exact hv w t
  obtain ⟨l, hl, hzero⟩ := hχ.2.2.1
  have h := cutoff_profile_pointwise hcharts E (χ i) hχ.1 hl.1 hzero c D s q
  change -(Hyperbolic.laplacian (liftScalar F) q.val - eigenvalue s * F (project H q)) =
    ZContinuationCutoff.endHeightFunction E
      (fun t => c * heightForcing (χ i) s t + D * heightForcing (χ i) (2 - s) t)
      (project H q) at h
  have hvq : V₀ s (project H q) = F (project H q) := by
    rw [hq]
    exact hv z y
  rw [← hq, hsource q, laplacian_congr_eventually heq, hvq, h, hq]
  exact ZContinuationCutoff.endHeightFunction_coord E _ z y

/-- The annular Laplacian source has at most the pole order of its cutoff.
This uses pointwise profiles and a subsequence of the regularized (L^2) germ. -/
theorem annular_source_order {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : Ends H m T} {d : VolumeFrame H} {ν π a V₀ B}
    (hcharts : QuotientCharts H)
    (hT : 2 ≤ T) (hcut : cutoffData d e ν π a V₀ B) {n : ℕ}
    (hn : CutoffPoleBound V₀ n) :
    -(n : ℤ) ≤ meromorphicOrderAt B criticalParameter := by
  classical
  obtain ⟨χ, b, hχb, hB, hp⟩ := hcut
  have ho : IsOpen continuationDomain := isOpen_lt continuous_const Complex.continuous_re
  have hnear : ∀ᶠ z in 𝓝[≠] criticalParameter, z ∈ continuationDomain ∧ z ≠ criticalParameter :=
    (show ∀ᶠ z in 𝓝[≠] criticalParameter, z ∈ continuationDomain from
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds critical_mem)).and self_mem_nhdsWithin
  let b₀ (s : ℂ) : OrbitSpace H → ℂ :=
    if hs : s ∈ continuationDomain ∧ s ≠ criticalParameter then
      Classical.choose (hp s hs.1 hs.2).2.2.2 else 0
  have hdata (s : ℂ) (hs : s ∈ continuationDomain ∧ s ≠ criticalParameter) :
      (fun x => B s x) =ᵐ[d.measure] b₀ s ∧
      Function.support (b₀ s) ⊆ tail e T \ tail e (2 * T) ∧
      ∀ p : Upper, b₀ s (project H p) =
        -(Hyperbolic.laplacian (liftScalar (V₀ s)) p.val - eigenvalue s * V₀ s (project H p)) := by
    have heq : b₀ s = Classical.choose (hp s hs.1 hs.2).2.2.2 := by
      dsimp only [b₀]
      exact dite_eq_left hs
    rw [heq]
    exact Classical.choose_spec (hp s hs.1 hs.2).2.2.2
  suffices hpoint : ∀ x : OrbitSpace H, MeromorphicAt (fun z => b₀ z x) criticalParameter ∧
      -(n : ℤ) ≤ meromorphicOrderAt (fun z => b₀ z x) criticalParameter by
    exact lp_order_of_pointwise (hB _ critical_mem) (hnear.mono fun s hs => (hdata s hs).1)
      (fun x => (hpoint x).1) (fun x => (hpoint x).2)
  intro x
  by_cases hx : x ∈ tail e T
  · obtain ⟨i, p, hpt, q, hq, rfl⟩ := Set.mem_iUnion.mp hx
    let C := meanLeading ν π a (e.endAt i).representative
    let y : Set.Ioi T := ⟨p.val 2, hpt⟩
    let z : ℂ ⧸ (e.endAt i).lattice := QuotientAddGroup.mk (Hyperbolic.horizontal p.val)
    have hcoord : ((e.endAt i).coord (z, y)).val = project H q :=
      (e.endAt i).coord_lift p hpt q hq
    let A : ℂ → ℂ := fun s => C * heightForcing (χ i) s y.val
    let R : ℂ → ℂ := fun s => b i s * heightForcing (χ i) (2 - s) y.val
    let P : ℂ → ℂ := fun s => (s - criticalParameter) * A s + R s
    let u : ℂ → ℂ := fun s => s - criticalParameter
    have hu : AnalyticAt ℂ u criticalParameter := analyticAt_id.sub analyticAt_const
    have hA : AnalyticAt ℂ A criticalParameter :=
      analyticAt_const.mul (analytic_height_forcing (χ i) p.property analyticAt_id)
    have hR : AnalyticAt ℂ R criticalParameter :=
      ((hχb i).2.1 _ critical_mem).mul
        (analytic_height_forcing (χ i) p.property (analyticAt_const.sub analyticAt_id))
    have hP : AnalyticAt ℂ P criticalParameter := (hu.mul hA).add hR
    have hEq : (fun z => b₀ z (project H q)) =ᶠ[𝓝[≠] criticalParameter] (P / u) := by
      filter_upwards [hnear] with s hs
      change b₀ s (project H q) = P s / u s
      rw [← hcoord, annular_value hcharts (hχb i).1 ((hp s hs.1 hs.2).1 i)
        (hdata s hs).2.2 z y]
      dsimp [P, A, R, u, C]
      field_simp [sub_ne_zero.mpr hs.2]
    refine ⟨(hP.meromorphicAt.div hu.meromorphicAt).congr hEq.symm, ?_⟩
    rw [meromorphicOrderAt_congr hEq, meromorphicOrderAt_div hP.meromorphicAt hu.meromorphicAt,
      show meromorphicOrderAt u criticalParameter = 1 from meromorphicOrderAt_id_sub_const]
    by_cases hzero : n = 0
    · subst n
      have hbzero := cutoff_numerator_zero hT (fun j => (hχb j).1)
        (fun j => (hχb j).2.1 _ critical_mem) (fun s hs hs' => (hp s hs hs').1) hn i
      have hPzero : P criticalParameter = 0 := by simp [P, R, hbzero]
      have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos hP.meromorphicAt).mp
        (hPzero ▸ hP.continuousAt.continuousWithinAt.tendsto)
      cases hval : meromorphicOrderAt P criticalParameter with
      | top => simp
      | coe k =>
        have hk : (0 : ℤ) < k := WithTop.coe_lt_coe.mp (hval ▸ hpos)
        change ((0 : ℤ) : WithTop ℤ) ≤ ((k : ℤ) : WithTop ℤ) - ((1 : ℤ) : WithTop ℤ)
        rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
        exact WithTop.coe_le_coe.mpr (by omega)
    · have hle : ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) :=
        WithTop.coe_le_coe.mpr (by omega)
      exact hle.trans (by
        rw [sub_eq_add_neg]
        simpa [add_comm] using add_le_add_left hP.meromorphicOrderAt_nonneg (-1 : WithTop ℤ))
  · have hEq : (fun z => b₀ z x) =ᶠ[𝓝[≠] criticalParameter] 0 := by
      filter_upwards [hnear] with z hz
      by_contra hne
      exact hx ((hdata z hz).2.1 hne).1
    refine ⟨(MeromorphicAt.const 0 _).congr hEq.symm, ?_⟩
    rw [meromorphicOrderAt_congr hEq]
    have hz : meromorphicOrderAt (0 : ℂ → ℂ) criticalParameter = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ => rfl)
    rw [hz]
    exact le_top


/-- The cusp product measures turn a fiberwise mean-zero condition into
orthogonality to a scalar source that depends only on height on each end. -/
theorem radial_pairing_zero {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : Ends H m T} {d : VolumeFrame H} {B : ScalarL2 d} {h : EnergySpace d}
    (M : Fin e.count → Measure (Set.Ioi T)) [∀ i, SFinite (M i)]
    (hmeas : ∀ i, Measurable (ZEnergyCuspMeasureSpec.cuspMap (e.endAt i)))
    (hvol : ∀ i, Measure.map (ZEnergyCuspMeasureSpec.cuspMap (e.endAt i))
      ((M i).prod (e.endAt i).horizontalMeasure) =
        d.measure.restrict (cuspRegion H (e.endAt i).representative T))
    (hmean : ∀ i, ∀ᵐ y ∂M i, horizontalMean (e.endAt i) (fun x => scalarMap d h x) y = 0)
    {b : OrbitSpace H → ℂ} (hb : (fun x => B x) =ᵐ[d.measure] b)
    (hsupp : Function.support b ⊆ tail e T)
    (hrad : ∀ i, ∃ f : Set.Ioi T → ℂ, ∀ y z, b ((e.endAt i).coord (z, y)).val = f y) :
    l2Pair B (scalarMap d h) = 0 := by
  let G : OrbitSpace H → ℂ := fun x => b x * star (scalarMap d h x)
  have hG : Integrable G d.measure :=
    (L2.integrable_inner (𝕜 := ℂ) (scalarMap d h) B).congr
      (hb.mono fun x hx => by simp only [RCLike.inner_apply, hx, G]; rfl)
  have hGt : Function.support G ⊆ tail e T :=
    fun x hx => hsupp fun hbx => hx (by simp [G, hbx])
  rw [l2Pair, L2.inner_def]
  simp only [RCLike.inner_apply]
  change (∫ x, B x * star (scalarMap d h x) ∂d.measure) = 0
  rw [integral_congr_ae (show (fun x => B x * star (scalarMap d h x)) =ᵐ[d.measure] G from
    hb.mono fun x hx => by simp [G, hx])]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    by_contra hz
    exact hx (hGt hz))]
  change (∫ x in ⋃ i, cuspRegion H (e.endAt i).representative T, G x ∂d.measure) = 0
  rw [integral_iUnion (fun i => (e.endAt i).open_region.measurableSet) e.disjoint hG.integrableOn]
  have hsum : ∑' (_ : Fin e.count), (0 : ℂ) = 0 := tsum_zero
  refine Eq.trans (tsum_congr fun i => ?_) hsum
  let E := e.endAt i
  let F := ZEnergyCuspMeasureSpec.cuspMap E
  let μ := (M i).prod E.horizontalMeasure
  let : IsProbabilityMeasure E.horizontalMeasure := ⟨E.probability⟩
  have hGmap : Integrable G (Measure.map F μ) := by rw [hvol i]; exact hG.integrableOn
  have hGF : Integrable (G ∘ F) μ :=
    (integrable_map_measure hGmap.aestronglyMeasurable (hmeas i).aemeasurable).mp hGmap
  change ∫ x, G x ∂d.measure.restrict (cuspRegion H E.representative T) = 0
  rw [← hvol i, integral_map (hmeas i).aemeasurable hGmap.aestronglyMeasurable]
  change (∫ z, (G ∘ F) z ∂μ) = 0
  rw [integral_prod _ hGF]
  obtain ⟨f, hf⟩ := hrad i
  apply integral_eq_zero_of_ae
  filter_upwards [hmean i] with y hy
  calc
    (∫ z, (G ∘ F) (y, z) ∂E.horizontalMeasure) =
        ∫ z, f y * star (scalarMap d h (E.coord (z, y)).val) ∂E.horizontalMeasure := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      change b (E.coord (z, y)).val * star (scalarMap d h (E.coord (z, y)).val) = _
      rw [hf y z]
    _ = 0 := by
      simp only [integral_const_mul]
      change f y * (∫ z, starRingEnd ℂ (scalarMap d h (E.coord (z, y)).val) ∂E.horizontalMeasure) = 0
      rw [integral_conj, show (∫ z, scalarMap d h (E.coord (z, y)).val ∂E.horizontalMeasure) = 0
        from hy]
      simp

theorem annular_orthogonality_of_end_means {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : Ends H m T} {d : VolumeFrame H} {ν π a V₀ B}
    (hcharts : QuotientCharts H) (hcut : cutoffData d e ν π a V₀ B)
    (M : Fin e.count → Measure (Set.Ioi T)) [∀ i, SFinite (M i)]
    (hmeas : ∀ i, Measurable (ZEnergyCuspMeasureSpec.cuspMap (e.endAt i)))
    (hvol : ∀ i, Measure.map (ZEnergyCuspMeasureSpec.cuspMap (e.endAt i))
      ((M i).prod (e.endAt i).horizontalMeasure) =
        d.measure.restrict (cuspRegion H (e.endAt i).representative T))
    {h : EnergySpace d}
    (hmean : ∀ i, ∀ᵐ y ∂M i, horizontalMean (e.endAt i) (fun x => scalarMap d h x) y = 0)
    {s : ℂ} (hs : s ∈ continuationDomain) (hs' : s ≠ criticalParameter) :
    l2Pair (B s) (scalarMap d h) = 0 := by
  obtain ⟨χ, b, hχb, _, hp⟩ := hcut
  obtain ⟨Bₛ, hb, hsup, hsrc⟩ := (hp s hs hs').2.2.2
  refine radial_pairing_zero M hmeas hvol hmean hb
    (hsup.trans Set.sdiff_subset) ?_
  intro i
  let g := (e.endAt i).representative
  refine ⟨fun y => meanLeading ν π a g * heightForcing (χ i) s y.val +
    (b i s / (s - criticalParameter)) * heightForcing (χ i) (2 - s) y.val, ?_⟩
  intro y z
  exact annular_value hcharts (hχb i).1 ((hp s hs hs').1 i) hsrc z y

/-- A nonzero cutoff residue on a positive-measure height band cannot
cancel the residue of the high-mean-zero energy remainder. -/
theorem scalar_residue_ne_zero_of_end {H : Subgroup Group} {m : Integer} {T : ℝ}
    {d : VolumeFrame H} {e : End H m T} {rF rU : EnergySpace d}
    {χ W : OrbitSpace H → ℂ} {f w : Set.Ioi T → ℂ}
    (M : Measure (Set.Ioi T)) [SFinite M]
    (hmeas : Measurable (ZEnergyCuspMeasureSpec.cuspMap e))
    (hvol : Measure.map (ZEnergyCuspMeasureSpec.cuspMap e) (M.prod e.horizontalMeasure) =
      d.measure.restrict (cuspRegion H e.representative T))
    (hrep : Represents rF (fun x => χ x * (scalarMap d rU x + W x)))
    (hχ : ∀ y z, χ (e.coord (z, y)).val = f y)
    (hW : ∀ y z, W (e.coord (z, y)).val = w y)
    (hband : ∃ᶠ y in ae M, f y ≠ 0 ∧ w y ≠ 0)
    (hmean : ∀ᵐ y ∂M, f y ≠ 0 → horizontalMean e (fun x => scalarMap d rU x) y = 0) :
    scalarMap d rF ≠ 0 := by
  intro hz
  let F := ZEnergyCuspMeasureSpec.cuspMap e
  let : IsProbabilityMeasure e.horizontalMeasure := ⟨e.probability⟩
  have hzero : ∀ᵐ x ∂d.measure, χ x * (scalarMap d rU x + W x) = 0 := by
    filter_upwards [hrep, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := d.measure)] with x hx hx'
    rw [← hx, hz, hx']
    rfl
  have hpre : ∀ᵐ p ∂M.prod e.horizontalMeasure,
      χ (F p) * (scalarMap d rU (F p) + W (F p)) = 0 := by
    have hyp : ∀ᵐ x ∂Measure.map F (M.prod e.horizontalMeasure),
        χ x * (scalarMap d rU x + W x) = 0 := by
      rw [show Measure.map F (M.prod e.horizontalMeasure) = _ from hvol]
      exact ae_restrict_of_ae hzero
    exact ae_of_ae_map hmeas.aemeasurable hyp
  have hhigh : ∀ᵐ y ∂M, ∀ᵐ z ∂e.horizontalMeasure,
      χ (e.coord (z, y)).val * (scalarMap d rU (e.coord (z, y)).val + W (e.coord (z, y)).val) = 0 :=
    Measure.ae_ae_of_ae_prod hpre
  obtain ⟨y, ⟨hf, hw⟩, hy, hzeroMean⟩ := (hband.and_eventually (hhigh.and hmean)).exists
  have ha : (fun z => scalarMap d rU (e.coord (z, y)).val) =ᵐ[e.horizontalMeasure]
      (fun _ => -w y) := by
    filter_upwards [hy] with z hz
    rw [hχ y z, hW y z] at hz
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left hf)
  have hi := integral_congr_ae ha
  change horizontalMean e (fun x => scalarMap d rU x) y = _ at hi
  rw [hzeroMean hf, integral_const] at hi
  have hn : (0 : ℂ) = -w y := by simpa [Measure.real, e.probability] using hi
  exact hw (neg_eq_zero.mp hn.symm)

private theorem continued_eq_of_initial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} (hf : MeromorphicOn f continuationDomain)
    (hg : MeromorphicOn g continuationDomain) {z₀ : ℂ} (hz₀ : z₀ ∈ convergenceDomain)
    (hfg : f =ᶠ[𝓝[≠] z₀] g) {s : ℂ} (hs : s ∈ continuationDomain) :
    f =ᶠ[𝓝[≠] s] g := by
  have hconn : IsPreconnected continuationDomain := (convex_halfSpace_re_gt (7 / 6)).isPreconnected
  have h₀ : meromorphicOrderAt (f - g) z₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hfg.mono fun z hz => by simp [hz])
  have h₁ := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hconn
    (convergence_subset hz₀) hs h₀
  exact (meromorphicOrderAt_eq_top_iff.mp h₁).mono fun z hz => sub_eq_zero.mp hz

/-- The initial series determines each localized meromorphic germ. -/
theorem local_continuations_agree {H : Subgroup Group} {d : VolumeFrame H}
    {ν : Character} {π : PrimaryPrime} {a : Fin 3 → ℂ} {χ : OrbitSpace H → ℂ}
    {F G : ℂ → EnergySpace d} (hinj : Function.Injective (scalarMap d))
    (hF : IsLocalContinuation ν π a χ F) (hG : IsLocalContinuation ν π a χ G)
    {s : ℂ} (hs : s ∈ continuationDomain) :
    F =ᶠ[𝓝[≠] s] G := by
  refine continued_eq_of_initial hF.1 hG.1 three_mem_convergence ?_ hs
  filter_upwards [hF.2 3 three_mem_convergence, hG.2 3 three_mem_convergence] with z hFz hGz
  obtain ⟨f, hf, hfRep⟩ := hFz
  obtain ⟨g, hg, hgRep⟩ := hGz
  have hfg : f = g := funext fun x => Quot.inductionOn x fun p => (hf p).trans (hg p).symm
  rw [hfg] at hfRep
  exact hinj (Lp.ext (hfRep.trans hgRep.symm))

/-- An energy remainder and each compact localization have pole order bounded by the
order of the cutoff means. -/
theorem pole_order : poleOrderStatement := by
  classical
  intro ν π a H m hgeo hinv T hT d e
  obtain ⟨V₀, B, S, U₀, hc, hS, hmean, hU, hstart, hweak, _, hlocalize⟩ :=
    ZContinuation.local_continuation ν π a H hgeo hinv T hT d e
  have hinj := (ZEnergy.weak_gradient H m hgeo d).1
  have hB : MeromorphicOn B continuationDomain := by
    obtain ⟨_, _, _, hB, _⟩ := hc
    exact hB
  have horth (h : S) (heig : ∀ v, WeakEquation criticalParameter h.val v 0) :
      ∀ᶠ z in 𝓝[≠] criticalParameter, l2Pair (B z) (scalarMap d h.val) = 0 := by
    have hh := WeakEndMeans.weak_end_means H m hgeo T hT d e h.val
      ((hmean h.val).mp h.property) heig
    choose period hp using fun i => ZEnergy.horizontal_period (e.endAt i)
    let M (i : Fin e.count) := (period i).covolume • heightVolume T
    let : SFinite (heightVolume T) := ZEnergy.heightVolume_sFinite T
    let : ∀ i, SFinite (M i) := fun i => by dsimp [M]; infer_instance
    have hMap i : Measure.map (cuspMap (e.endAt i))
        ((M i).prod (e.endAt i).horizontalMeasure) =
          d.measure.restrict (cuspRegion H (e.endAt i).representative T) := by
      let : IsProbabilityMeasure (e.endAt i).horizontalMeasure := ⟨(e.endAt i).probability⟩
      rw [show M i = (period i).covolume • heightVolume T from rfl, Measure.prod_smul_left]
      exact ZEnergy.cusp_volume (e.endAt i) d (period i) hgeo hT
    have hm i : ∀ᵐ y ∂M i, horizontalMean (e.endAt i) (fun x => scalarMap d h.val x) y = 0 := by
      rw [show M i = (period i).covolume • heightVolume T from rfl,
        Measure.ae_ennreal_smul_measure_eq (hp i).2.2.1.ne']
      exact hh i
    have ho : IsOpen continuationDomain := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds critical_mem),
      self_mem_nhdsWithin] with s hs hs'
    exact annular_orthogonality_of_end_means hgeo.2.2.1 hc M
      (fun i => ZEnergy.cuspMap_measurable (e.endAt i)) hMap hm hs hs'
  have hUord (n : ℕ) (hn : CutoffPoleBound V₀ n) :
      -(n : ℤ) ≤ meromorphicOrderAt U₀ criticalParameter :=
    order_bound_of_orthogonality hinj (hU _ critical_mem) (hB _ critical_mem)
      (annular_source_order hgeo.2.2.1 hT hc hn) (fun v => hweak v _ critical_mem) horth
  refine ⟨V₀, B, S, U₀, hc, hS, hmean, hU, hUord, ?_⟩
  intro χ hχ
  obtain ⟨Fχ, hF, hrep, _⟩ := hlocalize χ hχ
  have hFstart : IsLocalContinuation ν π a χ Fχ := by
    refine ⟨hF, fun s hs => ?_⟩
    filter_upwards [hstart s hs, hrep s (convergence_subset hs)] with z hz hz'
    obtain ⟨f, hf, hrep₀⟩ := hz
    refine ⟨f, hf, hz'.trans ?_⟩
    filter_upwards [hrep₀] with x hx
    change scalarMap d (U₀ z).val x = f x - V₀ z x at hx
    change χ x * (scalarMap d (U₀ z).val x + V₀ z x) = χ x * f x
    rw [hx, sub_add_cancel]
  have hFord (n : ℕ) (hn : CutoffPoleBound V₀ n) :
      -(n : ℤ) ≤ meromorphicOrderAt Fχ criticalParameter :=
    localized_order_bound hinj (hF _ critical_mem) (hU _ critical_mem) (hUord n hn)
      (cutoff_pointwise_meromorphic hT hc) hn (hrep _ critical_mem)
  exact ⟨Fχ, hFstart, hrep, hFord, hFord 1 (cutoff_has_at_most_simple_pole hT hc)⟩

/-- Regularity of the continued difference transfers the cusp comparison
to the residues of the localized series. -/
theorem residue_comparison : residueComparisonStatement := by
  intro ν π H m hgeo hinv d χ hχ
  obtain ⟨e⟩ := ZEnergy.ends H m hgeo 2 le_rfl
  let c : ℂ := ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  obtain ⟨_, _, _, _, _, _, _, _, _, hUlocal⟩ :=
    pole_order ν π ![0, 1, 0] H hgeo hinv 2 le_rfl d e
  obtain ⟨_, _, _, _, _, _, _, _, _, hVlocal⟩ :=
    pole_order ν π ![0, 0, 1] H hgeo hinv 2 le_rfl d e
  obtain ⟨V₀, _, _, _, hcut, _, _, _, _, hDlocal⟩ :=
    pole_order ν π ![0, 1, -c] H hgeo hinv 2 le_rfl d e
  obtain ⟨Uχ, hU, _, _, hUsimple⟩ := hUlocal χ hχ
  obtain ⟨Vχ, hV, _, _, hVsimple⟩ := hVlocal χ hχ
  obtain ⟨Dχ, hD, _, hDbound, _⟩ := hDlocal χ hχ
  have hV₀reg : CutoffPoleBound V₀ 0 := by
    apply cutoff_regular_of_regular_means le_rfl hcut
    intro g
    obtain ⟨A, hA, hg⟩ := Cusp.regular_combination ν π g 1 one_pos
    refine ⟨A, hA, ?_⟩
    intro s hs
    simpa [combinationMean, ZContinuationInitialEnergySpec.combinationMean,
      c, sub_eq_add_neg, neg_mul] using hg s hs
  have hDreg : 0 ≤ meromorphicOrderAt Dχ criticalParameter := by
    simpa using hDbound 0 hV₀reg
  obtain ⟨rU, hrU⟩ := exists_residue_of_order (hU.1 _ critical_mem) hUsimple
  obtain ⟨rV, hrV⟩ := exists_residue_of_order (hV.1 _ critical_mem) hVsimple
  refine ⟨Uχ, Vχ, rU, rV, hU, hrU, hV, hrV, ?_⟩
  have hinj := (ZEnergy.weak_gradient H m hgeo d).1
  let D := fun s => Uχ s - c • Vχ s
  have hDmero : MeromorphicOn D continuationDomain := by
    change MeromorphicOn (Uχ - (fun _ : ℂ => c) • Vχ) continuationDomain
    exact hU.1.sub ((MeromorphicOn.const c).smul hV.1)
  have hDseries : IsLocalContinuation ν π ![0, 1, -c] χ D := by
    refine ⟨hDmero, fun s hs => ?_⟩
    filter_upwards [hU.2 s hs, hV.2 s hs] with z hUz hVz
    obtain ⟨u, hu, hUr⟩ := hUz
    obtain ⟨v, hv, hVr⟩ := hVz
    refine ⟨u - c • v, ?_, ?_⟩
    · intro p
      rw [Pi.sub_apply, Pi.smul_apply, hu p, hv p]
      simp [combination, ZContinuationInitialEnergySpec.combination, smul_eq_mul, sub_eq_add_neg, neg_mul]
    · change (fun x => scalarMap d (Uχ z - c • Vχ z) x) =ᵐ[d.measure] χ * (u - c • v)
      rw [map_sub, map_smul]
      filter_upwards [Lp.coeFn_sub (scalarMap d (Uχ z)) (c • scalarMap d (Vχ z)),
        Lp.coeFn_smul c (scalarMap d (Vχ z)), hUr, hVr] with x hsub hsmul hur hvr
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hur, hvr]
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hcrit := local_continuations_agree hinj hDseries hD critical_mem
  have hscale : Tendsto (fun z => (z - criticalParameter) • Dχ z)
      (𝓝[≠] criticalParameter) (𝓝 0) := by
    simpa only [zpow_one] using tendsto_zero_of_order_lt_scale (k := 1)
      (hD.1 _ critical_mem) ((by decide : ((-1 : ℤ) : WithTop ℤ) < 0).trans_le hDreg)
  have hdiff : Tendsto (fun z => (z - criticalParameter) • D z)
      (𝓝[≠] criticalParameter) (𝓝 (rU - c • rV)) := by
    have hv : Tendsto (fun z => c • ((z - criticalParameter) • Vχ z))
        (𝓝[≠] criticalParameter) (𝓝 (c • rV)) := tendsto_const_nhds.smul hrV
    apply (hrU.sub hv).congr
    intro z
    change (z - criticalParameter) • Uχ z - c • ((z - criticalParameter) • Vχ z) =
      (z - criticalParameter) • (Uχ z - c • Vχ z)
    rw [smul_sub, smul_comm c]
  have hdiffZero : Tendsto (fun z => (z - criticalParameter) • D z)
      (𝓝[≠] criticalParameter) (𝓝 0) :=
    hscale.congr' (hcrit.symm.mono fun z hz => congrArg ((z - criticalParameter) • ·) hz)
  have hr : rU - c • rV = 0 := tendsto_nhds_unique hdiff hdiffZero
  exact sub_eq_zero.mp hr

open private level_nonzero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient

/-- The leading cusp coefficient at infinity detects a nonzero residue of the base series. -/
theorem nonzero_residue : nonzeroResidueStatement := by
  intro ν π H m hgeo hinv d
  have hm : m ≠ 0 := mul_ne_zero level_nonzero π.property.2.ne_zero
  have hT : (2 : ℝ) ≤ 2 := le_rfl
  obtain ⟨e, i, hi⟩ := WeakInfinityEnd.has_infinity_end hgeo hm hT
  let E := e.endAt i
  obtain ⟨V₀, _, S, U₀, hc, _, hmeans, hU, hUord, hlocalize⟩ :=
    pole_order ν π ![1, 0, 0] H hgeo hinv 2 hT d e
  obtain ⟨rU, hrU⟩ := exists_residue_of_order (hU _ critical_mem)
    (hUord 1 (cutoff_has_at_most_simple_pole hT hc))
  obtain ⟨W, χ₀, b, hW, hχb, hprofile⟩ := cutoff_residue_profile hT hc
  have hb : b i criticalParameter ≠ 0 := base_cutoff_numerator_nonzero
    (fun j => (hχb j).2.1) (fun j => (hχb j).2.2) i hi
  obtain ⟨φ, hφ, hcφ, hsφ, hband⟩ := WeakInfinityEnd.positive_height_band hT
  let ψ (y : ℝ) : ℂ := φ y
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hφ
  have hψsupp : tsupport ψ ⊆ tsupport φ := tsupport_comp_subset (map_zero Complex.ofRealHom) φ
  have hcψ : HasCompactSupport ψ := hcφ.of_isClosed_subset isClosed_closure hψsupp
  have hsψ : tsupport ψ ⊆ Set.Ioi (2 : ℝ) :=
    hψsupp.trans (hsφ.trans (Set.Ioi_subset_Ioi (by norm_num)))
  obtain ⟨χ, hχ, hχval, _⟩ := WeakEndMeans.end_height_smooth_test hgeo.2.2.1 E ψ hψ hcψ hsψ
  obtain ⟨Fχ, hF, hrep, _, hFsimple⟩ := hlocalize χ hχ
  obtain ⟨rF, hrF⟩ := exists_residue_of_order (hF.1 _ critical_mem) hFsimple
  refine ⟨χ, Fχ, rF, hχ, hF, hrF, ?_⟩
  have hrepR := localized_residue_representation hrU hrF hW (hrep _ critical_mem)
  obtain ⟨p, hp⟩ := ZEnergy.horizontal_period E
  let M := p.covolume • heightVolume 2
  let : SFinite (heightVolume 2) := ZEnergy.heightVolume_sFinite 2
  let : SFinite M := by dsimp [M]; infer_instance
  have hM : ae M = ae (heightVolume 2) :=
    Measure.ae_ennreal_smul_measure_eq hp.2.2.1.ne' (heightVolume 2)
  let f (y : Set.Ioi (2 : ℝ)) := ψ y.val
  let w (y : Set.Ioi (2 : ℝ)) :=
    (χ₀ i y : ℂ) * b i criticalParameter * (y.val : ℂ) ^ (2 - criticalParameter)
  refine scalar_residue_ne_zero_of_end M (ZEnergy.cuspMap_measurable E) ?_ hrepR
    (f := f) (w := w) (fun y z => hχval z y) (fun y z => hprofile i z y) ?_ ?_
  · let : IsProbabilityMeasure E.horizontalMeasure := ⟨E.probability⟩
    rw [show M = p.covolume • heightVolume 2 from rfl, Measure.prod_smul_left]
    exact ZEnergy.cusp_volume E d p hgeo hT
  · rw [hM]
    refine hband.mono fun y hy => ⟨Complex.ofReal_ne_zero.mpr hy, ?_⟩
    have hyhigh := hsφ (subset_tsupport φ hy)
    have hcut : χ₀ i y = 1 := (hχb i).1.2.2.2 _ hyhigh.le
    have hypos : 0 < y.val := zero_lt_two.trans y.property
    dsimp [w]
    rw [hcut, Complex.ofReal_one, one_mul]
    exact mul_ne_zero hb
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hypos.ne')))
  · rw [hM]
    have hzeroTail : ∀ᵐ y ∂(heightVolume 2).restrict {y | (2 : ℝ) * 2 < y.val},
        horizontalMean E (fun x => scalarMap d rU.val x) y = 0 := by
      rw [ZEnergy.height_null 2 hT]
      exact (hmeans rU.val).mp rU.property i
    have hzero := ae_imp_of_ae_restrict hzeroTail
    filter_upwards [hzero] with y hy hfy
    exact hy (hsφ (subset_tsupport φ (Complex.ofReal_ne_zero.mp hfy)))

end
end LocalUniformity.Eisenstein.Weak
