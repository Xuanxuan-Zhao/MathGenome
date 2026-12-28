import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PeriodicLower
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PeriodicEnergy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_PERIODIC_AVERAGE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Weak
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval ENNReal Topology RealInnerProductSpace
namespace FourVolumeAnalysis.AN17.PeriodicEnergy
open PrimitiveSpace
open private incl from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ZeroEndpoints

private theorem reflexive : VariationalNotes.Existence.Specs.IsReflexive X := by
  intro L
  let R := InnerProductSpace.toDual ℝ X
  let g := L.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨R.symm g, ContinuousLinearMap.ext fun f => ?_⟩
  obtain ⟨y,rfl⟩ := R.surjective f
  change ⟪y,R.symm g⟫ = g y
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]


variable {a : ℝ → ℝ} {α β : ℝ}

private lemma invBound (ha : assumptions a α β) :
    ∀ᵐ x ∂volume, |(a x)⁻¹| ≤ α⁻¹ := by
  filter_upwards [ha.2.2.2] with x hx
  rw [abs_of_pos (inv_pos.mpr (ha.2.2.1.trans_le hx.1))]
  exact (inv_anti₀ ha.2.2.1 hx.1)

theorem averageReciprocal (ha : assumptions a α β) (g : I → ℝ) (hg : Integrable g) :
    Tendsto (fun ε : ℝ => ∫ x : I, (a (x.val / ε))⁻¹ * g x) (𝓝[>] 0)
      (𝓝 (reciprocalMean a * ∫ x, g x)) := by
  let q := Function.extend ((↑) : I → ℝ) g (fun _ => 0)
  have eq (x : I) : q x = g x := Subtype.val_injective.extend_apply g (fun _ => 0) x
  have emb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  have hq : IntegrableOn q (Ioo (0:ℝ) 1) := by
    change Integrable q IntervalH1.μ
    rw [← incl.map_eq, emb.integrable_map_iff]
    simpa only [Function.comp_def,eq] using hg
  have h := periodicAverage (fun x => (a x)⁻¹) _ ha.1.inv.aestronglyMeasurable
    (invBound ha) (fun x => congrArg Inv.inv (ha.2.1 x)) (Ioo 0 1)
    inferInstance bddBelow_Ioo bddAbove_Ioo q hq
  have transfer (f : ℝ → ℝ) : (∫ x in Ioo (0:ℝ) 1, f x) = ∫ x : I, f x :=
    (incl.integral_comp emb f).symm
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc] at h
  simp only [transfer,eq] at h
  exact h

private lemma dualBound (ha : assumptions a α β) {ε : ℝ} (he : 0 < ε)
    (v w : X) (c : ℝ) :
    2*c*⟪w,v⟫ - c^2 * (∫ x : I, (a (x.val / ε))⁻¹ * (w.val x)^2) ≤
      quadratic a ε v := by
  let A := fun x : I => a (x.val / ε)
  have hb := (rescaling he).ae ha.2.2.2
  have hm : AEMeasurable A volume := ha.1.comp_quasiMeasurePreserving (rescaling he)
  have hi : Integrable (fun x : I => A x * (v.val x)^2) := by
    apply (Lp.memLp v.val).integrable_sq.bdd_mul (c := β) hm.aestronglyMeasurable
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (ha.2.2.1.trans_le hx.1)]
    exact hx.2
  have hj : Integrable (fun x : I => (A x)⁻¹ * (w.val x)^2) := by
    apply (Lp.memLp w.val).integrable_sq.bdd_mul (c := α⁻¹) hm.inv.aestronglyMeasurable
    exact (rescaling he).ae (invBound ha)
  change 2*c*⟪w.val,v.val⟫ - c^2 * _ ≤ _
  rw [L2.inner_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((L2.integrable_inner w.val v.val).const_mul _) (hj.const_mul _)]
  apply integral_mono_ae (((L2.integrable_inner w.val v.val).const_mul _).sub
    (hj.const_mul _)) hi
  filter_upwards [hb] with x hx
  have hp : 0 < A x := ha.2.2.1.trans_le hx.1
  change 2*c*⟪w.val x,v.val x⟫ - c^2 * ((A x)⁻¹ * (w.val x)^2) ≤ A x * (v.val x)^2
  rw [Real.inner_apply]
  field_simp
  nlinarith [sq_nonneg (A x * v.val x - c * w.val x)]

open private square from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ZeroEndpoints

private lemma limitBound (ha : assumptions a α β) (ε : ℕ → ℝ)
    (he : ∀ j, 0 < ε j) (ht : Tendsto ε atTop (𝓝 0))
    (u : Velocity) (s : ℕ → Velocity) (hs : Tendsto s atTop (𝓝 u))
    (t : ℝ) (ht0 : 0 ≤ t) (hb : ∀ j, energy a (ε j) (s j) ≤ ENNReal.ofReal t) :
    limit a u ≤ ENNReal.ofReal t := by
  choose v hv hR using fun j => sublevel ha (he j) (s j) (t := t) (by
    have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hb j)
    rwa [EReal.coe_ennreal_ofReal, max_eq_left ht0] at h)
  have bd : Bornology.IsBounded (range v) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (t / α), ?_⟩
    rintro _ ⟨j,rfl⟩
    exact hR j
  obtain ⟨k,hk,w,hw⟩ := weakSubsequence reflexive v bd
  have weak := (weakTendsto_iff (v ∘ k) w).mp hw
  let P := toL2.comp primitiveCLM
  have lim : u = P w := by
    apply ext_inner_left ℝ
    intro z
    have h : Tendsto (fun j => (innerSL ℝ z) (P (v (k j)))) atTop
        (𝓝 ((innerSL ℝ z) u)) :=
      (((innerSL ℝ z).continuous.tendsto u).comp (hs.comp hk.tendsto_atTop)).congr'
        (Eventually.of_forall fun j => congrArg (innerSL ℝ z) (hv (k j)).eq_toL2)
    exact tendsto_nhds_unique h (weak ((innerSL ℝ z).comp P))
  have hu : HasVelocity u w := by
    rw [lim]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (primitiveCLM w)
  have he' : Tendsto (ε ∘ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.comp hk.tendsto_atTop,Eventually.of_forall fun j => he (k j)⟩
  have avg := (averageReciprocal ha _ (Lp.memLp w.val).integrable_sq).comp he'
  let c := harmonic a
  have pair : Tendsto (fun j => ⟪w,v (k j)⟫) atTop (𝓝 ⟪w,w⟫) := weak (innerSL ℝ w)
  have H := (pair.const_mul (2*c)).sub (avg.const_mul (c^2))
  have bound : 2*c*⟪w,w⟫ - c^2 * (reciprocalMean a * ∫ x : I, (w.val x)^2) ≤ t := by
    apply le_of_tendsto H
    refine Eventually.of_forall fun j => (dualBound ha (he (k j)) (v (k j)) w c).trans ?_
    have h := hb (k j)
    change extendEnergy _ _ ≤ _ at h
    rw [(hv (k j)).eval, ENNReal.ofReal_le_ofReal_iff ht0] at h
    exact h
  change extendEnergy (fun z => c * ∫ x : I, (z.val x)^2) u ≤ _
  rw [hu.eval, ENNReal.ofReal_le_ofReal_iff ht0]
  rw [real_inner_self_eq_norm_sq, show ‖w‖ = ‖w.val‖ from rfl,
    square w.val EventuallyEq.rfl] at bound
  have idc : c^2 * reciprocalMean a = c := by
    change (reciprocalMean a)⁻¹ ^ 2 * reciprocalMean a = (reciprocalMean a)⁻¹
    by_cases h : reciprocalMean a = 0
    · simp [h]
    rw [sq, inv_mul_cancel_right₀ h]
  rw [← mul_assoc (c^2),idc] at bound
  linarith

theorem periodicLower : Spec.periodicLower := by
  intro a α β ha ε he ht u s hs
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  have hf : r ≠ ⊤ := (hr'.trans_le le_top).ne
  have freq := frequently_lt_of_liminf_lt (by isBoundedDefault) hr
  choose k hge hlt using frequently_atTop.mp freq
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono hge tendsto_id
  apply hr'.not_ge
  rw [← ENNReal.ofReal_toReal hf]
  apply limitBound ha (ε ∘ k) (fun j => he (k j)) (ht.comp hk) u (s ∘ k)
    (hs.comp hk) _ ENNReal.toReal_nonneg
  intro j
  rw [ENNReal.ofReal_toReal hf]
  exact (hlt j).le

end FourVolumeAnalysis.AN17.PeriodicEnergy
