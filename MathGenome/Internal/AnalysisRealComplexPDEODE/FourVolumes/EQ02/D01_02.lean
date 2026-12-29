import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.OsgoodScalar
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D01_01
import Mathlib.Topology.Connected.Clopen

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.Osgood
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I J A : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E}
  {k ω : ℝ → ℝ} {x y : ℝ → E} {B : Set E}

private lemma segment (hw : OsgoodModulus ω)
    (hx : ACSolution U f I x) (hy : ACSolution U f J y)
    (hk : NonnegLocallyIntegrableOn A k) (hf : AEStateModulusBound A B f k ω)
    {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I) (hj : Icc a b ⊆ J)
    (ha : Icc a b ⊆ A) (hs : ∀ t ∈ Icc a b, x t ∈ B ∧ y t ∈ B) :
    x a = y a ↔ x b = y b := by
  let d := fun t => ‖x t - y t‖
  have hd : AbsolutelyContinuousOnInterval d a b := ACRules.normAC
    ((hx.2.2.1 a b (by rwa [uIcc_of_le hab])).sub (hy.2.2.1 a b (by rwa [uIcc_of_le hab])))
  obtain ⟨v, hv, _⟩ := ACVector.ac_recovery hd
  rw [uIcc_of_le hab] at hv
  have bd : ∀ᵐ t ∂volume.restrict (Icc a b), |deriv d t| ≤ k t * ω (d t) := by
    filter_upwards [hv, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hi hx.2.2.2,
      ae_restrict_of_ae_restrict_of_subset hj hy.2.2.2,
      ae_restrict_of_ae_restrict_of_subset ha hf] with t ht mt dx dy h
    rw [ht.deriv]
    exact (ACRules.normBoundAt (dx.sub dy) ht).trans (h (x t, y t) (hs t mt))
  have ik := hk.1.integrableOn_compact_subset ha isCompact_Icc
  have nk := ae_restrict_of_ae_restrict_of_subset ha hk.2
  have nd : ∀ t ∈ Icc a b, 0 ≤ d t := fun _ _ => norm_nonneg _
  constructor
  · intro e
    have z := OsgoodScalar.forward hab hw ik nk hd nd (by simp [d, e])
      (bd.mono fun t h => (le_abs_self _).trans h) b (right_mem_Icc.mpr hab)
    simpa [d, sub_eq_zero] using z
  · intro e
    have z := OsgoodScalar.backward hab hw ik nk hd nd (by simp [d, e])
      (bd.mono fun t h => (neg_le_abs _).trans h) a (left_mem_Icc.mpr hab)
    simpa [d, sub_eq_zero] using z

theorem uniqueness : Types.uniqueness.{u} := by
  intro E _ _ _ T I J U f ω x y s hw hf hx hy hs he t ht
  let K := uIcc s t
  have hi : K ⊆ I := hx.1.1.uIcc_subset hs.1 ht.1
  have hj : K ⊆ J := hy.1.1.uIcc_subset hs.2 ht.2
  have cx := (hx.2.2.1 s t hi).continuousOn
  have cy := (hy.2.2.1 s t hj).continuousOn
  suffices h : ∀ a ∈ K, ∀ᶠ b in 𝓝[K] a, (x a = y a → x b = y b) ∧
      (x b = y b → x a = y a) from
    isPreconnected_uIcc.induction₂' (fun a b => x a = y a → x b = y b) h
      (fun _ _ _ _ _ _ p q => q ∘ p) left_mem_uIcc right_mem_uIcc he
  intro a ma
  by_cases e : x a = y a
  · obtain ⟨_, A, na, B, nb, _, _, k, hk, hb⟩ := hf _ (hx.2.1 a (hi ma))
    have sub : K ⊆ T := fun r mr => (hf _ (hx.2.1 r (hi mr))).1
    have nx : B ∈ 𝓝 (x a) := nb
    have ny : B ∈ 𝓝 (y a) := e ▸ nx
    have near : {r | r ∈ A ∧ x r ∈ B ∧ y r ∈ B} ∈ 𝓝[K] a :=
      inter_mem (nhdsWithin_mono a sub na) (inter_mem ((cx a ma) nx) ((cy a ma) ny))
    obtain ⟨V, nv, sv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
    obtain ⟨l, r, m, sm⟩ := mem_nhds_iff_exists_Ioo_subset.mp nv
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds m.1 m.2)]
      with b mb mb'
    have sk : uIcc a b ⊆ K := ordConnected_uIcc.uIcc_subset ma mb
    have z : ∀ w ∈ uIcc a b, w ∈ A ∧ x w ∈ B ∧ y w ∈ B :=
      fun w mw => sv ⟨sm (ordConnected_Ioo.uIcc_subset m mb' mw), sk mw⟩
    rcases le_total a b with h|h
    · rw [uIcc_of_le h] at sk z
      have p := (segment hw hx hy hk hb h (sk.trans hi) (sk.trans hj)
        (fun w mw => (z w mw).1) (fun w mw => (z w mw).2))
      exact ⟨p.mp, p.mpr⟩
    · rw [uIcc_comm, uIcc_of_le h] at sk z
      have p := (segment hw hx hy hk hb h (sk.trans hi) (sk.trans hj)
        (fun w mw => (z w mw).1) (fun w mw => (z w mw).2)).symm
      exact ⟨p.mp, p.mpr⟩
  · have n := (cx.sub cy a ma).preimage_mem_nhdsWithin
      (compl_singleton_mem_nhds (sub_ne_zero.mpr e))
    filter_upwards [n] with b h
    exact ⟨fun q => (e q).elim, fun q => (h (sub_eq_zero.mpr q)).elim⟩

theorem power : Types.power := by
  intro α b ha ha' hb q
  have hi : IntegrableOn (fun r => (q r)⁻¹) (Ioc 0 b) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
    refine IntervalIntegrable.congr (f := fun r : ℝ => r ^ (-α)) ?_
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    rw [uIoc_of_le hb.le]
    exact fun r hr => Real.rpow_neg hr.1.le _
  refine ⟨hi, fun s => ?_⟩
  have h := Clock.clock (q := q) hb (Real.continuous_rpow_const ha.le).continuousOn
    (Real.zero_rpow ha.ne') (fun r hr => Real.rpow_pos_of_pos hr.1 _) s
  exact ⟨h.1.mpr hi, h.2 hi⟩

open Real

theorem logarithmic : Types.logarithmic := by
  let g := fun r : ℝ => r - r * log r
  let ω := fun r : ℝ => g (min r 1)
  have cg : Continuous g := continuous_id.sub continuous_mul_log
  have cw : Continuous ω := cg.comp (continuous_id.min continuous_const)
  have mg : StrictMonoOn g (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) cg.continuousOn ?_
    intro r hr
    rw [interior_Icc] at hr
    have h : HasDerivAt g (1 - (log r + 1)) r :=
      (hasDerivAt_id' r).sub (hasDerivAt_mul_log hr.1.ne')
    rw [h.deriv]
    linarith [Real.log_neg hr.1 hr.2]
  have wz : g 0 = 0 := by simp [g]
  have wp (r : ℝ) (hr : 0 < r) : 0 < ω r := by
    have h := lt_min hr zero_lt_one
    exact wz ▸ mg (left_mem_Icc.mpr zero_le_one) ⟨h.le, min_le_right _ _⟩ h
  refine ⟨ω, ⟨cw.continuousOn, ?_, by simp [ω, wz], wp, ?_⟩, ?_⟩
  · intro r hr s hs h
    exact mg.monotoneOn ⟨le_min hr zero_le_one, min_le_right _ _⟩
      ⟨le_min hs zero_le_one, min_le_right _ _⟩ (min_le_min_right _ h)
  · intro b hb
    let a := min b 1
    have ha : 0 < a := lt_min hb zero_lt_one
    let F := fun r : ℝ => -log (1 - log r)
    let w := fun r : ℝ => 1 / ω r
    have hi (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : IntervalIntegrable w volume u v := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le huv]
      exact continuousOn_const.div cw.continuousOn fun r hr => (wp r (hu.trans_le hr.1)).ne'
    have df (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : HasDerivAt F (w r) r := by
      have h : 0 < 1 - log r := by linarith [Real.log_nonpos hr.le hr']
      have d := (((Real.hasDerivAt_log hr.ne').const_sub 1).log h.ne').neg
      convert d using 1
      dsimp [w, ω, g]
      rw [min_eq_left hr', ← mul_one_sub]
      field_simp
    apply tendsto_atTop.2
    intro M
    let L := M - F a - ∫ r in a..b, w r
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha),
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (1 - exp L))]
      with c hc hca hl
    have pc : 0 < c := hc
    have ca : c ≤ a := le_of_lt hca
    have e : (∫ r in c..a, w r) = F a - F c := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hi c a pc ca)
      rw [uIcc_of_le ca]
      exact fun r hr => df r (pc.trans_le hr.1) (hr.2.trans (min_le_right _ _))
    change M ≤ ∫ r in c..b, w r
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi c a pc ca)
      (hi a b ha (min_le_left _ _)), e]
    have h : exp L < 1 - log c := by linarith
    have hh := (Real.lt_log_iff_exp_lt ((exp_pos L).trans h)).mpr h
    change M ≤ F a - -log (1 - log c) + _
    dsimp [L] at hh
    linarith
  · intro r hr
    by_cases h : r = 0
    · simp [h, ω, wz]
    dsimp [ω, g]
    rw [min_eq_left hr.2, Real.log_div (exp_pos _).ne' h, Real.log_exp]
    ring

end FourVolumes.EQ02.Osgood
