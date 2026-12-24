import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainVelocity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

open Set Filter MeasureTheory D12Complex Metric
open scoped Topology NNReal

namespace YeChenExp

open private disk_open disk_zero chain_transition_data chain_transition_deriv chain_pair
  disk_schwarz from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private pair_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem holomorphic_continuousOn {D : Set ℂ} {f : ℂ → ℂ} (hf : HolomorphicOn D f) :
    ContinuousOn f D :=
  fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt

/-- A dense set of pointwise limits identifies all compact-open cluster limits
of a locally bounded family of holomorphic maps. -/
private theorem holomorphic_limit_of_dense {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {D A : Set ℂ} (hD : IsOpen D)
    (hAD : A ⊆ D) (hdense : D ⊆ closure A) {F : ι → ℂ → ℂ} {s : Set ι}
    (hs : s ∈ l) (hhol : ∀ i ∈ s, HolomorphicOn D (F i))
    (hb : ∀ S : Set ℂ, IsCompact S → S ⊆ D →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ s, ∀ z ∈ S, ‖F i z‖ ≤ C)
    {v : ℂ → ℂ} (hv : ∀ z ∈ A, Tendsto (fun i => F i z) l (𝓝 (v z))) :
    ∃ V : ℂ → ℂ, HolomorphicOn D V ∧ TendstoLocallyUniformlyOn F V l D := by
  have extract (u : ℕ → ι) (hu : Tendsto u atTop l) :
      ∃ w : ℕ → ι, Tendsto w atTop l ∧
        (∀ P : ι → Prop, (∀ᶠ n in atTop, P (u n)) → ∀ᶠ n in atTop, P (w n)) ∧
        ∃ g : ℂ → ℂ, HolomorphicOn D g ∧ EqOn g v A ∧
          TendstoLocallyUniformlyOn (F ∘ w) g atTop D := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually hs)
    obtain ⟨φ, g, hφ, hg, hlim⟩ :=
      HolomorphicCompactness.subsequence_holomorphic_limit D (F '' s) hD
        (by rintro _ ⟨i, hi, rfl⟩; exact hhol i hi)
        (by
          intro S hS hSD
          obtain ⟨C, hC, hbound⟩ := hb S hS hSD
          exact ⟨C, hC, by rintro _ ⟨i, hi, rfl⟩; exact hbound i hi⟩)
        (fun n => F (u (n + N))) (fun n => mem_image_of_mem F (hN _ (by omega)))
    let shift : ℕ → ℕ := fun n => φ n + N
    have hshift : Tendsto shift atTop atTop :=
      (show StrictMono shift from fun a b hab => Nat.add_lt_add_right (hφ hab) _).tendsto_atTop
    refine ⟨u ∘ shift, hu.comp hshift, fun P hP => hshift.eventually hP, g, hg, ?_, hlim⟩
    intro z hz
    exact tendsto_nhds_unique (hlim.tendsto_at (hAD hz)) ((hv z hz).comp (hu.comp hshift))
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  obtain ⟨_, _, _, V, hV, hVv, _⟩ := extract u hu
  refine ⟨V, hV, (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mpr ?_⟩
  intro S hSD hS
  apply tendstoUniformlyOn_iff.mpr
  intro ε hε
  let good := {i | ∀ z ∈ S, dist (V z) (F i z) < ε}
  change good ∈ l
  by_contra hgood
  have := notMem_iff_inf_principal_compl.mp hgood
  obtain ⟨u, hu⟩ := (l ⊓ 𝓟 goodᶜ).exists_seq_tendsto
  obtain ⟨w, _, hw, g, hg, hgv, hlim⟩ := extract u (hu.mono_right inf_le_left)
  have heq : EqOn g V D := by
    have heqA : EqOn g V A := fun z hz => (hgv hz).trans (hVv hz).symm
    have hclosed : IsClosed {z : D | g z = V z} :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (holomorphic_continuousOn hg))
        (continuousOn_iff_continuous_domRestrict.mp (holomorphic_continuousOn hV))
    intro z hz
    have hc : (⟨z, hz⟩ : D) ∈ closure (Subtype.val ⁻¹' A) := by
      apply closure_subtype.mpr
      rw [image_preimage_eq_of_subset (by simpa using hAD)]
      exact hdense hz
    exact closure_minimal
      (show Subtype.val ⁻¹' A ⊆ {x : D | g x = V x} from fun x hx => heqA hx)
      hclosed hc
  have hnear := tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp
      (hlim.congr_right heq) S hSD hS) ε hε
  have hbad : ∀ᶠ n in atTop, w n ∈ goodᶜ :=
    hw _ (hu.eventually (mem_inf_of_right (mem_principal_self _)))
  exact ((hbad.and hnear).exists).elim fun _ h => h.1 h.2

private theorem exists_good_times {J : ℝ} {A : Set ℂ} (hc : A.Countable)
    (hA : A ⊆ unitDisk) {H : ℝ → ℂ → ℂ}
    (hLip : ∀ z ∈ unitDisk, ∃ C : ℝ≥0,
      LipschitzOnWith C (fun K => H K z) (Icc 0 J)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo 0 J ∧
      (∀ᵐ K ∂chainTimeMeasure J, K ∈ E) ∧
      ∀ K ∈ E, ∀ z ∈ A, DifferentiableAt ℝ (fun t => H t z) K := by
  let good := {K | K ∈ Ioo 0 J ∧ ∀ z ∈ A, DifferentiableAt ℝ (fun t => H t z) K}
  have hinter : ∀ᵐ K ∂chainTimeMeasure J, K ∈ Ioo 0 J := by
    change ∀ᵐ K ∂volume.restrict (Icc 0 J), K ∈ Ioo 0 J
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hae : ∀ᵐ K ∂chainTimeMeasure J, K ∈ good := by
    have hsingle (z : ℂ) (hz : z ∈ A) :
        ∀ᵐ K ∂chainTimeMeasure J, DifferentiableAt ℝ (fun t => H t z) K := by
      obtain ⟨C, hC⟩ := hLip z (hA hz)
      have hdiff := hC.ae_differentiableWithinAt_of_mem (μ := volume)
      have hdiff' : ∀ᵐ K ∂chainTimeMeasure J, K ∈ Icc 0 J →
          DifferentiableWithinAt ℝ (fun t => H t z) (Icc 0 J) K := ae_restrict_of_ae hdiff
      filter_upwards [hinter, hdiff'] with K hK hK'
      exact (hK' (Ioo_subset_Icc_self hK)).differentiableAt
        (mem_of_superset (isOpen_Ioo.mem_nhds hK) Ioo_subset_Icc_self)
    filter_upwards [hinter, (ae_ball_iff hc).2 hsingle] with K hK h
    exact ⟨hK, h⟩
  have hn : NullMeasurableSet good (chainTimeMeasure J) :=
    ⟨univ, MeasurableSet.univ, hae.mono fun _ h => propext (iff_true_intro h)⟩
  obtain ⟨E, hEg, hE, hEq⟩ := hn.exists_measurable_subset_ae_eq
  exact ⟨E, hE, fun K hK => (hEg hK).1,
    (hEq.and hae).mono (fun _ h => h.1.mpr h.2), fun K hK => (hEg hK).2⟩

private theorem realSlope_eq_quotient (f : ℝ → ℂ) (x y : ℝ) :
    slope f x y = (f y - f x) / (↑(y - x) : ℂ) := by
  simp [slope_def_module, Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem normalized_transition_limit
    {I : ℝ → ℂ → ℂ} {q : ℂ → ℂ}
    (hI : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      HolomorphicOn unitDisk (I h) ∧ MapsTo (I h) unitDisk unitDisk ∧
      I h 0 = 0 ∧ deriv (I h) 0 = (↑(Real.exp (-h)) : ℂ))
    (hq : HolomorphicOn unitDisk q)
    (hlim : TendstoLocallyUniformlyOn (fun h : ℝ => fun z => (I h z - z) / (h : ℂ))
      q (𝓝[>] 0) unitDisk) :
    ∃ p : ℂ → ℂ, HolomorphicOn unitDisk p ∧ p 0 = 1 ∧
      ∀ z ∈ unitDisk, 0 ≤ (p z).re ∧ q z = -(z * p z) := by
  let F := fun h : ℝ => fun z : ℂ => (I h z - z) / (h : ℂ)
  have hq0 : q 0 = 0 := by
    refine tendsto_nhds_unique (hlim.tendsto_at disk_zero) ?_
    exact tendsto_const_nhds.congr' (hI.mono fun h hh => by simp [hh.2.2.1])
  have hderiv := (hlim.deriv (hI.mono fun h hh z hz =>
    (((hh.1.2 z hz).sub differentiableAt_id).div_const (h : ℂ)).differentiableWithinAt)
      disk_open).tendsto_at disk_zero
  have he : HasDerivAt (fun h : ℝ => (↑(Real.exp (-h)) : ℂ)) (-1) 0 := by
    simpa using ((Real.hasDerivAt_exp (-(0 : ℝ))).comp 0
      (hasDerivAt_id (0 : ℝ)).neg).ofReal_comp
  have helim : Tendsto (fun h : ℝ => ((↑(Real.exp (-h)) : ℂ) - 1) / (h : ℂ))
      (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [Complex.real_smul, div_eq_mul_inv, mul_comm] using he.tendsto_slope_zero_right
  have hq' : deriv q 0 = -1 := by
    apply tendsto_nhds_unique hderiv
    refine helim.congr' (hI.mono fun h hh => ?_)
    change _ = deriv (F h) 0
    have hd := (((hh.1.2 0 disk_zero).hasDerivAt.sub
      (hasDerivAt_id (0 : ℂ))).div_const (h : ℂ)).deriv
    simpa [F, hh.2.2.2] using hd.symm
  let p := fun z => -dslope q 0 z
  have hds := (Complex.differentiableOn_dslope (disk_open.mem_nhds disk_zero)).mpr
    (fun z hz => (hq.2 z hz).differentiableWithinAt)
  refine ⟨p, ⟨disk_open, fun z hz => (hds.differentiableAt (disk_open.mem_nhds hz)).neg⟩,
    by simp [p, hq'], ?_⟩
  intro z hz
  have hqz : q z = -(z * p z) := by
    simpa [p, smul_eq_mul, hq0] using (sub_smul_dslope q 0 z).symm
  refine ⟨?_, hqz⟩
  by_cases hz0 : z = 0
  · subst z
    simp [p, hq']
  have hpz : p z = -(q z / z) := by rw [hqz]; field_simp
  rw [hpz]
  have ht := ((hlim.tendsto_at hz).div_const z).neg
  apply isClosed_Ici.mem_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
  filter_upwards [hI, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh hpos
  have hpos' : (0 : ℝ) < h := hpos
  have hn := disk_schwarz hh.1 hh.2.1 hh.2.2.1 hz
  have hle : (I h z / z).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hz0)).mpr hn)
  change 0 ≤ (-(((I h z - z) / (h : ℂ)) / z)).re
  rw [div_right_comm, sub_div, div_self hz0, Complex.neg_re, Complex.div_ofReal_re,
    Complex.sub_re, Complex.one_re]
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hpos'.le)

private theorem chain_cocycle {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hU : IsChainInterpolation Ω U) {K L : ℝ}
    (hK : K ∈ Icc 0 (chainEndTime Ω)) (hL : L ∈ Icc 0 (chainEndTime Ω)) (hKL : K ≤ L)
    {z : ℂ} (hz : z ∈ unitDisk) :
    chainInitialTransition U L z = chainInitialTransition U K (chainTransition U K L z) := by
  have hp := chain_pair (hU.2.1 K hK).1
  have hψL := chain_pair (hU.2.1 L hL).1
  have hm : chainInverseChart U L z ∈ U K :=
    hU.1 hK hL hKL (hψL.2.2.1 hz)
  change chainChart U 0 (chainInverseChart U L z) =
    chainChart U 0 (chainInverseChart U K (chainChart U K (chainInverseChart U L z)))
  rw [hp.2.2.2.2.2 hm]

private theorem chain_right_velocity {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {K : ℝ} (hK : K ∈ Ioo 0 (chainEndTime Ω)) {V : ℂ → ℂ}
    (hV : TendstoLocallyUniformlyOn
      (fun t : ℝ => fun z =>
        (chainInitialTransition U t z - chainInitialTransition U K z) / (↑(t - K) : ℂ))
      V (𝓝[≠] K) unitDisk) :
    ∃ p : ℂ → ℂ, HolomorphicOn unitDisk p ∧ p 0 = 1 ∧
      (∀ z ∈ unitDisk, 0 ≤ (p z).re ∧
        V z = -(z * deriv (chainInitialTransition U K) z * p z)) ∧
      TendstoLocallyUniformlyOn
        (fun h : ℝ => fun z => (chainTransition U K (K + h) z - z) / (h : ℂ))
        (fun z => -(z * p z)) (𝓝[>] 0) unitDisk := by
  let H := chainInitialTransition U K
  let I := fun h : ℝ => chainTransition U K (K + h)
  let F := fun h : ℝ => fun z => (I h z - z) / (h : ℂ)
  let s : Set ℝ := {h | 0 < h ∧ K + h ∈ Icc 0 (chainEndTime Ω)}
  let l := 𝓝[>] (0 : ℝ)
  have hKc := Ioo_subset_Icc_self hK
  have h0 : (0 : ℝ) ∈ Icc 0 (chainEndTime Ω) := ⟨le_rfl, hK.1.le.trans hK.2.le⟩
  have halt : Tendsto (fun h : ℝ => K + h) l (𝓝 K) := by
    simpa [l] using (tendsto_const_nhds.add ((tendsto_id'.mpr nhdsWithin_le_nhds)) :
      Tendsto (fun h : ℝ => K + h) (𝓝[>] (0 : ℝ)) (𝓝 (K + 0)))
  have hs : s ∈ l := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      halt.eventually (isOpen_Ioo.mem_nhds hK)] with h hpos hh
    exact ⟨hpos, Ioo_subset_Icc_self hh⟩
  have data (h : ℝ) (hh : h ∈ s) :
      HolomorphicOn unitDisk (I h) ∧ MapsTo (I h) unitDisk unitDisk ∧
        I h 0 = 0 ∧ deriv (I h) 0 = (↑(Real.exp (-h)) : ℂ) := by
    have hle : K ≤ K + h := le_add_of_nonneg_right hh.1.le
    obtain ⟨hhol, hm, _, hzero⟩ := chain_transition_data (hU.2.1 K hKc).1
      (hU.2.1 (K + h) hh.2).1 (hU.1 hKc hh.2 hle)
    refine ⟨hhol, hm, hzero, ?_⟩
    simpa [I] using chain_transition_deriv hΩ hU hKc hh.2
  have hFhol (h : ℝ) (hh : h ∈ s) : HolomorphicOn unitDisk (F h) :=
    ⟨disk_open, fun z hz =>
      (((data h hh).1.2 z hz).sub differentiableAt_id).div_const _⟩
  have hbound (S : Set ℂ) (hS : IsCompact S) (hSD : S ⊆ unitDisk) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ s, ∀ z ∈ S, ‖F h z‖ ≤ C := by
    obtain ⟨C, hC⟩ := chainTransition_displacement hΩ hU S hS hSD
    refine ⟨C, C.coe_nonneg, fun h hh z hz => ?_⟩
    change ‖(I h z - z) / (h : ℂ)‖ ≤ (C : ℝ)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.1.le, div_le_iff₀ hh.1]
    simpa [I] using hC K hKc (K + h) hh.2 (le_add_of_nonneg_right hh.1.le) z hz
  have hHhol : HolomorphicOn unitDisk H :=
    (chain_transition_data (hU.2.1 0 h0).1 (hU.2.1 K hKc).1 (hU.1 h0 hKc hK.1.le)).1
  have hHne (z : ℂ) (hz : z ∈ unitDisk) : deriv H z ≠ 0 := by
    have p0 := chain_pair (hU.2.1 0 h0).1
    have pK := chain_pair (hU.2.1 K hKc).1
    have hm : chainInverseChart U K z ∈ U 0 :=
      hU.1 h0 hKc hK.1.le (pK.2.2.1 hz)
    have hne {a b : ℂ} (hab : a * b = 1) : b ≠ 0 :=
      fun hb => by simp [hb] at hab
    change deriv (chainChart U 0 ∘ chainInverseChart U K) z ≠ 0
    rw [deriv_comp z (p0.2.1.2 _ hm) (pK.1.2 z hz)]
    have p0' : BiholomorphicPair (U 0) unitDisk (chainChart U 0) (chainInverseChart U 0) :=
      ⟨p0.2.1, p0.1, p0.2.2.2.1, p0.2.2.1, p0.2.2.2.2.2, p0.2.2.2.2.1⟩
    exact mul_ne_zero (hne (pair_deriv_mul p0' hm)) (hne (pair_deriv_mul pK hz))
  have hshift : Tendsto (fun h : ℝ => K + h) l (𝓝[≠] K) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨halt, (show ∀ᶠ h in l, h ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin).mono
      (fun h hh => by
        change K + h ≠ K
        have hh' : 0 < h := hh
        exact ne_of_gt (by linarith))⟩
  have hpoint (z : ℂ) (hz : z ∈ unitDisk) :
      Tendsto (fun h => F h z) l (𝓝 (V z / deriv H z)) := by
    obtain ⟨C, hC, hb⟩ := hbound {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    have hhn : Tendsto (fun h : ℝ => ‖h‖) l (𝓝 0) := by
      simpa using continuous_norm.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : l ≤ 𝓝 0)
    have hIz : Tendsto (fun h => I h z) l (𝓝 z) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (by simpa using hhn.const_mul C)
      filter_upwards [hs] with h hh
      have hf := hb h hh z (mem_singleton z)
      change ‖(I h z - z) / (h : ℂ)‖ ≤ C at hf
      rw [norm_div, Complex.norm_real, div_le_iff₀ (norm_pos_iff.mpr hh.1.ne')] at hf
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hf
    have hds : Tendsto (fun h => dslope H z (I h z)) l (𝓝 (deriv H z)) := by
      simpa only [Function.comp_def, dslope_same] using
        (continuousAt_dslope_same.mpr (hHhol.2 z hz)).tendsto.comp hIz
    have hquot := (hV.tendsto_at hz).comp hshift
    refine (hquot.div hds (hHne z hz)).congr' ?_
    filter_upwards [hs, hds.eventually_ne (hHne z hz)] with h hh hne
    have he := chain_cocycle hU hKc hh.2 (le_add_of_nonneg_right hh.1.le) hz
    have hfactor : H (I h z) - H z = (I h z - z) * dslope H z (I h z) := by
      simpa [smul_eq_mul] using (sub_smul_dslope H z (I h z)).symm
    change ((chainInitialTransition U (K + h) z - H z) / (↑(K + h - K) : ℂ)) /
      dslope H z (I h z) = F h z
    rw [he, show K + h - K = h by ring, hfactor]
    change _ = (I h z - z) / (h : ℂ)
    field_simp
  obtain ⟨q, hq, hqlim⟩ := holomorphic_limit_of_dense disk_open Subset.rfl subset_closure
    hs hFhol hbound hpoint
  obtain ⟨p, hp, hp0, hpr⟩ := normalized_transition_limit (show ∀ᶠ h in l, _ from Filter.Eventually.mono hs (fun h hh => data h hh)) hq hqlim
  refine ⟨p, hp, hp0, ?_, hqlim.congr_right fun z hz => (hpr z hz).2⟩
  intro z hz
  have he := tendsto_nhds_unique (hqlim.tendsto_at hz) (hpoint z hz)
  have hprod := (eq_div_iff (hHne z hz)).mp he
  refine ⟨(hpr z hz).1, ?_⟩
  rw [← hprod, (hpr z hz).2]
  ring

theorem chainVelocity : Specs.YeChenExp.CChainVelocity.chainVelocity_type := by
  intro n Ω U hΩ hU
  let J := chainEndTime Ω
  let H := chainInitialTransition U
  obtain ⟨A, hAc, hAD, hAdense⟩ := TopologicalSpace.exists_countable_dense_subset unitDisk
  have hLip := chainInitialTransition_lipschitz hΩ hU
  obtain ⟨E, hE, hEI, hEae, hEd⟩ := exists_good_times hAc hAD (H := H) (J := J)
    (fun z hz => by
      obtain ⟨C, hC⟩ := hLip {z} isCompact_singleton (singleton_subset_iff.mpr hz)
      exact ⟨C, hC z (mem_singleton z)⟩)
  refine ⟨E, hE, hEI, hEae, fun K hK => ?_⟩
  have hKi := hEI hK
  have h0 : (0 : ℝ) ∈ Icc 0 J := ⟨le_rfl, hKi.1.le.trans hKi.2.le⟩
  have hol (t : ℝ) (ht : t ∈ Icc 0 J) : HolomorphicOn unitDisk (H t) :=
    (chain_transition_data (hU.2.1 0 h0).1 (hU.2.1 t ht).1 (hU.1 h0 ht ht.1)).1
  let F := fun t : ℝ => fun z => (H t z - H K z) / (↑(t - K) : ℂ)
  let s := Icc (0 : ℝ) J \ {K}
  have hs : s ∈ 𝓝[≠] K := by
    filter_upwards [self_mem_nhdsWithin (s := {K}ᶜ),
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hKi)] with t ht hti
    exact ⟨Ioo_subset_Icc_self hti, ht⟩
  have hF (t : ℝ) (ht : t ∈ s) : HolomorphicOn unitDisk (F t) :=
    ⟨disk_open, fun z hz => (((hol t ht.1).2 z hz).sub
      ((hol K (Ioo_subset_Icc_self hKi)).2 z hz)).div_const _⟩
  have hb (S : Set ℂ) (hS : IsCompact S) (hSD : S ⊆ unitDisk) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ s, ∀ z ∈ S, ‖F t z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hLip S hS hSD
    refine ⟨C, C.coe_nonneg, fun t ht z hz => ?_⟩
    have hp : 0 < ‖t - K‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht.2)
    change ‖(H t z - H K z) / (↑(t - K) : ℂ)‖ ≤ (C : ℝ)
    rw [norm_div, Complex.norm_real, div_le_iff₀ hp]
    simpa only [dist_eq_norm] using (hC z hz).dist_le_mul t ht.1 K (Ioo_subset_Icc_self hKi)
  have hv (z : ℂ) (hz : z ∈ A) :
      Tendsto (fun t => F t z) (𝓝[≠] K) (𝓝 (deriv (fun t => H t z) K)) := by
    refine (hEd K hK z hz).hasDerivAt.tendsto_slope.congr' (.of_forall fun t => ?_)
    exact realSlope_eq_quotient (fun t => H t z) K t
  obtain ⟨V, hVhol, hV⟩ := holomorphic_limit_of_dense disk_open hAD hAdense hs hF hb hv
  obtain ⟨p, hp, hp0, hrel, hlim⟩ := chain_right_velocity hΩ hU hKi hV
  exact ⟨V, p, hVhol, hp, hp0, hrel, hV, hlim⟩

end YeChenExp
