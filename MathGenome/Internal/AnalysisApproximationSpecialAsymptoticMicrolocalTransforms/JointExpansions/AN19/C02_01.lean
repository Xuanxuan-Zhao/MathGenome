import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import Mathlib.Analysis.Distribution.Distribution

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.ProperCalculus
open KernelLimit
variable {n : ℕ} {U : Opens (E n)} {m : ℝ}

theorem structureAndAction : Expected.structureAndAction :=
  ⟨fun h => h, fun h => h.2, ProperAction.cutoff, ProperAction.quantize,
    ProperAction.unique, ProperAction.localization, ProperAction.actions⟩

theorem psi_of_smooth {K : Kernel U} (h : IsSmoothingKernel K) : IsPsiMinusInfinity K := by
  obtain ⟨k,hk,ek⟩ := h
  intro m
  refine ⟨⟨k,hk.mono (fun _ h => h.1),fun φ _ => ek φ⟩,?_⟩
  intro x hx
  obtain ⟨S,hS,hxS,hSU⟩ := exists_compact_between (isCompact_singleton (x := x))
    U.isOpen (Set.singleton_subset_iff.mpr hx)
  let V : Opens (E n) := ⟨interior S,isOpen_interior⟩
  have hv : V ≤ U := interior_subset.trans hSU
  obtain ⟨c,hc⟩ := ProperAction.compact_cutoff hS hSU
  let g := fun z : Base n => c z.1 * c z.2 * k z
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport c ×ˢ tsupport c
    · exact ((c.contDiff.comp contDiff_fst).mul (c.contDiff.comp contDiff_snd)).contDiffAt.mul
        (hk.contDiffAt ((kernelDomain U).isOpen.mem_nhds
          ⟨c.tsupport_subset hz.1,c.tsupport_subset hz.2⟩))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [((isClosed_tsupport c).prod (isClosed_tsupport c)).isOpen_compl.mem_nhds hz]
      with w hw
    by_cases h : w.1 ∈ tsupport c
    · have hn : w.2 ∉ tsupport c := fun h' => hw ⟨h,h'⟩
      simp [g,image_eq_zero_of_notMem_tsupport hn]
    · simp [g,image_eq_zero_of_notMem_tsupport h]
  obtain ⟨p,hp,ep⟩ := ProperAction.smooth_amplitude hg V m
  obtain ⟨L,hL,_⟩ := distributionLimit hp
  refine ⟨V,hxS rfl,L,⟨hv,?_⟩,p,hp,hL⟩
  intro φ
  rw [ek,ep L hL]
  apply integral_congr_ae
  filter_upwards with z
  change k z * φ z = g z * φ z
  by_cases hz : z ∈ tsupport φ
  · obtain ⟨h1,h2⟩ := φ.tsupport_subset hz
    simp [g,(hc _ (interior_subset h1)).self_of_nhds,(hc _ (interior_subset h2)).self_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- At sufficiently negative order the cutoff converges even on the diagonal. -/
private theorem raw_limit {p : Amp n} (hp : Good U m p)
    (hm : m < -(Module.finrank ℝ (E n) : ℝ))
    {χ} (hχ : FrequencyCutoff χ) {S} (hs : S ⊆ (kernelDomain U : Set (Base n))) (hc : IsCompact S) :
    TendstoUniformlyOn (fun ε => cutoffKernel p χ ε) (rawKernel p) (𝓝[>] 0) S := by
  have e : χ 0 = 1 := hχ.2.2.self_of_nhds
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    have hz (ξ : E n) : ξ = 0 := by ext i; exact isEmptyElim i
    have eq : ∀ ε, cutoffKernel p χ ε = rawKernel p := by
      intro ε
      funext z
      have he (ξ : E n) : χ (ε • ξ) = 1 := by rw [hz ξ,smul_zero,e]
      simp [cutoffKernel,rawKernel,he]
    simp_rw [eq]
    simp [Metric.tendstoUniformlyOn_iff]
    aesop
  | inr h =>
    obtain ⟨i⟩ := h
    simpa using hp.power_zero hs hc hχ i (r := 0) (by simpa using hm)

private theorem raw_diff {p : Amp n} (hp : Good U m p)
    (hm : m + 1 < -(Module.finrank ℝ (E n) : ℝ)) {z} (hz : z ∈ kernelDomain U) :
    HasFDerivAt (rawKernel p) (derivatives rawKernel p z) z := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  let F := fun ε => cut χ (if ε = 0 then 1 else ε)
  have et : ∀ᶠ ε in 𝓝[>] (0:ℝ), F ε = cut χ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact congrArg (cut χ) (ite_eq_right (ne_of_gt he))
  have d : TendstoLocallyUniformlyOn (fun ε => derivatives (F ε) p)
      (derivatives rawKernel p) (𝓝[>] 0) (kernelDomain U : Set _) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (kernelDomain U).isOpen]
    intro S hs hc
    refine uniform_sum Finset.univ (f := fun v ε z => insertDir v (F ε (nextAmp v p) z)) (g := fun v z => insertDir v (rawKernel (nextAmp v p) z)) ?_
    intro v
    apply (insertDir v).uniformContinuous.comp_tendstoUniformlyOn
      (F := fun ε => F ε (nextAmp v p)) (f := rawKernel (nextAmp v p))
    apply (raw_limit (hp.step v) hm hχ hs hc).congr
    filter_upwards [et] with ε he
    rw [he]
    exact fun _ _ => rfl
  apply hasFDerivAt_of_tendstoLocallyUniformlyOn (kernelDomain U).isOpen d
    (f := fun ε => F ε p) _ _ hz
  · intro ε x hx
    obtain ⟨a,b⟩ := cutoff_d hp.1 hχ
      (show (if ε = 0 then 1 else ε) ≠ 0 by split <;> simp_all) hx
    unfold derivatives F cut
    simp_rw [← b,assemble_eq]
    exact a.hasFDerivAt
  · intro x hx
    apply ((raw_limit hp (by linarith) hχ (Set.singleton_subset_iff.mpr hx)
      isCompact_singleton).tendsto_at (Set.mem_singleton x)).congr'
    filter_upwards [et] with ε he
    rw [he]
    rfl

private theorem raw_regular (j : ℕ) {p : Amp n} (hp : Good U m p)
    (hm : m + j + 1 < -(Module.finrank ℝ (E n) : ℝ)) :
    ContDiffOn ℝ j (rawKernel p) (kernelDomain U : Set _) := by
  have d := fun z (hz : z ∈ kernelDomain U) => raw_diff hp (by linarith only [hm, Nat.cast_nonneg (α := ℝ) j]) hz
  induction j generalizing p m with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun z hz => (d z hz).continuousAt.continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (kernelDomain U).isOpen]
    refine ⟨fun z hz => (d z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have h (i : Side n) : ContDiffOn ℝ j
        (fun z => insertDir i (rawKernel (nextAmp i p) z)) (kernelDomain U : Set _) := by
      apply (insertDir i).contDiff.comp_contDiffOn
      apply ih (hp.step i)
      all_goals first | (push_cast at hm; linarith) | (intro z hz; exact raw_diff (hp.step i) (by push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) j]) hz)
    exact (ContDiffOn.sum (s := Finset.univ) (fun i _ => h i)).congr
      (fun z hz => (d z hz).fderiv)

private theorem raw_pair {p : Amp n} (hp : IsAmplitude U m p) {L : Kernel U}
    (hL : IsAmplitudeKernel p L) (hm : m + 1 < -(Module.finrank ℝ (E n) : ℝ))
    (φ : KernelTest U) : L φ = kernelPairing (rawKernel p) φ := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have ht := raw_limit (good_of_amp hp) (by linarith) hχ φ.tsupport_subset φ.hasCompactSupport
  apply tendsto_nhds_unique (hL χ hχ φ)
  have hcont := (raw_regular 0 (good_of_amp hp) (by simpa using hm)).continuousOn
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport φ) from φ.hasCompactSupport).exists_bound_of_continuousOn
    (hcont.mono φ.tsupport_subset)
  unfold kernelPairing euclideanVolume
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (C+1) * ‖φ z‖)
    ?_ ?_ ((φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.const_mul _)
    (.of_forall fun z => ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε he
    apply Continuous.aestronglyMeasurable
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport φ
    · exact (cutoff_d (good_of_amp hp).1 hχ (ne_of_gt he)
        (φ.tsupport_subset hz)).1.continuousAt.mul φ.contDiff.continuous.continuousAt
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
    simp [image_eq_zero_of_notMem_tsupport hw]
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with ε hε
    exact .of_forall fun z => by
      by_cases hz : z ∈ tsupport φ
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h := hε z hz
        rw [dist_eq_norm] at h
        exact le_trans (by simpa using norm_sub_le (rawKernel p z) (rawKernel p z - cutoffKernel p χ ε z))
          (add_le_add (hC z hz) h.le)
      · simp [image_eq_zero_of_notMem_tsupport hz]
  · by_cases hz : z ∈ tsupport φ
    · exact (ht.tendsto_at hz).mul tendsto_const_nhds
    · simp [image_eq_zero_of_notMem_tsupport hz]

private def Represents (K : Kernel U) (W : Set (Base n)) (f : Base n → ℂ) :=
  ∀ φ : KernelTest U, tsupport φ ⊆ W → K φ = kernelPairing f φ

set_option maxHeartbeats 600000 in
private theorem eq_local {K : Kernel U} {W : Set (Base n)} (hw : IsOpen W)
    (hu : W ⊆ kernelDomain U) {f g : Base n → ℂ}
    (hf : ContinuousOn f W) (hg : ContinuousOn g W)
    (ef : Represents K W f) (eg : Represents K W g) : Set.EqOn f g W := by
  let Ω : Opens (Base n) := ⟨W,hw⟩
  let μ : Measure (Base n) := (volume : Measure (E n)).prod volume
  have fi : LocallyIntegrableOn f Ω μ := hf.locallyIntegrableOn hw.measurableSet
  have gi : LocallyIntegrableOn g Ω μ := hg.locallyIntegrableOn hw.measurableSet
  apply Measure.eqOn_open_of_ae_eq (μ := μ) _ hw hf hg
  apply Distribution.ofFun_injective (n := ⊤) fi gi
  ext1 φ
  rw [Distribution.ofFun_apply fi, Distribution.ofFun_apply gi]
  have hs : tsupport (fun z => (φ z : ℂ)) ⊆ W := by
    simpa [tsupport,Function.support] using (show tsupport φ ⊆ W from φ.tsupport_subset)
  let ψ : KernelTest U := ⟨fun z => (φ z : ℂ),Complex.ofRealCLM.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp),hs.trans hu⟩
  have e := (ef ψ hs).symm.trans (eg ψ hs)
  change (∫ z, f z * (φ z : ℂ) ∂μ) = (∫ z, g z * (φ z : ℂ) ∂μ) at e
  simpa only [Complex.real_smul,mul_comm] using e

/-- Choose a fresh amplitude for each finite differentiability order on a compact neighborhood. -/
private theorem local_regular {K : Kernel U} (h : IsPsiMinusInfinity K)
    (j : ℕ) {C : Set (Base n)} (hc : IsCompact C) (hu : C ⊆ kernelDomain U) :
    ∃ W : Set (Base n), IsOpen W ∧ C ⊆ W ∧ W ⊆ kernelDomain U ∧
      ∃ f, ContDiffOn ℝ j f W ∧ Represents K W f := by
  obtain ⟨S,hS,hcS,hSU⟩ := exists_compact_between hc (kernelDomain U).isOpen hu
  let m : ℝ := -(Module.finrank ℝ (E n) : ℝ) - j - 2
  obtain ⟨p,L,hp,hL,e⟩ := ProperAction.compact_representation (h m) hS hSU
  refine ⟨interior S,isOpen_interior,hcS,interior_subset.trans hSU,rawKernel p,
    (raw_regular j (good_of_amp hp) (by unfold m; linarith)).mono (interior_subset.trans hSU),?_⟩
  intro φ hφ
  exact (e φ (hφ.trans interior_subset)).trans (raw_pair hp hL
    (by unfold m; linarith [Nat.cast_nonneg (α := ℝ) j]) φ)

/-- Continuous representatives agree pointwise on overlaps by uniqueness of regular distributions. This identifies the representatives obtained at every finite order. -/
theorem smoothing : Expected.smoothing := by
  intro n U K
  refine ⟨fun h => ?_,psi_of_smooth⟩
  have loc (z : Base n) (hz : z ∈ kernelDomain U) :=
    local_regular h 0 isCompact_singleton (Set.singleton_subset_iff.mpr hz)
  choose W hw hz hu f hf ef using loc
  classical
  let k := fun z => if h : z ∈ kernelDomain U then f z h z else 0
  have agree {V : Set (Base n)} (hv : IsOpen V) (hvu : V ⊆ kernelDomain U)
      {g} (hg : ContinuousOn g V) (eg : Represents K V g) : Set.EqOn k g V := by
    intro z hZ
    have a := hvu hZ
    rw [show k z = f z a z from dite_eq_left a]
    exact eq_local ((hw z a).inter hv) (Set.inter_subset_right.trans hvu)
      ((hf z a).continuousOn.mono Set.inter_subset_left) (hg.mono Set.inter_subset_right)
      (fun φ hφ => ef z a φ (hφ.trans Set.inter_subset_left))
      (fun φ hφ => eg φ (hφ.trans Set.inter_subset_right)) ⟨hz z a rfl,hZ⟩
  refine ⟨k,contDiffOn_infty.mpr ?_,?_⟩
  · intro j z hZ
    obtain ⟨V,hv,hs,hvu,g,hg,eg⟩ := local_regular h j isCompact_singleton
      (Set.singleton_subset_iff.mpr hZ)
    exact ((hg.congr (agree hv hvu hg.continuousOn eg)).contDiffAt
      (hv.mem_nhds (hs rfl))).contDiffWithinAt
  · intro φ
    obtain ⟨V,hv,hs,hvu,g,hg,eg⟩ := local_regular h 0 φ.hasCompactSupport φ.tsupport_subset
    rw [eg φ hs]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hZ : z ∈ tsupport φ
    · rw [agree hv hvu hg.continuousOn eg (hs hZ)]
    · simp [image_eq_zero_of_notMem_tsupport hZ]

open CompactSymbolTransform AmplitudeReduction

theorem pairing_ext {f g : E n → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v : Test n, testPairing f v = testPairing g v) : f = g := by
  apply Measure.eq_of_ae_eq (μ := volume) _ hf hg
  have fi := hf.locallyIntegrable (μ := volume)
  have gi := hg.locallyIntegrable (μ := volume)
  have e := Distribution.ofFun_injective (Ω := (⊤ : Opens (E n))) (n := ⊤)
    (fi.locallyIntegrableOn _) (gi.locallyIntegrableOn _)
  change _ → f =ᵐ[(volume : Measure (E n)).restrict Set.univ] g at e
  rw [Measure.restrict_univ] at e
  apply e
  ext1 φ
  rw [Distribution.ofFun_apply (fi.locallyIntegrableOn _),
    Distribution.ofFun_apply (gi.locallyIntegrableOn _)]
  let ψ : Test n := ⟨fun z => (φ z : ℂ),Complex.ofRealCLM.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp),Set.subset_univ _⟩
  have a := h ψ
  change (∫ z, f z * (φ z : ℂ)) = (∫ z, g z * (φ z : ℂ)) at a
  simpa only [Complex.real_smul,mul_comm] using a

private theorem shifted (u : Test n) (x t : E n) :
    ∃ v : Test n, ∀ b : Sym n, Op b v x =
      coeff n * fourier (fun ξ => b (x,ξ) * fourier u ξ) t := by
  let v : Test n := ⟨fun y => u (y - (x+t)),u.contDiff.comp (contDiff_id.sub contDiff_const),
    HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport u) from u.hasCompactSupport).image
        (continuous_id.add (continuous_const (y := x+t)))) (by
          intro y hy
          exact ⟨y-(x+t),subset_tsupport u hy,sub_add_cancel _ _⟩),Set.subset_univ _⟩
  refine ⟨v,fun b => ?_⟩
  unfold Op inverseFourier fourier coeff euclideanVolume
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← integral_add_left_eq_self (fun y => Complex.exp (-Complex.I * (dot y ξ : ℂ)) * v y) (x+t)]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have e : v (x+t+y) = u y := by change u (x+t+y-(x+t)) = _; rw [add_sub_cancel_left]
  rw [e]
  have ph : Complex.exp (Complex.I * (dot x ξ : ℂ)) *
      Complex.exp (-Complex.I * (dot (x+t+y) ξ : ℂ)) =
      Complex.exp (-Complex.I * (dot ξ t : ℂ)) * Complex.exp (-Complex.I * (dot y ξ : ℂ)) := by
    unfold dot
    rw [← Complex.exp_add,← Complex.exp_add,inner_add_left,inner_add_left,
      Complex.ofReal_add,Complex.ofReal_add,real_inner_comm ξ t]
    congr 1
    ring
  linear_combination (b (x,ξ) * u y) * ph

private theorem weighted_int {a : Sym n} (ha : IsSymbol Set.univ m a) (u : Test n) (x : E n) :
    Continuous (fun ξ => a (x,ξ) * fourier u ξ) ∧ Integrable (fun ξ => a (x,ξ) * fourier u ξ) := by
  have c : Continuous a := continuousOn_univ.mp (by simpa using ha.2.1.continuousOn)
  have d : Continuous (fun ξ => a (x,ξ) * fourier u ξ) := (c.comp (continuous_const (y := x) |>.prodMk continuous_id)).mul
    (FourierScale.l1 (n := n) u (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)).1
  refine ⟨d,?_⟩
  obtain ⟨C,_,h⟩ := symbol_bound (U := ⊤) ha (Set.subset_univ _) (isCompact_singleton (x := x))
  apply ((rho_pow_integrable m u).const_mul C).mono' d.aestronglyMeasurable
  filter_upwards with ξ
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x rfl ξ) (norm_nonneg _)

/-- Translate a test to recover the Fourier transform of the symbol times the transformed test. A modulated bump makes the latter factor one at the chosen frequency. -/
theorem op_injective {a b : Sym n} {l : ℝ} (ha : IsSymbol Set.univ m a)
    (hb : IsSymbol Set.univ l b)
    (h : ∀ u v : Test n, testPairing (Op a u) v = testPairing (Op b u) v) : a = b := by
  have e (u : Test n) := pairing_ext (ProperAction.smooth_op ha u).continuous
    (ProperAction.smooth_op hb u).continuous (h u)
  funext ⟨x,ξ⟩
  let c : ContDiffBump (0 : E n) := ⟨1,2,one_pos,one_lt_two⟩
  let u : Test n := ⟨fun y => wave y ξ * (c.normed volume y : ℂ),
    (wave_x ξ).mul (Complex.ofRealCLM.contDiff.comp c.contDiff_normed),
    HasCompactSupport.of_support_subset_isCompact (c.hasCompactSupport_normed (μ := volume))
      (fun y hy => subset_tsupport _ (by
        intro hz
        exact hy (by simp [hz]))),Set.subset_univ _⟩
  have eu : fourier u ξ = 1 := by
    unfold fourier euclideanVolume
    have h1 : (∫ y, (c.normed volume y : ℂ)) = 1 := by
      simp [integral_complex_ofReal,c.integral_normed]
    rw [← h1]
    apply integral_congr_ae
    filter_upwards with y
    change _ * (Complex.exp _ * _) = _
    rw [← mul_assoc,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,one_mul]
  obtain ⟨ca,ia⟩ := weighted_int ha u x
  obtain ⟨cb,ib⟩ := weighted_int hb u x
  let f := fun η => a (x,η) * fourier u η - b (x,η) * fourier u η
  have z : fourier f = 0 := by
    funext t
    obtain ⟨v,hv⟩ := shifted u x t
    have eq := congrFun (e v) x
    rw [hv,hv] at eq
    have hn : coeff n ≠ 0 := by unfold coeff; exact inv_ne_zero (pow_ne_zero _
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    have ee := mul_left_cancel₀ hn eq
    let w := fun η => Complex.exp (-Complex.I * (dot η t : ℂ))
    have hw : Continuous w := by unfold w dot; fun_prop
    have bd (η) : ‖w η‖ ≤ 1 := by
      unfold w
      rw [neg_mul,← mul_neg, mul_comm,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]
    unfold fourier euclideanVolume f
    simp_rw [mul_sub]
    rw [integral_sub (ia.bdd_mul hw.aestronglyMeasurable (.of_forall bd))
      (ib.bdd_mul hw.aestronglyMeasurable (.of_forall bd))]
    exact sub_eq_zero.mpr ee
  have ez := ((FourierScale.l1 f (ia.sub ib)).2.2.2 (by rw [z]; exact integrable_zero _ _ _)).2 ξ
    (ca.sub cb).continuousAt
  rw [z] at ez
  simpa [f,eu,inverseFourier,sub_eq_zero] using ez

private theorem mixed_sub {a b : Sym n} {V : Set (E n)} (hv : IsOpen V)
    (ha : ContDiffOn ℝ ∞ a (V ×ˢ Set.univ)) (hb : ContDiffOn ℝ ∞ b (V ×ˢ Set.univ))
    (ds : List (Base n)) :
    Set.EqOn (partials ds (a-b)) (partials ds a - partials ds b) (V ×ˢ Set.univ) := by
  have ho := hv.prod (isOpen_univ (X := E n))
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons v ds ih =>
    intro z hz
    have H := ho.mem_nhds hz
    change fderiv ℝ (partials ds (a-b)) z v = _
    rw [(ih.eventuallyEq_of_mem H).fderiv_eq,fderiv_sub
      (((smooth_partials ho ha ds).contDiffAt H).differentiableAt (by simp))
      (((smooth_partials ho hb ds).contDiffAt H).differentiableAt (by simp))]
    rfl

theorem symbol_sub {V : Set (E n)} {a b : Sym n} {r s : ℝ}
    (ha : IsSymbol V m a) (hb : IsSymbol V r b) (hm : m ≤ s) (hr : r ≤ s) :
    IsSymbol V s (a-b) := by
  refine ⟨ha.1,ha.2.1.sub hb.2.1,?_⟩
  intro C hu hc α β
  obtain ⟨A,hA,ea⟩ := ha.2.2 C hu hc α β
  obtain ⟨B,hB,eb⟩ := hb.2.2 C hu hc α β
  refine ⟨A+B,add_nonneg hA hB,fun x hx ξ => ?_⟩
  have hρ : 1 ≤ rho ξ := Real.one_le_sqrt.mpr (by simp)
  unfold mixed
  rw [mixed_sub ha.1 ha.2.1 hb.2.1 _ (show (x,ξ) ∈ _ from ⟨hu hx,trivial⟩),Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((ea x hx ξ).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hρ (sub_le_sub hm le_rfl)) hA))
    ((eb x hx ξ).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hρ (sub_le_sub hr le_rfl)) hB)))

open private tested from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction in
theorem smoothing_sub {K L : Kernel U} (hk : IsSmoothingKernel K) (hl : IsSmoothingKernel L) :
    IsSmoothingKernel (K-L) := by
  obtain ⟨f,hf,ef⟩ := hk
  obtain ⟨g,hg,eg⟩ := hl
  refine ⟨f-g,hf.sub hg,fun φ => ?_⟩
  rw [sub_apply,ef,eg]
  unfold kernelPairing
  rw [← integral_sub (tested hf φ) (tested hg φ)]
  simp only [Pi.sub_apply,sub_mul]

/-- The exact left symbol of the compact localization is independent of the order used to represent its kernel. -/
private theorem rapidly_localized {K : Kernel U} {p : Amp n}
    (hk : IsSmoothingKernel K) (hK : IsAmplitudeKernel p K) (χ : TestSpace U)
    {l : ℝ} (hq : Supported (tsupport χ) (tsupport χ) l
      (scaleBase (fun z => χ z.1 * χ z.2) p)) :
    Smoothing Set.univ (symbol (scaleBase (fun z => χ z.1 * χ z.2) p)) := by
  let b := fun z : Base n => χ z.1 * χ z.2
  let q := scaleBase b p
  obtain ⟨_,_,ha,_,act⟩ := reduction χ.hasCompactSupport χ.hasCompactSupport hq
  obtain ⟨Q,hQ,_⟩ := distributionLimit (U := ⊤) hq.1
  intro s
  obtain ⟨r,L,hr,hL,eq⟩ := ProperAction.local_rectangle (psi_of_smooth hk s) χ χ
  obtain ⟨d,hd,_,ed⟩ := ProperAction.localized_amplitude hr hL χ χ
  suffices symbol q = d by change IsSymbol _ _ (symbol q); rw [this]; exact hd
  apply op_injective ha hd
  intro u v
  rw [← act Q hQ,← ed,← (eq u v).1]
  obtain ⟨c,hc⟩ := exists_cutoff n
  unfold kernelAction
  apply tendsto_nhds_unique (hQ c hc _)
  apply (hK c hc _).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  have e : cutoffKernel q c ε z = b z * cutoffKernel p c ε z := by
    unfold cutoffKernel inverseFourier
    change _ * (∫ ξ, _ * (b z * p (z.1,z.2,ξ) * c (ε • ξ)) ∂euclideanVolume n) = _
    rw [mul_left_comm (b z),← integral_const_mul (b z)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  change cutoffKernel p c ε z * (v z.1 * χ z.1 * (u z.2 * χ z.2)) =
    cutoffKernel q c ε z * (v z.1 * u z.2)
  rw [e]
  unfold b
  ring

private theorem first_term (p : Amp n) : remainder p 1 =
    symbol p - (fun z => p (z.1,z.1,z.2)) := by
  have h : indices n 1 = {0} := by
    ext α
    simp only [indices,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · intro ha
      funext i
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (ha.1 i))
    · rintro rfl
      simp [Bookkeeping.degree]
  have hz : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  funext z
  simp [remainder,h,term,hz,Bookkeeping.degree,partials]

private theorem local_partials {a b : Sym n} {z : Base n} (h : a =ᶠ[𝓝 z] b)
    (ds : List (Base n)) : partials ds a z = partials ds b z := by
  induction ds generalizing z with
  | nil => exact h.self_of_nhds
  | cons v ds ih =>
    have e : partials ds a =ᶠ[𝓝 z] partials ds b :=
      h.eventually_nhds.mono fun _ hw => ih hw
    exact congrArg (fun L : Base n →L[ℝ] ℂ => L v) e.fderiv_eq

/-- On the region where both cutoffs are one, the first term of amplitude reduction is the original symbol. -/
private theorem drop_order {a : Sym n} {K : Kernel U} (ha : IsSymbol U m a)
    (hk : IsSmoothingKernel K) (hK : IsAmplitudeKernel (left a) K) :
    IsSymbol U (m-1) a := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro C hu hc
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff hc hu
  let b := fun z : Base n => χ z.1 * χ z.2
  let q := scaleBase b (left a)
  have hb : ContDiff ℝ ∞ b :=
    (χ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  have hq : Supported (tsupport χ) (tsupport χ) m q := by
    apply scale_supported hb χ.hasCompactSupport χ.tsupport_subset _ (leftAmplitude ha)
    intro z hz
    change χ z.1 * χ z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hs := rapidly_localized hk hK χ hq (m-1)
  have hr := expansion χ.hasCompactSupport χ.hasCompactSupport hq 1 one_pos
  rw [Nat.cast_one,first_term] at hr
  have hd := symbol_sub hs hr le_rfl le_rfl
  rw [sub_sub_cancel] at hd
  intro α β
  obtain ⟨A,hA,e⟩ := hd.2.2 C (Set.subset_univ _) hc α β
  refine ⟨A,hA,fun x hx ξ => ?_⟩
  have he : a =ᶠ[𝓝 (x,ξ)] (fun z => q (z.1,z.1,z.2)) := by
    filter_upwards [continuous_fst.continuousAt.eventually (hχ x hx)] with w hw
    simp [q,scaleBase,b,xy,left,hw]
  unfold mixed
  rw [local_partials he]
  exact e x hx ξ

theorem uniqueSymbol : Expected.uniqueSymbol := by
  rintro n U K L m r a b ⟨ha,A,hA,hka⟩ ⟨hb,B,hB,hlb⟩ h
  have hk : IsSmoothingKernel (A-B) := by
    rw [show A-B = (K-L) - ((K-A)-(L-B)) by abel]
    exact smoothing_sub h (smoothing_sub hka hlb)
  have he : IsAmplitudeKernel (left (a-b)) (A-B) :=
    kernel_sub (leftAmplitude ha) (leftAmplitude hb) hA hB
  have step (j : ℕ) : IsSymbol U (max m r - j) (a-b) := by
    induction j with
    | zero => simpa using symbol_sub ha hb (le_max_left m r) (le_max_right m r)
    | succ j ih => rw [Nat.cast_succ,← sub_sub]; exact drop_order ih hk he
  intro s
  obtain ⟨j,hj⟩ := exists_nat_gt (max m r - s)
  have hh := step j
  refine ⟨hh.1,hh.2.1,?_⟩
  intro C hu hc α β
  obtain ⟨A,hA,e⟩ := hh.2.2 C hu hc α β
  refine ⟨A,hA,fun x hx ξ => (e x hx ξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ rho ξ from Real.one_le_sqrt.mpr (by simp)) (by linarith)) hA

namespace Families
open P102.U4 (SmoothFunctions smoothWordJet smoothFunctions_withSeminorms
  smoothSeminorm_le_iff partialWord coordinateVector)
abbrev SF (U : Opens (E n)) := SmoothFunctions ℂ U
abbrev Smooth (U : Opens (E n)) (f : Base n → ℂ) :=
  ContDiffOn ℝ ∞ f (kernelDomain U : Set _)
variable {f : Base n → ℂ}

def col (hf : Smooth U f) (y : E n) : SF U := by
  classical
  by_cases h : y ∈ U
  · exact (P102.U4.smoothFunctions_representation n ℂ U (fun x => f (x,y))
      (hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx => ⟨hx,h⟩))).exists.choose
  · exact 0

theorem col_eq (hf : Smooth U f) {x y : E n} (hx : x ∈ U) (hy : y ∈ U) :
    (col hf y).val x = f (x,y) := by
  unfold col
  rw [dite_eq_left hy]
  exact (P102.U4.smoothFunctions_representation n ℂ U (fun x => f (x,y))
    (hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx => ⟨hx,hy⟩))).exists.choose_spec hx

def dy (i : Fin n) (f : Base n → ℂ) (z : Base n) :=
  fderiv ℝ f z (0,axis i)

theorem dy_smooth (hf : Smooth U f) (i : Fin n) : Smooth U (dy i f) :=
  (hf.fderiv_of_isOpen (kernelDomain U).isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const

def xword (l : List (Fin n)) := l.map (fun i => (coordinateVector n i,(0 : E n)))

theorem word_col (hf : Smooth U f) (l : List (Fin n)) {x y : E n}
    (hx : x ∈ U) (hy : y ∈ U) :
    partialWord (col hf y).val l x = partials (xword l) f (x,y) := by
  induction l generalizing x with
  | nil => exact col_eq hf hx hy
  | cons i l ih =>
    have e : partialWord (col hf y).val l =ᶠ[𝓝 x] fun w => partials (xword l) f (w,y) :=
      Filter.Eventually.mono (U.isOpen.mem_nhds hx) fun _ hw => ih hw
    have d := ((smooth_partials (kernelDomain U).isOpen hf (xword l)).contDiffAt
      ((kernelDomain U).isOpen.mem_nhds (show (x,y) ∈ kernelDomain U from ⟨hx,hy⟩))).differentiableAt
        (by simp)
    change fderiv ℝ (partialWord (col hf y).val l) x _ = _
    rw [e.fderiv_eq]
    change (fderiv ℝ (partials (xword l) f ∘ fun w => (w,y)) x) _ = _
    rw [(d.hasFDerivAt.comp (f := fun w => (w,y)) x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv]
    rfl

theorem word_jet (K : Compacts (E n)) (hK : (K : Set (E n)) ⊆ U)
    {k : ℕ} (a : Fin k → Fin n) (g : SF U) (x : K) :
    smoothWordJet ℂ K hK a g x = partialWord g.val (List.ofFn a) x := by
  obtain ⟨v,hv,e⟩ := P102.U4.smoothFunctions_local_representative g x (hK x.property)
  change iteratedFDeriv ℝ k g.val x _ = _
  rw [(e.iteratedFDeriv ℝ k).eq_of_nhds,(P102.U4.partialWord_eventuallyEq e _).eq_of_nhds,
    P102.U4.partialWord_ofFn hv]

theorem word_dy (hf : Smooth U f) (l : List (Fin n)) (i : Fin n)
    {z : Base n} (hz : z ∈ kernelDomain U) :
    partials (xword l) (dy i f) z = fderiv ℝ (partials (xword l) f) z (0,axis i) := by
  have e := partials_perm (kernelDomain U).isOpen hf
    (show (xword l ++ [(0,axis i)]).Perm ([(0,axis i)] ++ xword l) from List.perm_append_comm) hz
  simp only [partials,List.foldr_append] at e
  exact e

def rem (hf : Smooth U f) (z w : Base n) : SF U :=
  ((‖w-z‖⁻¹ : ℝ) : ℂ) • (col hf w.2 - col hf z.2 -
    ∑ i : Fin n, ((w.2-z.2) i : ℂ) • col (dy_smooth hf i) z.2)

theorem uniform_linear {g : Base n → ℂ} (hg : Smooth U g)
    (K : Compacts (E n)) (hK : (K : Set (E n)) ⊆ U)
    {z : Base n} (hz : z ∈ kernelDomain U) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ x ∈ K,
      ‖g (x,w.2) - g (x,z.2) - fderiv ℝ g (x,z.2) (0,w.2-z.2)‖ ≤ ε * ‖w-z‖ := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hz.2)
  let B := Metric.closedBall z.2 r
  have hc := K.isCompact.prod (isCompact_closedBall z.2 r)
  have sub : (K : Set (E n)) ×ˢ B ⊆ kernelDomain U := Set.prod_mono hK hs
  have hu := hc.uniformContinuousOn_of_continuous
    (((hg.fderiv_of_isOpen (kernelDomain U).isOpen (m := ∞) (by simp)).continuousOn).mono sub)
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [continuous_snd.continuousAt.eventually
    (Metric.ball_mem_nhds z.2 (lt_min hr hd))] with w hw
  intro x hx
  let D := fderiv ℝ g (x,z.2)
  have ha : ∀ y ∈ Metric.ball z.2 (min r δ), (x,y) ∈ (K : Set (E n)) ×ˢ B :=
    fun y hy => ⟨hx,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy).le.trans (min_le_left _ _))⟩
  have hz' : z.2 ∈ Metric.ball z.2 (min r δ) := Metric.mem_ball_self (lt_min hr hd)
  have est := (convex_ball z.2 (min r δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y => g (x,y) - D (x,y))
    (f' := fun y => (fderiv ℝ g (x,y) - D).comp (ContinuousLinearMap.inr ℝ (E n) (E n)))
    (x := z.2) (y := w.2) (C := ε) (by
      intro y hy
      have d := (hg.contDiffAt ((kernelDomain U).isOpen.mem_nhds (sub (ha y hy)))).differentiableAt
        (by simp)
      exact ((d.hasFDerivAt.sub D.hasFDerivAt).comp y (hasFDerivAt_prodMk_right x y)).hasFDerivWithinAt)
    (by
      intro y hy
      have b := hδ (x,y) (ha y hy) (x,z.2) (ha _ hz') (by
        simp [Prod.dist_eq,(Metric.mem_ball.mp hy).trans_le (min_le_right _ _)])
      rw [dist_eq_norm] at b
      apply ContinuousLinearMap.opNorm_le_bound _ he.le
      intro v
      apply ((fderiv ℝ g (x,y) - D).le_opNorm (0,v)).trans
      simpa using mul_le_mul_of_nonneg_right b.le (norm_nonneg v)) hz' hw
  rw [sub_sub_sub_comm,← map_sub] at est
  simp only [Prod.mk_sub_mk,sub_self] at est
  exact est.trans (mul_le_mul_of_nonneg_left (show ‖w.2-z.2‖ ≤ ‖w-z‖ from le_max_right _ _) he.le)

theorem ev_linear (l : List (Fin n)) {x : E n} (hx : x ∈ U) :
    ∃ L : SF U →ₗ[ℂ] ℂ, ∀ g, L g = partialWord g.val l x := by
  let K : Compacts (E n) := ⟨{x},isCompact_singleton⟩
  let J := smoothWordJet ℂ K (Set.singleton_subset_iff.mpr hx) l.get
  let t : K := ⟨x,rfl⟩
  refine ⟨(ContinuousMap.evalCLM ℂ t).toLinearMap.comp J,fun g => ?_⟩
  change J g t = _
  unfold J
  rw [word_jet,List.ofFn_get]

theorem eval_rem (hf : Smooth U f) (P : SF U →L[ℂ] SF U) (l : List (Fin n))
    {z w : Base n} (hw : w.1 ∈ U) :
    partialWord (P (rem hf z w)).val l w.1 =
    (‖w-z‖⁻¹ : ℝ) • (partialWord (P (col hf w.2)).val l w.1 -
      partialWord (P (col hf z.2)).val l w.1 -
      ∑ i : Fin n, (w.2-z.2) i • partialWord (P (col (dy_smooth hf i) z.2)).val l w.1) := by
  obtain ⟨L,hL⟩ := ev_linear l hw
  simp only [← hL,rem,map_smul,map_sub,map_sum,Complex.real_smul,smul_eq_mul]

/-- The normalized Taylor remainder in the parameter tends to zero in each compact smooth seminorm. -/
theorem rem_small (hf : Smooth U f) {z : Base n} (hz : z ∈ kernelDomain U) :
    Tendsto (rem hf z) (𝓝 z) (𝓝 0) := by
  rw [smoothFunctions_withSeminorms.tendsto_nhds]
  rintro ⟨⟨K,hK⟩,m⟩ ε he
  have hh (k : ℕ) (a : Fin k → Fin n) :
      ∀ᶠ w in 𝓝 z, ∀ x ∈ K, ‖partialWord (rem hf z w).val (List.ofFn a) x‖ ≤ ε/2 := by
    let l := List.ofFn a
    let g := partials (xword l) f
    have hg : Smooth U g := smooth_partials (kernelDomain U).isOpen hf _
    filter_upwards [uniform_linear hg K hK hz (half_pos he),(kernelDomain U).isOpen.mem_nhds hz]
      with w est hw
    intro x hx
    obtain ⟨L,e⟩ := ev_linear l (hK hx)
    change ‖partialWord (rem hf z w).val l x‖ ≤ _
    rw [← e]
    simp only [rem,map_smul,map_sub,map_sum]
    simp only [e,word_col hf l (hK hx) hw.2,
      word_col hf l (hK hx) hz.2,word_col (dy_smooth hf _) l (hK hx) hz.2,
      word_dy hf l _ (show (x,z.2) ∈ kernelDomain U from ⟨hK hx,hz.2⟩)]
    have eq (D : Base n →L[ℝ] ℂ) (v : E n) :
        (∑ i, (v i : ℂ) • D (0,axis i)) = D (0,v) := by
      have h' : (∑ i, v i • axis i) = v := by
        simpa [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
          (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
      simp_rw [smul_eq_mul,← Complex.real_smul,← map_smul,← map_sum]
      congr 1
      ext <;> simp [Prod.fst_sum,Prod.snd_sum,h']
    rw [eq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (est x hx) (by positivity : 0 ≤ ‖w-z‖⁻¹)).trans
    by_cases h0 : ‖w-z‖ = 0
    · simp [h0,(half_pos he).le]
    · rw [mul_left_comm,inv_mul_cancel₀ h0,mul_one]
  filter_upwards [(Finset.range (m+1)).eventually_all.mpr
    (fun k _ => Filter.eventually_all.mpr (hh k))] with w hw
  rw [sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply (smoothSeminorm_le_iff K hK m _ _ (half_pos he).le).mpr
  intro k hk a x hx
  have h := hw k (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)) a x hx
  rw [← word_jet K hK a _ ⟨x,hx⟩] at h
  exact h

theorem eval_small {g : Base n → SF U} {z : Base n} (hz : z ∈ kernelDomain U)
    (hg : Tendsto g (𝓝 z) (𝓝 0)) (l : List (Fin n)) :
    Tendsto (fun w => partialWord (g w).val l w.1) (𝓝 z) (𝓝 0) := by
  obtain ⟨C,hC,hx,hU⟩ := exists_compact_between (isCompact_singleton (x := z.1))
    U.isOpen (Set.singleton_subset_iff.mpr hz.1)
  let K : Compacts (E n) := ⟨C,hC⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  have h := (smoothFunctions_withSeminorms.tendsto_nhds _ _).mp hg (⟨K,hU⟩,l.length) ε he
  filter_upwards [h,continuous_fst.continuousAt.eventually
    (isOpen_interior.mem_nhds (hx rfl))] with w hw hW
  rw [sub_zero] at hw
  rw [dist_zero_right]
  have H := (smoothSeminorm_le_iff K hU l.length (g w) _ (apply_nonneg _ _)).mp le_rfl
    l.length le_rfl l.get w.1 (interior_subset hW)
  have e := word_jet K hU l.get (g w) ⟨w.1,interior_subset hW⟩
  rw [List.ofFn_get] at e
  rw [← e]
  exact H.trans_lt hw

def field (P : SF U →L[ℂ] SF U) (hf : Smooth U f) (l : List (Fin n)) (z : Base n) :=
  partialWord (P (col hf z.2)).val l z.1

theorem word_smooth (g : SF U) (l : List (Fin n)) :
    ContDiffOn ℝ ∞ (partialWord g.val l) (U : Set _) := by
  induction l with
  | nil => exact g.property.1
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const

def next (P : SF U →L[ℂ] SF U) (hf : Smooth U f) (l : List (Fin n)) :
    Side n → Base n → ℂ
  | .inl i => field P hf (i::l)
  | .inr i => field P (dy_smooth hf i) l

/-- Apply the continuous operator to the parameter remainder before evaluating the output derivative at the moving point. -/
theorem field_deriv (P : SF U →L[ℂ] SF U) (hf : Smooth U f) (l : List (Fin n))
    {z : Base n} (hz : z ∈ kernelDomain U) :
    HasFDerivAt (field P hf l) (assemble (fun i => next P hf l i z)) z := by
  let X := fun (g : SF U) (w : Base n) => partialWord g.val l w.1
  have d (g : SF U) : DifferentiableAt ℝ (X g) z :=
    (((word_smooth g l).contDiffAt (U.isOpen.mem_nhds hz.1)).differentiableAt
      (by simp)).comp z differentiableAt_fst
  let g := P (col hf z.2)
  let G := fun i => P (col (dy_smooth hf i) z.2)
  let c := fun i : Fin n => coordForm (Sum.inr i)
  let Y := fun i w => c i (w-z) • X (G i) w
  let R := field P hf l - X g - ∑ i, Y i
  have hR : HasFDerivAt R (0 : Base n →L[ℝ] ℂ) z := by
    have a := P.continuous.continuousAt.tendsto.comp (rem_small hf hz)
    rw [map_zero] at a
    have b := eval_small hz a l
    have h0 : R z = 0 := by simp [R,Y,g,X,field]
    rw [hasFDerivAt_iff_tendsto]
    have bn := b.norm
    rw [norm_zero] at bn
    apply bn.congr'
    filter_upwards [(kernelDomain U).isOpen.mem_nhds hz] with w hw
    simp only [Function.comp_apply,eval_rem hf P l (w := w) hw.1,h0,zero_apply,
      sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖w-z‖⁻¹)]
    simp only [R,Pi.sub_apply,Finset.sum_apply,Y,c,X,field,g,G,coordForm]
    rfl
  have hY (i : Fin n) : HasFDerivAt (Y i) ((c i).smulRight (X (G i) z)) z := by
    have a : HasFDerivAt (fun w => c i (w-z)) (c i) z := by
      simpa [map_sub] using (c i).hasFDerivAt.sub_const (c i z) (x := z)
    simpa only [sub_self,map_zero,zero_smul,zero_add] using! a.smul (d (G i)).hasFDerivAt
  have h := (hR.add (HasFDerivAt.sum (u := Finset.univ) (fun i _ => hY i))).add
    (d g).hasFDerivAt
  rw [show R + (∑ i, Y i) + X g = field P hf l by unfold R; abel,zero_add] at h
  convert h using 1
  rw [← assemble_eq (T := (∑ i, (c i).smulRight (X (G i) z)) + fderiv ℝ (X g) z)]
  congr 1
  funext i
  have ex : fderiv ℝ (X g) z = (fderiv ℝ (partialWord g.val l) z.1).comp
      (ContinuousLinearMap.fst ℝ _ _) :=
    ((((word_smooth g l).contDiffAt (U.isOpen.mem_nhds hz.1)).differentiableAt
      (by simp)).hasFDerivAt.comp (f := Prod.fst) z hasFDerivAt_fst).fderiv
  rw [ex]
  cases i with
  | inl i =>
    simp [c,unitDir,coordForm,next,field,g,partialWord,
      coordinateVector,axis,EuclideanSpace.basisFun_apply]
  | inr i =>
    simp [c,unitDir,coordForm,next,field,G,X,axis]

theorem field_smooth (P : SF U →L[ℂ] SF U) (hf : Smooth U f) (l : List (Fin n)) :
    Smooth U (field P hf l) := by
  apply contDiffOn_infty.mpr
  intro j
  induction j generalizing f l with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun z hz => (field_deriv P hf l hz).continuousAt.continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (kernelDomain U).isOpen]
    refine ⟨fun z hz => (field_deriv P hf l hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have d (i : Side n) : ContDiffOn ℝ j
        (fun z => insertDir i (next P hf l i z)) (kernelDomain U : Set _) := by
      apply (insertDir i).contDiff.comp_contDiffOn
      cases i with
      | inl i => exact ih hf (i::l)
      | inr i => exact ih (dy_smooth hf i) l
    exact (ContDiffOn.sum (s := Finset.univ) (fun i _ => d i)).congr
      (fun z hz => (field_deriv P hf l hz).fderiv)

end Families
open Families ProperAction

variable {f : Base n → ℂ}

def smoothKernel (U : Opens (E n)) (f : Base n → ℂ) : Kernel U :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
    ((volume : Measure (E n)).prod volume) f

theorem smoothKernel_apply (hf : Smooth U f) (φ : KernelTest U) :
    smoothKernel U f φ = kernelPairing f φ := by
  unfold smoothKernel
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    (hf.continuousOn.locallyIntegrableOn (kernelDomain U).isOpen.measurableSet)]
  exact integral_congr_ae (.of_forall fun z => mul_comm (φ z) (f z))

theorem smooth_swap (hf : Smooth U f) : Smooth U (f ∘ Prod.swap) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ h => ⟨h.2,h.1⟩

theorem action_swap (hf : Smooth U f) (u v : TestSpace U) :
    kernelAction (smoothKernel U (f ∘ Prod.swap)) u v = kernelAction (smoothKernel U f) v u := by
  unfold kernelAction
  rw [smoothKernel_apply (smooth_swap hf),smoothKernel_apply hf]
  unfold kernelPairing euclideanVolume
  rw [← integral_prod_swap (fun z => f z * kernelTensor u v z)]
  apply integral_congr_ae
  filter_upwards with z
  change f z.swap * (v z.1 * u z.2) = f z.swap * (u z.2 * v z.1)
  rw [mul_comm (v _)]

open private tested from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction in
theorem action_columns (hf : Smooth U f) (u v : TestSpace U) :
    kernelAction (smoothKernel U f) u v =
      ∫ y, testPairing (col hf y).val v * u y := by
  unfold kernelAction
  rw [smoothKernel_apply hf]
  unfold kernelPairing euclideanVolume
  have hi := tested hf (kernelTensor v u)
  unfold euclideanVolume at hi
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  unfold testPairing euclideanVolume
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  change f (x,y) * (v x * u y) = (col hf y).val x * v x * u y
  by_cases hu : u y = 0
  · simp [hu]
  by_cases hv : v x = 0
  · simp [hv]
  rw [col_eq hf (v.tsupport_subset (subset_tsupport _ hv)) (u.tsupport_subset (subset_tsupport _ hu)),mul_assoc]

theorem action_field (hf : Smooth U f) (P : SF U →L[ℂ] SF U) (S : TestSpace U →L[ℂ] TestSpace U)
    (e : ∀ g : SF U, ∀ v : TestSpace U, testPairing (P g).val v = testPairing g.val (S v))
    (u v : TestSpace U) :
    kernelAction (smoothKernel U (field P hf [])) u v = kernelAction (smoothKernel U f) u (S v) := by
  rw [action_columns (field_smooth P hf []),action_columns hf]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hu : u y = 0
  · simp [hu]
  congr 1
  rw [← e]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hv : v x = 0
  · simp [hv]
  rw [col_eq _ (v.tsupport_subset (subset_tsupport _ hv)) (u.tsupport_subset (subset_tsupport _ hu))]
  rfl

private theorem bump_test {V : Set (E n)} (hv : IsOpen V) (hu : V ⊆ U)
    {x : E n} (hx : x ∈ V) :
    ∃ v : TestSpace U, tsupport v ⊆ V ∧ v x = 1 ∧
      ∀ y, ∃ r : ℝ, 0 ≤ r ∧ v y = r := by
  obtain ⟨K,hk,hs,hvK⟩ := exists_compact_between (isCompact_singleton (x := x))
    hv (Set.singleton_subset_iff.mpr hx)
  obtain ⟨c,hc,hr,he,eq⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior isClosed_singleton hs
  have ht : tsupport (fun x => (c x : ℂ)) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro z hz
    apply interior_subset
    rw [← he]
    exact fun h => hz (by simp [h])
  exact ⟨⟨_,Complex.ofRealCLM.contDiff.comp hc,hk.of_isClosed_subset (isClosed_tsupport _) ht,
      ht.trans (hvK.trans hu)⟩,ht.trans hvK,by change (c x : ℂ) = 1; simp [(eq x).mp rfl],
    fun y => ⟨c y,(hr ⟨y,rfl⟩).1,rfl⟩⟩

/-- Rotate the kernel to have positive real part near a proposed nonzero value and test with two nonnegative bumps. -/
private theorem tensor_detect (hf : Smooth U f) {V W : Set (E n)}
    (hv : IsOpen V) (hw : IsOpen W) (hvu : V ⊆ U) (hwu : W ⊆ U)
    (h : ∀ u v : TestSpace U, tsupport v ⊆ V → tsupport u ⊆ W →
      kernelAction (smoothKernel U f) u v = 0) :
    ∀ z ∈ V ×ˢ W, f z = 0 := by
  intro z hz
  by_contra hn
  let c := starRingEnd ℂ (f z)
  have pos : 0 < (c * f z).re := by
    unfold c
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  have hc : ContinuousAt (fun w => (c * f w).re) z :=
    Complex.continuous_re.continuousAt.comp (f := fun w => c * f w) ((continuousAt_const (y := c)).mul (hf.continuousOn.continuousAt
      ((kernelDomain U).isOpen.mem_nhds ⟨hvu hz.1,hwu hz.2⟩)))
  obtain ⟨A,ha,B,hb,hs⟩ := mem_nhds_prod_iff.mp
    (inter_mem ((hv.prod hw).mem_nhds hz) (hc (isOpen_Ioi.mem_nhds pos)))
  obtain ⟨A',ha',oa,za⟩ := mem_nhds_iff.mp ha
  obtain ⟨B',hb',ob,zb⟩ := mem_nhds_iff.mp hb
  have av : A' ⊆ V := fun x hx => (hs (show (x,z.2) ∈ A ×ˢ B from ⟨ha' hx,hb' zb⟩)).1.1
  have bw : B' ⊆ W := fun y hy => (hs (show (z.1,y) ∈ A ×ˢ B from ⟨ha' za,hb' hy⟩)).1.2
  obtain ⟨v,sv,ev,pv⟩ := bump_test oa (av.trans hvu) za
  obtain ⟨u,su,eu,pu⟩ := bump_test ob (bw.trans hwu) zb
  let φ := kernelTensor v u
  let F := fun w => c * (f w * φ w)
  have cont : Continuous F := by
    apply continuous_const.mul
    rw [continuous_iff_continuousAt]
    intro w
    by_cases a : w ∈ tsupport φ
    · exact (hf.continuousOn.continuousAt ((kernelDomain U).isOpen.mem_nhds
        (φ.tsupport_subset a))).mul φ.continuous.continuousAt
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds a] with t ht
    simp [image_eq_zero_of_notMem_tsupport ht]
  have int : Integrable F ((volume : Measure (E n)).prod volume) := by
    apply cont.integrable_of_hasCompactSupport
    exact φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mul_subset_right.trans tsupport_mul_subset_right)
  have nonneg : 0 ≤ fun w => (F w).re := by
    intro w
    by_cases a : w ∈ tsupport φ
    · obtain ⟨ax,by'⟩ := tensor_support u v a
      have p : 0 < (c * f w).re := (hs (show w ∈ A ×ˢ B from ⟨ha' (sv ax),hb' (su by')⟩)).2
      obtain ⟨r,hr,er⟩ := pv w.1
      obtain ⟨s,hs',es⟩ := pu w.2
      change 0 ≤ (c * (f w * (v w.1 * u w.2))).re
      rw [er,es,← Complex.ofReal_mul,← mul_assoc,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero]
      exact mul_nonneg p.le (mul_nonneg hr hs')
    · simp [F,image_eq_zero_of_notMem_tsupport a]
  have pz : (F z).re ≠ 0 := by
    change (c * (f z * (v z.1 * u z.2))).re ≠ 0
    simpa [ev,eu] using pos.ne'
  have hp := integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp cont) int.re nonneg pz
  have eq := h u v (sv.trans av) (su.trans bw)
  unfold kernelAction at eq
  rw [smoothKernel_apply hf] at eq
  have ef : (∫ w, F w ∂(volume : Measure (E n)).prod volume) = 0 :=
    (integral_const_mul c _).trans (by rw [show (∫ w, f w * φ w ∂(volume : Measure (E n)).prod volume) = 0 from eq,mul_zero])
  exact hp.ne' ((integral_re int).trans (by rw [ef]; rfl))

private theorem support_exclude (hf : Smooth U f) {V W : Set (E n)}
    (hv : IsOpen V) (hw : IsOpen W) (hvu : V ⊆ U) (hwu : W ⊆ U)
    (h : ∀ u v : TestSpace U, tsupport v ⊆ V → tsupport u ⊆ W →
      kernelAction (smoothKernel U f) u v = 0) {z : Base n}
    (hz : z ∈ kernelSupport (smoothKernel U f)) (hzw : z ∈ V ×ˢ W) : False := by
  apply hz.2
  refine ⟨V ×ˢ W,⟨hv.prod hw,Set.prod_mono hvu hwu,?_⟩,hzw⟩
  intro φ hφ
  rw [smoothKernel_apply hf]
  apply integral_eq_zero_of_ae
  filter_upwards with w
  by_cases a : w ∈ tsupport φ
  · simp [tensor_detect hf hv hw hvu hwu h w (hφ a)]
  · simp [image_eq_zero_of_notMem_tsupport a]

private def Step (T : TestSpace U →L[ℂ] TestSpace U) :=
  ∀ C : Set (E n), C ⊆ U → IsCompact C →
    ∃ D : Set (E n), D ⊆ U ∧ IsCompact D ∧
      ∀ u : TestSpace U, tsupport u ⊆ C → tsupport (T u) ⊆ D

private theorem step_comp {S T : TestSpace U →L[ℂ] TestSpace U}
    (hs : Step S) (ht : Step T) : Step (S.comp T) := by
  intro C hu hc
  obtain ⟨D,hd,hD,e⟩ := ht C hu hc
  obtain ⟨F,hf,hF,a⟩ := hs D hd hD
  exact ⟨F,hf,hF,fun u h => a _ (e u h)⟩

private theorem pair_zero {v u : TestSpace U} {D : Set (E n)}
    (hv : tsupport v ⊆ D) (hu : tsupport u ⊆ (U : Set _) \ D) :
    testPairing v u = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases h : x ∈ tsupport u
  · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport v from fun a => (hu h).2 (hv a)),zero_mul]; rfl
  · simp [image_eq_zero_of_notMem_tsupport h]

/-- Compose support bounds on compact test steps in each direction, then detect the kernel support by rectangles. -/
private theorem proper_of_steps (hf : Smooth U f) {S T : TestSpace U →L[ℂ] TestSpace U}
    (hs : Step S) (ht : Step T)
    (es : ∀ u v, kernelAction (smoothKernel U f) u v = testPairing (S v) u)
    (et : ∀ u v, kernelAction (smoothKernel U f) u v = testPairing (T u) v) :
    ProperlySupported (smoothKernel U f) := by
  intro C hu hc
  obtain ⟨X,hX,hcx,hxu⟩ := exists_compact_between hc U.isOpen hu
  have h : interior X ⊆ U := interior_subset.trans hxu
  constructor
  · obtain ⟨D,hd,hD,e⟩ := hs _ hxu hX
    have eq : kernelSupport (smoothKernel U f) ∩ Prod.fst ⁻¹' C =
        kernelSupport (smoothKernel U f) ∩ C ×ˢ D := by
      ext z
      refine ⟨fun a => ⟨a.1,a.2,?_⟩,fun a => ⟨a.1,a.2.1⟩⟩
      by_contra hn
      exact support_exclude hf isOpen_interior (U.isOpen.sdiff hD.isClosed) h Set.sdiff_subset
        (fun u v hv hu' => (es u v).trans (pair_zero (e v (hv.trans interior_subset)) hu'))
        a.1 ⟨hcx a.2,a.1.1.2,hn⟩
    rw [eq]
    exact compact_support_piece (hc.prod hD) (Set.prod_mono hu hd)
  · obtain ⟨D,hd,hD,e⟩ := ht _ hxu hX
    have eq : kernelSupport (smoothKernel U f) ∩ Prod.snd ⁻¹' C =
        kernelSupport (smoothKernel U f) ∩ D ×ˢ C := by
      ext z
      refine ⟨fun a => ⟨a.1,?_,a.2⟩,fun a => ⟨a.1,a.2.2⟩⟩
      by_contra hn
      exact support_exclude hf (U.isOpen.sdiff hD.isClosed) isOpen_interior Set.sdiff_subset h
        (fun u v hv hu' => (et u v).trans (pair_zero (e u (hu'.trans interior_subset)) hv))
        a.1 ⟨⟨a.1.1.1,hn⟩,hcx a.2⟩
    rw [eq]
    exact compact_support_piece (hD.prod hc) (Set.prod_mono hd hu)

theorem ideal : Expected.ideal := by
  intro n U K R m hk hr hinf
  obtain ⟨P,Q,T,S,hT,hS,eP,eQ,_⟩ := actions hk
  obtain ⟨M,N,V,W,hV,hW,_,_,_⟩ := actions (K := R) (m := 0) ⟨hinf 0,hr⟩
  obtain ⟨r,hd,eq⟩ := smoothing.mp hinf
  have er : R = smoothKernel U r :=
    ContinuousLinearMap.ext fun φ => (eq φ).trans (smoothKernel_apply hd φ).symm
  let a := field P hd []
  let b := field Q (smooth_swap hd) [] ∘ Prod.swap
  have ha : Smooth U a := field_smooth P hd []
  have hb : Smooth U b := smooth_swap (field_smooth Q (smooth_swap hd) [])
  have ea (u v : TestSpace U) : kernelAction (smoothKernel U a) u v = kernelAction R u (S v) := by
    rw [er]
    exact action_field hd P S eP u v
  have eb (u v : TestSpace U) : kernelAction (smoothKernel U b) u v = kernelAction R (T u) v := by
    rw [er]
    exact (action_swap (field_smooth Q (smooth_swap hd) []) u v).trans
      ((action_field (smooth_swap hd) Q T eQ v u).trans (action_swap hd v (T u)))
  have sym (u v : TestSpace U) : testPairing u v = testPairing v u :=
    integral_congr_ae (.of_forall fun x => mul_comm (u x) (v x))
  have pa (u v : TestSpace U) : kernelAction (smoothKernel U a) u v = kernelAction K (V u) v :=
    (ea u v).trans (((hV.1 u (S v)).trans (sym _ _)).trans (hS.1 v (V u)).symm)
  have pb (u v : TestSpace U) : kernelAction (smoothKernel U b) u v = kernelAction K u (W v) :=
    (eb u v).trans (((hW.1 v (T u)).trans (sym _ _)).trans (hT.1 u (W v)).symm)
  refine ⟨smoothKernel U a,smoothKernel U b,⟨M,V,hV,pa⟩,⟨P,T,hT,eb⟩,?_,
    psi_of_smooth ⟨a,ha,smoothKernel_apply ha⟩,?_,psi_of_smooth ⟨b,hb,smoothKernel_apply hb⟩⟩
  · exact proper_of_steps ha (step_comp hW.2.2 hS.2.2) (step_comp hT.2.2 hV.2.2)
      (fun u v => (ea u v).trans (hW.1 (S v) u)) (fun u v => (pa u v).trans (hT.1 (V u) v))
  · exact proper_of_steps hb (step_comp hS.2.2 hW.2.2) (step_comp hV.2.2 hT.2.2)
      (fun u v => (pb u v).trans (hS.1 (W v) u)) (fun u v => (eb u v).trans (hV.1 (T u) v))

end JointExpansions.AN19.ProperCalculus
