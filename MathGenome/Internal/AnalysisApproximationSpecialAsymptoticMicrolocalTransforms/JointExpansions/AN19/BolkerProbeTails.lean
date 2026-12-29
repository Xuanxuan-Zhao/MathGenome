import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerProbeTails
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerProbeCritical
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Bolker.PrincipalDensity.ProbeTails
open FioLimits Conversion
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open private jets jets.common from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
section Reduction
variable {l n N M r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
variable (P : Patch Y X N) (Q : Patch Y X M)

open Classical
def angle (q : Space l n N) := P.Ω.indicator P.φ q

lemma angle_meas : Measurable (angle P) :=
  P.rep.2.1.1.2.1.continuousOn.measurable_piecewise continuous_zero.continuousOn
    P.rep.2.1.1.1.1.measurableSet

def factor (χ : E N → ℂ) (ε R : ℝ) (q : Space l n N) :=
  Complex.exp (Complex.I * ↑(R * angle P q)) *
    (rayAmplitude P R q * χ (ε • R • q.2))

def weight (R : ℝ) :=
  phaseFactor (l+n) N * ↑(R ^ ((N : ℝ) + phaseOrder (l+n) N P.order))

lemma cut_scale (χ : E N → ℂ) (ε : ℝ) {R : ℝ} (hr : 0 < R) (b : E l × E n) :
    cut P χ ε b = weight P R * ∫ t, factor P χ ε R (b,t) := by
  let φ := if N = 0 then fun _ => 0 else P.φ
  let G := fun t => Complex.exp (Complex.I * (φ (b,t) : ℂ)) *
    (P.a (b,t) * χ (ε • t))
  have eq : (∫ t, G t) = (R^N : ℝ) • ∫ t, G (R • t) := by
    simpa [smul_inv_smul₀ hr.ne', E] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
        (fun t => G (R • t)) hr.le
  change phaseFactor (Module.finrank ℝ (E l × E n)) N * (∫ t, G t) = _
  rw [eq, Complex.real_smul, weight, Real.rpow_add hr, Real.rpow_natCast,
    Complex.ofReal_mul, mul_assoc, mul_assoc]
  simp only [Module.finrank_prod, E, finrank_euclideanSpace_fin]
  congr 2
  rw [← integral_const_mul]
  apply integral_congr_ae
  have ha : ∀ᵐ t : E N, N = 0 ∨ t ≠ 0 := by
    by_cases hn : N = 0
    · simp [hn]
    have : NeZero N := ⟨hn⟩
    simp [hn,ae_iff]
  filter_upwards [ha] with t ht
  by_cases h : P.a (b,R • t) = 0
  · simp [G,factor,rayAmplitude,h]
  have hp : φ (b,R • t) = R * angle P (b,t) := by
    by_cases hn : N = 0
    · have ho : (b,t) ∉ P.Ω := by
        intro ho
        apply (P.rep.2.1.1.1.2 _ ho).1
        subst N
        exact Subsingleton.elim _ _
      simp [φ,hn,angle,ho]
    have ho := supportCone P (smul_ne_zero hr.ne' (ht.resolve_left hn)) h
    have hu : (b,t) ∈ P.Ω := by
      simpa [inv_smul_smul₀ hr.ne'] using
        (P.rep.2.1.1.1.2 _ ho).2 R⁻¹ (inv_pos.mpr hr)
    simp [φ,hn,angle,hu,P.rep.2.1.1.2.2 (b,t) hu R hr]
  simp only [G,hp,factor,rayAmplitude,Complex.real_smul,Real.rpow_neg hr.le,
    Complex.ofReal_inv]
  have hne : (↑(R ^ phaseOrder (l+n) N P.order) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  field_simp

lemma continuous_ray (R : ℝ) : Continuous (rayAmplitude P R) := by
  have ha : Continuous P.a := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    by_cases h : q.1 ∈ rectangle Y X
    · exact P.rep.2.2.2.1.1.1.continuousOn.continuousAt
        (((rectangle Y X).isOpen.prod isOpen_univ).mem_nhds ⟨h,trivial⟩)
    obtain ⟨A,B,_,hA,_,hB,hs⟩ := P.properSupport
    have hn : q ∉ tsupport P.a := fun ht => h (Set.prod_mono hA hB (hs ht).1)
    apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with p hp
    exact (image_eq_zero_of_notMem_tsupport hp).symm
  unfold rayAmplitude
  fun_prop

lemma factor_meas {χ : E N → ℂ} (hc : FrequencyCutoff χ) (ε R : ℝ) :
    Measurable (factor P χ ε R) := by
  have := angle_meas P
  have ha := (continuous_ray P R).measurable
  have hχ := hc.1.continuous.measurable
  unfold factor
  fun_prop

lemma norm_factor {χ : E N → ℂ} (hc : FrequencyCutoff χ) (ε R : ℝ) :
    Continuous (fun q => ‖factor P χ ε R q‖) := by
  simp only [factor,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul]
  have := continuous_ray P R
  have hχ := hc.1.continuous
  fun_prop

lemma factor_support {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) :
    ∃ A : Set (E l), ∃ B : Set (E N), IsCompact A ∧ IsCompact B ∧
      ∀ q, factor P χ ε R q ≠ 0 → q.1.1 ∈ A ∧ q.2 ∈ B := by
  obtain ⟨A,D,hA,_,_,_,hs⟩ := P.properSupport
  have hb : HasCompactSupport (fun t => χ ((ε*R) • t)) :=
    hc.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 _ (mul_pos he hr).ne'))
  refine ⟨A,_,hA,hb.isCompact,fun q h => ?_⟩
  constructor
  · apply (show P.a (q.1,R • q.2) ≠ 0 → q.1.1 ∈ A from
      fun ha => (hs (subset_tsupport _ ha)).1.1)
    intro ha
    simp [factor,rayAmplitude,ha] at h
  · apply subset_tsupport
    change χ ((ε*R) • q.2) ≠ 0
    rw [mul_smul]
    intro hχ
    simp [factor,hχ] at h

def product (χ : E N → ℂ) (ψ : E M → ℂ) (ε R : ℝ) (x : E n) (v : TestSpace X)
    (w : Cross l n N M) :=
  star (factor P χ ε R (firstArg x w)) * (factor Q ψ ε R (secondArg w) * v w.2.1)

lemma product_integrable {χ : E N → ℂ} {ψ : E M → ℂ} (hc : FrequencyCutoff χ)
    (hd : FrequencyCutoff ψ) {ε R : ℝ} (he : 0 < ε) (hr : 0 < R)
    (x : E n) (v : TestSpace X) : Integrable (product P Q χ ψ ε R x v) := by
  have hf : Continuous (firstArg (l := l) (N := N) (M := M) x) := by
    unfold firstArg
    fun_prop
  have hg : Continuous (secondArg (l := l) (n := n) (N := N) (M := M)) := by
    unfold secondArg
    fun_prop
  have hv := v.contDiff.continuous
  have hm : Measurable (product P Q χ ψ ε R x v) :=
    ((continuous_star.measurable).comp ((factor_meas P hc ε R).comp hf.measurable)).mul
      (((factor_meas Q hd ε R).comp hg.measurable).mul
        (hv.measurable.comp (measurable_fst.comp measurable_snd)))
  have hnorm : Continuous (fun w => ‖product P Q χ ψ ε R x v w‖) := by
    simp only [product,norm_mul,norm_star]
    exact ((norm_factor P hc ε R).comp hf).mul (((norm_factor Q hd ε R).comp hg).mul
      (hv.norm.comp (continuous_fst.comp continuous_snd)))
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  apply hnorm.integrable_of_hasCompactSupport
  obtain ⟨A,B,hA,hB,hs⟩ := factor_support P hc he hr
  obtain ⟨_,D,_,hD,ht⟩ := factor_support Q hd he hr
  apply HasCompactSupport.of_support_subset_isCompact
    ((hA.prod hB).prod (v.hasCompactSupport.isCompact.prod hD))
  intro w hw
  change ‖product P Q χ ψ ε R x v w‖ ≠ 0 at hw
  have h := mul_ne_zero_iff.mp (norm_ne_zero_iff.mp hw)
  have hp := hs _ (star_ne_zero.mp h.1)
  have hq := mul_ne_zero_iff.mp h.2
  exact ⟨hp,subset_tsupport _ hq.2,(ht _ hq.1).2⟩

lemma normal_scale {χ : E N → ℂ} {ψ : E M → ℂ} (hc : FrequencyCutoff χ)
    (hd : FrequencyCutoff ψ) {ε R : ℝ} (he : 0 < ε) (hr : 0 < R)
    (x : E n) (v : TestSpace X) :
    cutNormal P Q χ ψ ε v x = star (weight P R) * weight Q R *
      ∫ w, product P Q χ ψ ε R x v w := by
  have hi := product_integrable P Q hc hd he hr x v
  rw [Measure.volume_eq_prod] at hi
  have hj := hi.integral_prod_left
  rw [Measure.volume_eq_prod (E l) (E N)] at hj
  rw [cutNormal,Measure.volume_eq_prod,integral_prod _ hi,Measure.volume_eq_prod (E l) (E N),
    integral_prod _ hj,← integral_const_mul]
  apply integral_congr_ae
  have ha := hi.prod_right_ae
  rw [Measure.volume_eq_prod (E l) (E N)] at ha
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with y hy
  rw [cut_scale P χ ε hr,star_mul,Complex.star_def,← integral_conj,
    mul_assoc,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy] with t ht
  rw [Measure.volume_eq_prod] at ht
  rw [Measure.volume_eq_prod (E n) (E M),integral_prod _ ht,cutOutput,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  simp only [product,firstArg,secondArg,integral_const_mul,integral_mul_const,
    cut_scale Q ψ ε hr,Complex.star_def]
  ring

def leading (l n N M : ℕ) (R : ℝ) : ℂ :=
  star (phaseFactor (l+n) N) * phaseFactor (l+n) M *
    ↑(R ^ (((2*n+N+M : ℕ) : ℝ) / 2))

lemma weights {m R : ℝ} (hp : P.order = m) (hq : Q.order = m) (hr : 0 < R) :
    (↑(R ^ (-(2*m + ((l : ℝ)-n)/2))) : ℂ) * (star (weight P R) * weight Q R) =
      leading l n N M R := by
  have e : (((2*n+N+M : ℕ) : ℝ) / 2) =
      -(2*m + ((l : ℝ)-n)/2) + ((N : ℝ) + phaseOrder (l+n) N P.order) +
        ((M : ℝ) + phaseOrder (l+n) M Q.order) := by
    rw [hp,hq]
    unfold phaseOrder
    push_cast
    ring
  simp only [weight,leading,e,Real.rpow_add hr,Complex.ofReal_mul,star_mul,
    Complex.star_def,Complex.conj_ofReal]
  ring

lemma cutoff_on_compact {T : Type} [TopologicalSpace T] {K : Set T}
    (hk : IsCompact K) {f : T → E N} (hf : Continuous f)
    {χ : E N → ℂ} (hc : FrequencyCutoff χ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ K, χ (ε • f w) = 1 := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hc.2.2
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  have ht : Tendsto (fun ε : ℝ => ‖ε‖ * B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Continuous (fun ε : ℝ => ‖ε‖ * B) by fun_prop |>.tendsto 0)
      (s := Set.Ioi (0 : ℝ)))
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with ε he w hw
  apply h
  rw [dist_zero_right,norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hB w hw) (norm_nonneg _)) he

lemma phase_identity (z : E n × E n) (w : Cross l n N M)
    (hp : firstArg z.1 w ∈ P.Ω) (hq : secondArg w ∈ Q.Ω)
    (R : ℝ) :
    star (wave (R • z.2) z.1) *
      star (Complex.exp (Complex.I * ↑(R * angle P (firstArg z.1 w)))) *
      Complex.exp (Complex.I * ↑(R * angle Q (secondArg w))) *
      wave (R • z.2) w.2.1 =
    Complex.exp (Complex.I * ↑(R * crossPhase P Q z w)) := by
  simp only [wave,dot,angle,Set.indicator_of_mem hp,Set.indicator_of_mem hq,
    crossPhase,object,InnerProductSpace.toDual_apply_apply,inner_sub_right,
    real_inner_smul_right,Complex.star_def,← Complex.exp_conj,← Complex.exp_add,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  rw [real_inner_comm z.2 w.2.1,real_inner_comm z.2 z.1]
  congr 1
  ring

def remainder (χ : E N → ℂ) (ψ : E M → ℂ) (z : E n × E n)
    (u : TestSpace X) (β : Cross l n N M → ℝ) (p : ℝ × ℝ) : ℂ :=
  leading l n N M p.1 * star (wave (p.1 • z.2) z.1) *
    ∫ w, (1 - (β w : ℂ)) *
      product P Q χ ψ p.2 p.1 z.1 (modulate u (p.1 • z.2)) w

variable (F : Family Y X r) (i j : Fin r) (z : E n × E n)
    (u : TestSpace X) {β : Cross l n (F.N i) (F.N j) → ℝ}
    {χ : E (F.N i) → ℂ} {ψ : E (F.N j) → ℂ}

lemma core_window (hb : Window F i j z β) (hc : FrequencyCutoff χ)
    (hd : FrequencyCutoff ψ) (R : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    core (F.P i) (F.P j) z u β R =
      leading l n (F.N i) (F.N j) R * star (wave (R • z.2) z.1) *
      ∫ w, (β w : ℂ) *
        product (F.P i) (F.P j) χ ψ ε R z.1 (modulate u (R • z.2)) w := by
  have hk := hb.2.1.isCompact
  filter_upwards [cutoff_on_compact hk
    (f := fun w => R • w.1.2) (by fun_prop) hc,
    cutoff_on_compact hk (f := fun w => R • w.2.2) (by fun_prop) hd] with ε hχ hψ
  rw [mul_assoc,← integral_const_mul,core,leading]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ tsupport β
  · obtain ⟨hp,hq⟩ := hb.2.2.1 w hw
    rw [← phase_identity _ _ z w hp hq R]
    have hv : modulate u (R • z.2) w.2.1 = wave (R • z.2) w.2.1 * u w.2.1 := rfl
    simp only [product,factor,hv,show (firstArg z.1 w).2 = w.1.2 from rfl,
      show (secondArg w).2 = w.2.2 from rfl,hχ w hw,hψ w hw,mul_one,star_mul]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hw]

lemma pair_remainder {C : Set (Rel l n)} {m : ℝ} (h : Hyp F C m)
    (hb : Window F i j z β) (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ) :
    ∀ᶠ p : ℝ × ℝ in atTop.curry (𝓝[>] 0),
      (p.1 ^ (-(2*m + ((l : ℝ)-n)/2)) : ℝ) • (star (wave (p.1 • z.2) z.1) *
        cutNormal (F.P i) (F.P j) χ ψ p.2 (modulate u (p.1 • z.2)) z.1) -
      core (F.P i) (F.P j) z u β p.1 =
      remainder (F.P i) (F.P j) χ ψ z u β p := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
  filter_upwards [core_window F i j z u hb hc hd R, self_mem_nhdsWithin] with ε hw he
  change 0 < ε at he
  let g := product (F.P i) (F.P j) χ ψ ε R z.1 (modulate u (R • z.2))
  have hi : Integrable g := product_integrable _ _ hc hd he hr _ _
  obtain ⟨B,hB⟩ := hb.2.1.isCompact.exists_bound_of_continuousOn hb.1.continuous.continuousOn
  have hj : Integrable (fun w => (β w : ℂ) * g w) := by
    refine hi.bdd_mul (c := max B 0)
      (Complex.continuous_ofReal.comp hb.1.continuous).aestronglyMeasurable ?_
    filter_upwards with w
    change ‖(β w : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    by_cases h' : w ∈ tsupport β
    · exact (hB w h').trans (le_max_left _ _)
    simp [image_eq_zero_of_notMem_tsupport h']
  have eq : (∫ w, (1 - (β w : ℂ)) * g w) = (∫ w, g w) - ∫ w, (β w : ℂ) * g w := by
    simp only [sub_mul,one_mul,integral_sub hi hj]
  simp only [remainder,hw,normal_scale _ _ hc hd he hr,Complex.real_smul]
  rw [eq,← weights _ _ (h.order i) (h.order j) hr]
  unfold g
  ring

lemma response_remainder {C : Set (Rel l n)} {m : ℝ} (h : Hyp F C m)
    (b : ∀ i j, Cross l n (F.N i) (F.N j) → ℝ)
    (hb : ∀ i j, Window F i j z (b i j))
    (c : ∀ i, E (F.N i) → ℂ) (hc : ∀ i, FrequencyCutoff (c i)) :
    (fun p : ℝ × ℝ =>
      cutResponse F c (2*m + ((l : ℝ)-n)/2) z.1 z.2 u p - coreSum F z u b p.1)
      =ᶠ[atTop.curry (𝓝[>] 0)] fun p =>
        ∑ i, ∑ j, remainder (F.P i) (F.P j) (c i) (c j) z u (b i j) p := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    pair_remainder F i j z u h (hb i j) (hc i) (hc j)] with p hp
  simp only [cutResponse,coreSum,Finset.mul_sum,Finset.smul_sum,← Finset.sum_sub_distrib,hp]

open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

theorem localize_of_decay (windows : ProbeCritical.Expected.windows)
    (decay : ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
      (F : Family Y X r) (C : Set (Rel l n)) (m : ℝ), Hyp F C m → n ≤ l →
      ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 → ∀ i j β, Window F i j z β →
      ∀ u : TestSpace X, (∀ᶠ y in 𝓝 z.1, u y = 1) →
      ∀ χ ψ, FrequencyCutoff χ → FrequencyCutoff ψ →
      Tendsto (remainder (F.P i) (F.P j) χ ψ z u β) (atTop.curry (𝓝[>] 0)) (𝓝 0)) :
    Expected.localize := by
  intro l n r X Y F C m h hnl z hx hξ
  obtain ⟨b,hb⟩ := (windows F C m h hnl z hx hξ).2
  refine ⟨b,hb,Set.univ,univ_mem,?_⟩
  intro u hu _
  choose c hc using fun i => existsCut (F.N i)
  refine ⟨c,hc,?_⟩
  have hl := tendsto_finsetSum (s := Finset.univ) fun i _ =>
    tendsto_finsetSum (s := Finset.univ) fun j _ =>
      decay F C m h hnl z hx hξ i j _ (hb i j) u hu _ _ (hc i) (hc j)
  apply Tendsto.congr' (response_remainder F z u h b hb c hc).symm
  simpa using hl

def domain (x : E n) : Set (Cross l n N M) :=
  firstArg x ⁻¹' P.Ω ∩ secondArg ⁻¹' Q.Ω

lemma domain_open (x : E n) : IsOpen (domain P Q x) :=
  (P.rep.2.1.1.1.1.preimage (by unfold firstArg; fun_prop)).inter
    (Q.rep.2.1.1.1.1.preimage (by unfold secondArg; fun_prop))

lemma cross_smooth : ContDiffOn ℝ ∞ (crossPhase P Q z) (domain P Q z.1) := by
  unfold crossPhase
  have hq : ContDiff ℝ ∞ (secondArg (l := l) (n := n) (N := N) (M := M)) := by unfold secondArg; fun_prop
  have hp : ContDiff ℝ ∞ (firstArg (l := l) (N := N) (M := M) z.1) := by unfold firstArg; fun_prop
  exact ((Q.rep.2.1.1.2.1.comp hq.contDiffOn (s := domain P Q z.1) (fun _ hw => hw.2)).sub
    (P.rep.2.1.1.2.1.comp hp.contDiffOn (fun _ hw => hw.1))).add
      ((object z).2.contDiff.comp (show ContDiff ℝ ∞ (fun w : Cross l n N M => w.2.1 - z.1) by fun_prop)).contDiffOn

lemma essential_of_closure (q : Space l n N) (hq : q ∈ P.Ω)
    (ha : q ∈ closure (phaseEssentialSupport P.a)) :
    q ∈ phaseEssentialSupport P.a := by
  refine ⟨(P.rep.2.1.1.1.2 _ hq).1,?_⟩
  rintro ⟨V,hV,hq,hb⟩
  obtain ⟨p,hp,hp'⟩ := mem_closure_iff.mp ha V hV.1 hq
  exact hp'.2 ⟨V,hV,hp,hb⟩

def essentialPart (x : E n) : Set (Cross l n N M) :=
  firstArg x ⁻¹' closure (phaseEssentialSupport P.a) ∩
    secondArg ⁻¹' closure (phaseEssentialSupport Q.a)

lemma essential_closed (x : E n) : IsClosed (essentialPart P Q x) :=
  (isClosed_closure.preimage (by unfold firstArg; fun_prop)).inter
    (isClosed_closure.preimage (by unfold secondArg; fun_prop))

lemma gradient_bound (stationary : ProbeCritical.Expected.stationary)
    {C : Set (Rel l n)} {m : ℝ} (h : Hyp F C m) (hn : n ≤ l)
    (hx : z.1 ∈ X) (hξ : z.2 ≠ 0) (hb : Window F i j z β)
    {K : Set (Cross l n (F.N i) (F.N j))} (hk : IsCompact K)
    (hs : K ⊆ domain (F.P i) (F.P j) z.1) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ (K ∩ tsupport (fun w => 1 - β w)) ∩
      essentialPart (F.P i) (F.P j) z.1,
      c ≤ ‖fderiv ℝ (crossPhase (F.P i) (F.P j) z) w‖ := by
  have hc := ((cross_smooth (F.P i) (F.P j) z).continuousOn_fderiv_of_isOpen
    (domain_open _ _ _) (by simp)).norm
  apply ((hk.inter_right (isClosed_tsupport _)).inter_right
    (essential_closed _ _ _)).exists_forall_le' (hc.mono fun _ hw => hs hw.1.1)
  rintro w ⟨⟨hw,ht⟩,hp,hq⟩
  apply norm_pos_iff.mpr
  intro he
  obtain ⟨ha,hb'⟩ := hs hw
  have hmatch := (stationary F C m h hn z hx hξ i j w).1 ha hb'
    (essential_of_closure _ _ ha hp) (essential_of_closure _ _ hb' hq) |>.mp he
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
  filter_upwards [hb.2.2.2 w hmatch] with v hv
  simp [hv]

set_option maxHeartbeats 250000

lemma smooth_ray (R : ℝ) : ContDiff ℝ ∞ (rayAmplitude P R) := by
  have ha : ContDiff ℝ ∞ P.a := by
    refine contDiff_iff_contDiffAt.mpr fun q => ?_
    by_cases h : q.1 ∈ rectangle Y X
    · exact P.rep.2.2.2.1.1.1.contDiffAt
        (((rectangle Y X).isOpen.prod isOpen_univ).mem_nhds ⟨h,trivial⟩)
    obtain ⟨A,B,_,hA,_,hB,hs⟩ := P.properSupport
    have hn : q ∉ tsupport P.a := fun ht => h (Set.prod_mono hA hB (hs ht).1)
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)
  unfold rayAmplitude
  fun_prop

abbrev Radius := Set.Ici (1 : ℝ)

lemma ray_jets {K : Set (Space l n N)} (hk : IsCompact K) (hs : K ⊆ P.Ω)
    (d : ℕ) : jets K d (fun R : Radius => rayAmplitude P R) := by
  have ha := P.rep.2.2.2.1.1
  have hsub : K ⊆ (rectangle Y X : Set _) ×ˢ {t | t ≠ 0} :=
    fun _ h => ⟨(P.rep.1 (hs h)).1,(P.rep.2.1.1.1.2 _ (hs h)).1⟩
  have hb := symbolRays ha hk (hs.trans P.rep.1)
  have hj := rescaledJets ha hk hsub hb (r := fun R : Radius => R.val)
    (fun R => R.property) d
  simp only [Module.finrank_prod,E,finrank_euclideanSpace_fin] at hj
  exact hj

def leftMap (l n N M : ℕ) : Cross l n N M →L[ℝ] Space l n N :=
  (leftIn l n N).comp (ContinuousLinearMap.fst ℝ _ _)

def rightMap (l n N M : ℕ) : Cross l n N M →L[ℝ] Space l n M :=
  let a := ContinuousLinearMap.fst ℝ (U l N) (V n M)
  let b := ContinuousLinearMap.snd ℝ (U l N) (V n M)
  (((ContinuousLinearMap.fst ℝ _ _).comp a).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp b)).prod ((ContinuousLinearMap.snd ℝ _ _).comp b)

lemma cross_jets {K : Set (Cross l n N M)} (hk : IsCompact K) (hs : K ⊆ domain P Q z.1)
    (b : Cross l n N M → ℂ) (hb : ContDiff ℝ ∞ b) (d : ℕ) :
    jets K d (fun R : Radius => fun w =>
      b w * star (rayAmplitude P R (firstArg z.1 w)) * rayAmplitude Q R (secondArg w)) := by
  let f := fun R : Radius => fun w : Cross l n N M => rayAmplitude P R (firstArg z.1 w)
  let g := fun R : Radius => fun w : Cross l n N M => rayAmplitude Q R (secondArg w)
  have hf (R : Radius) : ContDiff ℝ ∞ (f R) :=
    (smooth_ray P R).comp (show ContDiff ℝ ∞ (firstArg (l := l) (N := N) (M := M) z.1)
      by unfold firstArg; fun_prop)
  have eg : g = fun R : Radius => rayAmplitude Q R ∘ rightMap l n N M := by
    funext R w
    rfl
  have hg (R : Radius) : ContDiff ℝ ∞ (g R) := by
    rw [eg]
    exact (smooth_ray Q R).comp (rightMap l n N M).contDiff
  have hj : jets K d g := by
    rw [eg]
    exact pullJets (f := fun R : Radius => rayAmplitude Q R) (fun R => smooth_ray Q R.val)
      (ray_jets Q (hk.image (rightMap l n N M).continuous)
        (Set.image_subset_iff.mpr fun _ h => (hs h).2) d)
      (rightMap l n N M) (Set.mapsTo_image _ _)
  have hi : jets K d (fun R => Complex.conjLIE ∘ f R) := by
    have h := ray_jets P (hk.image (show Continuous (firstArg (l := l) (N := N) (M := M) z.1)
      by unfold firstArg; fun_prop)) (Set.image_subset_iff.mpr fun _ h => (hs h).1) d
    intro k hk'
    obtain ⟨B,hB,hb'⟩ := h k hk'
    let L := leftMap l n N M
    let p : Space l n N := ((0,z.1),0)
    refine ⟨B * ‖L‖ ^ k,by positivity,fun R w hw => ?_⟩
    have e (v : Cross l n N M) : p + L v = firstArg z.1 v := by
      simp [p,L,leftMap,leftIn,firstArg]
    have eq : f R = (fun q => rayAmplitude P R (p+q)) ∘ L := by
      funext v
      simp only [Function.comp_apply,e,f]
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left,eq]
    apply (pullLinear (g := fun q => rayAmplitude P R (p+q)) ((smooth_ray P R).comp ((contDiff_const (c := p)).add contDiff_id)) L k w).trans
    rw [iteratedFDeriv_comp_add_left,e]
    exact mul_le_mul_of_nonneg_right (hb' R _ (Set.mem_image_of_mem _ hw)) (by positivity)
  have hjf (R : Radius) : ContDiff ℝ ∞ (Complex.conjLIE ∘ f R) := Complex.conjCLE.contDiff.comp (hf R)
  have hh := mulJets (f := fun _ : Radius => b) (g := fun R => Complex.conjLIE ∘ f R) (fun _ => hb) hjf (fixedJets hk hb) hi
  exact mulJets (f := fun R w => b w * (Complex.conjLIE ∘ f R) w) (g := g) (fun R => hb.mul (hjf R)) hg hh hj

def crossAmp (z : E n × E n) (b : Cross l n N M → ℂ) (R : ℝ) (w : Cross l n N M) :=
  b w * star (rayAmplitude P R (firstArg z.1 w)) * rayAmplitude Q R (secondArg w)

lemma compact_ibp {K : Set (Cross l n N M)} (hk : IsCompact K)
    (hs : K ⊆ domain P Q z.1) {c : ℝ} (hc : 0 < c)
    (hl : ∀ w ∈ K, c ≤ ‖fderiv ℝ (crossPhase P Q z) w‖)
    (b : Cross l n N M → ℂ) (hb : ContDiff ℝ ∞ b) (ht : tsupport b ⊆ K)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ‖∫ w, Complex.exp (Complex.I * ↑(R * crossPhase P Q z w)) *
        crossAmp P Q z b R w‖ ≤ C * (R ^ d)⁻¹ := by
  obtain ⟨B,hB⟩ := jets.common (cross_jets P Q z hk hs b hb d)
  have hφ := cross_smooth P Q z
  have ho := domain_open P Q z.1
  have h (k : ℕ) := hk.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (k := k) hφ ho (by simp)).mono hs)
  choose D hD using h
  obtain ⟨A,hA⟩ := ((Set.finite_Iic (d+1)).image D).bddAbove
  have : Measure.IsAddHaarMeasure (volume : Measure (Cross l n N M)) := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod (E l) (E N),Measure.volume_eq_prod (E n) (E M)]
    infer_instance
  obtain ⟨C,hC,hest⟩ := Shells.uniformIBP (volume : Measure (Cross l n N M)) hk d c (max A B) hc
  refine ⟨C,hC,fun R hr => ?_⟩
  have hsub : tsupport (crossAmp P Q z b R) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro w hw
    exact ht (subset_tsupport _ (show b w ≠ 0 from fun he => hw (by simp [crossAmp,he])))
  have ha : ContDiff ℝ ∞ (crossAmp P Q z b R) := by
    have hf := smooth_ray P R
    have hg := smooth_ray Q R
    unfold crossAmp firstArg secondArg
    simp only [Complex.star_def,← Complex.conjCLE_apply]
    fun_prop
  simp only [Complex.ofReal_mul,← mul_assoc Complex.I]
  refine hest _ _ _ ho hφ ha hsub ?_ R hr
  intro w hw
  refine ⟨hs (hsub hw),hl w (hsub hw),?_,?_⟩
  · intro k hkd
    exact (hD k _ (hsub hw)).trans ((hA (Set.mem_image_of_mem D
      (show k ∈ Set.Iic (d+1) from hkd))).trans (le_max_left _ _))
  · intro k hkd
    exact (hB ⟨R,hr⟩ w (hsub hw) k hkd).trans (le_max_right _ _)

lemma ray_bound {K : Set (Space l n N)} (hk : IsCompact K) (hs : K ⊆ P.Ω)
    (d : ℕ) (he : d = 0 ∨ ∀ p ∈ K, p ∉ phaseEssentialSupport P.a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K,
      ‖rayAmplitude P R p‖ ≤ C * (R ^ d)⁻¹ := by
  have ha := P.rep.2.2.2.1.1
  have hsub : K ⊆ (rectangle Y X : Set _) ×ˢ {t | t ≠ 0} :=
    fun _ h => ⟨(P.rep.1 (hs h)).1,(P.rep.2.1.1.1.2 _ (hs h)).1⟩
  let a := phaseOrder (l+n) N P.order
  have hb : phaseBounds (rays K) (a - d) P.a := by
    rcases he with rfl|h
    · simpa [a,Module.finrank_prod,E,finrank_euclideanSpace_fin] using
        symbolRays ha hk (hs.trans P.rep.1)
    exact rapidRays ha hk hsub h _
  obtain ⟨C,hC,h⟩ := rescaledJets ha hk hsub hb (r := fun R : Radius => R.val)
    (fun R => R.property) 0 0 le_rfl
  refine ⟨C,hC,fun R hr p hp => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  have hi : ‖renorm P.a (a - d) R p‖ ≤ C := by
    simpa using h ⟨R,hr⟩ p hp
  have eq : rayAmplitude P R p = ((R ^ d)⁻¹ : ℝ) • renorm P.a (a - d) R p := by
    change (R ^ (-a) : ℝ) • P.a (p.1,R • p.2) =
      ((R ^ d)⁻¹ : ℝ) • (R ^ (-(a - d)) : ℝ) • P.a (p.1,R • p.2)
    rw [smul_smul,← Real.rpow_natCast,← Real.rpow_neg hr'.le,← Real.rpow_add hr']
    ring_nf
  rw [eq,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

lemma rapid_product {K : Set (Cross l n N M)} (hk : IsCompact K)
    (hs : K ⊆ domain P Q z.1)
    (he : ∀ w ∈ K, w ∉ essentialPart P Q z.1) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ w ∈ K,
      ‖rayAmplitude P R (firstArg z.1 w)‖ * ‖rayAmplitude Q R (secondArg w)‖ ≤
        C * (R ^ d)⁻¹ := by
  have hf : Continuous (firstArg (l := l) (N := N) (M := M) z.1) := by
    unfold firstArg
    fun_prop
  have hg : Continuous (secondArg (l := l) (n := n) (N := N) (M := M)) := by
    unfold secondArg
    fun_prop
  let A := firstArg (l := l) (N := N) (M := M) z.1 ⁻¹' closure (phaseEssentialSupport P.a)
  let B := secondArg (l := l) (n := n) (N := N) (M := M) ⁻¹' closure (phaseEssentialSupport Q.a)
  have hA : IsClosed A := isClosed_closure.preimage hf
  have hB : IsClosed B := isClosed_closure.preimage hg
  have sub : K ∩ A ⊆ Bᶜ := fun w hw h => he w hw.1 ⟨hw.2,h⟩
  obtain ⟨W,hW,hw,hw'⟩ := normal_exists_closure_subset
    (hk.isClosed.inter hA) hB.isOpen_compl sub
  obtain ⟨D,hD,hp⟩ := ray_bound P (hk.image hf)
    (Set.image_subset_iff.mpr fun _ h => (hs h).1) 0 (Or.inl rfl)
  obtain ⟨E',hE,hq⟩ := ray_bound Q (hk.image hg)
    (Set.image_subset_iff.mpr fun _ h => (hs h).2) 0 (Or.inl rfl)
  obtain ⟨G,hG,hg'⟩ := ray_bound Q ((hk.inter_right isClosed_closure).image hg)
    (Set.image_subset_iff.mpr fun _ h => (hs h.1).2) d (Or.inr
      (show ∀ p ∈ secondArg '' (K ∩ closure W), p ∉ phaseEssentialSupport Q.a by
        rintro _ ⟨w,hw,rfl⟩ ha
        exact hw' hw.2 (subset_closure ha)))
  obtain ⟨H,hH,hf'⟩ := ray_bound P ((hk.inter_right hW.isClosed_compl).image hf)
    (Set.image_subset_iff.mpr fun _ h => (hs h.1).1) d (Or.inr (by
      rintro _ ⟨w,hw'',rfl⟩ ha
      exact hw''.2 (hw ⟨hw''.1,subset_closure ha⟩)))
  simp only [pow_zero,inv_one,mul_one] at hp hq
  refine ⟨max (D*G) (H*E'),by positivity,fun R hr w hwK => ?_⟩
  by_cases h : w ∈ W
  · apply (mul_le_mul (hp R hr _ (Set.mem_image_of_mem _ hwK))
      (hg' R hr _ ⟨w,⟨hwK,subset_closure h⟩,rfl⟩) (norm_nonneg _) hD).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · apply (mul_le_mul (hf' R hr _ ⟨w,⟨hwK,h⟩,rfl⟩)
      (hq R hr _ (Set.mem_image_of_mem _ hwK)) (norm_nonneg _) (by positivity)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

def localized (z : E n × E n) (b : Cross l n N M → ℂ) (R : ℝ) (w : Cross l n N M) :=
  Complex.exp (Complex.I * ↑(R * crossPhase P Q z w)) * crossAmp P Q z b R w

lemma compact_rapid {K : Set (Cross l n N M)} (hk : IsCompact K)
    (hs : K ⊆ domain P Q z.1)
    (he : ∀ w ∈ K, w ∉ essentialPart P Q z.1)
    (b : Cross l n N M → ℂ) (hb : ContDiff ℝ ∞ b) (ht : tsupport b ⊆ K) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ‖∫ w, localized P Q z b R w‖ ≤ C * (R ^ d)⁻¹ := by
  obtain ⟨D,hD,h⟩ := rapid_product P Q z hk hs he d
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hb.continuous.continuousOn
  refine ⟨max B 0 * D * volume.real K,by positivity,fun R hr => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun w hw => by
    simp [localized,crossAmp,image_eq_zero_of_notMem_tsupport (fun h => hw (ht h))]),
    mul_right_comm _ (volume.real K)]
  apply norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
  intro w hw
  simp only [localized,crossAmp,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul,norm_star,
    mul_assoc]
  exact mul_le_mul ((hB w hw).trans (le_max_left _ _)) (h R hr w hw)
    (by positivity) (by positivity)

lemma localized_integrable {K : Set (Cross l n N M)} (hk : IsCompact K)
    (hs : K ⊆ domain P Q z.1) (b : Cross l n N M → ℂ) (hb : ContDiff ℝ ∞ b)
    (ht : tsupport b ⊆ K) (R : ℝ) : Integrable (localized P Q z b R) := by
  have hc : ContinuousOn (localized P Q z b R) K := by
    have hf := continuous_ray P R
    have hg := continuous_ray Q R
    have hφ := (cross_smooth P Q z).continuousOn.mono hs
    have ha : Continuous (crossAmp P Q z b R) := by
      have hb' := hb.continuous
      unfold crossAmp firstArg secondArg
      fun_prop
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hφ))).cexp.mul ha.continuousOn
  apply (integrableOn_iff_integrable_of_support_subset _).mp (hc.integrableOn_compact hk)
  intro w hw
  exact ht (subset_tsupport _ (show b w ≠ 0 from fun he => hw (by simp [localized,crossAmp,he])))

lemma compact_decay {K : Set (Cross l n N M)} (hk : IsCompact K)
    (hs : K ⊆ domain P Q z.1) {c : ℝ} (hc : 0 < c)
    (hl : ∀ w ∈ K ∩ essentialPart P Q z.1, c ≤ ‖fderiv ℝ (crossPhase P Q z) w‖)
    (b : Cross l n N M → ℂ) (hb : ContDiff ℝ ∞ b) (ht : tsupport b ⊆ K)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ‖∫ w, localized P Q z b R w‖ ≤ C * (R ^ d)⁻¹ := by
  let S := K ∩ essentialPart P Q z.1
  have hS : IsCompact S := hk.inter_right (essential_closed _ _ _)
  have nh : {w | c/2 < ‖fderiv ℝ (crossPhase P Q z) w‖} ∈ 𝓝ˢ S := by
    apply mem_nhdsSet_iff_forall.mpr
    intro w hw
    exact ((cross_smooth P Q z).continuousOn_fderiv_of_isOpen
      (domain_open _ _ _) (by simp)).norm.continuousAt
        ((domain_open _ _ _).mem_nhds (hs hw.1))
        (lt_mem_nhds ((half_lt_self hc).trans_le (hl w hw)))
  obtain ⟨W,hW,hsW,hw⟩ := hS.exists_isOpen_closure_subset nh
  obtain ⟨V,hV,hsV,hv⟩ := hS.exists_isOpen_closure_subset
    (mem_nhdsSet_iff_forall.mpr fun p hp => hW.mem_nhds (hsW hp))
  obtain ⟨a,ha,_,he,ha'⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW
    isClosed_closure hv
  let f := fun w => (a w : ℂ) * b w
  let g := fun w => (1 - (a w : ℂ)) * b w
  have hf : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp ha).mul hb
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp ha)).mul hb
  have ht₁ : tsupport f ⊆ K ∩ closure W := by
    intro w h
    refine ⟨ht (tsupport_mul_subset_right h),?_⟩
    rw [← he]
    apply closure_mono _ h
    intro v hv he
    exact hv (by simp [f,show a v = 0 from he])
  have ht₂ : tsupport g ⊆ K ∩ Vᶜ := by
    intro w h
    refine ⟨ht (tsupport_mul_subset_right h),fun h' => ?_⟩
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
    filter_upwards [hV.mem_nhds h'] with v hv
    simp [g,(ha' v).mp (subset_closure hv)]
  obtain ⟨A,hA,hf'⟩ := compact_ibp P Q z (hk.inter_right isClosed_closure)
    (fun _ h => hs h.1) (half_pos hc) (fun _ h => le_of_lt (hw h.2)) f hf ht₁ d
  obtain ⟨B,hB,hg'⟩ := compact_rapid P Q z (hk.inter_right hV.isClosed_compl)
    (fun _ h => hs h.1) (fun _ h he => h.2 (hsV ⟨h.1,he⟩)) g hg ht₂ d
  refine ⟨A+B,by positivity,fun R hr => ?_⟩
  have eq : localized P Q z b R = fun w =>
      localized P Q z f R w + localized P Q z g R w := by
    funext w
    unfold localized crossAmp f g
    ring
  rw [eq,integral_add (localized_integrable P Q z hk hs f hf (fun _ h => (ht₁ h).1) R)
    (localized_integrable P Q z hk hs g hg (fun _ h => (ht₂ h).1) R),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf' R hr) (hg' R hr))

lemma compact_tail (stationary : ProbeCritical.Expected.stationary)
    {C : Set (Rel l n)} {m : ℝ} (h : Hyp F C m) (hn : n ≤ l)
    (hx : z.1 ∈ X) (hξ : z.2 ≠ 0) (hb : Window F i j z β)
    (a : Cross l n (F.N i) (F.N j) → ℂ) (ha : ContDiff ℝ ∞ a)
    (hk : HasCompactSupport a) (hs : tsupport a ⊆ domain (F.P i) (F.P j) z.1) :
    Tendsto (fun R : ℝ => leading l n (F.N i) (F.N j) R *
      ∫ w, localized (F.P i) (F.P j) z
        (fun w => ((1 - β w : ℝ) : ℂ) * a w) R w) atTop (𝓝 0) := by
  obtain ⟨c,hc,hl⟩ := gradient_bound F i j z stationary h hn hx hξ hb hk.isCompact hs
  let s := (((2*n+F.N i+F.N j : ℕ) : ℝ) / 2)
  obtain ⟨d,hd⟩ := exists_nat_gt s
  let b := fun w => ((1 - β w : ℝ) : ℂ) * a w
  have hsub : tsupport b ⊆ tsupport a ∩ tsupport (fun w => 1 - β w) := by
    intro w hw
    refine ⟨tsupport_mul_subset_right hw,closure_mono ?_ hw⟩
    intro v hv hv'
    exact hv (by simp only [b,show 1 - β v = 0 from hv',Complex.ofReal_zero,zero_mul])
  obtain ⟨D,hD,he⟩ := compact_decay (F.P i) (F.P j) z
    (hk.isCompact.inter_right (isClosed_tsupport _)) (fun _ h => hs h.1) hc hl b
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hb.1)).mul ha) hsub d
  let A := star (phaseFactor (l+n) (F.N i)) * phaseFactor (l+n) (F.N j)
  have ht : Tendsto (fun R : ℝ => ‖A‖ * D * R ^ (-((d : ℝ) - s))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).const_mul (‖A‖ * D)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hr
  have hr' := zero_lt_one.trans_le hr
  change ‖A * (↑(R ^ s) : ℂ) * ∫ w, localized (F.P i) (F.P j) z b R w‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_pos_of_pos hr' _).le]
  apply (mul_le_mul_of_nonneg_left (he R hr) (by positivity : 0 ≤ ‖A‖ * R ^ s)).trans
  rw [neg_sub,Real.rpow_sub hr',Real.rpow_natCast]
  exact le_of_eq (by ring)

lemma compact_tail_cut (stationary : ProbeCritical.Expected.stationary)
    {C : Set (Rel l n)} {m : ℝ} (h : Hyp F C m) (hn : n ≤ l)
    (hx : z.1 ∈ X) (hξ : z.2 ≠ 0) (hb : Window F i j z β)
    (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    (a : Cross l n (F.N i) (F.N j) → ℝ) (ha : ContDiff ℝ ∞ a)
    (hk : HasCompactSupport a) (hs : tsupport a ⊆ domain (F.P i) (F.P j) z.1) :
    Tendsto (fun p : ℝ × ℝ =>
      leading l n (F.N i) (F.N j) p.1 * star (wave (p.1 • z.2) z.1) *
        ∫ w, (a w : ℂ) * ((1 - (β w : ℂ)) *
          product (F.P i) (F.P j) χ ψ p.2 p.1 z.1 (modulate u (p.1 • z.2)) w))
      (atTop.curry (𝓝[>] 0)) (𝓝 0) := by
  let b := fun w => (a w : ℂ) * u w.2.1
  have hsub : tsupport b ⊆ tsupport a := by
    apply closure_mono
    intro w hw he
    exact hw (by simp [b,show a w = 0 from he])
  have hsm : ContDiff ℝ ∞ b := (Complex.ofRealCLM.contDiff.comp ha).mul
    (u.contDiff.comp (show ContDiff ℝ ∞ (fun w : Cross l n (F.N i) (F.N j) => w.2.1) by fun_prop))
  have ht := compact_tail F i j z stationary h hn hx hξ hb b hsm
    (hk.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hs)
  apply (ht.comp (tendsto_fst.mono_left curry_le_prod)).congr'
  rw [EventuallyEq,eventually_curry_iff]
  filter_upwards with R
  filter_upwards [cutoff_on_compact hk.isCompact
    (f := fun w => R • w.1.2) (by fun_prop) hc,
    cutoff_on_compact hk.isCompact (f := fun w => R • w.2.2) (by fun_prop) hd] with ε hχ hψ
  simp only [Function.comp_apply]
  rw [mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ tsupport a
  · obtain ⟨hp,hq⟩ := hs hw
    rw [localized,← phase_identity _ _ z w hp hq R]
    have hv : modulate u (R • z.2) w.2.1 = wave (R • z.2) w.2.1 * u w.2.1 := rfl
    simp only [crossAmp,b,product,factor,hv,show (firstArg z.1 w).2 = w.1.2 from rfl,
      show (secondArg w).2 = w.2.2 from rfl,hχ w hw,hψ w hw,mul_one,star_mul,
      Complex.ofReal_sub,Complex.ofReal_one]
    ring
  · simp [localized,crossAmp,b,image_eq_zero_of_notMem_tsupport hw]


lemma decay_of_exterior (stationary : ProbeCritical.Expected.stationary)
    {C : Set (Rel l n)} {m : ℝ} (h : Hyp F C m) (hn : n ≤ l)
    (hx : z.1 ∈ X) (hξ : z.2 ≠ 0) (hb : Window F i j z β)
    (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    (a : Cross l n (F.N i) (F.N j) → ℝ) (ha : ContDiff ℝ ∞ a)
    (hk : HasCompactSupport a) (hs : tsupport a ⊆ domain (F.P i) (F.P j) z.1)
    (hone : ∀ w ∈ tsupport β, a w = 1)
    (hext : Tendsto (remainder (F.P i) (F.P j) χ ψ z u a)
      (atTop.curry (𝓝[>] 0)) (𝓝 0)) :
    Tendsto (remainder (F.P i) (F.P j) χ ψ z u β) (atTop.curry (𝓝[>] 0)) (𝓝 0) := by
  have ht := (compact_tail_cut F i j z u stationary h hn hx hξ hb hc hd a ha hk hs).add hext
  rw [zero_add] at ht
  apply ht.congr'
  rw [EventuallyEq,eventually_curry_iff]
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  let g := product (F.P i) (F.P j) χ ψ ε R z.1 (modulate u (R • z.2))
  have hi : Integrable g := product_integrable _ _ hc hd he hr _ _
  have mul (b : Cross l n (F.N i) (F.N j) → ℝ) (hsm : ContDiff ℝ ∞ b)
      (hcomp : HasCompactSupport b) (f : Cross l n (F.N i) (F.N j) → ℂ)
      (hf : Integrable f) : Integrable (fun w => (b w : ℂ) * f w) := by
    obtain ⟨B,hB⟩ := hcomp.isCompact.exists_bound_of_continuousOn hsm.continuous.continuousOn
    refine hf.bdd_mul (c := max B 0)
      (Complex.continuous_ofReal.comp hsm.continuous).aestronglyMeasurable ?_
    filter_upwards with w
    change ‖(b w : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    by_cases h' : w ∈ tsupport b
    · exact (hB w h').trans (le_max_left _ _)
    simp [image_eq_zero_of_notMem_tsupport h']
  have hi₁ : Integrable (fun w => (1 - (β w : ℂ)) * g w) := by
    simp only [sub_mul,one_mul]
    exact hi.sub (mul β hb.1 hb.2.1 g hi)
  have hi₂ : Integrable (fun w => (1 - (a w : ℂ)) * g w) := by
    simp only [sub_mul,one_mul]
    exact hi.sub (mul a ha hk g hi)
  simp only [remainder]
  rw [← mul_add,← integral_add (mul a ha hk _ hi₁) hi₂]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ tsupport β
  · simp [hone w hw,g]
  · simp only [image_eq_zero_of_notMem_tsupport hw,Complex.ofReal_zero,g]
    ring


/-- Index zero retains the entire low frequency piece. -/
def bandCut (χ : E N → ℂ) : ℕ → E N → ℂ
  | 0 => χ
  | k+1 => fun t => χ (((1/2 : ℝ)^(k+1)) • t) - χ (((1/2 : ℝ)^k) • t)

lemma bandCut_sum (χ : E N → ℂ) (k : ℕ) (t : E N) :
    ∑ i ∈ Finset.range (k+1), bandCut χ i t = χ (((1/2 : ℝ)^k) • t) := by
  induction k with
  | zero => simp [bandCut]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,bandCut]
    ring

lemma bandCut_cont {χ : E N → ℂ} (hc : FrequencyCutoff χ) (k : ℕ) :
    Continuous (bandCut χ k) := by
  cases k with
  | zero => exact hc.1.continuous
  | succ k =>
    have := hc.1.continuous
    rw [bandCut]
    fun_prop

lemma bandCut_cover {T : Type} [TopologicalSpace T] {K : Set T}
    (hk : IsCompact K) {f : T → E N} (hf : Continuous f)
    {χ : E N → ℂ} (hc : FrequencyCutoff χ) :
    ∀ᶠ k : ℕ in atTop, ∀ w ∈ K, ∑ i ∈ Finset.range (k+1), bandCut χ i (f w) = 1 := by
  have ht : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun k => show (0 : ℝ) < (1/2 : ℝ)^k from by positivity⟩
  filter_upwards [ht.eventually (cutoff_on_compact hk hf hc)] with k h w hw
  rw [bandCut_sum,h w hw]

def tile (χ : E N → ℂ) (ψ : E M → ℂ) (R : ℝ) (i j : ℕ) (w : Cross l n N M) :=
  star (bandCut χ i (R • w.1.2)) * bandCut ψ j (R • w.2.2)

lemma partition_integral {χ : E N → ℂ} {ψ : E M → ℂ}
    (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ) (R : ℝ)
    {g : Cross l n N M → ℂ} (hi : Integrable g) (hk : HasCompactSupport g) :
    ∀ᶠ k : ℕ in atTop,
      (∫ w, g w) = ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
        ∫ w, tile χ ψ R i j w * g w := by
  have hint (i j : ℕ) : Integrable (fun w => tile χ ψ R i j w * g w) := by
    have ht : Continuous (tile (l := l) (n := n) χ ψ R i j) := by
      have ha := bandCut_cont hc i
      have hb := bandCut_cont hd j
      unfold tile
      fun_prop
    obtain ⟨B,hB⟩ := hk.isCompact.exists_bound_of_continuousOn ht.continuousOn
    refine (hi.norm.const_mul (max B 0)).mono' (ht.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with w
    rw [norm_mul]
    by_cases hw : w ∈ tsupport g
    · exact mul_le_mul_of_nonneg_right ((hB w hw).trans (le_max_left _ _)) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hw]
  filter_upwards [bandCut_cover hk.isCompact (f := fun w => R • w.1.2) (by fun_prop) hc,
    bandCut_cover hk.isCompact (f := fun w => R • w.2.2) (by fun_prop) hd] with k h1 h2
  simp_rw [← integral_finsetSum _ (fun j _ => hint _ j)]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ tsupport g
    · simp only [tile,← Finset.sum_mul,← Finset.mul_sum,← star_sum,h1 w hw,h2 w hw,
        star_one,one_mul]
    simp [image_eq_zero_of_notMem_tsupport hw]
  · exact fun i _ => integrable_finsetSum _ fun j _ => hint i j

lemma sum_bound (k : ℕ) (v : ℕ → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ i j, ‖v i j‖ ≤ B * (1/2 : ℝ)^i * (1/2 : ℝ)^j) :
    ‖∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, v i j‖ ≤ B * 2 * 2 := by
  have bound (b : ℝ) (hb : 0 ≤ b) :
      ∑ i ∈ Finset.range k, b * (1/2 : ℝ)^i ≤ b * 2 := by
    have h := geo b
    exact (h.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq h.tsum_eq
  apply (norm_sum_le _ _).trans
  apply le_trans _ (bound (B*2) (by positivity))
  apply Finset.sum_le_sum
  intro i _
  rw [mul_right_comm B]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hv i j).trans
    (bound _ (by positivity)))

def exterior (χ : E N → ℂ) (ψ : E M → ℂ) (z : E n × E n)
    (u : TestSpace X) (a : Cross l n N M → ℝ) (p : ℝ × ℝ) (w : Cross l n N M) :=
  (1 - (a w : ℂ)) * product P Q χ ψ p.2 p.1 z.1 (modulate u (p.1 • z.2)) w

lemma exterior_integrable {χ : E N → ℂ} {ψ : E M → ℂ}
    (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    {a : Cross l n N M → ℝ} (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    Integrable (exterior P Q χ ψ z u a (R,ε)) ∧
      HasCompactSupport (exterior P Q χ ψ z u a (R,ε)) := by
  let v := modulate u (R • z.2)
  let g := product P Q χ ψ ε R z.1 v
  have hi : Integrable g := product_integrable _ _ hc hd he hr _ _
  constructor
  · obtain ⟨B,hB⟩ := hk.isCompact.exists_bound_of_continuousOn ha.continuous.continuousOn
    have hj : Integrable (fun w => (a w : ℂ) * g w) := by
      refine hi.bdd_mul (c := max B 0)
        (Complex.continuous_ofReal.comp ha.continuous).aestronglyMeasurable ?_
      filter_upwards with w
      change ‖(a w : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      by_cases h' : w ∈ tsupport a
      · exact (hB w h').trans (le_max_left _ _)
      simp [image_eq_zero_of_notMem_tsupport h']
    change Integrable (fun w => (1 - (a w : ℂ)) * g w)
    simp only [sub_mul,one_mul]
    exact hi.sub hj
  obtain ⟨A,B,hA,hB,hs⟩ := factor_support P hc he hr
  obtain ⟨_,D,_,hD,ht⟩ := factor_support Q hd he hr
  apply HasCompactSupport.of_support_subset_isCompact
    ((hA.prod hB).prod (v.hasCompactSupport.isCompact.prod hD))
  intro w hw
  have h : g w ≠ 0 := (mul_ne_zero_iff.mp hw).2
  have hp := hs _ (star_ne_zero.mp (mul_ne_zero_iff.mp h).1)
  have hq := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2
  exact ⟨hp,subset_tsupport _ hq.2,(ht _ hq.1).2⟩

def bandResponse (χ : E N → ℂ) (ψ : E M → ℂ) (z : E n × E n)
    (u : TestSpace X) (a : Cross l n N M → ℝ) (p : ℝ × ℝ) (i j : ℕ) :=
  leading l n N M p.1 * star (wave (p.1 • z.2) z.1) *
    ∫ w, tile χ ψ p.1 i j w * exterior P Q χ ψ z u a p w

lemma exterior_of_bands {χ : E N → ℂ} {ψ : E M → ℂ}
    (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    {a : Cross l n N M → ℝ} (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ p : ℝ × ℝ in atTop.curry (𝓝[>] 0), ∀ i j,
      ‖bandResponse P Q χ ψ z u a p i j‖ ≤ B * p.1⁻¹ * (1/2 : ℝ)^i * (1/2 : ℝ)^j) :
    Tendsto (remainder P Q χ ψ z u a) (atTop.curry (𝓝[>] 0)) (𝓝 0) := by
  have ht : Tendsto (fun p : ℝ × ℝ => B * p.1⁻¹ * 2 * 2)
      (atTop.curry (𝓝[>] 0)) (𝓝 0) := by
    have hh := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul B).mul_const 2).mul_const 2
    simpa [Function.comp_def] using hh.comp (tendsto_fst.mono_left
      (curry_le_prod (l := atTop) (m := 𝓝[>] (0 : ℝ))))
  apply squeeze_zero_norm' _ ht
  rw [eventually_curry_iff] at h ⊢
  filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with R hR hr
  filter_upwards [hR,self_mem_nhdsWithin] with ε hε he
  obtain ⟨hi,hs⟩ := exterior_integrable P Q z u hc hd ha hk hr he
  obtain ⟨k,hk⟩ := (partition_integral hc hd R hi hs).exists
  have eq : remainder P Q χ ψ z u a (R,ε) =
      ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
        bandResponse P Q χ ψ z u a (R,ε) i j := by
    unfold remainder
    change _ * (∫ w, exterior P Q χ ψ z u a (R,ε) w) = _
    rw [hk]
    simp only [Finset.mul_sum,bandResponse]
  rw [eq]
  exact sum_bound _ _ (B * R⁻¹) (by positivity) hε

/-- A uniform summable bound for the noncompact region. -/
def ExteriorEstimate : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    (F : Family Y X r) (C : Set (Rel l n)) (m : ℝ), Hyp F C m → n ≤ l →
    ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 → ∀ i j β, Window F i j z β →
    ∀ u : TestSpace X, (∀ᶠ y in 𝓝 z.1, u y = 1) →
    ∀ χ ψ, FrequencyCutoff χ → FrequencyCutoff ψ →
    ∃ a : Cross l n (F.N i) (F.N j) → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      tsupport a ⊆ domain (F.P i) (F.P j) z.1 ∧ (∀ w ∈ tsupport β, a w = 1) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p : ℝ × ℝ in atTop.curry (𝓝[>] 0), ∀ k t,
        ‖bandResponse (F.P i) (F.P j) χ ψ z u a p k t‖ ≤
          B * p.1⁻¹ * (1/2 : ℝ)^k * (1/2 : ℝ)^t

theorem localize_of_exterior_estimate
    (bound : ExteriorEstimate) :
    Expected.localize := by
  apply localize_of_decay ProbeCritical.windows
  intro l n r X Y F C m h hn z hx hξ i j β hb u hu χ ψ hc hd
  obtain ⟨a,ha,hk,hs,hone,B,hB,hest⟩ := bound F C m h hn z hx hξ i j β hb u hu χ ψ hc hd
  exact decay_of_exterior F i j z u ProbeCritical.stationary h hn hx hξ hb hc hd a ha hk hs hone
    (exterior_of_bands _ _ z u hc hd ha hk hB hest)

end Reduction

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {l n N M r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
section Collar

abbrev Ratios := ℝ × ℝ × ℝ

def scales : Set Ratios :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩
    {a | max a.1 (max a.2.1 a.2.2) = 1}

lemma compact_scales : IsCompact scales :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

variable (φ : Space l n N → ℝ) (ψ : Space l n M → ℝ) (z : E n × E n)

def mixed (a : Ratios) (w : Cross l n N M) :=
  a.2.2 * ψ (secondArg w) - a.2.1 * φ (firstArg z.1 w) +
    a.1 * (object z).2 (w.2.1 - z.1)

lemma mixed_smooth (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (Function.uncurry (mixed φ ψ z)) := by
  unfold Function.uncurry mixed secondArg firstArg
  fun_prop

lemma mixed_deriv (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ)
    (a : Ratios) (w v : Cross l n N M) :
    fderiv ℝ (mixed φ ψ z a) w v =
      a.2.2 * fderiv ℝ ψ (secondArg w) ((v.1.1,v.2.1),v.2.2) -
      a.2.1 * fderiv ℝ φ (firstArg z.1 w) ((v.1.1,0),v.1.2) +
      a.1 * (object z).2 v.2.1 := by
  have d := hasFDerivAt_id (𝕜 := ℝ) w
  have c := hasFDerivAt_const (𝕜 := ℝ) z.1 w
  have dp := ((hp.differentiable (by simp) (firstArg z.1 w)).hasFDerivAt).comp w
    ((d.fst.fst.prodMk c).prodMk d.fst.snd)
  have dq := ((hq.differentiable (by simp) (secondArg w)).hasFDerivAt).comp w
    ((d.fst.fst.prodMk d.snd.fst).prodMk d.snd.snd)
  have dm := (object z).2.hasFDerivAt.comp w (d.snd.fst.sub c)
  refine (DFunLike.congr_fun (((dq.const_mul a.2.2).sub (dp.const_mul a.2.1)).add
    (dm.const_mul a.1)).fderiv v).trans ?_
  change _ - _ + a.1 * (object z).2 (v.2.1 - 0) = _
  rw [sub_zero]
  rfl

def regularLegs (f : Space l n N → ℝ) (q : Space l n N) : Prop :=
  (fderiv ℝ f q).comp (leftIn l n N) ≠ 0 ∧
  (fderiv ℝ f q).comp (rightIn l n N) ≠ 0

lemma interior_of_stationary (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ)
    (hz : z.2 ≠ 0) {a : Ratios} (ha : a ∈ scales) (w : Cross l n N M)
    (hP : 0 < a.2.1 → regularLegs φ (firstArg z.1 w))
    (hQ : 0 < a.2.2 → regularLegs ψ (secondArg w))
    (hd : fderiv ℝ (mixed φ ψ z a) w = 0) :
    0 < min a.1 (min a.2.1 a.2.2) := by
  have D := mixed_deriv φ ψ z hp hq a w
  rw [hd] at D
  have ht : 0 < a.2.2 := by
    by_contra! ht
    have et := le_antisymm ht ha.1.2.2.1
    have er : a.1 = 0 := by
      have he := D ((0,0),(z.2,0))
      simpa [et,object,hz,show ((0 : E l),(0 : E n)) = 0 from rfl,
        show ((0 : E l × E n),(0 : E N)) = 0 from rfl] using he
    have es : 0 < a.2.1 := by
      have H := ha.2
      change max a.1 (max a.2.1 a.2.2) = 1 at H
      rw [er,et,max_eq_left ha.1.2.1.1,max_eq_right ha.1.2.1.1] at H
      exact H.symm ▸ zero_lt_one
    apply (hP es).1
    apply ContinuousLinearMap.ext
    rintro ⟨y,t⟩
    have he := D ((y,t),(0,0))
    simp [et,es.ne'] at he
    exact he
  have hs : 0 < a.2.1 := by
    by_contra! hs
    have es := le_antisymm hs ha.1.2.1.1
    apply (hQ ht).1
    apply ContinuousLinearMap.ext
    rintro ⟨y,t⟩
    have he := D ((y,0),(0,t))
    simp [es,ht.ne'] at he
    exact he
  refine lt_min ?_ (lt_min hs ht)
  by_contra! hr
  have er := le_antisymm hr ha.1.1.1
  apply (hQ ht).2
  apply ContinuousLinearMap.ext
  rintro ⟨x,t⟩
  have he := D ((0,0),(x,t))
  simp [er,ht.ne',show ((0 : E l),(0 : E n)) = 0 from rfl,
    show ((0 : E l × E n),(0 : E N)) = 0 from rfl] at he
  exact he

lemma mixed_continuous (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ) :
    Continuous (fun p : Ratios × Cross l n N M => fderiv ℝ (mixed φ ψ z p.1) p.2) := by
  have h := mixed_smooth φ ψ z hp hq
  have e : (fun p : Ratios × Cross l n N M => fderiv ℝ (mixed φ ψ z p.1) p.2) =
      fun p => (fderiv ℝ (Function.uncurry (mixed φ ψ z)) p).comp
        (ContinuousLinearMap.inr ℝ Ratios (Cross l n N M)) := by
    funext p
    exact ((h.differentiable (by simp) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  rw [e]
  exact (h.continuous_fderiv (by simp)).clm_comp continuous_const

def edge (b c : ℝ) (a : Ratios) :=
  max (min a.1 (min a.2.1 a.2.2)) (max (b*a.2.1) (c*a.2.2))

/-- With a nonzero flag the corresponding annulus is treated by rapid
decay unless its normalized frequency is small. -/
lemma collar (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ) (hz : z.2 ≠ 0)
    {K : Set (Cross l n N M)} (hk : IsCompact K) (b c : ℝ)
    (hP : b ≤ 0 → ∀ w ∈ K, regularLegs φ (firstArg z.1 w))
    (hQ : c ≤ 0 → ∀ w ∈ K, regularLegs ψ (secondArg w)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ scales, edge b c a < δ →
      ∀ w ∈ K, δ ≤ ‖fderiv ℝ (mixed φ ψ z a) w‖ := by
  let f := fun p : Ratios × Cross l n N M =>
    max (edge b c p.1) ‖fderiv ℝ (mixed φ ψ z p.1) p.2‖
  have hf : Continuous f :=
    Continuous.max (by unfold edge; fun_prop) (mixed_continuous φ ψ z hp hq).norm
  have pos : ∀ p ∈ scales ×ˢ K, 0 < f p := by
    rintro ⟨a,w⟩ ⟨ha,hw⟩
    change 0 < max (edge b c a) ‖fderiv ℝ (mixed φ ψ z a) w‖
    by_contra! he
    obtain ⟨he,hd⟩ := max_le_iff.mp he
    obtain ⟨hm,hbc⟩ := max_le_iff.mp he
    exact hm.not_gt (interior_of_stationary φ ψ z hp hq hz ha w
      (fun hs => hP (le_of_not_gt fun h => (max_le_iff.mp hbc).1.not_gt (mul_pos h hs)) w hw)
      (fun ht => hQ (le_of_not_gt fun h => (max_le_iff.mp hbc).2.not_gt (mul_pos h ht)) w hw)
      (norm_le_zero_iff.mp hd))
  obtain ⟨δ,hδ,h⟩ := (compact_scales.prod hk).exists_forall_le' hf.continuousOn pos
  refine ⟨δ,hδ,fun a ha he w hw => ?_⟩
  exact (le_max_iff.mp (h (a,w) ⟨ha,hw⟩)).resolve_left he.not_ge

lemma mixed_ibp (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ)
    {K : Set (Cross l n N M)} (hk : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} {g : ι → Cross l n N M → ℂ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (ht : ∀ i, tsupport (g i) ⊆ K)
    (d : ℕ) (hj : jets K d g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ scales,
      (∀ w ∈ K, δ ≤ ‖fderiv ℝ (mixed φ ψ z a) w‖) →
      ∀ i L, 1 ≤ L →
      ‖∫ w, Complex.exp (Complex.I * ↑(L * mixed φ ψ z a w)) * g i w‖ ≤
        C * (L ^ d)⁻¹ := by
  obtain ⟨B,hB⟩ := jets.common hj
  have hh := mixed_smooth φ ψ z hp hq
  have h (k : ℕ) := (compact_scales.prod hk).exists_bound_of_continuousOn
    (hh.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  choose D hD using h
  obtain ⟨A,hA⟩ := ((Set.finite_Iic (d+1)).image D).bddAbove
  have : Measure.IsAddHaarMeasure (volume : Measure (Cross l n N M)) := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod (E l) (E N),Measure.volume_eq_prod (E n) (E M)]
    infer_instance
  obtain ⟨C,hC,hest⟩ := Shells.uniformIBP (volume : Measure (Cross l n N M)) hk d δ (max A B) hδ
  refine ⟨C,hC,fun a ha hl i L hL => ?_⟩
  simp only [Complex.ofReal_mul,← mul_assoc Complex.I]
  have hs : ContDiff ℝ ∞ (mixed φ ψ z a) :=
    hh.comp (contDiff_const.prodMk contDiff_id)
  refine hest _ _ Set.univ isOpen_univ hs.contDiffOn (hg i) (ht i) ?_ L hL
  intro w hw
  refine ⟨Set.mem_univ _,hl w (ht i hw),?_,?_⟩
  · intro k hkd
    apply (sliceJet hh a k w).trans
    exact (hD k (a,w) ⟨ha,ht i hw⟩).trans ((hA (Set.mem_image_of_mem D
      (show k ∈ Set.Iic (d+1) from hkd))).trans (le_max_left _ _))
  · intro k hkd
    exact (hB i w (ht i hw) k hkd).trans (le_max_right _ _)

/-- The normalized phase admits arbitrary inverse powers of the maximum
scale on the exterior. A flagged leg needs only a pointwise rapid estimate
when its own frequency is comparable to the maximum. -/
lemma mixed_decay (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ) (hz : z.2 ≠ 0)
    {K : Set (Cross l n N M)} (hk : IsCompact K) (b c : ℝ)
    (hP : b ≤ 0 → ∀ w ∈ K, regularLegs φ (firstArg z.1 w))
    (hQ : c ≤ 0 → ∀ w ∈ K, regularLegs ψ (secondArg w)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type} (g : ι → Cross l n N M → ℂ),
    (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, tsupport (g i) ⊆ K) →
    ∀ d : ℕ, jets K d g → ∀ D : ℝ, 0 ≤ D →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ scales, min a.1 (min a.2.1 a.2.2) < δ →
      ∀ i L, 1 ≤ L →
      (δ ≤ max (b*a.2.1) (c*a.2.2) → ∀ w ∈ K, ‖g i w‖ ≤ D * (L ^ d)⁻¹) →
      ‖∫ w, Complex.exp (Complex.I * ↑(L * mixed φ ψ z a w)) * g i w‖ ≤
        C * (L ^ d)⁻¹ := by
  obtain ⟨δ,hδ,h⟩ := collar φ ψ z hp hq hz hk b c hP hQ
  refine ⟨δ,hδ,?_⟩
  intro ι g hg ht d hj D hD
  obtain ⟨C,hC,hest⟩ := mixed_ibp φ ψ z hp hq hk hδ hg ht d hj
  refine ⟨max C (D * volume.real K),le_max_of_le_left hC,?_⟩
  intro a ha hm i L hL hr
  rcases lt_or_ge (max (b*a.2.1) (c*a.2.2)) δ with he|he
  · exact (hest a ha (h a ha (max_lt hm he)) i L hL).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun w hw => by
    simp [image_eq_zero_of_notMem_tsupport (fun h => hw (ht i h))]),
    mul_right_comm _ (volume.real K)]
  apply norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
  intro w hw
  simpa [norm_mul,Complex.norm_exp,Complex.mul_re] using hr he w hw
end Collar

section Pieces

/-- One regular or rapidly decreasing term on a fixed compact frequency shell.
The flag is positive for the terms with rapid decay. -/
structure ShellPiece (l n N : ℕ) where
  K : Set (Space l n N)
  compact : IsCompact K
  phase : Space l n N → ℝ
  smooth : ContDiff ℝ ∞ phase
  amp : Radius → Space l n N → ℂ
  supp : ∀ S, tsupport (amp S) ⊆ K
  diff : ∀ S, ContDiff ℝ ∞ (amp S)
  bounds : ∀ d : ℕ, jets K d amp
  flag : ℝ
  regular : flag ≤ 0 → ∀ q ∈ K, regularLegs phase q
  decay : ∀ d : ℕ, 0 < flag → ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Radius, ∀ q ∈ K,
    ‖amp S q‖ ≤ C * ((S.val : ℝ) ^ d)⁻¹

variable (P : Patch Y X N)

lemma annular_pieces {ρ : E N → ℂ} (hρ : Shells.annular ρ) :
    ∃ A B : ShellPiece l n N, A.K ⊆ P.Ω ∧ B.K ⊆ P.Ω ∧
    (∀ q ∈ A.K, A.phase =ᶠ[𝓝 q] P.φ) ∧ (∀ q ∈ B.K, B.phase =ᶠ[𝓝 q] P.φ) ∧
    ∀ S : Radius, ∀ q, A.amp S q + B.amp S q = rayAmplitude P S q * ρ q.2 := by
  obtain ⟨K,hs,hk,ht⟩ := commonShell P hρ
  obtain ⟨φ,hφ,he⟩ := extendedPhase P hk hs
  obtain ⟨c,hc,b,hb,hgood,hbad⟩ := separateShell P hk hs
  let s := phaseOrder (l+n) N P.order
  have hsym : phaseBounds (rays K) s P.a := by
    simpa [s,Module.finrank_prod,E,finrank_euclideanSpace_fin] using
      symbolRays P.rep.2.2.2.1.1 hk (hs.trans P.rep.1)
  let make := fun (g : Space l n N → ℂ) (hg : ContDiff ℝ ∞ g) (t : ℝ)
      (h₁ : t ≤ 0 → ∀ q ∈ K ∩ tsupport g, c ≤ FioLimits.slope P q)
      (h₂ : 0 < t → ∀ q ∈ K ∩ tsupport g, q ∉ phaseEssentialSupport P.a) =>
    (show ShellPiece l n N from {
      K := K ∩ tsupport g
      compact := hk.inter_right (isClosed_tsupport _)
      phase := φ
      smooth := hφ
      amp := fun S => normalizedWeight P ρ g s S.val
      supp := fun S _ h => ⟨ht _ (zero_lt_one.trans_le S.property)
        (weightSupp P s S.val h).1,(weightSupp P s S.val h).2⟩
      diff := fun S => weightSmooth P hρ hg s (zero_lt_one.trans_le S.property)
      bounds := by
        intro d k hkd
        obtain ⟨D,hD,h⟩ := weightJets P hρ hg hk hs hsym (r := fun S : Radius => S.val)
          (fun S => S.property) d k hkd
        exact ⟨D,hD,fun S q hq => h S q hq.1⟩
      flag := t
      regular := by
        intro h q hq
        have hpos := hc.trans_le (h₁ h q hq)
        unfold regularLegs
        rw [(he q hq.1).fderiv_eq]
        simpa [FioLimits.slope,lt_min_iff,norm_pos_iff] using hpos
      decay := by
        intro d h
        obtain ⟨D,hD,hD'⟩ := ray_bound P (hk.inter_right (isClosed_tsupport g))
          (fun _ hq => hs hq.1) d (.inr (h₂ h))
        obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
          ((hρ.1.continuous.comp continuous_snd).mul hg.continuous).continuousOn
        refine ⟨D * max B 0,by positivity,fun S q hq => ?_⟩
        change ‖rayAmplitude P S q * (ρ q.2 * g q)‖ ≤ _
        rw [norm_mul,mul_right_comm D]
        exact mul_le_mul (hD' S S.property q hq) ((hB q hq.1).trans (le_max_left _ _))
          (norm_nonneg _) (by have : 0 < S.val := zero_lt_one.trans_le S.property; positivity)
    })
  refine ⟨make b hb 0 (fun _ => hgood) (fun h => (lt_irrefl _ h).elim),
    make (fun q => 1 - b q) (contDiff_const.sub hb) 1
      (fun h => (not_le.mpr zero_lt_one h).elim) (fun _ => hbad),
    fun _ h => hs h.1,fun _ h => hs h.1,fun q h => he q h.1,fun q h => he q h.1,?_⟩
  intro S q
  change rayAmplitude P S q * (ρ q.2 * b q) +
    rayAmplitude P S q * (ρ q.2 * (1 - b q)) = _
  ring

lemma low_piece {χ : E N → ℂ} (hc : FrequencyCutoff χ) :
    ∃ A : ShellPiece l n 0, A.phase = 0 ∧
      ∀ q, A.amp ⟨1,show (1 : ℝ) ≤ 1 from le_rfl⟩ q = cut P χ 1 q.1 := by
  obtain ⟨U,V,hU,_,hV,_,hs⟩ := P.properSupport
  let K : Set (Space l n 0) := (U ×ˢ V) ×ˢ {0}
  have hk : IsCompact K := (hU.prod hV).prod isCompact_singleton
  let f : Space l n 0 → ℂ := fun q => cut P χ 1 q.1
  have hf : ContDiff ℝ ∞ f := (cut_smooth P hc zero_lt_one).comp contDiff_fst
  have ht : tsupport f ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro q hq
    exact ⟨cut_support P hU hV hs χ 1 (subset_tsupport _ hq),Subsingleton.elim _ _⟩
  refine ⟨{
    K := K
    compact := hk
    phase := 0
    smooth := contDiff_const
    amp := fun S => if S.val = 1 then f else 0
    supp := by intro S; split; exact ht; simp
    diff := by intro S; split; exact hf; exact contDiff_const
    bounds := by
      intro d k hkd
      obtain ⟨C,hC,h⟩ := fixedJets (ι := Radius) (j := d) hk hf k hkd
      refine ⟨C,hC,fun S q hq => ?_⟩
      dsimp only
      split
      · exact h S q hq
      simpa using hC
    flag := 1
    regular := fun h => (not_le.mpr zero_lt_one h).elim
    decay := by
      intro d _
      obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
      refine ⟨max C 0,le_max_right _ _,fun S q hq => ?_⟩
      split
      · rename_i e
        simpa [e] using (hC q hq).trans (le_max_left C 0)
      simp only [Pi.zero_apply,norm_zero]
      have : 0 < S.val := zero_lt_one.trans_le S.property
      positivity
    },rfl,fun q => by simp [f]⟩

namespace ShellPiece
variable (A : ShellPiece l n N) (B : ShellPiece l n M) (z : E n × E n)

def joint : Set (Cross l n N M) :=
  firstArg z.1 ⁻¹' A.K ∩ secondArg ⁻¹' B.K

lemma joint_compact : IsCompact (A.joint B z) := by
  let f : Space l n N × Space l n M → Cross l n N M :=
    fun p => ((p.1.1.1,p.1.2),p.2.1.2,p.2.2)
  apply ((A.compact.prod B.compact).image (show Continuous f by unfold f; fun_prop)).of_isClosed_subset
  · exact (A.compact.isClosed.preimage (by unfold firstArg; fun_prop)).inter
      (B.compact.isClosed.preimage (by unfold secondArg; fun_prop))
  intro w hw
  exact ⟨(firstArg z.1 w,secondArg w),hw,rfl⟩

def tensor (S T : Radius) (w : Cross l n N M) :=
  star (A.amp S (firstArg z.1 w)) * B.amp T (secondArg w)

lemma tensor_supp (S T : Radius) : tsupport (A.tensor B z S T) ⊆ A.joint B z := by
  apply closure_minimal _ (A.joint_compact B z).isClosed
  intro w hw
  change star (A.amp S (firstArg z.1 w)) * B.amp T (secondArg w) ≠ 0 at hw
  exact ⟨A.supp S (subset_tsupport _ (by simpa using left_ne_zero_of_mul hw)),
    B.supp T (subset_tsupport _ (right_ne_zero_of_mul hw))⟩

lemma tensor_diff (S T : Radius) : ContDiff ℝ ∞ (A.tensor B z S T) := by
  have hf := A.diff S
  have hg := B.diff T
  unfold tensor firstArg secondArg
  simp only [Complex.star_def,← Complex.conjCLE_apply]
  fun_prop

lemma tensor_jets {ι : Type} (S T : ι → Radius) (d : ℕ) :
    jets (A.joint B z) d (fun i => A.tensor B z (S i) (T i)) := by
  let f := fun i => fun w : Cross l n N M => A.amp (S i) (firstArg z.1 w)
  let g := fun i => B.amp (T i) ∘ rightMap l n N M
  have hf (i) : ContDiff ℝ ∞ (f i) :=
    (A.diff (S i)).comp (show ContDiff ℝ ∞ (firstArg (l := l) (N := N) (M := M) z.1)
      by unfold firstArg; fun_prop)
  have hg (i) : ContDiff ℝ ∞ (g i) := (B.diff (T i)).comp (rightMap l n N M).contDiff
  have hj : jets (A.joint B z) d g := by
    have h := pullJets (f := B.amp) B.diff (B.bounds d) (rightMap l n N M)
      (S := A.joint B z) (fun _ hw => hw.2)
    intro k hk
    obtain ⟨D,hD,h⟩ := h k hk
    exact ⟨D,hD,fun i => h (T i)⟩
  have hi : jets (A.joint B z) d (fun i => Complex.conjLIE ∘ f i) := by
    intro k hk
    obtain ⟨D,hD,h⟩ := A.bounds d k hk
    let L := leftMap l n N M
    let p : Space l n N := ((0,z.1),0)
    refine ⟨D * ‖L‖ ^ k,by positivity,fun i w hw => ?_⟩
    have e (v : Cross l n N M) : p + L v = firstArg z.1 v := by
      simp [p,L,leftMap,leftIn,firstArg]
    have eq : f i = (fun q => A.amp (S i) (p+q)) ∘ L := by
      funext v
      simp only [Function.comp_apply,e,f]
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left,eq]
    apply (pullLinear (g := fun q => A.amp (S i) (p+q))
      ((A.diff (S i)).comp ((contDiff_const (c := p)).add contDiff_id)) L k w).trans
    rw [iteratedFDeriv_comp_add_left,e]
    exact mul_le_mul_of_nonneg_right (h (S i) _ hw.1) (by positivity)
  exact mulJets (f := fun i => Complex.conjLIE ∘ f i) (g := g)
    (fun i => Complex.conjCLE.contDiff.comp (hf i)) hg hi hj

lemma uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ S q, q ∈ A.K → ‖A.amp S q‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := A.bounds 0 0 le_rfl
  exact ⟨C,hC,fun S q hq => by simpa using h S q hq⟩

lemma rapid {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Radius, ∀ L : ℝ, 1 ≤ L → δ ≤ A.flag * (S.val / L) →
      ∀ q ∈ A.K, ‖A.amp S q‖ ≤ C * (L ^ d)⁻¹ := by
  rcases le_or_gt A.flag 0 with hf|hf
  · refine ⟨0,le_rfl,fun S L hL h => ?_⟩
    have hs : 0 < S.val := zero_lt_one.trans_le S.property
    exact (hδ.not_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg hf (by positivity)))).elim
  obtain ⟨C,hC,h⟩ := A.decay d hf
  refine ⟨C * ((δ/A.flag)^d)⁻¹,by positivity,fun S L hL he q hq => ?_⟩
  have hL' := zero_lt_one.trans_le hL
  have hl : δ/A.flag * L ≤ S.val :=
    (le_div_iff₀ hL').mp ((div_le_iff₀' hf).mpr he)
  apply (h S q hq).trans
  rw [mul_assoc,← mul_inv,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hl d)) hC

lemma tensor_rapid {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S T : Radius, ∀ L : ℝ, 1 ≤ L →
      δ ≤ max (A.flag * (S.val/L)) (B.flag * (T.val/L)) →
      ∀ w ∈ A.joint B z, ‖A.tensor B z S T w‖ ≤ C * (L ^ d)⁻¹ := by
  obtain ⟨D,hD,hd⟩ := A.rapid hδ d
  obtain ⟨G,hG,hg⟩ := B.rapid hδ d
  obtain ⟨U,hU,hu⟩ := A.uniform
  obtain ⟨V,hV,hv⟩ := B.uniform
  refine ⟨max (D*V) (U*G),by positivity,fun S T L hL he w hw => ?_⟩
  rw [tensor,norm_mul,norm_star]
  rcases le_max_iff.mp he with h|h
  · apply (mul_le_mul (hd S L hL h _ hw.1) (hv T _ hw.2) (norm_nonneg _) (by positivity)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  apply (mul_le_mul (hu S _ hw.1) (hg T L hL h _ hw.2) (norm_nonneg _) hU).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

set_option maxHeartbeats 240000
def largest (R S T : ℝ) := max R (max S T)

lemma normalized_scales {R S T : ℝ} (hr : 1 ≤ R) (hs : 1 ≤ S) (ht : 1 ≤ T) :
    let L := largest R S T
    (R/L,S/L,T/L) ∈ scales := by
  let L := largest R S T
  have hR : R ≤ L := le_max_left _ _
  have hS : S ≤ L := le_max_of_le_right (le_max_left _ _)
  have hT : T ≤ L := le_max_of_le_right (le_max_right _ _)
  have hL := zero_lt_one.trans_le (hr.trans hR)
  refine ⟨⟨⟨by positivity,(div_le_one hL).mpr hR⟩,⟨by positivity,(div_le_one hL).mpr hS⟩,
    ⟨by positivity,(div_le_one hL).mpr hT⟩⟩,?_⟩
  change max (R/L) (max (S/L) (T/L)) = 1
  rw [max_div_div_right hL.le,max_div_div_right hL.le]
  exact div_self hL.ne'

def oscillatory (R : ℝ) (S T : Radius) (g : Cross l n N M → ℂ) :=
  ∫ w, Complex.exp (Complex.I * ↑(T.val * B.phase (secondArg w) -
    S.val * A.phase (firstArg z.1 w) + R * (object z).2 (w.2.1-z.1))) *
    (g w * A.tensor B z S T w)

theorem unequal (hz : z.2 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type} (g : ι → Cross l n N M → ℂ),
      (∀ i, ContDiff ℝ ∞ (g i)) → ∀ d : ℕ, jets (A.joint B z) d g →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i (R : ℝ) (S T : Radius), 1 ≤ R →
      let L := largest R S T
      min (R/L) (min (S.val/L) (T.val/L)) < δ →
      ‖A.oscillatory B z R S T (g i)‖ ≤ C * (L ^ d)⁻¹ := by
  obtain ⟨δ,hδ,h⟩ := mixed_decay A.phase B.phase z A.smooth B.smooth hz
    (A.joint_compact B z) A.flag B.flag (fun h _ hw => A.regular h _ hw.1)
      (fun h _ hw => B.regular h _ hw.2)
  refine ⟨δ,hδ,?_⟩
  intro ι g hg d hj
  let f := fun p : ι × Radius × Radius => g p.1
  let t := fun p : ι × Radius × Radius => A.tensor B z p.2.1 p.2.2
  have hf (p) : ContDiff ℝ ∞ (f p) := hg _
  have ht (p) : ContDiff ℝ ∞ (t p) := A.tensor_diff B z _ _
  have hfj : jets (A.joint B z) d f := by
    intro k hk
    obtain ⟨D,hD,hb⟩ := hj k hk
    exact ⟨D,hD,fun p => hb p.1⟩
  have htj : jets (A.joint B z) d t :=
    A.tensor_jets (ι := ι × Radius × Radius) B z (fun p => p.2.1) (fun p => p.2.2) d
  obtain ⟨D,hD,hr⟩ := A.tensor_rapid B z hδ d
  obtain ⟨E,hE,he⟩ := hj 0 (Nat.zero_le _)
  obtain ⟨C,hC,hest⟩ := h (ι := ι × Radius × Radius) (fun p w => f p w * t p w) (fun p => (hf p).mul (ht p))
    (fun p _ hw => A.tensor_supp B z p.2.1 p.2.2 (tsupport_mul_subset_right (f := f p) (g := t p) hw)) d
    (mulJets (f := f) (g := t) hf ht hfj htj) (E*D) (mul_nonneg hE hD)
  refine ⟨C,hC,?_⟩
  intro i R S T hR L hm
  have hL : 1 ≤ L := hR.trans (le_max_left _ _)
  have hL' := (zero_lt_one.trans_le hL).ne'
  let a : Ratios := (R/L,S.val/L,T.val/L)
  have eq (w : Cross l n N M) : L * mixed A.phase B.phase z a w =
      T.val * B.phase (secondArg w) - S.val * A.phase (firstArg z.1 w) +
      R * (object z).2 (w.2.1-z.1) := by
    simp only [a,mixed,mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ hL']
  unfold oscillatory
  simp_rw [← eq]
  refine hest a (normalized_scales (S := S.val) (T := T.val) hR S.property T.property) hm (i,S,T) L hL ?_
  intro hmax w hw
  rw [norm_mul,mul_assoc]
  have hi : ‖f (i,S,T) w‖ ≤ E := by simpa [f] using he i w hw
  exact mul_le_mul hi (hr S T L hL hmax w hw) (norm_nonneg _) hE

end ShellPiece
end Pieces

section Enlargement
variable (P : Patch Y X N) (Q : Patch Y X M) (z : E n × E n)

def stretch (s t : ℝ) (w : Cross l n N M) : Cross l n N M :=
  ((w.1.1,s • w.1.2),(w.2.1,t • w.2.2))

lemma enlarge {K : Set (Cross l n N M)} (hk : IsCompact K)
    (hs : K ⊆ domain P Q z.1) {δ : ℝ} (hδ : 0 < δ)
    {b : Cross l n N M → ℝ} (hb : HasCompactSupport b) (ht : tsupport b ⊆ domain P Q z.1) :
    ∃ a : Cross l n N M → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
    tsupport a ⊆ domain P Q z.1 ∧ (∀ w ∈ tsupport b, a w = 1) ∧
    ∀ w ∈ K, ∀ s ∈ Set.Icc δ δ⁻¹, ∀ t ∈ Set.Icc δ δ⁻¹, a (stretch s t w) = 1 := by
  let D := Set.Icc δ δ⁻¹
  let f : (ℝ × ℝ) × Cross l n N M → Cross l n N M :=
    fun p => stretch p.1.1 p.1.2 p.2
  let H := tsupport b ∪ f '' ((D ×ˢ D) ×ˢ K)
  have hc : IsCompact H := hb.isCompact.union
    (((isCompact_Icc.prod isCompact_Icc).prod hk).image (show Continuous f by
      unfold f stretch; fun_prop))
  have sub : H ⊆ domain P Q z.1 := by
    apply Set.union_subset ht
    rintro _ ⟨⟨⟨s,t⟩,w⟩,⟨⟨hs',ht'⟩,hw⟩,rfl⟩
    exact ⟨(P.rep.2.1.1.1.2 _ (hs hw).1).2 s (hδ.trans_le hs'.1),
      (Q.rep.2.1.1.1.2 _ (hs hw).2).2 t (hδ.trans_le ht'.1)⟩
  obtain ⟨L,hl,hsl,hls⟩ := exists_compact_between hc (domain_open P Q z.1) sub
  obtain ⟨a,ha,_,he,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hc.isClosed hsl
  have hta : tsupport a ⊆ L := closure_minimal (he ▸ interior_subset) hl.isClosed
  exact ⟨a,ha,hl.of_isClosed_subset isClosed_closure hta,hta.trans hls,
    fun w hw => (ho w).mp (.inl hw),
    fun w hw s hs' t ht' => (ho _).mp (.inr ⟨((s,t),w),⟨⟨hs',ht'⟩,hw⟩,rfl⟩)⟩

end Enlargement
set_option maxHeartbeats 300000
section Multipliers

lemma compact_parameters {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set W} (hk : IsCompact K)
    {J : Set U} (hc : IsCompact J) {f : U × W → ℂ} (hf : ContDiff ℝ ∞ f)
    {ι : Type} (p : ι → U) (hp : ∀ i, p i ∈ J) (d : ℕ) :
    jets K d (fun i w => f (p i,w)) := by
  intro k _
  obtain ⟨C,hC⟩ := (hc.prod hk).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  exact ⟨max C 0,le_max_right _ _,fun i w hw =>
    (sliceJet hf (p i) k w).trans ((hC _ ⟨hp i,hw⟩).trans (le_max_left _ _))⟩

lemma compact_ratio {K : Set (Space l n N)} (hk : IsCompact K)
    (hn : ∀ q ∈ K, q.2 ≠ 0) {T : Set (E N)} (ht : IsCompact T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ K, ∀ s : ℝ, s • q.2 ∈ T → ‖s‖ ≤ L := by
  obtain ⟨c,hc,h⟩ := hk.exists_forall_le' continuous_snd.norm.continuousOn
    (fun q hq => norm_pos_iff.mpr (hn q hq))
  obtain ⟨D,hD⟩ := ht.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max D 0 / c,by positivity,fun q hq s hs => (le_div_iff₀ hc).mpr ?_⟩
  apply (mul_le_mul_of_nonneg_left (h q hq) (norm_nonneg s)).trans
  rw [← norm_smul]
  exact (hD _ hs).trans (le_max_left _ _)

variable (A : ShellPiece l n N) (B : ShellPiece l n M) (z : E n × E n)

def multiplier (χ : E N → ℂ) (ψ : E M → ℂ) (a : Cross l n N M → ℝ) (u : TestSpace X)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) (w : Cross l n N M) :=
  (1 - (a (stretch p.1.1 p.1.2 w) : ℂ)) * u w.2.1 *
    star (χ (p.2.1 • w.1.2)) * ψ (p.2.2 • w.2.2)

lemma multiplier_smooth {χ : E N → ℂ} {ψ : E M → ℂ}
    (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    {a : Cross l n N M → ℝ} (ha : ContDiff ℝ ∞ a) (u : TestSpace X) :
    ContDiff ℝ ∞ (Function.uncurry (multiplier χ ψ a u)) := by
  have hχ := hc.1
  have hψ := hd.1
  have hu := u.contDiff
  unfold Function.uncurry multiplier stretch
  simp only [Complex.star_def,← Complex.conjCLE_apply,← Complex.ofRealCLM_apply]
  fun_prop

lemma clamp_ratio {K : Set (Space l n N)} (hk : IsCompact K)
    (hn : ∀ q ∈ K, q.2 ≠ 0) {T : Set (E N)} (ht : IsCompact T) :
    ∃ J : Set ℝ, IsCompact J ∧ ∃ f : ℝ → ℝ, (∀ s, f s ∈ J) ∧
    ∀ q ∈ K, ∀ s : ℝ, s ≠ f s → s • q.2 ∉ T ∧ f s • q.2 ∉ T := by
  obtain ⟨L,hL,h⟩ := compact_ratio hk hn ht
  let f := fun s : ℝ => if ‖s‖ ≤ L then s else L+1
  refine ⟨Metric.closedBall 0 (L+1),isCompact_closedBall _ _,f,?_,?_⟩
  · intro s
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold f
    split
    · linarith
    rw [Real.norm_of_nonneg (by positivity)]
  intro q hq s hs
  have e : ¬ ‖s‖ ≤ L := fun he => hs (ite_eq_left he).symm
  refine ⟨fun ht => e (h q hq s ht),fun ht => ?_⟩
  have h' := h q hq _ ht
  rw [show f s = L+1 from ite_eq_right e,Real.norm_of_nonneg (by positivity)] at h'
  linarith

abbrev Four := (ℝ × ℝ) × ℝ × ℝ

lemma bounded_parameters (hA : ∀ q ∈ A.K, q.2 ≠ 0) (hB : ∀ q ∈ B.K, q.2 ≠ 0)
    {χ : E N → ℂ} {ψ : E M → ℂ} (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    {a : Cross l n N M → ℝ} (hk : HasCompactSupport a) (u : TestSpace X) :
    ∃ J : Set Four, IsCompact J ∧ ∃ f : Four → Four, (∀ p, f p ∈ J) ∧
      ∀ p, Set.EqOn (multiplier χ ψ a u p) (multiplier χ ψ a u (f p)) (A.joint B z) := by
  obtain ⟨I,hI,g,hg,hg'⟩ := clamp_ratio A.compact hA (hc.2.1.isCompact.union
    (hk.isCompact.image continuous_fst.snd))
  obtain ⟨J,hJ,h,hh,hh'⟩ := clamp_ratio B.compact hB (hd.2.1.isCompact.union
    (hk.isCompact.image continuous_snd.snd))
  refine ⟨(I ×ˢ J) ×ˢ I ×ˢ J,(hI.prod hJ).prod (hI.prod hJ),
    fun p => ((g p.1.1,h p.1.2),g p.2.1,h p.2.2),fun _ => ⟨⟨hg _,hh _⟩,hg _,hh _⟩,?_⟩
  rintro ⟨⟨s,t⟩,v,w⟩ x hx
  have hl := hg' (firstArg z.1 x) hx.1
  have hr := hh' (secondArg x) hx.2
  simp only [firstArg,secondArg] at hl hr
  have eχ : χ (v • x.1.2) = χ (g v • x.1.2) := by
    by_cases e : v = g v
    · exact congrArg (fun r => χ (r • x.1.2)) e
    rw [image_eq_zero_of_notMem_tsupport (fun ht => (hl v e).1 (.inl ht)),
      image_eq_zero_of_notMem_tsupport (fun ht => (hl v e).2 (.inl ht))]
  have eψ : ψ (w • x.2.2) = ψ (h w • x.2.2) := by
    by_cases e : w = h w
    · exact congrArg (fun r => ψ (r • x.2.2)) e
    rw [image_eq_zero_of_notMem_tsupport (fun ht => (hr w e).1 (.inl ht)),
      image_eq_zero_of_notMem_tsupport (fun ht => (hr w e).2 (.inl ht))]
  have ea : a (stretch s t x) = a (stretch (g s) (h t) x) := by
    by_cases es : s = g s
    · by_cases et : t = h t
      · rw [← es,← et]
      exact (image_eq_zero_of_notMem_tsupport (fun ht => (hr t et).1 (.inr ⟨_,ht,rfl⟩))).trans
        (image_eq_zero_of_notMem_tsupport (fun ht => (hr t et).2 (.inr ⟨_,ht,rfl⟩))).symm
    exact (image_eq_zero_of_notMem_tsupport (fun ht => (hl s es).1 (.inr ⟨_,ht,rfl⟩))).trans
      (image_eq_zero_of_notMem_tsupport (fun ht => (hl s es).2 (.inr ⟨_,ht,rfl⟩))).symm
  simp only [multiplier,eχ,eψ,ea]

lemma comparable {δ R S L : ℝ} (hδ : 0 < δ) (hr : 0 < R) (hrL : R ≤ L)
    (hsL : S ≤ L) (hR : δ ≤ R/L) (hS : δ ≤ S/L) : S/R ∈ Set.Icc δ δ⁻¹ := by
  have hl := hr.trans_le hrL
  refine ⟨(le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left hrL hδ.le).trans
    ((le_div_iff₀ hl).mp hS)),?_⟩
  rw [← one_div,div_le_div_iff₀ hr hδ,one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hsL hδ.le).trans ((le_div_iff₀ hl).mp hR)

theorem annular_decay (X : Opens (E n)) (hz : z.2 ≠ 0) (hA : ∀ q ∈ A.K, q.2 ≠ 0)
    (hB : ∀ q ∈ B.K, q.2 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {χ : E N → ℂ} {ψ : E M → ℂ}, FrequencyCutoff χ →
      FrequencyCutoff ψ → ∀ {a : Cross l n N M → ℝ}, ContDiff ℝ ∞ a → HasCompactSupport a →
      (∀ w ∈ A.joint B z, ∀ s ∈ Set.Icc δ δ⁻¹, ∀ t ∈ Set.Icc δ δ⁻¹, a (stretch s t w) = 1) →
      ∀ (u : TestSpace X) (d : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (S T : Radius), 1 ≤ R →
      ∀ v w : ℝ, ‖A.oscillatory B z R S T
        (multiplier χ ψ a u ((S.val/R,T.val/R),v,w))‖ ≤
          C * (ShellPiece.largest R S T ^ d)⁻¹ := by
  obtain ⟨δ,hδ,h⟩ := A.unequal B z hz
  refine ⟨δ,hδ,?_⟩
  intro χ ψ hc hd a ha hk ho u d
  obtain ⟨J,hJ,f,hf,he⟩ := bounded_parameters (a := a) (χ := χ) (ψ := ψ) A B z hA hB hc hd hk u
  have hm := multiplier_smooth hc hd ha u
  let g := fun p : Four => fun w : Cross l n N M => Function.uncurry (multiplier χ ψ a u) (f p,w)
  have hg (p : Four) : ContDiff ℝ ∞ (g p) := by
    have hpair : ContDiff ℝ ∞ (fun x : Cross l n N M => (f p,x)) := contDiff_const.prodMk contDiff_id
    exact hm.comp hpair
  obtain ⟨C,hC,hest⟩ := h (ι := Four) g hg d (compact_parameters (f := Function.uncurry (multiplier χ ψ a u)) (A.joint_compact B z) hJ hm f hf d)
  refine ⟨C,hC,?_⟩
  intro R S T hr v w
  let L := ShellPiece.largest R S T
  let p : Four := ((S.val/R,T.val/R),v,w)
  have hrL : R ≤ L := le_max_left _ _
  have hpos := zero_lt_one.trans_le hr
  have hl := hpos.trans_le hrL
  by_cases hsmall : min (R/L) (min (S.val/L) (T.val/L)) < δ
  · apply le_trans _ (hest p R S T hr hsmall)
    apply le_of_eq
    apply congrArg norm
    unfold ShellPiece.oscillatory
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ A.joint B z
    · change _ * (multiplier χ ψ a u p x * _) = _
      rw [show multiplier χ ψ a u p x = g p x from he p hx]
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (A.tensor_supp B z S T h))]
  obtain ⟨hR,hst⟩ := le_min_iff.mp (le_of_not_gt hsmall)
  obtain ⟨hs,ht⟩ := le_min_iff.mp hst
  have es := comparable hδ hpos hrL (le_max_of_le_right (le_max_left _ _)) hR hs
  have et := comparable hδ hpos hrL (le_max_of_le_right (le_max_right _ _)) hR ht
  have eq : A.oscillatory B z R S T (multiplier χ ψ a u p) = 0 := by
    unfold ShellPiece.oscillatory
    rw [← integral_zero (μ := (volume : Measure (Cross l n N M))) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ A.joint B z
    · simp [multiplier,p,ho x hx _ es _ et]
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (A.tensor_supp B z S T h))]
  change ‖A.oscillatory B z R S T (multiplier χ ψ a u p)‖ ≤ _
  rw [eq,norm_zero]
  exact mul_nonneg hC (inv_nonneg.mpr (pow_nonneg hl.le _))
end Multipliers

section Bridge
set_option maxHeartbeats 1600000

lemma integral_stretch {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (f : Cross l n N M → ℂ) :
    (∫ w, f w) = ((s ^ N * t ^ M : ℝ) : ℂ) * ∫ w, f (stretch s t w) := by
  let L : Cross l n N M →ₗ[ℝ] Cross l n N M :=
    ((1 : E l →ₗ[ℝ] E l).prodMap (s • (1 : E N →ₗ[ℝ] E N))).prodMap
      ((1 : E n →ₗ[ℝ] E n).prodMap (t • (1 : E M →ₗ[ℝ] E M)))
  have hd : LinearMap.det L = s^N * t^M := by
    simp [L,LinearMap.det_prodMap,LinearMap.det_smul,E]
  have hp : 0 < LinearMap.det L := by rw [hd]; positivity
  have : Measure.IsAddHaarMeasure (volume : Measure (Cross l n N M)) := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod (E l) (E N),Measure.volume_eq_prod (E n) (E M)]
    infer_instance
  let e : Cross l n N M ≃ₜ Cross l n N M :=
    ((Homeomorph.refl (E l)).prodCongr (Homeomorph.smul (Units.mk0 s hs.ne'))).prodCongr
      ((Homeomorph.refl (E n)).prodCongr (Homeomorph.smul (Units.mk0 t ht.ne')))
  have h : (∫ w, f (stretch s t w)) = ∫ w, f w ∂Measure.map L volume :=
    (integral_map_equiv e.toMeasurableEquiv f).symm
  rw [h,Measure.map_linearMap_addHaar_eq_smul_addHaar volume hp.ne',integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (inv_pos.mpr hp),Complex.real_smul,
    hd,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀,one_mul]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma bandCut_scale (χ : E N → ℂ) (k : ℕ) (x : E N) :
    bandCut χ (k+1) ((2:ℝ)^k • x) = delta χ x := by
  simp only [bandCut,delta,smul_smul,one_div,inv_pow,pow_succ]
  rw [mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul,one_smul]

variable (P : Patch Y X N)

def shellFactor (χ : E N → ℂ) (ε S : ℝ) (q : Space l n N) :=
  Complex.exp (Complex.I * ↑(S * angle P q)) *
    (rayAmplitude P S q * delta χ q.2 * χ ((ε*S) • q.2))

lemma angle_scale (q : Space l n N) {s : ℝ} (hs : 0 < s) :
    angle P (q.1,s • q.2) = s * angle P q := by
  by_cases h : q ∈ P.Ω
  · simp [angle,h,(P.rep.2.1.1.1.2 q h).2 s hs,P.rep.2.1.1.2.2 q h s hs]
  have he : (q.1,s • q.2) ∉ P.Ω := by
    intro he
    apply h
    simpa [inv_smul_smul₀ hs.ne'] using (P.rep.2.1.1.1.2 _ he).2 _ (inv_pos.mpr hs)
  simp [angle,h,he]

def correction (R S : ℝ) : ℂ :=
  ↑((S/R) ^ phaseOrder (l+n) N P.order : ℝ)

lemma factor_band (χ : E N → ℂ) (ε : ℝ) {R : ℝ} (hr : 0 < R)
    (k : ℕ) (q : Space l n N) :
    let S := (2 : ℝ)^k
    bandCut χ (k+1) (R • (S/R) • q.2) * factor P χ ε R (q.1,(S/R) • q.2) =
      correction P R S * shellFactor P χ ε S q := by
  intro S
  have hs : 0 < S := by unfold S; positivity
  have e : R • (S/R) • q.2 = S • q.2 := by rw [smul_smul,mul_div_cancel₀ _ hr.ne']
  rw [e,bandCut_scale, factor,angle_scale P q (div_pos hs hr),← mul_assoc R,
    mul_div_cancel₀ _ hr.ne']
  simp only [shellFactor,rayAmplitude,correction,e,← smul_smul,Complex.real_smul,
    Real.div_rpow hs.le hr.le,Real.rpow_neg hs.le,Real.rpow_neg hr.le,
    Complex.ofReal_inv,Complex.ofReal_div]
  have hn : (↑(S ^ phaseOrder (l+n) N P.order) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs _).ne'
  field_simp

variable (Q : Patch Y X M) (z : E n × E n)

def paired (R : ℝ) (a : Cross l n N M → ℝ) (u : TestSpace X)
    (F : Space l n N → ℂ) (G : Space l n M → ℂ) :=
  star (wave (R • z.2) z.1) *
    ∫ w : Cross l n N M, (1 - (a w : ℂ)) * star (F (firstArg z.1 w)) *
      (G (secondArg w) * modulate u (R • z.2) w.2.1)

lemma high_scale (χ : E N → ℂ) (ψ : E M → ℂ)
    (u : TestSpace X) (a : Cross l n N M → ℝ) (ε : ℝ) {R : ℝ} (hr : 0 < R)
    (k j : ℕ) :
    let S := (2 : ℝ)^k
    let T := (2 : ℝ)^j
    bandResponse P Q χ ψ z u a (R,ε) (k+1) (j+1) =
      leading l n N M R * ↑((S/R)^N * (T/R)^M) * star (correction P R S) * correction Q R T *
        paired z R (a ∘ stretch (S/R) (T/R)) u (shellFactor P χ ε S) (shellFactor Q ψ ε T) := by
  intro S T
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  rw [bandResponse,integral_stretch (div_pos hs hr) (div_pos ht hr),paired]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  trans leading l n N M R * ↑((S/R)^N * (T/R)^M) *
    star (wave (R • z.2) z.1) * (1 - (a (stretch (S/R) (T/R) w) : ℂ)) *
    star (correction P R S * shellFactor P χ ε S (firstArg z.1 w)) *
    (correction Q R T * shellFactor Q ψ ε T (secondArg w)) * modulate u (R • z.2) w.2.1
  · dsimp only [S,T]
    rw [← factor_band P χ ε hr k (firstArg z.1 w),← factor_band Q ψ ε hr j (secondArg w)]
    simp only [tile,exterior,product,stretch,firstArg,secondArg,star_mul]
    ring
  simp only [star_mul,Function.comp_apply]
  ring

def packet (A : ShellPiece l n N) (χ : E N → ℂ) (ε : ℝ) (S : Radius) (q : Space l n N) :=
  Complex.exp (Complex.I * ↑(S.val * A.phase q)) *
    (A.amp S q * χ ((ε*S.val) • q.2))

lemma shell_split {χ : E N → ℂ} (hc : FrequencyCutoff χ) :
    ∃ A B : ShellPiece l n N, A.K ⊆ P.Ω ∧ B.K ⊆ P.Ω ∧
      ∀ (ε : ℝ) (S : Radius),
        shellFactor P χ ε S = packet A χ ε S + packet B χ ε S := by
  obtain ⟨A,B,hA,hB,ha,hb,he⟩ := annular_pieces P (delta_annular hc)
  have eq (D : ShellPiece l n N) (hD : D.K ⊆ P.Ω)
      (hd : ∀ q ∈ D.K, D.phase =ᶠ[𝓝 q] P.φ) (ε : ℝ) (S : Radius) (q : Space l n N) :
      packet D χ ε S q = Complex.exp (Complex.I * ↑(S.val * angle P q)) *
        (D.amp S q * χ ((ε*S.val) • q.2)) := by
    by_cases h : q ∈ D.K
    · simp [packet,angle,hD h,(hd q h).self_of_nhds]
    simp [packet,image_eq_zero_of_notMem_tsupport (fun ht => h (D.supp S ht))]
  refine ⟨A,B,hA,hB,fun ε S => ?_⟩
  funext q
  rw [Pi.add_apply,eq A hA ha,eq B hB hb,shellFactor,← he]
  ring

lemma paired_packet (A : ShellPiece l n N) (B : ShellPiece l n M)
    (χ : E N → ℂ) (ψ : E M → ℂ) (a : Cross l n N M → ℝ) (u : TestSpace X)
    (ε R : ℝ) (S T : Radius) :
    paired z R (a ∘ stretch (S.val/R) (T.val/R)) u (packet A χ ε S) (packet B ψ ε T) =
      A.oscillatory B z R S T (multiplier χ ψ a u ((S.val/R,T.val/R),ε*S.val,ε*T.val)) := by
  rw [paired,← integral_const_mul,ShellPiece.oscillatory]
  apply integral_congr_ae
  filter_upwards with w
  have hv : modulate u (R • z.2) w.2.1 = wave (R • z.2) w.2.1 * u w.2.1 := rfl
  have he : star (wave (R • z.2) z.1) *
      star (Complex.exp (Complex.I * ↑(S.val * A.phase (firstArg z.1 w)))) *
      Complex.exp (Complex.I * ↑(T.val * B.phase (secondArg w))) *
      wave (R • z.2) w.2.1 =
      Complex.exp (Complex.I * ↑(T.val * B.phase (secondArg w) -
        S.val * A.phase (firstArg z.1 w) + R * (object z).2 (w.2.1-z.1))) := by
    simp only [wave,dot,object,InnerProductSpace.toDual_apply_apply,inner_sub_right,
      real_inner_smul_right,Complex.star_def,← Complex.exp_conj,← Complex.exp_add,
      Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,map_mul,
      Complex.conj_ofReal,Complex.conj_I]
    rw [real_inner_comm z.2 w.2.1,real_inner_comm z.2 z.1]
    congr 1
    ring
  rw [← he,hv]
  simp only [packet,multiplier,ShellPiece.tensor,Function.comp_apply,firstArg,secondArg,star_mul]
  ring

lemma packet_cont (A : ShellPiece l n N) {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    (ε : ℝ) (S : Radius) : Continuous (packet A χ ε S) := by
  have hf := (A.diff S).continuous
  have hp := A.smooth.continuous
  have hχ := hc.1.continuous
  unfold packet
  fun_prop

lemma packet_support (A : ShellPiece l n N) (χ : E N → ℂ)
    (ε : ℝ) (S : Radius) : HasCompactSupport (packet A χ ε S) := by
  apply A.compact.of_isClosed_subset isClosed_closure
  intro q h
  exact A.supp S (tsupport_mul_subset_left (tsupport_mul_subset_right h))

def Good {D : Type} [TopologicalSpace D] (f : D → ℂ) :=
  Continuous f ∧ HasCompactSupport f

lemma Good.add {D : Type} [TopologicalSpace D] {f g : D → ℂ} (hf : Good f) (hg : Good g) :
    Good (f + g) := ⟨hf.1.add hg.1,hf.2.add hg.2⟩

lemma paired_int (R : ℝ) {a : Cross l n N M → ℝ} (ha : Continuous a) (u : TestSpace X)
    {F : Space l n N → ℂ} {G : Space l n M → ℂ} (hf : Good F) (hg : Good G) :
    Integrable (fun w : Cross l n N M => (1 - (a w : ℂ)) * star (F (firstArg z.1 w)) *
      (G (secondArg w) * modulate u (R • z.2) w.2.1)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have hF := hf.1
    have hG := hg.1
    have h := (modulate u (R • z.2)).continuous
    unfold firstArg secondArg
    fun_prop
  let f : Space l n N × Space l n M → Cross l n N M :=
    fun p => ((p.1.1.1,p.1.2),p.2.1.2,p.2.2)
  have hk := (hf.2.isCompact.prod hg.2.isCompact).image (show Continuous f by unfold f; fun_prop)
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro w hw
  refine ⟨(firstArg z.1 w,secondArg w),⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩,rfl⟩
  · intro h
    exact hw (by simp [h])
  intro h
  exact hw (by simp [h])

lemma paired_sum (R : ℝ) {a : Cross l n N M → ℝ} (ha : Continuous a) (u : TestSpace X)
    {F F' : Space l n N → ℂ} {G G' : Space l n M → ℂ} (hf : Good F) (hf' : Good F')
    (hg : Good G) (hg' : Good G') :
    paired z R a u (F+F') (G+G') =
    (paired z R a u F G + paired z R a u F G') +
    (paired z R a u F' G + paired z R a u F' G') := by
  unfold paired
  rw [← mul_add,← mul_add,← mul_add,← integral_add' (paired_int z R ha u hf hg)
    (paired_int z R ha u hf hg'),← integral_add' (paired_int z R ha u hf' hg)
    (paired_int z R ha u hf' hg'),← integral_add
    ((paired_int z R ha u hf hg).add (paired_int z R ha u hf hg'))
    ((paired_int z R ha u hf' hg).add (paired_int z R ha u hf' hg'))]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  simp only [Pi.add_apply,star_add]
  ring

abbrev Response {l n N M : ℕ} := (Cross l n N M → ℝ) → ℝ → ℝ → Radius → Radius → ℂ

def HighBound (H : Response (l := l) (n := n) (N := N) (M := M)) :=
  ∃ K : Set (Cross l n N M), IsCompact K ∧ K ⊆ domain P Q z.1 ∧
    ∀ a : Cross l n N M → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
    (∀ w ∈ K, a w = 1) → ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε R : ℝ, 1 ≤ R → ∀ S T : Radius,
      ‖H a ε R S T‖ ≤ C * (ShellPiece.largest R S T ^ d)⁻¹

lemma HighBound.add {H G} (h : HighBound P Q z H) (g : HighBound P Q z G) :
    HighBound P Q z (H+G) := by
  obtain ⟨K,hk,hs,h⟩ := h
  obtain ⟨L,hl,ht,g⟩ := g
  refine ⟨K ∪ L,hk.union hl,Set.union_subset hs ht,?_⟩
  intro a ha hc ho d
  obtain ⟨C,hC,h⟩ := h a ha hc (fun w hw => ho w (.inl hw)) d
  obtain ⟨D,hD,g⟩ := g a ha hc (fun w hw => ho w (.inr hw)) d
  refine ⟨C+D,add_nonneg hC hD,fun ε R hr S T => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h ε R hr S T) (g ε R hr S T))

def packetPair (A : ShellPiece l n N) (B : ShellPiece l n M)
    (χ : E N → ℂ) (ψ : E M → ℂ) (u : TestSpace X) : Response (l := l) (n := n) (N := N) (M := M) :=
  fun a ε R S T => paired z R (a ∘ stretch (S.val/R) (T.val/R)) u
    (packet A χ ε S) (packet B ψ ε T)

lemma packet_bound (hz : z.2 ≠ 0) {A : ShellPiece l n N} {B : ShellPiece l n M}
    (hA : A.K ⊆ P.Ω) (hB : B.K ⊆ Q.Ω)
    {χ : E N → ℂ} {ψ : E M → ℂ} (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    (u : TestSpace X) : HighBound P Q z (packetPair z A B χ ψ u) := by
  obtain ⟨δ,hδ,h⟩ := annular_decay A B z X hz
    (fun _ h => (P.rep.2.1.1.1.2 _ (hA h)).1)
    (fun _ h => (Q.rep.2.1.1.1.2 _ (hB h)).1)
  obtain ⟨b,_,hb,hs,_,ho⟩ := enlarge P Q z (A.joint_compact B z)
    (fun _ hw => ⟨hA hw.1,hB hw.2⟩) hδ (b := 0) (HasCompactSupport.zero) (by simp)
  refine ⟨tsupport b,hb.isCompact,hs,?_⟩
  intro a ha hk he d
  obtain ⟨C,hC,hest⟩ := h hc hd ha hk (fun w hw s hs t ht =>
    he _ (subset_tsupport b (by change b (stretch s t w) ≠ 0; rw [ho w hw s hs t ht]; exact one_ne_zero))) u d
  refine ⟨C,hC,fun ε R hr S T => ?_⟩
  rw [packetPair,paired_packet]
  exact hest R S T hr _ _

lemma high_bound (hz : z.2 ≠ 0) {χ : E N → ℂ} {ψ : E M → ℂ}
    (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ) (u : TestSpace X) :
    HighBound P Q z (fun a ε R S T => paired z R (a ∘ stretch (S.val/R) (T.val/R)) u
      (shellFactor P χ ε S) (shellFactor Q ψ ε T)) := by
  obtain ⟨A,A',hA,hA',he⟩ := shell_split P hc
  obtain ⟨B,B',hB,hB',hf⟩ := shell_split Q hd
  have H := HighBound.add P Q z
    (HighBound.add P Q z (packet_bound P Q z hz hA hB hc hd u)
      (packet_bound P Q z hz hA hB' hc hd u))
    (HighBound.add P Q z (packet_bound P Q z hz hA' hB hc hd u)
      (packet_bound P Q z hz hA' hB' hc hd u))
  obtain ⟨K,hk,hs,h⟩ := H
  refine ⟨K,hk,hs,?_⟩
  intro a ha ht ho d
  obtain ⟨C,hC,hest⟩ := h a ha ht ho d
  refine ⟨C,hC,fun ε R hr S T => ?_⟩
  have hcont : Continuous (a ∘ stretch (S.val/R) (T.val/R)) :=
    ha.continuous.comp (by unfold stretch; fun_prop)
  have hP (D : ShellPiece l n N) : Good (packet D χ ε S) :=
    ⟨packet_cont D hc _ _,packet_support D χ _ _⟩
  have hQ (D : ShellPiece l n M) : Good (packet D ψ ε T) :=
    ⟨packet_cont D hd _ _,packet_support D ψ _ _⟩
  dsimp only
  rw [he,hf,paired_sum z R hcont u (hP A) (hP A') (hQ B) (hQ B')]
  exact hest ε R hr S T
end Bridge

section Scalar
set_option maxHeartbeats 1600000
open ShellPiece
lemma pow_loss (s : ℝ) : ∃ a : ℕ, ∀ x L : ℝ, 1 ≤ x → x ≤ L → x ^ s ≤ L ^ a := by
  obtain ⟨a,ha⟩ := exists_nat_gt s
  refine ⟨a,fun x L hx hl => ?_⟩
  apply (Real.rpow_le_rpow_of_exponent_le hx ha.le).trans
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (zero_le_one.trans hx) hl _

lemma ratio_loss (s : ℝ) : ∃ a : ℕ, ∀ x y L : ℝ, 1 ≤ x → 1 ≤ y → x ≤ L → y ≤ L →
    (x/y) ^ s ≤ L ^ a := by
  obtain ⟨a,ha⟩ := pow_loss s
  obtain ⟨b,hb⟩ := pow_loss (-s)
  refine ⟨a+b,fun x y L hx hy hl hm => ?_⟩
  have hx' := zero_le_one.trans hx
  have hy' := zero_le_one.trans hy
  rw [Real.div_rpow hx' hy',div_eq_mul_inv,← Real.rpow_neg hy',pow_add]
  exact mul_le_mul (ha x L hx hl) (hb y L hy hm) (Real.rpow_nonneg hy' _)
    (pow_nonneg (hx'.trans hl) _)

variable (P : Patch Y X N) (Q : Patch Y X M) (z : E n × E n)

def front (R S T : ℝ) :=
  leading l n N M R * ↑((S/R)^N * (T/R)^M) * star (correction P R S) * correction Q R T

lemma front_loss : ∃ D : ℝ, 0 ≤ D ∧ ∃ d : ℕ, ∀ R S T : ℝ, 1 ≤ R → 1 ≤ S → 1 ≤ T →
    ‖front P Q R S T‖ ≤ D * largest R S T ^ d := by
  let p := ((2*n+N+M : ℕ) : ℝ) / 2
  let A := phaseOrder (l+n) N P.order
  let B := phaseOrder (l+n) M Q.order
  let D := ‖star (phaseFactor (l+n) N) * phaseFactor (l+n) M‖
  obtain ⟨a,ha⟩ := pow_loss p
  obtain ⟨b,hb⟩ := ratio_loss A
  obtain ⟨c,hc⟩ := ratio_loss B
  have hd : 0 ≤ D := norm_nonneg _
  refine ⟨D,hd,a+(N+M)+b+c,fun R S T hr hs ht => ?_⟩
  let L := largest R S T
  have hR : R ≤ L := le_max_left _ _
  have hS : S ≤ L := le_max_of_le_right (le_max_left _ _)
  have hT : T ≤ L := le_max_of_le_right (le_max_right _ _)
  have hl := (zero_lt_one.trans_le hr).trans_le hR
  change ‖(((star _ * _ * (↑(R ^ p) : ℂ)) * (↑((S/R)^N * (T/R)^M) : ℂ)) *
    star (↑((S/R)^A) : ℂ)) * (↑((T/R)^B) : ℂ)‖ ≤ D * L ^ _
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_star,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  rw [pow_add,pow_add,pow_add,pow_add,← mul_assoc D,← mul_assoc D,← mul_assoc D]
  have he : (S/R)^N * (T/R)^M ≤ L^N * L^M :=
    mul_le_mul (pow_le_pow_left₀ (by positivity)
      ((div_le_self (by positivity) hr).trans hS) N)
      (pow_le_pow_left₀ (by positivity) ((div_le_self (by positivity) hr).trans hT) M)
        (by positivity) (by positivity)
  exact mul_le_mul (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (ha R L hr hR) hd) he (by positivity) (by positivity))
    (hb S R L hs hr hS hR) (by positivity) (by positivity))
      (hc T R L ht hr hT hR) (by positivity) (by positivity)

lemma absorb (d : ℕ) (D C : ℝ) (hd : 0 ≤ D) (hc : 0 ≤ C)
    {R S T : ℝ} (hr : 1 ≤ R) (hs : 1 ≤ S) (ht : 1 ≤ T) :
    let L := largest R S T
    (D * L^d) * (C * (L^(d+3))⁻¹) ≤ D*C*R⁻¹*S⁻¹*T⁻¹ := by
  intro L
  have hR : R ≤ L := le_max_left _ _
  have hS : S ≤ L := le_max_of_le_right (le_max_left _ _)
  have hT : T ≤ L := le_max_of_le_right (le_max_right _ _)
  have hl := (zero_lt_one.trans_le hr).trans_le hR
  have he : R*S*T ≤ L^3 := by
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul hR hS (by positivity) hl.le) hT (by positivity) (by positivity)
  calc
    _ = D*C*(L^3)⁻¹ := by rw [pow_add]; field_simp
    _ ≤ D*C*(R*S*T)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) he) (by positivity)
    _ = _ := by simp only [mul_inv,mul_assoc]

def dyadicRadius (k : ℕ) : Radius :=
  ⟨(2 : ℝ)^k,show (1 : ℝ) ≤ 2^k from one_le_pow₀ (by norm_num)⟩

/-- Both dyadic indices are positive. The bound is uniform in the cutoff
parameter and includes the case of unequal frequencies. -/
theorem high_high (hz : z.2 ≠ 0) {χ : E N → ℂ} {ψ : E M → ℂ}
    (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ) (u : TestSpace X) :
    ∃ K : Set (Cross l n N M), IsCompact K ∧ K ⊆ domain P Q z.1 ∧
    ∀ a : Cross l n N M → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
    (∀ w ∈ K, a w = 1) → ∃ B : ℝ, 0 ≤ B ∧
    ∀ ε R : ℝ, 1 ≤ R → ∀ k j : ℕ,
      ‖bandResponse P Q χ ψ z u a (R,ε) (k+1) (j+1)‖ ≤
        B * R⁻¹ * (1/2 : ℝ)^(k+1) * (1/2 : ℝ)^(j+1) := by
  obtain ⟨K,hk,hs,h⟩ := high_bound P Q z hz hc hd u
  obtain ⟨D,hD,d,hl⟩ := front_loss P Q
  refine ⟨K,hk,hs,?_⟩
  intro a ha ht ho
  obtain ⟨C,hC,hest⟩ := h a ha ht ho (d+3)
  refine ⟨4*(D*C),by positivity,fun ε R hr k j => ?_⟩
  let S := dyadicRadius k
  let T := dyadicRadius j
  have hS : 1 ≤ S.val := S.property
  have hT : 1 ≤ T.val := T.property
  rw [high_scale P Q z χ ψ u a ε (zero_lt_one.trans_le hr) k j,norm_mul]
  apply (mul_le_mul (hl R S T hr hS hT) (hest ε R hr S T) (norm_nonneg _)
    (mul_nonneg hD (pow_nonneg ((zero_le_one.trans hr).trans (le_max_left _ _)) _))).trans
  apply (absorb d D C hD hC hr hS hT).trans
  simp only [S,T,dyadicRadius,one_div,pow_succ,inv_pow]
  exact le_of_eq (by ring)
end Scalar

section LowFrequencies
variable (P : Patch Y X N) (Q : Patch Y X M) (z : E n × E n)
def sliced (χ : E N → ℂ) (k : ℕ) (ε R : ℝ) (q : Space l n N) :=
  bandCut χ k (R • q.2) * factor P χ ε R q

def legWeight (R S : ℝ) := (↑((S/R)^N) : ℂ) * correction P R S

/-- Integrate one frequency band before pairing. Positive bands use the two
annular pieces. The low band uses the smooth cutoff kernel on a frequency
space of dimension zero, with its constant volume absorbed into c. -/
structure Model (χ : E N → ℂ) (k : ℕ → ℕ) where
  dim : ℕ
  cut : E dim → ℂ
  cutoff : FrequencyCutoff cut
  A : ShellPiece l n dim
  B : ShellPiece l n dim
  away : ∀ D ∈ ({A,B} : Set _), dim = 0 ∨ ∀ q ∈ D.K, q.2 ≠ 0
  scale : ℕ → Radius
  index : ∀ i, (scale i).val⁻¹ ≤ 2 * (1/2 : ℝ)^(k i)
  c : ℂ
  eval : ∀ R : ℝ, 0 < R → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ b : E l × E n,
    (∫ t, sliced P χ (k i) ε R (b,t)) =
    c * legWeight P R (scale i) *
      ∫ t, (packet A cut ε (scale i) + packet B cut ε (scale i)) (b,t)

lemma high_model {χ : E N → ℂ} (hc : FrequencyCutoff χ) :
    Nonempty (Model P χ Nat.succ) := by
  obtain ⟨A,B,hA,hB,he⟩ := shell_split P hc
  refine ⟨⟨N,χ,hc,A,B,?_,dyadicRadius,?_,1,?_⟩⟩
  · intro D hD
    right
    have hs : D.K ⊆ P.Ω := by
      rcases hD with rfl|h
      · exact hA
      rw [Set.mem_singleton_iff.mp h]
      exact hB
    exact fun _ h => (P.rep.2.1.1.1.2 _ (hs h)).1
  · intro i
    simp only [dyadicRadius,pow_succ,one_div,inv_pow]
    exact le_of_eq (by ring)
  intro R hr
  filter_upwards with ε i b
  let S := (dyadicRadius i).val
  have hs : 0 < S := by unfold S dyadicRadius; positivity
  let f := fun t => sliced P χ (i+1) ε R (b,t)
  have eq : (∫ t, f t) = ((S/R)^N : ℝ) • ∫ t, f ((S/R) • t) := by
    simpa [-inv_div,smul_inv_smul₀ (div_pos hs hr).ne', E] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
        (fun t => f ((S/R) • t)) (div_pos hs hr).le
  change (∫ t, f t) = _
  rw [eq,Complex.real_smul,one_mul,legWeight,mul_assoc,← he,← integral_const_mul
    (correction P R (dyadicRadius i))]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  exact factor_band P χ ε hr i (b,t)

def unitScale : Radius := ⟨1,show (1 : ℝ) ≤ 1 from le_rfl⟩

open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
lemma low_model {χ : E N → ℂ} (hc : FrequencyCutoff χ) :
    ∃ A : Model P χ (fun _ => 0), ∀ i, (A.scale i).val = 1 := by
  obtain ⟨A,hA,he⟩ := low_piece P hc
  obtain ⟨ψ,hψ⟩ := existsCut 0
  let V := volume.real (Set.univ : Set (E 0))
  let c := (phaseFactor (l+n) N * (V : ℂ) * 2)⁻¹
  refine ⟨⟨0,ψ,hψ,A,A,fun _ _ => .inl rfl,fun _ => unitScale,
    fun _ => by norm_num [unitScale],c,?_⟩,fun _ => rfl⟩
  intro R hr
  filter_upwards [cutoff_on_compact hc.2.1.isCompact continuous_id hc] with ε hε i b
  have eq : (∫ t, sliced P χ 0 ε R (b,t)) = ∫ t, factor P χ 1 R (b,t) := by
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : χ (R • t) = 0
    · simp [sliced,bandCut,factor,ht]
    have hh : χ (ε • R • t) = 1 := hε _ (subset_tsupport _ ht)
    simp [sliced,bandCut,factor,hh]
    ring
  have hψ' (t : E 0) : ψ t = 1 := (Subsingleton.elim t 0) ▸ hψ.2.2.self_of_nhds
  have hf (t : E 0) : packet A ψ ε unitScale (b,t) = cut P χ 1 b := by
    unfold packet
    rw [hA,hψ',unitScale,he]
    simp
  simp only [eq,Pi.add_apply,hf,integral_const,Complex.real_smul,cut_scale P χ (1 : ℝ) hr]
  change _ = c * legWeight P R 1 * ((V : ℂ) * _)
  have hv : V ≠ 0 := by
    have hk : IsCompact (Set.univ : Set (E 0)) := Set.Subsingleton.isCompact (fun _ _ _ _ => Subsingleton.elim _ _)
    exact (ENNReal.toReal_pos ((isOpen_univ.measure_pos volume Set.univ_nonempty).ne') hk.measure_lt_top.ne).ne'
  have hp : phaseFactor (l+n) N ≠ 0 := by unfold phaseFactor; exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hr' : (↑(R ^ phaseOrder (l+n) N P.order) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  have hv' := Complex.ofReal_ne_zero.mpr hv
  have hn := Complex.ofReal_ne_zero.mpr (pow_ne_zero N hr.ne')
  simp only [c,legWeight,weight,correction,Real.rpow_add hr,Real.rpow_natCast,
    one_div,Real.inv_rpow hr.le,inv_pow,Complex.ofReal_inv,Complex.ofReal_mul]
  field_simp
  ring

def basePair (R : ℝ) (u : TestSpace X) (F G : E l × E n → ℂ) :=
  star (wave (R • z.2) z.1) *
    ∫ y, star (F (y,z.1)) * ∫ x, G (y,x) * modulate u (R • z.2) x

def plain (R : ℝ) (u : TestSpace X) (F : Space l n N → ℂ) (G : Space l n M → ℂ)
    (w : Cross l n N M) :=
  star (F (firstArg z.1 w)) * (G (secondArg w) * modulate u (R • z.2) w.2.1)

lemma fubini (R : ℝ) (u : TestSpace X) (F : Space l n N → ℂ) (G : Space l n M → ℂ)
    (hi : Integrable (plain z R u F G)) :
    paired z R 0 u F G =
      basePair z R u (fun b => ∫ t, F (b,t)) (fun b => ∫ t, G (b,t)) := by
  simp only [paired,Pi.zero_apply,Complex.ofReal_zero,sub_zero,one_mul,basePair]
  congr 1
  change (∫ w, plain z R u F G w) = _
  rw [Measure.volume_eq_prod] at hi
  have hj := hi.integral_prod_left
  rw [Measure.volume_eq_prod (E l) (E N)] at hj
  rw [Measure.volume_eq_prod,integral_prod _ hi,Measure.volume_eq_prod (E l) (E N),
    integral_prod _ hj]
  apply integral_congr_ae
  have ha := hi.prod_right_ae
  rw [Measure.volume_eq_prod (E l) (E N)] at ha
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with y hy
  rw [Complex.star_def,← integral_conj,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hy] with t ht
  rw [Measure.volume_eq_prod] at ht
  rw [Measure.volume_eq_prod (E n) (E M),integral_prod _ ht,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [plain,firstArg,secondArg,integral_const_mul,integral_mul_const,Complex.star_def]

lemma sliced_int {χ : E N → ℂ} {ψ : E M → ℂ} (hc : FrequencyCutoff χ)
    (hd : FrequencyCutoff ψ) (u : TestSpace X) {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) (k j : ℕ) :
    Integrable (plain z R u (sliced P χ k ε R) (sliced Q ψ j ε R)) := by
  let g := product P Q χ ψ ε R z.1 (modulate u (R • z.2))
  have hi : Integrable g := product_integrable P Q hc hd he hr _ _
  have hk : HasCompactSupport g := by
    have ha : ContDiff ℝ ∞ (0 : Cross l n N M → ℝ) := contDiff_const
    have hs := (exterior_integrable P Q z u hc hd ha HasCompactSupport.zero hr he).2
    unfold exterior at hs
    simpa [g] using hs
  have ht : Continuous (tile (l := l) (n := n) χ ψ R k j) := by
    have ha := bandCut_cont hc k
    have hb := bandCut_cont hd j
    unfold tile
    fun_prop
  obtain ⟨B,hB⟩ := hk.isCompact.exists_bound_of_continuousOn ht.continuousOn
  have eq : plain z R u (sliced P χ k ε R) (sliced Q ψ j ε R) =
      fun w => tile χ ψ R k j w * g w := by
    funext w
    simp only [plain,sliced,tile,g,product,star_mul,firstArg,secondArg]
    ring
  rw [eq]
  refine (hi.norm.const_mul (max B 0)).mono' (ht.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with w
  rw [norm_mul]
  by_cases hw : w ∈ tsupport g
  · exact mul_le_mul_of_nonneg_right ((hB w hw).trans (le_max_left _ _)) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hw]

variable {P Q} {χ : E N → ℂ} {ψ : E M → ℂ} {k j : ℕ → ℕ}
    (A : Model P χ k) (B : Model Q ψ j)

def Model.sum (ε : ℝ) (S : Radius) :=
  packet A.A A.cut ε S + packet A.B A.cut ε S

lemma Model.good (ε : ℝ) (S : Radius) : Good (A.sum ε S) :=
  Good.add ⟨packet_cont _ A.cutoff ε S,packet_support _ _ _ _⟩
    ⟨packet_cont _ A.cutoff ε S,packet_support _ _ _ _⟩

lemma base_mul (R : ℝ) (u : TestSpace X) (F G : E l × E n → ℂ) (c d : ℂ) :
    basePair z R u (fun b => c * F b) (fun b => d * G b) =
      star c * d * basePair z R u F G := by
  simp only [basePair,star_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma model_eq (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ) (u : TestSpace X)
    {R : ℝ} (hr : 0 < R) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i t,
      bandResponse P Q χ ψ z u 0 (R,ε) (k i) (j t) =
        (star A.c * B.c) * front P Q R (A.scale i) (B.scale t) *
          paired z R 0 u (A.sum ε (A.scale i)) (B.sum ε (B.scale t)) := by
  filter_upwards [A.eval R hr,B.eval R hr,self_mem_nhdsWithin] with ε ha hb he i t
  have hi : Integrable (plain z R u (A.sum ε (A.scale i)) (B.sum ε (B.scale t))) := by
    have h := paired_int z R (a := 0) continuous_const u (A.good ε (A.scale i)) (B.good ε (B.scale t))
    unfold plain
    simpa using h
  have heq : bandResponse P Q χ ψ z u 0 (R,ε) (k i) (j t) =
      leading l n N M R * paired z R 0 u (sliced P χ (k i) ε R) (sliced Q ψ (j t) ε R) := by
    rw [bandResponse,paired,← mul_assoc]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    simp only [tile,exterior,product,sliced,firstArg,secondArg,star_mul]
    ring
  rw [heq,fubini z R u _ _ (sliced_int P Q z hc hd u he hr _ _),fubini z R u _ _ hi]
  simp_rw [ha,hb]
  rw [base_mul]
  simp only [Model.sum,legWeight,front,star_mul,Complex.ofReal_mul,Complex.star_def,
    Complex.conj_ofReal]
  ring

lemma bounded_cut (D : ShellPiece l n N) (hc : FrequencyCutoff χ)
    (hn : N = 0 ∨ ∀ q ∈ D.K, q.2 ≠ 0) :
    ∃ J : Set ℝ, IsCompact J ∧ ∃ f : ℝ → ℝ, (∀ s, f s ∈ J) ∧
      ∀ q ∈ D.K, ∀ s, χ (s • q.2) = χ (f s • q.2) := by
  rcases hn with rfl|hn
  · exact ⟨{0},isCompact_singleton,fun _ => 0,fun _ => rfl,fun _ _ _ =>
      congrArg χ (Subsingleton.elim _ _)⟩
  obtain ⟨J,hJ,f,hf,h⟩ := clamp_ratio D.compact hn hc.2.1.isCompact
  refine ⟨J,hJ,f,hf,fun q hq s => ?_⟩
  by_cases he : s = f s
  · exact congrArg (fun r => χ (r • q.2)) he
  exact (image_eq_zero_of_notMem_tsupport (h q hq s he).1).trans
    (image_eq_zero_of_notMem_tsupport (h q hq s he).2).symm

open ShellPiece
def LowBound {k j : ℕ → Radius} (H : ℝ → ℝ → ℕ → ℕ → ℂ) :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ ε : ℝ, ∀ i t,
    ‖H R ε i t‖ ≤ C * (largest R (k i) (j t) ^ d)⁻¹

lemma LowBound.add {s t : ℕ → Radius} {H G} (h : LowBound (k := s) (j := t) H)
    (g : LowBound (k := s) (j := t) G) : LowBound (k := s) (j := t) (H+G) := by
  intro d
  obtain ⟨C,hC,h⟩ := h d
  obtain ⟨D,hD,g⟩ := g d
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,g] with R hr gr ε i j
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hr ε i j) (gr ε i j))

lemma packet_low (hz : z.2 ≠ 0) (D : ShellPiece l n N) (F : ShellPiece l n M)
    (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    (hD : N = 0 ∨ ∀ q ∈ D.K, q.2 ≠ 0) (hF : M = 0 ∨ ∀ q ∈ F.K, q.2 ≠ 0)
    {s t : ℕ → Radius} (hsmall : (∀ i, (s i).val = 1) ∨ (∀ i, (t i).val = 1))
    (u : TestSpace X) :
    LowBound (k := s) (j := t) (fun R ε i j =>
      paired z R 0 u (packet D χ ε (s i)) (packet F ψ ε (t j))) := by
  obtain ⟨δ,hδ,h⟩ := D.unequal F z hz
  obtain ⟨I,hI,p,hp,he⟩ := bounded_cut D hc hD
  obtain ⟨J,hJ,q,hq,hf⟩ := bounded_cut F hd hF
  have hm := multiplier_smooth (l := l) hc hd (a := 0) contDiff_const u
  let f : ℝ × ℝ → Four := fun r => ((0,0),p r.1,q r.2)
  let g := fun r : ℝ × ℝ => fun w : Cross l n N M =>
    Function.uncurry (multiplier (l := l) χ ψ 0 u) (f r,w)
  have hg (r : ℝ × ℝ) : ContDiff ℝ ∞ (g r) := by
    have hpair : ContDiff ℝ ∞ (fun x : Cross l n N M => (f r,x)) := contDiff_const.prodMk contDiff_id
    exact hm.comp hpair
  intro d
  obtain ⟨C,hC,hest⟩ := h (ι := ℝ × ℝ) g hg d
    (compact_parameters (f := Function.uncurry (multiplier (l := l) χ ψ 0 u)) (D.joint_compact F z)
      ((show IsCompact ({(0,0)} : Set (ℝ × ℝ)) from isCompact_singleton).prod (hI.prod hJ)) hm f
      (fun _ => ⟨rfl,hp _,hq _⟩) d)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (1/δ),eventually_ge_atTop (1 : ℝ)] with R hr hR ε i j
  let S := s i
  let T := t j
  let L := largest R S T
  have hl : R ≤ L := le_max_left _ _
  have hl' := zero_lt_one.trans_le (hR.trans hl)
  have he' : 1/L < δ := (div_lt_iff₀ hl').mpr
    ((div_lt_iff₀' hδ).mp (hr.trans_le hl))
  have hs : min (R/L) (min (S.val/L) (T.val/L)) < δ := by
    apply lt_of_le_of_lt (min_le_right _ _)
    rcases hsmall with h|h
    · exact lt_of_le_of_lt (min_le_left _ _) (by simpa [S,h i] using he')
    exact lt_of_le_of_lt (min_le_right _ _) (by simpa [T,h j] using he')
  let r := (ε*S.val,ε*T.val)
  apply le_trans _ (hest r R S T hR hs)
  apply le_of_eq
  apply congrArg norm
  have eq : (0 : Cross l n N M → ℝ) = (0 : Cross l n N M → ℝ) ∘ stretch (S.val/R) (T.val/R) := rfl
  rw [eq,paired_packet]
  unfold oscillatory
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D.joint F z
  · have h₁ := he (firstArg z.1 x) hx.1 (ε*S.val)
    have h₂ := hf (secondArg x) hx.2 (ε*T.val)
    simp only [firstArg,secondArg] at h₁ h₂
    simp only [g,Function.uncurry,f,r,multiplier,Pi.zero_apply,S,T] at h₁ h₂ ⊢
    rw [h₁,h₂]
  simp [image_eq_zero_of_notMem_tsupport (fun h => hx (D.tensor_supp F z S T h)),S,T]

lemma model_decay (hz : z.2 ≠ 0)
    (hs : (∀ i, (A.scale i).val = 1) ∨ (∀ i, (B.scale i).val = 1)) (u : TestSpace X) :
    LowBound (k := A.scale) (j := B.scale) (fun R ε i t =>
      paired z R 0 u (A.sum ε (A.scale i)) (B.sum ε (B.scale t))) := by
  have h (D) (ha : D ∈ ({A.A,A.B} : Set _)) (F) (hb : F ∈ ({B.A,B.B} : Set _)) :=
    packet_low z hz D F A.cutoff B.cutoff (A.away D ha) (B.away F hb) hs u
  have H := LowBound.add
    (LowBound.add (h A.A (by simp) B.A (by simp)) (h A.A (by simp) B.B (by simp)))
    (LowBound.add (h A.B (by simp) B.A (by simp)) (h A.B (by simp) B.B (by simp)))
  intro d
  obtain ⟨C,hC,hest⟩ := H d
  refine ⟨C,hC,?_⟩
  filter_upwards [hest] with R hr ε i t
  have hP (D : ShellPiece l n A.dim) : Good (packet D A.cut ε (A.scale i)) :=
    ⟨packet_cont D A.cutoff _ _,packet_support D _ _ _⟩
  have hQ (D : ShellPiece l n B.dim) : Good (packet D B.cut ε (B.scale t)) :=
    ⟨packet_cont D B.cutoff _ _,packet_support D _ _ _⟩
  simp only [Model.sum,paired_sum z R (a := 0) continuous_const u
    (hP A.A) (hP A.B) (hQ B.A) (hQ B.B)]
  exact hr ε i t

def SeriesBound (P : Patch Y X N) (Q : Patch Y X M) (χ : E N → ℂ) (ψ : E M → ℂ)
    (z : E n × E n) (u : TestSpace X) (k j : ℕ → ℕ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p : ℝ × ℝ in atTop.curry (𝓝[>] 0), ∀ i t,
    ‖bandResponse P Q χ ψ z u 0 p (k i) (j t)‖ ≤ B * p.1⁻¹ * (1/2 : ℝ)^(k i) * (1/2 : ℝ)^(j t)

lemma series_bound (hz : z.2 ≠ 0) (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    (hs : (∀ i, (A.scale i).val = 1) ∨ (∀ i, (B.scale i).val = 1)) (u : TestSpace X) :
    SeriesBound P Q χ ψ z u k j := by
  obtain ⟨D,hD,d,hfront⟩ := front_loss P Q
  obtain ⟨C,hC,h⟩ := model_decay z A B hz hs u (d+3)
  let V := ‖star A.c * B.c‖
  have hv : 0 ≤ V := norm_nonneg _
  refine ⟨4*(V*(D*C)),by positivity,?_⟩
  rw [eventually_curry_iff]
  filter_upwards [h,eventually_ge_atTop (1 : ℝ)] with R hR hr
  filter_upwards [model_eq z A B hc hd u (zero_lt_one.trans_le hr)] with ε he i t
  have hi : 1 ≤ (A.scale i).val := (A.scale i).property
  have ht : 1 ≤ (B.scale t).val := (B.scale t).property
  have hl : 0 ≤ largest R (A.scale i) (B.scale t) := (zero_le_one.trans hr).trans (le_max_left _ _)
  rw [he i t,mul_assoc,norm_mul,norm_mul (front P Q R _ _)]
  have h1 := (mul_le_mul (hfront R _ _ hr hi ht) (hR ε i t) (norm_nonneg _)
    (mul_nonneg hD (pow_nonneg hl _))).trans (absorb d D C hD hC hr hi ht)
  apply (mul_le_mul_of_nonneg_left h1 hv).trans
  have h2 := mul_le_mul (A.index i) (B.index t) (inv_nonneg.mpr (zero_le_one.trans ht)) (by positivity)
  apply le_trans _ (show V * (D*C*R⁻¹ * ((2*(1/2 : ℝ)^(k i)) * (2*(1/2 : ℝ)^(j t)))) ≤ _
    from le_of_eq (by ring))
  rw [mul_assoc (D*C*R⁻¹)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hv

/-- The compact enlargement stays away from each frequency origin. Thus a
low physical band misses it once the probe frequency is large enough. -/
lemma low_unchanged (hc : FrequencyCutoff χ) (hd : FrequencyCutoff ψ)
    (u : TestSpace X) {a : Cross l n N M → ℝ}
    (hk : HasCompactSupport a) (hs : tsupport a ⊆ domain P Q z.1) :
    ∀ᶠ R : ℝ in atTop, ∀ ε : ℝ, ∀ i t : ℕ, i = 0 ∨ t = 0 →
      bandResponse P Q χ ψ z u a (R,ε) i t = bandResponse P Q χ ψ z u 0 (R,ε) i t := by
  have hf : Continuous (firstArg (l := l) (N := N) (M := M) z.1) := by unfold firstArg; fun_prop
  have hg : Continuous (secondArg (l := l) (n := n) (N := N) (M := M)) := by unfold secondArg; fun_prop
  obtain ⟨C,_,hC⟩ := compact_ratio (hk.isCompact.image hf)
    (by rintro _ ⟨w,hw,rfl⟩; exact (P.rep.2.1.1.1.2 _ (hs hw).1).1) hc.2.1.isCompact
  obtain ⟨D,_,hD⟩ := compact_ratio (hk.isCompact.image hg)
    (by rintro _ ⟨w,hw,rfl⟩; exact (Q.rep.2.1.1.1.2 _ (hs hw).2).1) hd.2.1.isCompact
  filter_upwards [eventually_gt_atTop C,eventually_gt_atTop D] with R hr hr' ε i t h
  unfold bandResponse
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ tsupport a
  · have he : tile χ ψ R i t w = 0 := by
      rcases h with rfl|rfl
      · have e : χ (R • w.1.2) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hm
          exact hr.not_ge ((le_abs_self R).trans (hC _ (Set.mem_image_of_mem _ hw) R hm))
        simp [tile,bandCut,e]
      have e : ψ (R • w.2.2) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        exact hr'.not_ge ((le_abs_self R).trans (hD _ (Set.mem_image_of_mem _ hw) R hm))
      simp [tile,bandCut,e]
    simp [he]
  simp [exterior,image_eq_zero_of_notMem_tsupport hw]

lemma enlarge_bound {B C x y R : ℝ} (hb : B ≤ C) (hr : 0 < R) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    B * R⁻¹ * x * y ≤ C * R⁻¹ * x * y :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (by positivity)) hx) hy

theorem exterior_estimate : ExteriorEstimate := by
  intro l n r X Y F C m h hn z hx hz i j β hb u hu χ ψ hc hd
  let P := F.P i
  let Q := F.P j
  obtain ⟨K,hk,hs,hhigh⟩ := high_high P Q z hz hc hd u
  obtain ⟨a,ha,ht,hsub,ho,ha'⟩ := enlarge P Q z hk hs (δ := 1) zero_lt_one
    hb.2.1 hb.2.2.1
  have hone : ∀ w ∈ K, a w = 1 := by
    intro w hw
    simpa [stretch] using ha' w hw 1 (by simp) 1 (by simp)
  obtain ⟨D,hD,hdd⟩ := hhigh a ha ht hone
  obtain ⟨A,hA⟩ := low_model P hc
  obtain ⟨B,hB⟩ := low_model Q hd
  obtain ⟨A'⟩ := high_model P hc
  obtain ⟨B'⟩ := high_model Q hd
  obtain ⟨U,hU,h00⟩ := series_bound z A B hz hc hd (.inl hA) u
  obtain ⟨V,hV,h01⟩ := series_bound z A B' hz hc hd (.inl hA) u
  obtain ⟨W,hW,h10⟩ := series_bound z A' B hz hc hd (.inr hB) u
  let L := U+V+W+D
  refine ⟨a,ha,ht,hsub,ho,L,by unfold L; positivity,?_⟩
  rw [eventually_curry_iff] at h00 h01 h10 ⊢
  filter_upwards [h00,h01,h10,low_unchanged z hc hd u ht hsub,
    eventually_ge_atTop (1 : ℝ)] with R h₀ h₁ h₂ he hr
  filter_upwards [h₀,h₁,h₂] with ε e₀ e₁ e₂ k t
  have hr' := zero_lt_one.trans_le hr
  cases k with
  | zero =>
    rw [he ε 0 t (.inl rfl)]
    cases t with
    | zero =>
      exact (e₀ 0 0).trans (enlarge_bound (C := L) (by unfold L; linarith) hr'
        (by positivity) (by positivity))
    | succ t =>
      exact (e₁ 0 t).trans (enlarge_bound (C := L) (by unfold L; linarith) hr'
        (by positivity) (by positivity))
  | succ k =>
    cases t with
    | zero =>
      rw [he ε (k+1) 0 (.inr rfl)]
      exact (e₂ k 0).trans (enlarge_bound (C := L) (by unfold L; linarith) hr'
        (by positivity) (by positivity))
    | succ t =>
      exact (hdd ε R hr k t).trans (enlarge_bound (C := L) (by unfold L; linarith) hr'
        (by positivity) (by positivity))

theorem localize : Expected.localize := localize_of_exterior_estimate exterior_estimate
end LowFrequencies

end JointExpansions.AN19.Bolker.PrincipalDensity.ProbeTails
