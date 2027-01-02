import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletTrace
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
open MeasureTheory Filter Set Topology
noncomputable section
namespace IndexGeometry.GEO12.DirichletKernels.Galerkin
variable {a b : ℝ}

def primitive (a d : ℝ) (f : ℝ → ℝ) (t : ℝ) := d - ∫ r in a..t, f r

variable {d : ℝ} {f k : ℝ → ℝ}

lemma primitive_ac (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (primitive a d f) a b := by
  have hc : LipschitzOnWith 0 (fun _ : ℝ => d) (uIcc a b) :=
    fun _ _ _ _ => by simp
  exact hc.absolutelyContinuousOnInterval.sub
    (hf.absolutelyContinuousOnInterval_intervalIntegral (by simp))

lemma primitive_deriv (hf : IntervalIntegrable f volume a b) :
    ∀ᵐ t, t ∈ uIcc a b → deriv (primitive a d f) t = -f t := by
  filter_upwards [hf.ae_hasDerivAt_integral] with t ht h
  exact ((ht h a (by simp)).const_sub d).deriv

lemma primitive_ae (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hk : IntervalIntegrable k volume a b)
    (hw : ∀ φ ψ : ℝ → ℝ, ContinuousOn ψ (Icc a b) →
      (∀ t ∈ Icc a b, HasDerivWithinAt φ (ψ t) (Icc a b) t) → φ b = 0 →
      (∫ t in a..b, φ t * f t - ψ t * k t) = φ a * d) :
    k =ᵐ[volume.restrict (Icc a b)] primitive a d f := by
  have ac := primitive_ac (d := d) hf
  have hi := intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) (f := k) hab
  have hcp := ac.continuousOn
  rw [uIcc_of_le hab] at hcp
  apply ae_eq_of_integral_contDiff_smul_eq (hi.mp hk).locallyIntegrable
    (hcp.integrableOn_Icc).locallyIntegrable
  intro ψ hs _
  have cp := hs.continuous
  let φ := fun t => ∫ r in b..t, ψ r
  have dp (t : ℝ) : HasDerivAt φ (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right (cp.intervalIntegrable _ _)
      (cp.stronglyMeasurableAtFilter _ _) cp.continuousAt
  have hb : φ b = 0 := by simp [φ]
  have af : AbsolutelyContinuousOnInterval φ a b :=
    (cp.intervalIntegrable a b).absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have h := hw φ ψ cp.continuousOn (fun t _ => (dp t).hasDerivWithinAt) hb
  have h' : (∫ t in a..b, φ t * f t - ψ t * primitive a d f t) = φ a * d := by
    have e := af.integral_deriv_mul_eq_sub ac
    rw [hb,show primitive a d f a = d by simp [primitive],zero_mul] at e
    rw [show φ a * d = -(0 - φ a * d) by ring,← e,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [primitive_deriv (d := d) hf] with t ht ht'
    rw [(dp t).deriv,ht (uIoc_subset_uIcc ht')]
    ring
  rw [intervalIntegral.integral_sub (hf.continuousOn_mul af.continuousOn)
    (hk.continuousOn_mul cp.continuousOn)] at h
  rw [intervalIntegral.integral_sub (hf.continuousOn_mul af.continuousOn)
    ((ac.continuousOn.intervalIntegrable).continuousOn_mul cp.continuousOn)] at h'
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le hab]
  simp only [smul_eq_mul]
  linarith

lemma primitive_energy (hf : IntervalIntegrable f volume a b) (d : ℝ) :
    primitive a d f b ^ 2 = d^2 - 2 * ∫ t in a..b, primitive a d f t * f t := by
  have ac := primitive_ac (d := d) hf
  have h := ac.integral_deriv_mul_eq_sub ac
  have eq : (∫ t in a..b, -2 * (primitive a d f t * f t)) =
      primitive a d f b * primitive a d f b - primitive a d f a * primitive a d f a := by
    rw [← h]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [primitive_deriv (d := d) hf] with t ht ht'
    rw [ht (uIoc_subset_uIcc ht')]
    ring
  rw [intervalIntegral.integral_const_mul,show primitive a d f a = d by simp [primitive]] at eq
  linarith
variable {I H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] {J : H →L[ℝ] L} {e : I → H}

def modeSum (J : H →L[ℝ] L) (e : I → H) (s : Finset I) (z : H) :=
  ∑ i ∈ s, inner ℝ (J (e i)) (J z) • e i

lemma partial_orth (ho : Orthonormal ℝ (J ∘ e)) (w : I → ℝ)
    (he : ∀ i y, inner ℝ (e i) y = w i * inner ℝ (J (e i)) (J y))
    (s : Finset I) (z : H) {i : I} (hi : i ∈ s) :
    inner ℝ (e i) (z - modeSum J e s z) = 0 := by
  rw [inner_sub_right,he,he]
  simp only [modeSum,map_sum,map_smul]
  rw [show inner ℝ (J (e i)) (∑ j ∈ s, inner ℝ (J (e j)) (J z) • J (e j)) =
    inner ℝ (J (e i)) (J z) from ho.inner_right_sum (fun j => inner ℝ (J (e j)) (J z)) hi]
  ring

lemma partial_norm (ho : Orthonormal ℝ (J ∘ e)) (w : I → ℝ)
    (he : ∀ i y, inner ℝ (e i) y = w i * inner ℝ (J (e i)) (J y))
    (s : Finset I) (z : H) : ‖modeSum J e s z‖ ≤ ‖z‖ := by
  have hz : inner ℝ (modeSum J e s z) (z - modeSum J e s z) = 0 := by
    nth_rw 1 [modeSum]
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro i hi
    rw [real_inner_smul_left,partial_orth ho w he s z hi,mul_zero]
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hz
  nlinarith [norm_sub_sq_real (modeSum J e s z) z, sq_nonneg ‖modeSum J e s z-z‖,
    norm_nonneg z,norm_nonneg (modeSum J e s z)]

lemma partial_limit (ho : Orthonormal ℝ (J ∘ e)) (w : I → ℝ)
    (he : ∀ i y, inner ℝ (e i) y = w i * inner ℝ (J (e i)) (J y))
    (hd : (Submodule.span ℝ (range e)).topologicalClosure = ⊤) (z : H) :
    Tendsto (fun s => modeSum J e s z) atTop (𝓝 z) := by
  have hmem : z ∈ closure (Submodule.span ℝ (range e) : Set H) := by
    rw [← Submodule.topologicalClosure_coe,hd]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,hzy⟩ := Metric.mem_closure_iff.mp hmem ε hε
  have ev : ∀ᶠ s in (atTop : Filter (Finset I)), inner ℝ y (z - modeSum J e s z) = 0 := by
    change y ∈ Submodule.span ℝ (range e) at hy
    clear hzy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
      exact partial_orth ho w he s z (hs (by simp))
    | zero => simp
    | add x y _ _ hx hy =>
      filter_upwards [hx,hy] with s hs ht
      rw [inner_add_left,hs,ht,add_zero]
    | smul r x _ hx =>
      filter_upwards [hx] with s hs
      rw [real_inner_smul_left,hs,mul_zero]
  filter_upwards [ev] with s hs
  have hz : inner ℝ (modeSum J e s z) (z - modeSum J e s z) = 0 := by
    nth_rw 1 [modeSum]
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro i hi
    rw [real_inner_smul_left,partial_orth ho w he s z hi,mul_zero]
  rw [dist_comm,dist_eq_norm]
  rw [dist_eq_norm] at hzy
  have eq : inner ℝ (modeSum J e s z - y) (z - modeSum J e s z) = 0 := by
    rw [inner_sub_left,hz,hs,sub_zero]
  have h := norm_sub_sq_real (z - modeSum J e s z) (y - modeSum J e s z)
  rw [sub_sub_sub_cancel_right,real_inner_comm,← neg_sub (modeSum J e s z) y,
    inner_neg_left,eq] at h
  nlinarith [sq_nonneg ‖-(modeSum J e s z - y)‖,norm_nonneg (z-y)]


lemma series_trace [CompleteSpace L] {v : I → L} (ho : Orthonormal ℝ v)
    (p : I → ℝ → ℝ) (cp : ∀ i, ContinuousOn (p i) (Icc a b))
    (E : ℝ → ℝ) (cE : ContinuousOn E (Icc a b))
    (h : ∀ t ∈ Icc a b, HasSum (fun i => p i t ^ 2) (E t)) :
    ∃ U : ℝ → L, ContinuousOn U (Icc a b) ∧ ∀ t ∈ Icc a b,
      HasSum (fun i => p i t • v i) (U t) ∧ ‖U t‖^2 = E t := by
  let U := fun t => ∑' i, p i t • v i
  let S := fun (s : Finset I) t => ∑ i ∈ s, p i t • v i
  let A := fun (s : Finset I) t => ∑ i ∈ s, p i t ^ 2
  have hs (t) (ht : t ∈ Icc a b) : Tendsto (fun s => S s t) atTop (𝓝 (U t)) := by
    have summ : Summable (fun i => p i t • v i) := by
      apply (ho.orthogonalFamily.summable_iff_norm_sq_summable (fun i => p i t)).mpr
      simpa only [Real.norm_eq_abs,sq_abs] using (h t ht).summable
    exact summ.hasSum
  have hn (s) (t) : ‖S s t‖^2 = A s t := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [S,A,sq] using ho.inner_sum (fun i => p i t) (fun i => p i t) s
  have hu (t) (ht : t ∈ Icc a b) : ‖U t‖^2 = E t := by
    apply tendsto_nhds_unique ((hs t ht).norm.pow 2)
    simp_rw [hn]
    exact h t ht
  refine ⟨U,?_,fun t ht => ⟨hs t ht,hu t ht⟩⟩
  have ha : TendstoUniformlyOn A E atTop (Icc a b) := by
    apply Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
    · exact fun s => continuousOn_finsetSum _ fun i _ => (cp i).pow 2
    · exact fun t _ _ _ hst => Finset.sum_le_sum_of_subset_of_nonneg hst
        (fun _ _ _ => sq_nonneg _)
    · exact cE
    · exact h
  have hv : TendstoUniformlyOn S U atTop (Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha (ε^2) (by positivity)] with s hεs
    intro t ht
    have hi (i : I) : inner ℝ (v i) (U t) = p i t := by
      apply tendsto_nhds_unique ((tendsto_const_nhds (x := v i)).inner (𝕜 := ℝ) (hs t ht))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({i} : Finset I)] with r hr
      exact (ho.inner_right_sum (fun j => p j t) (hr (by simp))).symm
    have he : inner ℝ (S s t) (U t) = A s t := by
      simp [S,A,sum_inner,real_inner_smul_left,hi,sq]
    have hb := hεs t ht
    rw [Real.dist_eq] at hb
    rw [dist_comm,dist_eq_norm]
    have eq := norm_sub_sq_real (S s t) (U t)
    rw [hu t ht,hn,he] at eq
    nlinarith [(abs_lt.mp hb).1,(abs_lt.mp hb).2]
  apply hv.continuousOn
  apply Eventually.frequently
  exact Eventually.of_forall fun s => continuousOn_finsetSum s fun i _ =>
    (cp i).smul (continuousOn_const (c := v i))

variable {F : ℝ → H →L[ℝ] ℝ} {z : ℝ → H}

lemma mode_energy (hab : a ≤ b) (d : I → ℝ)
    (hf : ∀ y, IntervalIntegrable (fun r => F r y) volume a b)
    (hp : ∀ᵐ r ∂volume.restrict (Icc a b), ∀ i,
      inner ℝ (J (e i)) (J (z r)) = primitive a (d i) (fun u => F u (e i)) r)
    (s : Finset I) :
    (∑ i ∈ s, primitive a (d i) (fun u => F u (e i)) b ^ 2) =
      (∑ i ∈ s, d i ^ 2) - 2 * ∫ r in a..b, F r (modeSum J e s (z r)) := by
  let p := fun i => primitive a (d i) (fun u => F u (e i))
  have hi (i : I) : IntervalIntegrable (fun r => p i r * F r (e i)) volume a b :=
    (hf (e i)).continuousOn_mul (primitive_ac (d := d i) (hf (e i))).continuousOn
  have eq : (∫ r in a..b, F r (modeSum J e s (z r))) =
      ∫ r in a..b, ∑ i ∈ s, p i r * F r (e i) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp] with r hr
    simp only [modeSum,map_sum,map_smul,smul_eq_mul,hr,p]
  rw [eq,intervalIntegral.integral_finsetSum (fun i _ => hi i),
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => primitive_energy (hf (e i)) (d i)

lemma applied_meas {μ : Measure ℝ} (hf : AEStronglyMeasurable F μ)
    (hz : AEStronglyMeasurable z μ) (P : H → H) (hc : Continuous P) :
    AEStronglyMeasurable (fun r => F r (P (z r))) μ := by
  have h : Continuous (fun q : (H →L[ℝ] ℝ) × H => q.1 (P q.2)) := by fun_prop
  exact h.comp_aestronglyMeasurable (hf.prodMk hz)

lemma mode_limit [Countable I] (hab : a ≤ b)
    (ho : Orthonormal ℝ (J ∘ e)) (w : I → ℝ)
    (he : ∀ i y, inner ℝ (e i) y = w i * inner ℝ (J (e i)) (J y))
    (hd : (Submodule.span ℝ (range e)).topologicalClosure = ⊤)
    (hz : MemLp z 2 (volume.restrict (Icc a b)))
    (hf : MemLp F 2 (volume.restrict (Icc a b))) :
    Tendsto (fun s => ∫ r in a..b, F r (modeSum J e s (z r))) atTop
      (𝓝 (∫ r in a..b, F r (z r))) := by
  simp_rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  apply tendsto_integral_filter_of_dominated_convergence (fun r => ‖F r‖ * ‖z r‖)
  · exact Eventually.of_forall fun s => applied_meas hf.aestronglyMeasurable hz.aestronglyMeasurable (modeSum J e s)
      (by unfold modeSum; fun_prop)
  · exact Eventually.of_forall fun s => Eventually.of_forall fun r =>
      ((F r).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (partial_norm ho w he s (z r)) (norm_nonneg _))
  · exact hf.norm.integrable_mul hz.norm
  · exact Eventually.of_forall fun r =>
      ((F r).continuous.tendsto _).comp (partial_limit ho w he hd (z r))


lemma primitive_cont (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (d : ℝ) :
    ContinuousOn (primitive a d f) (Icc a b) := by
  simpa only [uIcc_of_le hab] using (primitive_ac (d := d) hf).continuousOn

theorem energy_trace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {J : H →L[ℝ] L} {a b c : ℝ}
    (hs : Dirichlet.Expansion J c) (hab : a ≤ b)
    (x : L) (z : ℝ → H) (F : ℝ → H →L[ℝ] ℝ)
    (hz : MemLp z 2 (volume.restrict (Icc a b)))
    (hf : MemLp F 2 (volume.restrict (Icc a b)))
    (hw : ∀ φ ψ : ℝ → ℝ, ContinuousOn ψ (Icc a b) →
      (∀ t ∈ Icc a b, HasDerivWithinAt φ (ψ t) (Icc a b) t) → φ b = 0 →
      ∀ y, (∫ t in a..b, φ t * F t y - ψ t * inner ℝ (J y) (J (z t))) =
        φ a * inner ℝ (J y) x) :
    ∃ U : ℝ → L, ContinuousOn U (Icc a b) ∧
      U =ᵐ[volume.restrict (Icc a b)] (fun t => J (z t)) ∧ U a = x ∧
      (∀ y, ∀ t ∈ Icc a b, inner ℝ (J y) (U t) =
        inner ℝ (J y) x - ∫ r in a..t, F r y) ∧
      ∀ t ∈ Icc a b, ‖U t‖^2 = ‖x‖^2 - 2 * ∫ r in a..t, F r (z r) := by
  obtain ⟨I,hI,e,ev,ho,hL,hH,_,he,_⟩ := hs
  have hi (y : H) : IntervalIntegrable (fun r => F r y) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hf.integrable (by norm_num)).apply_continuousLinearMap y)
  have hk (y : H) : IntervalIntegrable (fun r => inner ℝ (J y) (J (z r))) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((J.integrable_comp (hz.integrable (by norm_num))).const_inner (J y))
  have ha (y : H) : (fun r => inner ℝ (J y) (J (z r))) =ᵐ[volume.restrict (Icc a b)]
      primitive a (inner ℝ (J y) x) (fun r => F r y) :=
    primitive_ae hab (hi y) (hk y) fun φ ψ hψ hφ hb => hw φ ψ hψ hφ hb y
  let d := fun i => inner ℝ (J (e i)) x
  let p := fun i => primitive a (d i) (fun r => F r (e i))
  have hp : ∀ᵐ r ∂volume.restrict (Icc a b), ∀ i, inner ℝ (J (e i)) (J (z r)) = p i r :=
    ae_all_iff.mpr fun i => ha (e i)
  let E := fun t => ‖x‖^2 - 2 * ∫ r in a..t, F r (z r)
  have hFz : IntervalIntegrable (fun r => F r (z r)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact (hf.norm.integrable_mul hz.norm).mono'
      (applied_meas hf.aestronglyMeasurable hz.aestronglyMeasurable id continuous_id)
      (Eventually.of_forall fun r => (F r).le_opNorm _)
  have cE : ContinuousOn E (Icc a b) := by
    have h := primitive_cont hab hFz 0
    apply ((continuousOn_const (c := ‖x‖^2)).sub ((continuousOn_const (c := (2 : ℝ))).mul h.neg)).congr
    intro t _
    simp [E,primitive]
  have hx : HasSum (fun i => d i ^ 2) (‖x‖^2) := by
    have h := (HilbertBasis.mk ho hL.ge).hasSum_inner_mul_inner x x
    simp only [HilbertBasis.coe_mk, real_inner_self_eq_norm_sq] at h
    convert h using 1
    funext i
    simp [d,sq,real_inner_comm x]
  have sum (t : ℝ) (ht : t ∈ Icc a b) : HasSum (fun i => p i t ^ 2) (E t) := by
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hsub : uIcc a t ⊆ uIcc a b := by rwa [uIcc_of_le ht.1,uIcc_of_le hab]
    have w (i : I) (y : H) : inner ℝ (e i) y =
        (ev i + c) * inner ℝ (J (e i)) (J y) := by linarith [(he i).2 y]
    have lim := mode_limit ht.1 ho (fun i => ev i + c) w hH
      (hz.mono_measure (Measure.restrict_mono sub le_rfl))
      (hf.mono_measure (Measure.restrict_mono sub le_rfl))
    change Tendsto (fun s : Finset I => ∑ i ∈ s, p i t ^ 2) atTop (𝓝 (E t))
    have h0 : Tendsto (fun s : Finset I => ∑ i ∈ s, d i ^ 2) atTop (𝓝 (‖x‖^2)) := hx
    apply (h0.sub (lim.const_mul 2)).congr'
    exact Eventually.of_forall fun s => (mode_energy ht.1 d (fun y => (hi y).mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset sub hp) s).symm
  obtain ⟨U,cu,hu⟩ := series_trace ho p (fun i => primitive_cont hab (hi (e i)) _) E cE sum
  have repr (v : L) : HasSum (fun i => inner ℝ (J (e i)) v • J (e i)) v := by
    simpa only [HilbertBasis.repr_apply_apply,HilbertBasis.coe_mk,Function.comp_apply] using
      (HilbertBasis.mk ho hL.ge).hasSum_repr v
  have ua : U a = x := by
    apply (hu a (left_mem_Icc.mpr hab)).1.unique
    simpa [p,d,primitive] using repr x
  have uz : U =ᵐ[volume.restrict (Icc a b)] (fun t => J (z t)) := by
    filter_upwards [hp,ae_restrict_mem measurableSet_Icc] with t ht h
    apply (hu t h).1.unique
    simpa only [Function.comp_apply,ht] using repr (J (z t))
  refine ⟨U,cu,uz,ua,?_,fun t ht => (hu t ht).2⟩
  intro y
  rcases hab.eq_or_lt with rfl | hlt
  · simp [ua]
  have eq : (fun t => inner ℝ (J y) (U t)) =ᵐ[volume.restrict (Icc a b)]
      primitive a (inner ℝ (J y) x) (fun r => F r y) := by
    filter_upwards [uz,ha y] with t ht hy
    rw [ht]
    exact hy
  exact fun t ht => Measure.eqOn_of_ae_eq eq (continuousOn_const.inner cu)
    (primitive_cont hab (hi y) _) (by rw [interior_Icc,closure_Ioo hlt.ne]) ht

end IndexGeometry.GEO12.DirichletKernels.Galerkin
