import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FastMass
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiPairing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.RadialFiber

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.FastMass
variable {d : ℕ}

theorem shift : Expected.shift := by
  intro d g η h ξ
  unfold semiFourier fourier
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold wave dot
  rw [mul_comm (g x), ← mul_assoc, ← Complex.exp_add]
  simp only [real_inner_smul_right, inner_sub_right]
  push_cast
  rw [show (-(Complex.I) * _ + Complex.I * _ : ℂ) =
    -Complex.I * ((h.val : ℂ)⁻¹ * (↑(inner ℝ x ξ) - (h.val : ℂ)⁻¹ * ↑(inner ℝ x η))) by
      simp only [div_eq_mul_inv]; ring]

private lemma approach : Tendsto (fun h : SemiParam => h.val) semiZero (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

private lemma separation (η : E d) (hne : η ≠ 0) (U : Set (CompactFiber d))
    (hu : U ∈ 𝓝 (infiniteFiber ⟨‖η‖⁻¹ • η, norm_smul_inv_norm hne⟩)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h in semiZero, ∀ ξ ∉ finiteFiber ⁻¹' U,
      c / h.val ^ 2 ≤ ‖h.val⁻¹ • (ξ - h.val⁻¹ • η)‖ := by
  let L := semiZero ×ˢ 𝓝 η
  have ht : Tendsto (fun p : SemiParam × E d => finiteFiber (p.1.val⁻¹ • p.2)) L
      (𝓝 (infiniteFiber ⟨‖η‖⁻¹ • η, norm_smul_inv_norm hne⟩)) := by
    apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
    rintro s (⟨V, _, rfl⟩ | ⟨V, hv, rfl⟩) hs
    · obtain ⟨x, _, e⟩ := hs
      cases e
    have hy : Tendsto (fun p : SemiParam × E d => p.2) L (𝓝 η) := tendsto_snd
    have hh : Tendsto (fun p : SemiParam × E d => p.1.val) L (𝓝 0) :=
      approach.comp tendsto_fst
    have hn := hy.norm.inv₀ (norm_ne_zero_iff.mpr hne)
    have ht' := (hh.mul hn).prodMk_nhds (hn.smul hy)
    rw [zero_mul] at ht'
    filter_upwards [ht' (hv.mem_nhds hs.2), hy.eventually (eventually_ne_nhds hne)]
      with ⟨h,y⟩ hV ny
    have hp := h.property.1
    refine ⟨?_, ?_⟩
    · exact fun e => smul_ne_zero (inv_ne_zero hp.ne') ny (Sum.inl.inj e)
    change ((‖h.val⁻¹ • y‖)⁻¹, (‖h.val⁻¹ • y‖)⁻¹ • h.val⁻¹ • y) ∈ V
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_inv, inv_inv,
      smul_smul, mul_comm h.val, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one,
      mul_comm _ h.val]
    exact hV
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp (ht hu)
  obtain ⟨c, hc, cb⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨c, hc, ?_⟩
  filter_upwards [ha] with h hh
  intro ξ hξ
  have hp := h.property.1
  have bound : c ≤ ‖h.val • ξ - η‖ := by
    rw [← dist_eq_norm]
    by_contra! lt
    have m := hab (Set.mk_mem_prod hh (cb lt))
    apply hξ
    change finiteFiber (h.val⁻¹ • h.val • ξ) ∈ U at m
    rwa [inv_smul_smul₀ hp.ne'] at m
  rw [show ξ - h.val⁻¹ • η = h.val⁻¹ • (h.val • ξ - η) by
    rw [smul_sub, inv_smul_smul₀ hp.ne'], smul_smul, ← sq, inv_pow, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

private def arg (η : E d) (h : SemiParam) (ξ : E d) :=
  h.val⁻¹ • (ξ - h.val⁻¹ • η)

private def transport (η : E d) (h : SemiParam) (w : E d → ℝ) (ξ : E d) :=
  ((2 * Real.pi * h.val) ^ (-(d : ℝ) / 2)) ^ (2 : ℕ) * w (arg η h ξ)

private lemma total (η : E d) (h : SemiParam) (w : E d → ℝ) :
    (∫ ξ, transport η h w ξ) = ((2 * Real.pi)^d)⁻¹ * ∫ x, w x := by
  have hp := h.property.1
  unfold transport arg
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => w (h.val⁻¹ • x)),
    Measure.integral_comp_smul, finrank_euclideanSpace_fin, ← inv_pow, inv_inv,
    abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc,
    ← Real.rpow_mul_natCast (by positivity)]
  simp only [Nat.cast_ofNat, div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv,
    mul_assoc, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero d hp.ne')]

private lemma integrable_transport (η : E d) (h : SemiParam) {w : E d → ℝ}
    (hw : Integrable w) : Integrable (transport η h w) :=
  ((hw.comp_smul (inv_ne_zero h.property.1.ne')).comp_sub_right
    (h.val⁻¹ • η)).const_mul _

private def moment (G : SchwartzMap (E d) ℂ) (n : ℕ) (x : E d) :=
  ‖x‖ ^ n * ‖G x‖ ^ 2

private lemma integrable_moment (G : SchwartzMap (E d) ℂ) (n : ℕ) :
    Integrable (moment G n) := by
  unfold moment
  simp only [sq, ← mul_assoc]
  apply (G.integrable_pow_mul volume n).mul_bdd G.continuous.norm.aestronglyMeasurable
    (c := SchwartzMap.seminorm ℝ 0 0 G)
  filter_upwards with x
  simpa using G.norm_le_seminorm ℝ x

private lemma density {g : E d → ℂ} {G : SchwartzMap (E d) ℂ} (e : ⇑G = fourier g)
    (η : E d) (h : SemiParam) :
    (fun ξ => ‖semiFourier h (wave g η h) ξ‖ ^ 2) = transport η h (moment G 0) := by
  funext ξ
  rw [shift g η h ξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp [transport, moment, arg, e]

private lemma tail {g : E d → ℂ} {G : SchwartzMap (E d) ℂ} (e : ⇑G = fourier g)
    (η : E d) (s : Set (E d)) {c : ℝ} (hc : 0 < c)
    (sep : ∀ᶠ h in semiZero, ∀ ξ ∈ s, c / h.val ^ 2 ≤ ‖arg η h ξ‖) :
    IsSemiNegligible (fun h => mass (semiFourier h (wave g η h)) s) := by
  intro K _
  obtain ⟨n, hn⟩ := exists_nat_gt K
  let A := ((2 * Real.pi)^d)⁻¹ * ∫ x, moment G n x
  apply Asymptotics.IsBigO.of_bound (Real.sqrt (A / c ^ n))
  filter_upwards [sep] with h hh
  have hp := h.property.1
  have hi := integrable_transport η h (integrable_moment G n)
  have hz := integrable_transport η h (integrable_moment G 0)
  have hbound : (∫ ξ in s, transport η h (moment G 0) ξ) ≤
      (h.val ^ n)^2 / c ^ n * A := by
    rw [show A = ∫ ξ, transport η h (moment G n) ξ from (total η h _).symm,
      ← integral_const_mul]
    have hmul := hi.const_mul ((h.val ^ n)^2 / c ^ n)
    refine le_trans (integral_mono_ae hz.integrableOn hmul.integrableOn ?_)
      (setIntegral_le_integral hmul ?_)
    · have he : ∀ᵐ ξ ∂volume.restrict s, c / h.val ^ 2 ≤ ‖arg η h ξ‖ := by
        apply (ae_restrict_iff (measurableSet_le measurable_const
          (show Continuous (fun ξ => ‖arg η h ξ‖) by unfold arg; fun_prop).measurable)).mpr
        exact Eventually.of_forall hh
      filter_upwards [he] with ξ ht
      have hpow := pow_le_pow_left₀ hc.le ((div_le_iff₀ (by positivity : 0 < h.val^2)).mp ht) n
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul] at hpow
      have h1 : 1 ≤ (h.val ^ n)^2 / c ^ n * ‖arg η h ξ‖ ^ n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul, mul_comm]
        exact hpow
      simp only [transport, moment, pow_zero, one_mul]
      convert mul_le_mul_of_nonneg_left h1
        (show 0 ≤ ((2 * Real.pi * h.val) ^ (-(d : ℝ) / 2)) ^ (2 : ℕ) *
          ‖G (arg η h ξ)‖ ^ 2 by positivity) using 1 <;> ring
    · filter_upwards with ξ
      dsimp [transport, moment]
      positivity
  unfold mass
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), density e,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _)]
  apply (Real.sqrt_le_sqrt hbound).trans
  rw [show (h.val ^ n)^2 / c ^ n * A = (h.val ^ n)^2 * (A / c ^ n) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hp h.property.2 hn.le

private lemma mass_sq (f : E d → ℂ) (s : Set (E d)) :
    mass f s ^ 2 = ∫ ξ in s, ‖f ξ‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private lemma cover (f : E d → ℂ) (s : Set (E d))
    (hf : Integrable (fun x => ‖f x‖ ^ 2)) :
    (∫ x, ‖f x‖ ^ 2) ≤ mass f s ^ 2 + mass f sᶜ ^ 2 := by
  have hm := Measure.restrict_union_le (μ := (volume : Measure (E d))) s sᶜ
  rw [Set.union_compl_self, Measure.restrict_univ] at hm
  rw [mass_sq, mass_sq, ← integral_add_measure hf.integrableOn hf.integrableOn]
  exact integral_mono_measure hm (Eventually.of_forall fun _ => sq_nonneg _)
    (Integrable.add_measure hf.integrableOn hf.integrableOn)

theorem concentration : Expected.concentration := by
  intro d g hg hs η hη U hu s F
  obtain ⟨c, hc, sep⟩ := separation η hη U hu
  obtain ⟨⟨G, e⟩, _, hinv, _⟩ := FourierScale.schwartz (hs.toSchwartzMap hg)
  change ⇑G = fourier g at e
  have small : IsSemiNegligible (fun h => mass (F h) sᶜ) := tail e η sᶜ hc sep
  refine ⟨⟨c, hc, sep⟩, small, ?_⟩
  intro hne
  have nonzero : ∃ x, G x ≠ 0 := by
    by_contra! hz
    apply hne
    change inverseFourier (fourier g) = g at hinv
    rw [← e] at hinv
    rw [← hinv]
    funext x
    simp [inverseFourier, hz]
  obtain ⟨x, hx⟩ := nonzero
  let A := ((2 * Real.pi)^d)⁻¹ * ∫ y, moment G 0 y
  have hA : 0 < A := by
    apply mul_pos (by positivity)
    apply integral_pos_of_integrable_nonneg_nonzero (x := x) _ (integrable_moment G 0)
    · intro y
      simp [moment]
    · simp [moment, hx]
    · unfold moment
      fun_prop
  have ht : Tendsto (fun h => mass (F h) sᶜ) semiZero (𝓝 0) := by
    apply (small 1 (by norm_num)).trans_tendsto
    simpa using approach
  have ht2 := ht.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht2
  refine ⟨Real.sqrt (A / 2), by positivity, ?_⟩
  filter_upwards [ht2.eventually (gt_mem_nhds (half_pos hA))] with h hh
  have hi : Integrable (fun ξ => ‖F h ξ‖ ^ 2) := by
    unfold F
    rw [density e]
    exact integrable_transport η h (integrable_moment G 0)
  have hcov := cover (F h) s hi
  have eq : (∫ ξ, ‖F h ξ‖ ^ 2) = A := by
    unfold F
    rw [density e, total]
  rw [eq] at hcov
  apply (Real.sqrt_le_iff).mpr
  exact ⟨Real.sqrt_nonneg _, by linarith⟩

/-- Specialization to multiplication by a fixed smooth spatial cutoff. -/
theorem localized (χ f : E d → ℂ) (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (η : E d) (hη : η ≠ 0) (U : Set (CompactFiber d))
    (hu : U ∈ 𝓝 (infiniteFiber ⟨‖η‖⁻¹ • η, norm_smul_inv_norm hη⟩)) :
    let s := finiteFiber ⁻¹' U
    let F := fun h => semiFourier h (χ * wave f η h)
    (∀ h ξ, F h ξ =
      (((2 * Real.pi * h.val) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        fourier (χ * f) (h.val⁻¹ • (ξ - h.val⁻¹ • η))) ∧
    IsSemiNegligible (fun h => mass (F h) sᶜ) ∧
    (χ * f ≠ 0 → ∃ b : ℝ, 0 < b ∧ ∀ᶠ h in semiZero, b ≤ mass (F h) s) := by
  have eq : ∀ h, χ * wave f η h = wave (χ * f) η h := by
    intro h
    funext x
    simp only [Pi.mul_apply, wave, mul_assoc]
  simp only [eq]
  exact ⟨shift (χ * f) η, (concentration (χ * f) (hχ.mul hf) hs.mul_left η hη U hu).2⟩

end JointExpansions.AN19.FastMass
