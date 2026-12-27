import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PullbackIntegral
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PhaseDecay
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestOrder
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open TopologicalSpace MeasureTheory P102.U4 Filter
open scoped ContDiff RealInnerProductSpace Topology
namespace JointAnalysis.AN11
set_option backward.isDefEq.respectTransparency false
variable {d m : ℕ} {X : Opens (Space d)} {V : Opens (Space m)}
  {F : Space d → Space m} {Γ : Set (Space m)} {Λ : Set (Space d)}
  {K : Compacts (Space d)}

private def kernel (F : Space d → Space m) (ξ : Space d) (η : Space m) (x : Space d) :=
  Complex.exp (2 * Real.pi * Complex.I * ↑(⟪F x, η⟫ - ⟪x, ξ⟫ : ℝ))

private def outer (F : Space d → Space m) (g : Space m → ℂ)
    (b : Space d → ℂ) (ξ : Space d) (η : Space m) :=
  g η * ∫ x, kernel F ξ η x * b x

private lemma joint (hf : ContDiffOn ℝ ∞ F X) (b : TestSpace ℂ X) (ξ : Space d) :
    Continuous (fun p : Space m × Space d => kernel F ξ p.1 p.2 * b p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : p.2 ∈ tsupport b
  · have hc : ContinuousAt (fun z : Space m × Space d => F z.2) p :=
      (hf.continuousOn.continuousAt (X.isOpen.mem_nhds (b.tsupport_subset h))).comp
        continuousAt_snd
    have hb := b.contDiff.continuous
    exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      ((hc.inner continuousAt_fst).sub (continuousAt_snd.inner continuousAt_const)))).cexp.mul
        (hb.continuousAt.comp continuousAt_snd)
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [continuousAt_snd.eventually
      ((isClosed_tsupport b).isOpen_compl.eventually_mem h)] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

private lemma trivialBound (F : Space d → Space m) (b : FixedSupport d ℂ K)
    (N : ℕ) (η : Space m) (ξ : Space d) :
    ‖∫ x, kernel F ξ η x * b x‖ ≤
      volume.real (K : Set (Space d)) * coordinateSupSeminorm ℂ K N b := by
  have hz : ∀ x ∉ (K : Set (Space d)), kernel F ξ η x * b x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (b.tsupport_subset h)), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rw [mul_comm (volume.real _)]
  apply norm_setIntegral_le_of_norm_le_const K.isCompact.measure_lt_top
  intro x _
  have hw : ‖kernel F ξ η x‖ = 1 := by
    simp [kernel, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [norm_mul, hw, one_mul]
  exact partialWord_stage_bound K b N [] (by simp) x

private lemma outside (u : DistributionSpace ℂ V) (a : TestSpace ℂ V)
    (ho : IsOpenCone Γ) (hw : ∀ y ∈ tsupport a, ∀ η, (y, η) ∈ wavefrontSet u → η ∈ Γ) :
    RapidDecayOn (localizedFourier u a) {η | η ≠ 0 ∧ η ∉ Γ} := by
  let L := Metric.sphere (0 : Space m) 1 ∩ Γᶜ
  have hd : Disjoint (tsupport a ×ˢ L) (wavefrontSet u) :=
    Set.disjoint_left.mpr fun p hp h => hp.2.2 (hw _ hp.1 _ h)
  intro N
  obtain ⟨C,hC⟩ := wavefrontCutoffDecay u _ L a.hasCompactSupport a.tsupport_subset
    (Metric.isClosed_sphere.inter ho.1.isClosed_compl) Set.inter_subset_left hd a Set.Subset.rfl N
  refine ⟨C, ?_⟩
  rintro η ⟨hne,hout⟩
  have ht := norm_pos_iff.mpr hne
  have he := smul_inv_smul₀ ht.ne' η
  apply hC
  refine ⟨‖η‖⁻¹ • η, ⟨?_, ?_⟩, ‖η‖, ht, he.symm⟩
  · simp [norm_smul, ht.ne']
  · intro h
    exact hout (he ▸ ho.2.2 _ h _ ht)

private lemma dichotomy (hf : ContDiffOn ℝ ∞ F X) (hk : (K : Set (Space d)) ⊆ X)
    {c : ℝ} (_hc : 0 < c)
    (hs : ∀ x ∈ X, ∀ η ∈ Γ, ∀ ξ ∈ Λ,
      c * (‖η‖ + ‖ξ‖) ≤ ‖(fderiv ℝ F x).adjoint η - ξ‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ Λ, ∀ η : Space m,
      (∀ x ∈ K, min c (1/2) * (‖η‖ + ‖ξ‖) ≤ ‖(fderiv ℝ F x).adjoint η - ξ‖) ∨
      (η ≠ 0 ∧ η ∉ Γ ∧ 1 + ‖η‖ + ‖ξ‖ ≤ B * (1 + ‖η‖)) := by
  obtain ⟨M,hM⟩ := K.isCompact.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen X.isOpen (by simp)).mono hk)
  refine ⟨2 + 2 * |M|, by positivity, ?_⟩
  intro ξ hx η
  by_cases h : η ∈ Γ
  · exact Or.inl fun x hy => (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by positivity : 0 ≤ ‖η‖ + ‖ξ‖)).trans (hs _ (hk hy) _ h _ hx)
  by_cases ht : ‖ξ‖ ≤ (1 + 2 * |M|) * ‖η‖ ∧ η ≠ 0
  · exact Or.inr ⟨ht.2,h,by linarith [ht.1, abs_nonneg M]⟩
  left
  intro x hy
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ ‖η‖ + ‖ξ‖)).trans
  by_cases hz : η = 0
  · simp [hz]; linarith [norm_nonneg ξ]
  have hl := lt_of_not_ge (fun he => ht ⟨he,hz⟩)
  have hb := (fderiv ℝ F x).adjoint.le_opNorm η
  rw [LinearIsometryEquiv.norm_map] at hb
  have ha := hb.trans (mul_le_mul_of_nonneg_right ((hM x hy).trans (le_abs_self M)) (norm_nonneg η))
  linarith [norm_sub_norm_le ξ ((fderiv ℝ F x).adjoint η),
    norm_sub_rev ξ ((fderiv ℝ F x).adjoint η)]

private lemma weighted (hf : ContDiffOn ℝ ∞ F X) (hk : (K : Set (Space d)) ⊆ X)
    {g : Space m → ℂ} {k : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hg : ∀ η, ‖g η‖ ≤ A * (1 + ‖η‖)^k)
    (hr : RapidDecayOn g {η | η ≠ 0 ∧ η ∉ Γ})
    {c : ℝ} (hc : 0 < c)
    (hs : ∀ x ∈ X, ∀ η ∈ Γ, ∀ ξ ∈ Λ,
      c * (‖η‖ + ‖ξ‖) ≤ ‖(fderiv ℝ F x).adjoint η - ξ‖) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : FixedSupport d ℂ K) (ξ : Space d), ξ ∈ Λ →
      ∀ η, ‖outer F g b ξ η‖ * (1 + ‖η‖ + ‖ξ‖)^N ≤
        D * coordinateSupSeminorm ℂ K (k+N) b := by
  obtain ⟨B,hB,ht⟩ := dichotomy hf hk hc hs
  obtain ⟨C,hC,hp⟩ := phaseDecay X F hf K hk (min c (1/2)) (by positivity) (k+N)
  obtain ⟨R,hR⟩ := hr N
  let W := volume.real (K : Set (Space d))
  refine ⟨max (A*C) (|R| * W * B^N), le_max_of_le_left (by positivity), ?_⟩
  intro b ξ hx η
  let P := coordinateSupSeminorm ℂ K (k+N) b
  have hP : 0 ≤ P := apply_nonneg _ _
  let I := ‖∫ x, kernel F ξ η x * b x‖
  have hi : 0 ≤ I := norm_nonneg _
  let t := 1 + ‖η‖ + ‖ξ‖
  unfold outer
  rw [norm_mul]
  rcases ht ξ hx η with h|⟨hn,ho,he⟩
  · have hv : I ≤ C * P * (t^(k+N))⁻¹ := hp b η ξ h
    rw [← div_eq_mul_inv, le_div_iff₀ (by unfold t; positivity)] at hv
    have hu : 1 + ‖η‖ ≤ t := le_add_of_nonneg_right (norm_nonneg _)
    calc
      _ ≤ A * t^k * I * t^N := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right ((hg η).trans (by gcongr)) hi
      _ = A * (I * t^(k+N)) := by rw [pow_add]; ring
      _ ≤ A * (C * P) := by gcongr
      _ = A * C * P := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hP
  · have hv := hR η ⟨hn,ho⟩
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hv
    have hw : I ≤ W * P := trivialBound F b (k+N) η ξ
    calc
      _ ≤ ‖g η‖ * I * (B * (1 + ‖η‖))^N := by gcongr
      _ = (‖g η‖ * (1 + ‖η‖)^N) * I * B^N := by rw [mul_pow]; ring
      _ ≤ |R| * (W * P) * B^N := by
        have := hv.trans (le_abs_self R)
        gcongr
      _ = |R| * W * B^N * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hP

private lemma integrated (hf : ContDiffOn ℝ ∞ F X) (hk : (K : Set (Space d)) ⊆ X)
    {g : Space m → ℂ} (hcont : Continuous g) {k : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hg : ∀ η, ‖g η‖ ≤ A * (1 + ‖η‖)^k)
    (hr : RapidDecayOn g {η | η ≠ 0 ∧ η ∉ Γ})
    {c : ℝ} (hc : 0 < c)
    (hs : ∀ x ∈ X, ∀ η ∈ Γ, ∀ ξ ∈ Λ,
      c * (‖η‖ + ‖ξ‖) ≤ ‖(fderiv ℝ F x).adjoint η - ξ‖) (N : ℕ) :
    ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : FixedSupport d ℂ K) (ξ : Space d), ξ ∈ Λ →
      Integrable (outer F g b ξ) ∧
      ‖∫ η, outer F g b ξ η‖ ≤ C * coordinateSupSeminorm ℂ K l b * ((1 + ‖ξ‖)^N)⁻¹ := by
  let q := (volume : Measure (Space m)).integrablePower
  let w := fun η : Space m => ((1 + ‖η‖)^q)⁻¹
  have hi : Integrable w := by
    have hh := (volume : Measure (Space m)).integrable_pow_neg_integrablePower
    simpa only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖(_ : Space m)‖), Real.rpow_natCast] using hh
  obtain ⟨D,hD,hd⟩ := weighted hf hk ha hg hr hc hs (q+N)
  have hw : 0 ≤ ∫ η, w η := integral_nonneg fun η => by unfold w; positivity
  refine ⟨k+(q+N), D * ∫ η, w η, by positivity, ?_⟩
  intro b ξ hx
  let P := coordinateSupSeminorm ℂ K (k+(q+N)) b
  have hP : 0 ≤ P := apply_nonneg _ _
  let H := D * P * ((1 + ‖ξ‖)^N)⁻¹
  have hm : ∀ᵐ η, ‖outer F g b ξ η‖ ≤ H * w η := by
    filter_upwards with η
    unfold H w
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity),
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc]
    refine le_trans ?_ (hd b ξ hx η)
    rw [pow_add]
    have h1 : 1 + ‖η‖ ≤ 1 + ‖η‖ + ‖ξ‖ := by linarith [norm_nonneg ξ]
    have h2 : 1 + ‖ξ‖ ≤ 1 + ‖η‖ + ‖ξ‖ := by linarith [norm_nonneg η]
    gcongr
  constructor
  · apply (hi.const_mul H).mono' _ hm
    exact (hcont.stronglyMeasurable.mul
      (joint hf (stageInclusion ℂ hk b) ξ).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le (hi.const_mul H) hm).trans ?_
    rw [integral_const_mul]
    unfold H P
    exact le_of_eq (by ring)

private def onSupport (b : TestSpace ℂ X) :
    FixedSupport d ℂ ⟨tsupport b, b.hasCompactSupport⟩ :=
  ⟨b,b.contDiff,fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩

private lemma innerInt (hf : ContDiffOn ℝ ∞ F X) (b : TestSpace ℂ X) (η : Space m) :
    Integrable (fun x => kernel F 0 η x * b x) := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport b)
  · apply ContinuousOn.integrableOn_compact b.hasCompactSupport
    exact ((joint hf b 0).comp (continuous_const.prodMk continuous_id)).continuousOn
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

private def pairing (hf : ContDiffOn ℝ ∞ F X) (g : Space m → ℂ)
    (hi : ∀ b : TestSpace ℂ X, Integrable (outer F g b 0)) :
    TestSpace ℂ X →ₗ[ℂ] ℂ where
  toFun b := ∫ η, outer F g b 0 η
  map_add' b a := by
    rw [← integral_add (hi b) (hi a)]
    apply integral_congr_ae
    filter_upwards with η
    unfold outer
    change g η * (∫ x, kernel F 0 η x * (b x + a x)) = _
    simp only [mul_add, integral_add (innerInt hf b η) (innerInt hf a η)]
  map_smul' z b := by
    change _ = z * ∫ η, outer F g b 0 η
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with η
    unfold outer
    change g η * (∫ x, kernel F 0 η x * (z * b x)) = _
    rw [mul_left_comm z, ← integral_const_mul z]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    ring

private lemma modulation (w : DistributionSpace ℂ X) (g : Space m → ℂ)
    (he : ∀ b : TestSpace ℂ X, w b = ∫ η, outer F g b 0 η)
    (b : TestSpace ℂ X) (ξ : Space d) :
    localizedFourier w b ξ = ∫ η, outer F g b ξ η := by
  let e := Expected.planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
  change w (coefficientTestProduct ⟨e.val, e.property.1.mono (Set.subset_univ _)⟩ b) = _
  rw [he]
  apply integral_congr_ae
  filter_upwards with η
  unfold outer
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have hw : e.val x = Complex.exp (-2 * Real.pi * Complex.I * ↑⟪x, ξ⟫) := by
    rw [real_inner_comm]
    unfold e Expected.planeWaveValue
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
    push_cast
    rfl
  change kernel F 0 η x * (e.val x * b x) = _
  unfold kernel
  rw [hw, ← mul_assoc, ← Complex.exp_add, inner_zero_right, sub_zero]
  push_cast
  ring_nf

theorem pullbackIntegral : Expected.pullbackIntegral := by
  intro d m X V F u a Γ hf ho hw c hc hs
  let g := localizedFourier u a
  have hr : RapidDecayOn g {η | η ≠ 0 ∧ η ∉ Γ} := outside u a ho hw
  obtain ⟨h,he⟩ := localizedFourier_spec u a
  obtain ⟨hcont,_,k,hk⟩ := compactFrequency (localize u a) h
  obtain ⟨A,ha,hg⟩ := hk []
  have hcg : Continuous g := by unfold g; rw [he]; exact hcont.continuous
  have hpg : ∀ η, ‖g η‖ ≤ A * (1 + ‖η‖)^k := by unfold g; rw [he]; exact hg
  have hz : ∀ x ∈ X, ∀ η ∈ Γ, ∀ ξ ∈ ({0} : Set (Space d)),
      c * (‖η‖ + ‖ξ‖) ≤ ‖(fderiv ℝ F x).adjoint η - ξ‖ := by
    rintro x hx η hy ξ (rfl : ξ = 0)
    simpa using hs x hx η hy
  have hi (b : TestSpace ℂ X) : Integrable (outer F g b 0) := by
    obtain ⟨_,_,_,hb⟩ := integrated hf (K := ⟨tsupport b,b.hasCompactSupport⟩)
      b.tsupport_subset hcg ha hpg hr hc hz 0
    exact (hb (onSupport b) 0 rfl).1
  have hlin : Continuous (pairing hf g hi) := by
    apply (AN07.localOrder d ℂ X _).2
    intro K hK
    obtain ⟨l,C,hC,hb⟩ := integrated hf hK hcg ha hpg hr hc hz 0
    refine ⟨l,C,hC,?_⟩
    intro b
    change ‖∫ η, outer F g b 0 η‖ ≤ _
    simpa only [pow_zero, inv_one, mul_one] using (hb b 0 rfl).2
  let w : DistributionSpace ℂ X := ⟨pairing hf g hi,hlin⟩
  refine ⟨w,?_,?_⟩
  · intro b
    have eq : outer F g b 0 = fun η => g η *
        ∫ x, Complex.exp (2 * Real.pi * Complex.I * ↑⟪F x, η⟫) * b x := by
      funext η
      simp only [outer,kernel,inner_zero_right,sub_zero]
    exact ⟨eq ▸ hi b, congrArg (fun f : Space m → ℂ => ∫ η, f η) eq⟩
  intro Λ c' hc' hs' b N
  obtain ⟨l,C,_,hb⟩ := integrated hf (K := ⟨tsupport b,b.hasCompactSupport⟩)
    b.tsupport_subset hcg ha hpg hr hc' hs' N
  refine ⟨C * coordinateSupSeminorm ℂ _ l (onSupport b), ?_⟩
  intro ξ hx
  change ‖localizedFourier w b ξ‖ ≤ _
  rw [modulation (F := F) w g (fun _ => rfl)]
  exact (hb (onSupport b) ξ hx).2

end JointAnalysis.AN11
