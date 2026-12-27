import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D02_01

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open P102.Specs.U3 (Euclidean WeakTempered)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.Potential
namespace JointAnalysis.AN11.Potential

variable {d : ℕ}

lemma square {X E : Type} [MeasurableSpace X] [TopologicalSpace E] [ENorm E]
    {μ : Measure X} {g : X → E} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hg

lemma unweight : spatial (1 : Euclidean d → ℝ) 2 = volume := by
  simp [spatial, weighted, show (fun _ : Euclidean d => (1 : ℝ≥0∞)) = 1 from rfl]

lemma blockContinuous (φ : ℕ → Symbol d) (u : WeakTempered d) (j : ℕ) :
    Continuous (blockFun φ u j) :=
  (Diagonal.block_representation φ u j).choose.1.continuous

lemma bSquare (s : ℝ) (g : ℕ → Euclidean d → ℂ) :
    bSize 1 s 2 2 g ^ 2 = ∑' j, factor s j ^ 2 * eLpNorm (g j) 2 volume ^ 2 := by
  unfold bSize
  rw [unweight, square (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
  simp [mul_pow]

lemma countSquare (f : ℕ → ℝ≥0∞) :
    eLpNorm f 2 Measure.count ^ 2 = ∑' j, f j ^ 2 := by
  rw [square (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
  simp

lemma root (x : ℝ≥0∞) : (x ^ 2) ^ (1/2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast_mul]
  norm_num

/-- Tonelli after squaring the two mixed norms, including the infinite case. -/
lemma mixed (s : ℝ) (g : ℕ → Euclidean d → ℂ) (hg : ∀ j, Continuous (g j)) :
    bSize 1 s 2 2 g = fSize 1 s 2 2 g := by
  let F := fun x => eLpNorm (fun j => factor s j * ‖g j x‖ₑ) 2 Measure.count
  have hF : Measurable (fun x => F x ^ 2) := by
    simp only [F, countSquare]
    exact Measurable.tsum fun j =>
      (measurable_const.mul (hg j).measurable.enorm).pow_const _
  have h : Measurable F := by
    simpa only [root] using hF.pow_const (1/2 : ℝ)
  suffices H : bSize 1 s 2 2 g ^ 2 = fSize 1 s 2 2 g ^ 2 by
    simpa only [root] using congrArg (fun x : ℝ≥0∞ => x ^ (1/2 : ℝ)) H
  rw [bSquare, fSize, unweight, square h.aestronglyMeasurable]
  simp only [F, enorm_eq_self, countSquare, mul_pow]
  rw [lintegral_tsum (f := fun j x => factor s j ^ 2 * ‖g j x‖ₑ ^ 2) (fun j => (measurable_const.mul
    ((hg j).measurable.enorm.pow_const 2)).aemeasurable)]
  congr 1
  funext j
  rw [square (hg j).aestronglyMeasurable,
    lintegral_const_mul _ ((hg j).measurable.enorm.pow_const 2)]

lemma allowed (a : Axis d) : Allowed a 1 := by
  refine Or.inr ⟨fun _ _ => 1, ?_, fun i => ⟨2, by norm_num, ⟨measurable_const.aemeasurable,
    Filter.Eventually.of_forall fun _ => zero_lt_one⟩, ?_⟩⟩
  · ext x; simp [productWeight]
  refine lt_of_le_of_lt (b := 1) (iSup_le fun x => iSup_le fun r => iSup_le fun hr => ?_) (by simp)
  have hv : volume (interval x r) = ENNReal.ofReal (2*r) := by
    rw [interval, Real.volume_Ioo]; ring_nf
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (μ := volume) (s := interval x r) (by rw [hv]; positivity) (by rw [hv]; finiteness)
  norm_num [characteristic, eLpNorm'_const]

lemma spaces (a : Axis d) (φ : ℕ → Symbol d) (s : ℝ) :
    Besov a φ 1 s 2 2 = TriebelLizorkin a φ 1 s 2 2 := by
  ext u
  simp [Besov, TriebelLizorkin, mixed s _ (blockContinuous φ u)]

open AN06.Fourier.Tempered
open scoped FourierTransform SchwartzMap

abbrev Hilbert (d : ℕ) := Lp ℂ 2 (volume : Measure (Euclidean d))

/-- Identify the actual smooth block with any L² representative using compact tests. -/
lemma regular_iff (φ : ℕ → Symbol d) (u : WeakTempered d) (j : ℕ)
    (f : Hilbert d) :
    regularLp f = block φ j u ↔ ⇑f =ᵐ[volume] blockFun φ u j := by
  obtain ⟨h,e⟩ := Diagonal.block_representation φ u j
  change regularFunction h = block φ j u at e
  erw [← e, regularLp_eq_iff]
  simp only [regularFunction_apply]
  constructor
  · intro he
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp f).locallyIntegrable (by norm_num)) h.1.continuous.locallyIntegrable
    intro g hg hc
    let ψ := (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    simp only [Complex.real_smul]
    exact he ψ
  · intro he ψ
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]

lemma regular_fourier (φ : ℕ → Symbol d) (u : WeakTempered d) (j : ℕ)
    (f : Hilbert d) :
    regularLp (𝓕 f) = multiply (φ j).val (fourier d u) ↔
      ⇑f =ᵐ[volume] blockFun φ u j := by
  rw [← regular_iff, block]
  erw [multiplier_apply, ContinuousLinearEquiv.eq_symm_apply]
  have hf : fourier d (regularLp f) = regularLp (𝓕 f) :=
    Lp.fourier_toTemperedDistribution_eq f
  exact iff_of_eq (congrArg (fun z => z = _) hf.symm)

lemma symbol_mul (m : Symbol d) {g : Euclidean d → ℂ}
    (hg : ∀ K : Set (Euclidean d), IsCompact K → MemLp g 2 (volume.restrict K)) :
    MemLp (m.val * g) 2 volume := by
  have h := (memLp_indicator_iff_restrict m.property.2.isClosed.measurableSet.nullMeasurableSet).mpr
    (hg _ m.property.2)
  have e : m.val * g = m.val * (tsupport m.val).indicator g := by
    ext x
    by_cases hx : x ∈ tsupport m.val
    · simp [hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e]
  exact (m.property.1.continuous.memLp_top_of_hasCompactSupport m.property.2 volume).mul h


lemma freq_block (φ : ℕ → Symbol d) {u : WeakTempered d} {g : Euclidean d → ℂ}
    (hg : Represents u g) (j : ℕ) :
    eLpNorm (blockFun φ u j) 2 volume = eLpNorm ((φ j).val * g) 2 volume := by
  let m := φ j
  have hm := symbol_mul m hg.1
  let f := hm.toLp _
  have he : regularLp f = multiply m.val (fourier d u) := by
    apply (regularLp_eq_iff _ _).mpr
    intro ψ
    let χ : Symbol d := ⟨m.val * ψ, m.property.1.mul (ψ.smooth ⊤), m.property.2.mul_right⟩
    have eq : SchwartzMap.smulLeftCLM ℂ m.val ψ =
        χ.property.2.toSchwartzMap χ.property.1 := by
      ext x
      exact schwartzMultiply_apply (m.property.2.hasTemperateGrowth m.property.1) ψ x
    rw [multiply_apply, eq, hg.2 χ]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    change ψ x * (hm.toLp _ x) = (m.val x * ψ x) * g x
    rw [hx, Pi.mul_apply]
    ring
  have he' := (regular_fourier φ u j (𝓕⁻ f)).mp (by
    rw [FourierTransform.fourier_fourierInv_eq]; exact he)
  rw [← eLpNorm_congr_ae he', ← Lp.enorm_def]
  change ‖𝓕⁻ f‖ₑ = eLpNorm (m.val * g) 2 volume
  have hn := Lp.norm_fourier_eq (𝓕⁻ f)
  rw [FourierTransform.fourier_fourierInv_eq] at hn
  rw [← ofReal_norm, ← hn, ofReal_norm]
  exact Lp.enorm_toLp hm

def density (φ : ℕ → Symbol d) (s : ℝ) (x : Euclidean d) :=
  ∑' j, factor s j ^ 2 * ‖(φ j).val x‖ₑ ^ 2

lemma plIdentity (φ : ℕ → Symbol d) {u : WeakTempered d} {g : Euclidean d → ℂ}
    (hg : Represents u g) (s : ℝ) :
    bSize 1 s 2 2 (blockFun φ u) ^ 2 = ∫⁻ x, density φ s x * ‖g x‖ₑ ^ 2 := by
  let F := fun j x => factor s j ^ 2 * ‖((φ j).val * g) x‖ₑ ^ 2
  have hF (j : ℕ) : AEMeasurable (F j) volume :=
    ((symbol_mul (φ j) hg.1).aemeasurable.enorm.pow_const 2).const_mul _
  have eq (x : Euclidean d) : density φ s x * ‖g x‖ₑ ^ 2 = ∑' j, F j x := by
    simp only [density, ← ENNReal.tsum_mul_right, F, Pi.mul_apply, enorm_mul, mul_pow, mul_assoc]
  simp_rw [eq]
  rw [bSquare, lintegral_tsum hF]
  congr 1
  funext j
  rw [freq_block φ hg j, square (symbol_mul (φ j) hg.1).aestronglyMeasurable]
  exact (lintegral_const_mul' _ _ (by unfold factor; finiteness)).symm

open Filter Topology

lemma profile {a : Axis d} (_ha : Valid a) {φ : ℕ → Symbol d} (hp : Admissible a φ) :
    ∃ m : Symbol d, (∀ᶠ x in 𝓝 0, m.val x = 0) ∧
      ∀ j x, (φ (j+1)).val x = m.val (dilation a ((2:ℝ)^(j+1))⁻¹ x) := by
  rcases hp with ⟨χ,hχ,rfl⟩ | ⟨m,hm,hj,_⟩
  · let n : Symbol d := ⟨fun x => χ.val (dilation a 2 x), by
      have hi : Function.Injective (dilation a 2) := by
        intro x y h
        ext i
        exact mul_left_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (a i)).ne'
          (congrArg (fun z : Euclidean d => z i) h)
      let e := LinearEquiv.ofBijective (dilation a 2) ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
      exact ⟨χ.property.1.comp e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff,
        χ.property.2.comp_homeomorph e.toContinuousLinearEquiv.toHomeomorph⟩⟩
    refine ⟨⟨χ.val - n.val, χ.property.1.sub n.property.1, χ.property.2.sub n.property.2⟩, ?_, ?_⟩
    · have ht : Tendsto (dilation a 2) (𝓝 0) (𝓝 0) := by
        simpa using (dilation a 2).continuous_of_finiteDimensional.tendsto 0
      filter_upwards [hχ, ht.eventually hχ] with x hx hy
      exact sub_eq_zero.mpr (hx.trans hy.symm)
    · intro j x
      change _ - χ.val (dilation a ((2:ℝ)^j)⁻¹ x) = _ - χ.val (dilation a 2 (dilation a ((2:ℝ)^(j+1))⁻¹ x))
      apply congrArg (fun z => (rescale a (j+1) χ).val x - χ.val z)
      ext i
      change ((2:ℝ)^j)⁻¹ ^ a i * x i = 2 ^ a i * (((2:ℝ)^(j+1))⁻¹ ^ a i * x i)
      rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity), pow_succ, mul_inv_rev,
        ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul]
  · exact ⟨m,hm,fun j x => by rw [hj]; rfl⟩


variable [NeZero d] {a : Axis d} {φ : ℕ → Symbol d}

omit [NeZero d] in
lemma rho_le (a : Axis d) (x : Euclidean d) (i : Fin d) :
    |x i| ^ (1 / a i) ≤ rho a x :=
  le_ciSup (Set.finite_range (fun j => |x j| ^ (1 / a j))).bddAbove i

lemma rho_nn (a : Axis d) (x : Euclidean d) : 0 ≤ rho a x :=
  (Real.rpow_nonneg (abs_nonneg _) _).trans (rho_le a x 0)

omit [NeZero d] in
lemma rho_pos (a : Axis d) {x : Euclidean d} (hx : x ≠ 0) : 0 < rho a x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (by ext i; exact h i)
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hi) _).trans_le (rho_le a x i)

lemma rho_cont (ha : Valid a) : Continuous (rho a) := by
  have h (i : Fin d) : Continuous (fun x : Euclidean d => |x i| ^ (1 / a i)) :=
    (PiLp.continuous_apply 2 _ i).abs.rpow_const (fun x => Or.inr
      (one_div_nonneg.mpr (zero_le_one.trans (ha i))))
  unfold rho
  simpa only [Finset.sup'_univ_eq_ciSup] using
    Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => h i)

def Control (φ : ℕ → Symbol d) (r : Euclidean d → ℝ) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ j x, (φ j).val x ≠ 0 →
    ‖(φ j).val x‖ ≤ K ∧ r x ≤ K * 2^j ∧ (2:ℝ)^j ≤ K * r x

/-- The inverse radius is bounded on the high profile support. The low symbol
only needs an upper radius bound since the inhomogeneous weight is at least one. -/
lemma control (ha : Valid a) (hp : Admissible a φ) :
    Control φ (fun x => 1 + rho a x) := by
  obtain ⟨m,hm,he⟩ := profile ha hp
  have hn : 0 ∉ tsupport m.val := notMem_tsupport_iff_eventuallyEq.mpr hm
  have hc := rho_cont ha
  obtain ⟨A,hA⟩ := m.property.2.bddAbove_image (hc.continuousOn.inv₀
    (fun x hx => (rho_pos a (fun h => hn (h ▸ hx))).ne'))
  obtain ⟨B,hB⟩ := (IsCompact.union m.property.2 (φ 0).property.2).bddAbove_image hc.continuousOn
  obtain ⟨C,hC⟩ := m.property.2.exists_bound_of_continuousOn m.property.1.continuous.continuousOn
  obtain ⟨D,hD⟩ := (φ 0).property.2.exists_bound_of_continuousOn (φ 0).property.1.continuous.continuousOn
  let K := max (max 1 A) (max (1+B) (max C D))
  have hk : 1 ≤ K ∧ A ≤ K ∧ 1+B ≤ K ∧ C ≤ K ∧ D ≤ K := by
    unfold K; simp only [le_max_iff]; grind
  obtain ⟨k,kA,kB,kC,kD⟩ := hk
  have kp : 0 ≤ K := zero_le_one.trans k
  refine ⟨K,k,fun j x hx => ?_⟩
  have rx := rho_nn a x
  cases j with
  | zero =>
    have h := subset_tsupport _ hx
    have hb : rho a x ≤ B := hB ⟨x, Or.inr h, rfl⟩
    simp only [pow_zero, mul_one]
    exact ⟨(hD x h).trans kD, by linarith, by nlinarith⟩
  | succ j =>
    rw [he] at hx ⊢
    let t := (2:ℝ)^(j+1)
    let y := dilation a t⁻¹ x
    have ht : 1 ≤ t := one_le_pow₀ one_le_two
    have ht' : 0 < t := by linarith
    have hy : y ∈ tsupport m.val := subset_tsupport _ hx
    have hb : rho a y ≤ B := hB ⟨y, Or.inl hy, rfl⟩
    have hi : (rho a y)⁻¹ ≤ K := le_trans (hA ⟨y,hy,rfl⟩) kA
    have hpos := rho_pos a (x := y) (fun h => hn (h ▸ hy))
    have hl := (inv_le_iff_one_le_mul₀ hpos).mp hi
    have eq : rho a y * t = rho a x := by
      have hh : rho a y = t⁻¹ * rho a x := Diagonal.homogeneous ha (inv_pos.mpr ht') x
      rw [hh, mul_comm, mul_inv_cancel_left₀ ht'.ne']
    refine ⟨(hC y hy).trans kC, ?_, ?_⟩
    · change 1 + rho a x ≤ K * t
      nlinarith [mul_le_mul_of_nonneg_right (show 1 + rho a y ≤ K by linarith) ht'.le]
    · change t ≤ K * (1 + rho a x)
      calc
        t ≤ K * rho a y * t := by nlinarith
        _ ≤ _ := by rw [mul_assoc, eq]; nlinarith

lemma local_finite (ha : Valid a) (hp : Admissible a φ)
    (S : Set (Euclidean d)) (hS : IsCompact S) :
    ∃ t : Finset ℕ, ∀ x ∈ S, ∀ j ∉ t, (φ j).val x = 0 := by
  obtain ⟨K,hk,h⟩ := control ha hp
  obtain ⟨B,hB⟩ := hS.bddAbove_image (rho_cont ha).continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (K * (1+B)) (by norm_num : (1:ℝ) < 2)
  refine ⟨Finset.range n,fun x hx j hj => ?_⟩
  by_contra he
  have hb : rho a x ≤ B := hB ⟨x,hx,rfl⟩
  exact hn.not_ge ((pow_le_pow_right₀ one_le_two (Nat.le_of_not_gt (mt Finset.mem_range.mpr hj))).trans
    ((h j x he).2.2.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))))

omit [NeZero d] in
lemma regular_mul (m : Symbol d) (f : Hilbert d)
    (h : MemLp (m.val * ⇑f) 2 volume) :
    regularLp (h.toLp _) = multiply m.val (regularLp f) := by
  apply (regularLp_eq_iff _ _).mpr
  intro ψ
  rw [multiply_apply, regularLp_apply]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, Pi.mul_apply, schwartzMultiply_apply (m.property.2.hasTemperateGrowth m.property.1)]
  ring

omit [NeZero d] in
lemma commute (m n : Symbol d) (v : WeakTempered d) :
    multiply m.val (multiply n.val v) = multiply n.val (multiply m.val v) := by
  ext ψ
  simp only [multiply_apply]
  congr 1
  ext x
  simp only [schwartzMultiply_apply (m.property.2.hasTemperateGrowth m.property.1),
    schwartzMultiply_apply (n.property.2.hasTemperateGrowth n.property.1)]
  ring

omit [NeZero d] in
/-- Commuting the multipliers gives φᵢ Fⱼ = φⱼ Fᵢ a.e. Choose a nonzero φᵢ at each point. -/
lemma support_ae (ha : Valid a) (hp : Admissible a φ)
    (F : ℕ → Hilbert d) (v : WeakTempered d)
    (hf : ∀ j, regularLp (F j) = multiply (φ j).val v) :
    ∀ᵐ x, ∀ j, (φ j).val x = 0 → F j x = 0 := by
  have hc (i j : ℕ) : (φ i).val * ⇑(F j) =ᵐ[volume] (φ j).val * ⇑(F i) := by
    have h (k l : ℕ) := symbol_mul (φ k) (g := ⇑(F l)) (fun S _ => (Lp.memLp (F l)).restrict S)
    have e : (h i j).toLp _ = (h j i).toLp _ := by
      apply regularLp_injective
      rw [regular_mul, regular_mul, hf, hf, commute]
    exact (h i j).coeFn_toLp.symm.trans (by rw [e]; exact (h j i).coeFn_toLp)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hc i))] with x hx
  intro j hj
  obtain ⟨i,hi⟩ : ∃ i, (φ i).val x ≠ 0 := by
    by_contra! h0
    have ht := (Diagonal.partition ha hp x).tsum_eq
    simp [h0] at ht
  have e := hx i j
  simp only [Pi.mul_apply, hj, zero_mul, mul_eq_zero, hi, false_or] at e
  exact e

/-- On each compact set the sum agrees almost everywhere with a finite sum,
which suffices both for local L² and for evaluating compactly supported tests. -/
lemma glue (ha : Valid a) (hp : Admissible a φ)
    (F : ℕ → Hilbert d) (u : WeakTempered d)
    (hf : ∀ j, regularLp (F j) = multiply (φ j).val (fourier d u)) :
    ∃ g, Represents u g := by
  have hs := support_ae ha hp F _ hf
  let g := fun x => ∑' j, F j x
  refine ⟨g, ?_, ?_⟩
  · intro S hS
    obtain ⟨t,ht⟩ := local_finite ha hp S hS
    apply (memLp_finsetSum t (fun j _ => (Lp.memLp (F j)).restrict S)).ae_eq
    filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem hS.measurableSet] with x hx hSx
    exact (tsum_eq_sum (fun j hj => hx j (ht x hSx j hj))).symm
  intro m
  obtain ⟨t,ht⟩ := local_finite ha hp _ m.property.2
  let ψ := m.property.2.toSchwartzMap m.property.1
  have hsum : (∑ j ∈ t, SchwartzMap.smulLeftCLM ℂ (φ j).val ψ) = ψ := by
    ext x
    rw [sum_apply]
    simp only [schwartzMultiply_apply ((φ _).property.2.hasTemperateGrowth (φ _).property.1)]
    rw [← Finset.sum_mul]
    by_cases hx : m.val x = 0
    · change _ * m.val x = m.val x
      rw [hx, mul_zero]
    have h := (Diagonal.partition ha hp x).tsum_eq
    rw [tsum_eq_sum (ht x (subset_tsupport _ hx))] at h
    rw [h, one_mul]
  have hi (j : ℕ) (_ : j ∈ t) : Integrable (fun x => ψ x * F j x) volume :=
    (ψ.memLp 2 volume).integrable_mul (Lp.memLp (F j))
  calc
    _ = fourier d u (∑ j ∈ t, SchwartzMap.smulLeftCLM ℂ (φ j).val ψ) := by rw [hsum]
    _ = ∑ j ∈ t, ∫ x, ψ x * F j x := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← regularLp_apply, hf, multiply_apply]
    _ = _ := by
      rw [← integral_finsetSum _ hi]
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [← Finset.mul_sum]
      change m.val x * _ = _
      by_cases hm : m.val x = 0
      · simp [hm]
      rw [show g x = _ from tsum_eq_sum (fun j hj => hx j (ht x (subset_tsupport _ hm) j hj))]

lemma representative (ha : Valid a) (hp : Admissible a φ) {s : ℝ} {u : WeakTempered d}
    (hu : bSize 1 s 2 2 (blockFun φ u) < ∞) : ∃ g, Represents u g := by
  have h : ∀ j, MemLp (blockFun φ u j) 2 volume := by
    intro j
    have he : bSize 1 s 2 2 (blockFun φ u) ^ 2 < ∞ := ENNReal.pow_lt_top hu
    rw [bSquare] at he
    have hle := (ENNReal.le_tsum j).trans_lt he
    have hn : factor s j ≠ 0 := by unfold factor; positivity
    rw [memLp_iff]
    by_contra! ht
    simp [top_unique ht, hn] at hle
  exact glue ha hp (fun j => 𝓕 ((h j).toLp _)) u
    (fun j => (regular_fourier φ u j _).mpr (h j).coeFn_toLp)

lemma alternate_bounds (a : Axis d) (x : Euclidean d) :
    0 < alternate a x ∧ 1 + rho a x ≤ 2 * alternate a x ∧
    alternate a x ≤ (d + 1 : ℝ) * (1 + rho a x) := by
  let y := fun i => |x i| ^ (1 / a i)
  have h (i) : |x i| ^ (2 / a i) = (y i)^2 := by
    unfold y
    rw [← Real.rpow_mul_natCast (abs_nonneg _)]
    push_cast
    ring_nf
  have eq : alternate a x ^ 2 = 1 + ∑ i, (y i)^2 := by
    unfold alternate
    simp_rw [h, Real.sq_sqrt (by positivity : 0 ≤ 1 + ∑ i, (y i)^2)]
  have h1 : 1 ≤ alternate a x := by
    have : 0 ≤ alternate a x := Real.sqrt_nonneg _
    nlinarith [show 0 ≤ ∑ i, (y i)^2 by positivity]
  have h2 : rho a x ≤ alternate a x := by
    apply ciSup_le
    intro i
    change y i ≤ _
    nlinarith [Finset.single_le_sum (f := fun k => (y k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)]
  refine ⟨by linarith, by linarith, ?_⟩
  have hr := rho_nn a x
  have hs : ∑ i, (y i)^2 ≤ ∑ _ : Fin d, rho a x ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) (rho_le a x i) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hu : alternate a x ^ 2 ≤ (d + 1 : ℝ) * (1 + rho a x)^2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hu.trans (mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α := ℝ) d)]) (sq_nonneg _))

lemma control_alt (ha : Valid a) (hp : Admissible a φ) : Control φ (alternate a) := by
  obtain ⟨K,hk,h⟩ := control ha hp
  let M := (d:ℝ)+2
  have hm : 2 ≤ M := by unfold M; simp
  have km : K ≤ M*K := by nlinarith
  refine ⟨M*K,hk.trans km,fun j x hx => ?_⟩
  obtain ⟨hb,hu,hl⟩ := h j x hx
  obtain ⟨ht,h1,h2⟩ := alternate_bounds a x
  refine ⟨hb.trans km,h2.trans ?_,hl.trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul (by unfold M; linarith) hu (by linarith [rho_nn a x]) (by linarith)
  · rw [mul_comm M, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by linarith)

lemma power_bound {x y K : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < K)
    (h : x ≤ K*y) (h' : y ≤ K*x) (p : ℝ) :
    x ^ p ≤ K ^ |p| * y ^ p := by
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp, ← Real.mul_rpow hk.le hy.le]
    exact Real.rpow_le_rpow hx.le h hp
  · rw [abs_of_nonpos hp, Real.rpow_neg_eq_inv_rpow, ← Real.mul_rpow (by positivity) hy.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hk).mpr h') hp


omit [NeZero d] in
/-- Starting at the first active scale, N consecutive indices suffice. The
partition identity forces at least one of their symbols to have modulus ≥ 1/N. -/
lemma window (ha : Valid a) (hp : Admissible a φ)
    {r : Euclidean d → ℝ} {K : ℝ} (hk : 1 ≤ K)
    (h : ∀ j x, (φ j).val x ≠ 0 →
      ‖(φ j).val x‖ ≤ K ∧ r x ≤ K * 2^j ∧ (2:ℝ)^j ≤ K * r x)
    {N : ℕ} (hN : K*K < (2:ℝ)^N) (x : Euclidean d) :
    ∃ t : Finset ℕ, t.card = N ∧ (∀ j ∉ t, (φ j).val x = 0) ∧
      ∃ j ∈ t, 1 ≤ (N : ℝ) * ‖(φ j).val x‖ := by
  classical
  have ne : ∃ i, (φ i).val x ≠ 0 := by
    by_contra! h0
    have ht := (Diagonal.partition ha hp x).tsum_eq
    simp [h0] at ht
  let i := Nat.find ne
  have hi : (φ i).val x ≠ 0 := Nat.find_spec ne
  let t := Finset.Ico i (N+i)
  have hc : t.card = N := by simp [t]
  have ht : ∀ j ∉ t, (φ j).val x = 0 := by
    intro j hj
    by_contra hj'
    apply hj
    refine Finset.mem_Ico.mpr ⟨Nat.find_min' ne hj', ?_⟩
    by_contra! hn
    have he : (2:ℝ)^(N+i) ≤ K * (K * 2^i) :=
      (pow_le_pow_right₀ one_le_two hn).trans ((h j x hj').2.2.trans
        (mul_le_mul_of_nonneg_left (h i x hi).2.1 (by linarith)))
    rw [pow_add, ← mul_assoc] at he
    exact hN.not_ge (le_of_mul_le_mul_right he (by positivity))
  have hmem : i ∈ t := by by_contra hn; exact hi (ht i hn)
  obtain ⟨j,hj,hmax⟩ := t.exists_max_image (fun k => ‖(φ k).val x‖) ⟨i,hmem⟩
  refine ⟨t,hc,ht,j,hj,?_⟩
  have hsum := (Diagonal.partition ha hp x).tsum_eq
  rw [tsum_eq_sum ht] at hsum
  calc
    (1:ℝ) = ‖∑ k ∈ t, (φ k).val x‖ := by rw [hsum,norm_one]
    _ ≤ ∑ k ∈ t, ‖(φ k).val x‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ t, ‖(φ j).val x‖ := Finset.sum_le_sum hmax
    _ = _ := by simp [hc]

omit [NeZero d] in
lemma density_sum (φ : ℕ → Symbol d) (s : ℝ) (x : Euclidean d) (t : Finset ℕ)
    (ht : ∀ j ∉ t, (φ j).val x = 0) :
    density φ s x = ENNReal.ofReal (∑ j ∈ t, ((2:ℝ)^j)^(2*s) * ‖(φ j).val x‖^2) := by
  unfold density
  rw [tsum_eq_sum (s := t), ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  · apply Finset.sum_congr rfl
    intro j _
    have e : ((2:ℝ)^j)^(2*s) = ((2:ℝ)^((j:ℝ)*s))^2 := by
      rw [Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by positivity)]
      push_cast
      rw [mul_comm s]
    rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ofReal_norm]
    rfl
  · intro j hj
    simp [ht j hj]

omit [NeZero d] in
lemma density_bounds (ha : Valid a) (hp : Admissible a φ)
    {r : Euclidean d → ℝ} (hr : ∀ x, 0 < r x) (hc : Control φ r) (s : ℝ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ x,
      density φ s x ≤ C * ENNReal.ofReal (r x ^ (2*s)) ∧
      ENNReal.ofReal (r x ^ (2*s)) ≤ C * density φ s x := by
  obtain ⟨K,hk,h⟩ := hc
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (K*K) (by norm_num : (1:ℝ) < 2)
  have kp : 0 < K := by linarith
  let A := K ^ |2*s|
  have ap : 0 < A := by unfold A; positivity
  let C := 1 + (N : ℝ)*A*K^2 + A*(N:ℝ)^2
  have cp : 0 < C := by unfold C; positivity
  refine ⟨ENNReal.ofReal C,by positivity,ENNReal.ofReal_lt_top,fun x => ?_⟩
  obtain ⟨t,hcard,ht,i,hi,hl⟩ := window ha hp hk h hN x
  let w := fun j : ℕ => ((2:ℝ)^j)^(2*s)
  let b := fun j => w j * ‖(φ j).val x‖^2
  have wb (j : ℕ) : 0 < w j := by unfold w; positivity
  have bn (j) : 0 ≤ b j := mul_nonneg (wb j).le (sq_nonneg _)
  have rx := hr x
  have rp := Real.rpow_pos_of_pos rx (2*s)
  rw [density_sum φ s x t ht, ← ENNReal.ofReal_mul cp.le, ← ENNReal.ofReal_mul cp.le]
  constructor <;> apply ENNReal.ofReal_le_ofReal
  · calc
      ∑ j ∈ t, b j ≤ ∑ _ ∈ t, A * r x ^ (2*s) * K^2 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : (φ j).val x = 0
        · simp only [b,hj,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
          positivity
        obtain ⟨hm,h1,h2⟩ := h j x hj
        exact mul_le_mul (power_bound (by positivity) rx kp h2 h1 _)
          (pow_le_pow_left₀ (norm_nonneg _) hm 2) (sq_nonneg _) (by positivity)
      _ = (N*A*K^2) * r x ^ (2*s) := by
        rw [Finset.sum_const,hcard,nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; nlinarith [show 0 ≤ A*(N:ℝ)^2 by positivity]) rp.le
  · have hn : (φ i).val x ≠ 0 := by intro e; norm_num [e] at hl
    have hw : r x ^ (2*s) ≤ A * w i :=
      power_bound rx (by positivity) kp (h i x hn).2.1 (h i x hn).2.2 _
    calc
      _ ≤ A * w i := hw
      _ ≤ A * w i * ((N:ℝ) * ‖(φ i).val x‖)^2 :=
        le_mul_of_one_le_right (mul_nonneg ap.le (wb i).le) (one_le_pow₀ hl)
      _ = A*(N:ℝ)^2 * b i := by unfold b; ring
      _ ≤ C * ∑ j ∈ t, b j := mul_le_mul
        (by unfold C; linarith [show 0 ≤ (N:ℝ)*A*K^2 by positivity])
        (Finset.single_le_sum (fun j _ => bn j) hi) (bn i) cp.le

lemma characterize (ha : Valid a) (hp : Admissible a φ)
    {r : Euclidean d → ℝ} (hr : ∀ x, 0 < r x) (hc : Control φ r) (s : ℝ) :
    characterization a φ s r := by
  obtain ⟨C,hpC,hC,h⟩ := density_bounds ha hp hr hc s
  refine ⟨C,hpC,hC,fun u => ?_⟩
  have bounds (g : Euclidean d → ℂ) (hg : Represents u g) :
      bSize 1 s 2 2 (blockFun φ u) ^ 2 ≤ C * energy s r g ∧
      energy s r g ≤ C * bSize 1 s 2 2 (blockFun φ u) ^ 2 := by
    rw [plIdentity φ hg, energy, ← lintegral_const_mul' _ _ hC.ne,
      ← lintegral_const_mul' _ _ hC.ne]
    constructor
    · apply lintegral_mono
      intro x
      simp only [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x).1 (by positivity)
    · apply lintegral_mono
      intro x
      simp only [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x).2 (by positivity)
  refine ⟨⟨?_,?_⟩,bounds⟩
  · rintro ⟨_,_,_,_,_,hu⟩
    obtain ⟨g,hg⟩ := representative ha hp hu
    exact ⟨g,hg,(bounds g hg).2.trans_lt (ENNReal.mul_lt_top hC (ENNReal.pow_lt_top hu))⟩
  · rintro ⟨g,hg,he⟩
    refine ⟨ha,hp,allowed a,by norm_num,by norm_num,?_⟩
    have hb := (bounds g hg).1.trans_lt (ENNReal.mul_lt_top hC he)
    by_contra! ht
    simp [top_unique ht] at hb

/-- AN11-D02-05. Both frequency models characterize the common unweighted space. -/
theorem scale : Specs.JointAnalysis.AN11.Potential.scale := by
  intro d hd a φ ha hp s
  exact ⟨spaces a φ s,fun u => mixed s _ (blockContinuous φ u),
    characterize ha hp (fun x => add_pos_of_pos_of_nonneg zero_lt_one (rho_nn a x))
      (control ha hp) s,
    characterize ha hp (fun x => (alternate_bounds a x).1) (control_alt ha hp) s⟩

end JointAnalysis.AN11.Potential
