import Mathlib.LinearAlgebra.Lagrange
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BoxPolynomials
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BoxPoincare
import MathGenome.Internal.FourierSobolev.P102.U4.PointSupport

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4
open scoped ENNReal
namespace JointAnalysis.AN11.BoxPoly

variable {d n : ℕ} {𝕜 : Type} [RCLike 𝕜]
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

lemma basisSmooth (α : MultiIndex d) : Smooth (basisFn α) := by
  apply contDiff_prod
  intro i _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).pow _ |>.div_const _

lemma polySmooth (c : Coeff d n 𝕜) : Smooth (polynomial c) := by
  apply ContDiff.sum
  intro i _
  exact (basisSmooth i.val).smul contDiff_const

lemma basisPartial (α β : MultiIndex d) (x : Space d) :
    multiPartial (basisFn α) β x =
      ∏ i, ((α.count i).descFactorial (β.count i) : ℝ) *
        x i ^ (α.count i - β.count i) / (α.count i).factorial := by
  unfold multiPartial basisFn
  rw [partialWord_separable (fun i t => (t - (0 : Space d) i) ^ α.count i / (α.count i).factorial)
    (fun i => (contDiff_id.sub contDiff_const).pow _ |>.div_const _)]
  apply Finset.prod_congr rfl
  intro i _
  have hc : (β.sort (· ≤ ·)).count i = β.count i :=
    (Multiset.coe_count i (β.sort (· ≤ ·))).symm.trans
      (congrArg (Multiset.count i) (Multiset.sort_eq _ _))
  simp only [hc, PiLp.zero_apply, sub_zero, div_eq_mul_inv]
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_pow]

lemma basisOff {α β : MultiIndex d} (h : ¬ β ≤ α) (x : Space d) :
    multiPartial (basisFn α) β x = 0 := by
  rw [basisPartial]
  rw [Multiset.le_iff_count] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi])

lemma basisDiag (α : MultiIndex d) (x : Space d) :
    multiPartial (basisFn α) α x = 1 := by
  rw [basisPartial]
  apply Finset.prod_eq_one
  intro i _
  simp [Nat.descFactorial_self, Nat.factorial_ne_zero]

lemma polyWord (c : Coeff d n 𝕜) (l : List (Fin d)) :
    partialWord (polynomial c) l =
      fun x => ∑ i, partialWord (basisFn i.val) l x • c i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext x
    simp only [partialWord, ih]
    have hd (i : SobolevIndex d n) :=
      ((partialWord_contDiff (basisSmooth i.val) l).differentiable (by simp)).differentiableAt (x := x)
    rw [fderiv_fun_sum (A := fun i y => partialWord (basisFn i.val) l y • c i)
      (fun i _ => (hd i).smul_const _), sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_smul_const (hd i)]
    rfl

lemma polyPartial (c : Coeff d n 𝕜) (β : MultiIndex d) (x : Space d) :
    multiPartial (polynomial c) β x = ∑ i, multiPartial (basisFn i.val) β x • c i :=
  congrFun (polyWord c _) x

lemma polyTop (c : Coeff d n 𝕜) {β : MultiIndex d} (h : n < β.card) (x : Space d) :
    multiPartial (polynomial c) β x = 0 := by
  rw [polyPartial]
  apply Finset.sum_eq_zero
  intro i _
  rw [basisOff (fun he => h.not_ge ((Multiset.card_le_card he).trans i.property)), zero_smul]

variable {Ω : Opens (Space d)}
local notation "S" => (Ω : Set (Space d))
local notation "μ" => volume.restrict (Ω : Set (Space d))

lemma intSmooth (hb : Bornology.IsBounded S) {f : Space d → 𝕜} (hf : Smooth f)
    (α : MultiIndex d) : Integrable (multiPartial f α) μ :=
  ((partialWord_contDiff hf (α.sort (· ≤ ·))).continuous.continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure

lemma meansSum (hb : Bornology.IsBounded S) (c : Coeff d n 𝕜) (β : SobolevIndex d n) :
    means Ω c β = ∑ i, (⨍ x, multiPartial (basisFn i.val) β.val x ∂μ) • c i := by
  let f := fun i : SobolevIndex d n => fun x => multiPartial (basisFn i.val) β.val x • c i
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (f i) μ :=
    (intSmooth hb (basisSmooth i.val) β.val).smul_const _
  have he : multiPartial (polynomial c) β.val = ∑ i, f i := by
    funext x
    rw [polyPartial, Finset.sum_apply]
  unfold means
  rw [he, average_finsetSum hi]
  simp only [f, average_smul_const]

theorem interpolation : Expected.Interpolation := by
  intro d n K inst Ω hb hn
  classical
  let L : Coeff d n K →ₗ[K] Coeff d n K :=
    { toFun := means Ω
      map_add' := by
        intro c e
        funext β
        simp only [Pi.add_apply, meansSum hb, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext β
        simp only [Pi.smul_apply, meansSum hb, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _ }
  suffices h : Function.Injective L from ⟨LinearEquiv.ofInjectiveEndo L h, fun _ => rfl⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  by_contra h
  have hnz : (Finset.univ.filter (fun i => c i ≠ 0)).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨β, hβ, hmax⟩ := Finset.exists_max_image _ (fun i => i.val.card) hnz
  apply (Finset.mem_filter.mp hβ).2
  have he : means Ω c β = 0 := congrFun hc β
  let ν := volume.restrict (Ω : Set (Space d))
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : NeZero ν := ⟨fun h0 => (Ω.isOpen.measure_pos volume hn).ne' (by
    simpa [ν] using congrArg (fun m : Measure (Space d) => m univ) h0)⟩
  rw [meansSum hb, Finset.sum_eq_single β] at he
  · simp only [basisDiag, average_const (volume.restrict (Ω : Set (Space d))), one_smul] at he
    exact he
  · intro i hi hine
    by_cases hz : c i = 0
    · rw [hz, smul_zero]
    have hle : ¬ β.val ≤ i.val := fun hle => hine (Subtype.ext
      (Multiset.eq_of_le_of_card_le hle (hmax i (Finset.mem_filter.mpr ⟨hi,hz⟩))).symm)
    simp only [basisOff hle, average_const (volume.restrict (Ω : Set (Space d))), zero_smul]
  · simp

theorem projection : Expected.Projection := by
  intro d n K inst Ω hb hn p hp
  obtain ⟨L, hL⟩ := interpolation (n := n) (𝕜 := K) Ω hb hn
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Space d))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let D : Sobolev K Ω (n+1) p →ₗ[K] Coeff d n K :=
    { toFun := data
      map_add' := by
        intro u v
        funext i
        let a := sobolevDerivative u (lowerIndex i)
        let b := sobolevDerivative v (lowerIndex i)
        exact (average_congr (Lp.coeFn_add a b)).trans (average_add
          ((Lp.memLp a).integrable hp.out) ((Lp.memLp b).integrable hp.out))
      map_smul' := by
        intro r u
        funext i
        let a := sobolevDerivative u (lowerIndex i)
        exact (average_congr (Lp.coeFn_smul r a)).trans (average_const_smul _ r a) }
  refine ⟨L.symm.toLinearMap.comp D, fun u c => ?_⟩
  rw [← hL]
  exact L.eq_symm_apply.symm

lemma wordLinear {f g : Space d → 𝕜} (hf : Smooth f) (hg : Smooth g)
    (a : 𝕜) (l : List (Fin d)) :
    partialWord (fun x => a * f x + g x) l = a • partialWord f l + partialWord g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    have df := ((partialWord_contDiff hf l).differentiable (by simp)).differentiableAt (x := x)
    have dg := ((partialWord_contDiff hg l).differentiable (by simp)).differentiableAt (x := x)
    simp only [partialWord, ih, fderiv_add (df.const_smul a) dg, fderiv_const_smul df,
      add_apply, smul_apply, Pi.add_apply, Pi.smul_apply]

theorem smoothProjection : Expected.SmoothProjection := by
  intro d n K inst Ω hb hn
  obtain ⟨L, hL⟩ := interpolation (n := n) (𝕜 := K) Ω hb hn
  refine ⟨fun f => L.symm (smoothData Ω f), ?_, ?_⟩
  · intro f _ c
    rw [← hL]
    exact L.eq_symm_apply.symm
  intro f g hf hg a
  rw [← map_smul, ← map_add]
  apply congrArg L.symm
  funext i
  unfold smoothData multiPartial
  rw [wordLinear hf hg]
  refine (average_add ((intSmooth hb hf i.val).smul a) (intSmooth hb hg i.val)).trans ?_
  exact congrArg (fun t => t + (⨍ x in Ω, multiPartial g i.val x))
    (average_const_smul (volume.restrict (Ω : Set (Space d))) a (multiPartial f i.val))

lemma partialCons {f : Space d → 𝕜} (hf : Smooth f) (α : MultiIndex d) (i : Fin d)
    (x : Space d) :
    fderiv ℝ (multiPartial f α) x (coordinateVector d i) = multiPartial f (i ::ₘ α) x := by
  apply congrFun (partialWord_perm hf (l := i :: α.sort (· ≤ ·))
    (l' := (i ::ₘ α).sort (· ≤ ·)) _)
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq]
  change i ::ₘ (↑(α.sort (· ≤ ·)) : MultiIndex d) = _
  rw [Multiset.sort_eq]

lemma opBound (T : Space d →L[ℝ] 𝕜) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖T (coordinateVector d i)‖ ≤ B) : ‖T‖ ≤ d * B := by
  apply T.opNorm_le_bound (by positivity)
  intro x
  have hx : ∑ i, x i • coordinateVector d i = x :=
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  calc
    ‖T x‖ = ‖∑ i, x i • T (coordinateVector d i)‖ := by
      simp_rw [← map_smul, ← map_sum, hx]
    _ ≤ ∑ _ : Fin d, ‖x‖ * B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_smul_le _ _).trans (mul_le_mul (PiLp.norm_apply_le x i) (h i)
        (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by simp; ring

lemma iterateBound {m : ℕ} {K r B : ℝ} (hK : 1 ≤ K) (hr : 0 < r) (hB : 0 ≤ B)
    (P : ℕ → ℝ → Prop) (mono : ∀ k a b, a ≤ b → P k a → P k b)
    (top : P m B) (step : ∀ k, k < m → ∀ b, 0 ≤ b → P (k+1) b → P k (K*r*b))
    (k : ℕ) (hk : k ≤ m) : P k (K^m * r^(m-k) * B) := by
  have hK0 : 0 < K := by linarith
  apply mono k ((K*r)^(m-k) * B)
  · rw [mul_pow]
    gcongr
    exact Nat.sub_le _ _
  induction hk using Nat.decreasingInduction with
  | self => simpa
  | of_succ k hk ih =>
    rw [show m-k = m-(k+1)+1 by omega, pow_succ', mul_assoc]
    exact step k hk _ (by positivity) ih

theorem supEstimate : Expected.SupEstimate := by
  intro d n K inst A hA
  have hA0 : 0 < A := by linarith
  let M : ℝ := 1 + 2*A*d
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨M^(n+1), pow_pos (by linarith) _, ?_⟩
  intro Ω z r hr hΩ f hf c hc B hB ht α hα
  have hb := Metric.isBounded_ball.subset hΩ.2.2
  have hd := (Metric.diam_mono hΩ.2.2 Metric.isBounded_ball).trans
    (Metric.diam_ball (by positivity))
  let P := fun k b => ∀ β : MultiIndex d, β.card = k → ∀ x ∈ Ω,
    ‖multiPartial f β x - multiPartial (polynomial c) β x‖ ≤ (b : ℝ)
  suffices h : ∀ k, k ≤ n+1 → P k (M^(n+1) * r^(n+1-k) * B) from h _ hα α rfl
  apply iterateBound hM hr hB P
  · exact fun _ _ _ h t β e x hx => (t β e x hx).trans h
  · intro β e x hx
    rw [polyTop c (by omega : n < β.card), sub_zero]
    exact ht β e x hx
  intro k hk b hb0 ih β he x hx
  let g := multiPartial f β - multiPartial (polynomial c) β
  have hg : Smooth g := (partialWord_contDiff hf _).sub (partialWord_contDiff (polySmooth c) _)
  have hz : (⨍ y in Ω, g y) = 0 := by
    refine (average_sub (intSmooth hb hf β) (intSmooth hb (polySmooth c) β)).trans ?_
    exact sub_eq_zero.mpr (congrFun hc (⟨β, by omega⟩ : SobolevIndex d n)).symm
  have hder : ∀ y ∈ Ω, ‖fderiv ℝ g y‖ ≤ d * b := by
    intro y hy
    apply opBound _ hb0
    intro i
    have df : DifferentiableAt ℝ (multiPartial f β) y :=
      ((partialWord_contDiff hf _).differentiable (by simp)).differentiableAt
    have dp : DifferentiableAt ℝ (multiPartial (polynomial c) β) y :=
      ((partialWord_contDiff (polySmooth c) _).differentiable (by simp)).differentiableAt
    unfold g
    rw [fderiv_sub df dp, sub_apply, partialCons hf, partialCons (polySmooth c)]
    exact ih _ (by simp [he]) y hy
  have H := boxPoincareSup Ω hb hΩ.1 g (hg.of_le (by simp)).contDiffOn _
    (by positivity : 0 ≤ (d : ℝ)*b) hder x hx
  rw [hz, sub_zero] at H
  refine H.trans ((mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_)
  unfold M
  nlinarith [show 0 ≤ r*b by positivity]

open SlabPoincareData SlabPoincareProof
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma memBounded (hb : Bornology.IsBounded S) {f : Space d → 𝕜} (hf : Continuous f)
    (q : ℝ≥0∞) : MemLp f q μ := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))

lemma liftSmooth (hb : Bornology.IsBounded S) {f : Space d → 𝕜} (hf : Smooth f)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ v : Sobolev 𝕜 Ω m p, ∀ α : SobolevIndex d m,
      (sobolevDerivative v α : Space d → 𝕜) =ᵐ[μ] multiPartial f α.val := by
  have reg (g : Space d → 𝕜) (hg : Continuous g) :
      regularDistribution Ω ((memBounded hb hg p).toLp g) = regularDistribution Ω g :=
    (regular_injectivity d 𝕜 Ω _ _ (domainLp_locallyIntegrable Ω p _)
      (hg.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)).mpr (MemLp.coeFn_toLp _)
  have hd (α : MultiIndex d) : Continuous (multiPartial f α) :=
    (partialWord_contDiff hf _).continuous
  let a := (memBounded hb hf.continuous p).toLp f
  let b := fun α => (memBounded hb (hd α) p).toLp (multiPartial f α)
  have H (α : MultiIndex d) : distributionPartial α (regularDistribution Ω a) =
      regularDistribution Ω (b α) := by
    unfold a b
    rw [reg f hf.continuous, reg _ (hd α)]
    exact derivative_classicalCompatibility d 𝕜 Ω α f (hf.of_le (by simp)).contDiffOn
  have ha : a ∈ Set.range (@sobolevUnderlying d 𝕜 _ Ω m p _) := by
    rw [sobolev_range]
    exact fun α _ => ⟨b α, H α⟩
  obtain ⟨v,hv⟩ := ha
  refine ⟨v, fun α => ?_⟩
  rw [← sobolev_derivative_unique Ω m p v α (b α.val) (by rw [hv]; exact H _)]
  exact MemLp.coeFn_toLp _

lemma liftDerivative (v : Sobolev 𝕜 Ω (n+1) p) (α : SobolevIndex d (n+1))
    (ha : α.val.card ≤ n) :
    ∃ w : Sobolev 𝕜 Ω 1 p, sobolevUnderlying w = sobolevDerivative v α ∧
      ∀ i, sobolevFirstDerivative w i =
        sobolevDerivative v ⟨i ::ₘ α.val, by simp [ha]⟩ := by
  let b := fun β : SobolevIndex d 1 => sobolevDerivative v
    ⟨β.val + α.val, by rw [Multiset.card_add]; have := β.property; omega⟩
  have H (β : SobolevIndex d 1) :
      distributionPartial β.val (regularDistribution Ω (sobolevDerivative v α)) =
        regularDistribution Ω (b β) := by
    rw [← sobolev_derivative_distribution Ω (n+1) p, ← derivative_add d 𝕜 Ω]
    exact sobolev_derivative_distribution Ω (n+1) p v ⟨β.val + α.val, by
      rw [Multiset.card_add]; have := β.property; omega⟩
  have hr : sobolevDerivative v α ∈ Set.range (@sobolevUnderlying d 𝕜 _ Ω 1 p _) := by
    rw [sobolev_range]
    exact fun β h => ⟨_, H ⟨β,h⟩⟩
  obtain ⟨w,hw⟩ := hr
  refine ⟨w, hw, fun i => ?_⟩
  have h := sobolev_derivative_unique Ω 1 p w (SlabPoincareData.firstSobolevIndex i) (b (SlabPoincareData.firstSobolevIndex i))
    (by rw [hw]; exact H _)
  simpa only [b, SlabPoincareData.firstSobolevIndex, Multiset.singleton_add, sobolevFirstDerivative] using h.symm

lemma zeroStep (hb : Bornology.IsBounded S) (hv : Convex ℝ S) (hp : p ≠ ∞)
    (v : Sobolev 𝕜 Ω (n+1) p) (α : SobolevIndex d (n+1))
    (ha : α.val.card ≤ n) (hz : (⨍ x in Ω, sobolevDerivative v α x) = 0)
    {b : ℝ} (ih : ∀ β : SobolevIndex d (n+1), β.val.card = α.val.card + 1 →
      ‖sobolevDerivative v β‖ ≤ b) :
    ‖sobolevDerivative v α‖ ≤ 2^(d+1) * Metric.diam S * (d*b) := by
  obtain ⟨w,hw,hi⟩ := liftDerivative v α ha
  have h := boxPoincare Ω hb hv p hp w
  rw [hw, hz] at h
  simp only [sub_zero] at h
  rw [Lp.norm_def]
  refine h.trans (mul_le_mul_of_nonneg_left ((sobolevGradient_norm_le_sum w).trans ?_)
    (by positivity))
  calc
    _ ≤ ∑ _ : Fin d, b := Finset.sum_le_sum fun i _ => by
      rw [hi]
      exact ih _ (by simp)
    _ = _ := by simp

theorem estimate : Expected.Estimate := by
  intro d n K inst p hp1 hp A hA
  have hA0 : 0 < A := by linarith
  let M : ℝ := 1 + 2^(d+1)*2*A*d
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨M^(n+1), pow_pos (by linarith) _, ?_⟩
  intro Ω z r hr hΩ u c hc α
  have hb := Metric.isBounded_ball.subset hΩ.2.2
  have hd := (Metric.diam_mono hΩ.2.2 Metric.isBounded_ball).trans
    (Metric.diam_ball (by positivity))
  let ν := volume.restrict (Ω : Set (Space d))
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨w, hw⟩ := liftSmooth hb (polySmooth c) (n+1) p
  let v := u - w
  have he (i : SobolevIndex d (n+1)) :
      (sobolevDerivative v i : Space d → K) =ᵐ[ν]
        fun x => sobolevDerivative u i x - multiPartial (polynomial c) i.val x := by
    filter_upwards [Lp.coeFn_sub (sobolevDerivative u i) (sobolevDerivative w i), hw i]
      with x hx hx'
    exact hx.trans (congrArg (sobolevDerivative u i x - ·) hx')
  rw [← eLpNorm_congr_ae (he α), ← Lp.norm_def]
  let B := ∑ β : SobolevIndex d (n+1), if β.val.card = n+1 then ‖sobolevDerivative u β‖ else 0
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by split <;> positivity
  let P := fun k b => ∀ i : SobolevIndex d (n+1), i.val.card = k → ‖sobolevDerivative v i‖ ≤ (b : ℝ)
  suffices H : ∀ k, k ≤ n+1 → P k (M^(n+1) * r^(n+1-k) * B) from H _ α.property α rfl
  apply iterateBound hM hr hB P
  · exact fun _ _ _ h t i e => (t i e).trans h
  · intro i hi
    have hi' : sobolevDerivative v i = sobolevDerivative u i := by
      apply Lp.ext
      filter_upwards [he i] with x hx
      rw [hx, polyTop c (by omega : n < i.val.card), sub_zero]
    rw [hi']
    have hh := Finset.single_le_sum (f := fun β : SobolevIndex d (n+1) =>
      if β.val.card = n+1 then ‖sobolevDerivative u β‖ else 0)
      (fun _ _ => by split <;> positivity) (Finset.mem_univ i)
    rwa [ite_eq_left hi] at hh
  intro k hk b hb0 ih i hi
  have ha : i.val.card ≤ n := by omega
  have hz : (⨍ x in Ω, sobolevDerivative v i x) = 0 := by
    refine (average_congr (he i)).trans ?_
    refine (average_sub ((Lp.memLp (sobolevDerivative u i)).integrable hp1.out)
      (intSmooth hb (polySmooth c) i.val)).trans ?_
    exact sub_eq_zero.mpr (congrFun hc (⟨i.val,ha⟩ : SobolevIndex d n)).symm
  refine (zeroStep hb hΩ.1 hp v i ha hz (b := b)
    (fun j hj => ih j (by omega))).trans ?_
  calc
    _ ≤ 2^(d+1) * (2 * (A*r)) * (d*b) := by gcongr
    _ ≤ _ := by unfold M; nlinarith [show 0 ≤ r*b by positivity]

open Polynomial

def ray (z : Space d) (t : ℝ) (x : Space d) := t • (x - z) + z

/-- Restriction to a line. The coarse degree bound d*n suffices for interpolation. -/
lemma basisRay (z x : Space d) (i : SobolevIndex d n) (α : MultiIndex d) :
    ∃ q : ℝ[X], q.natDegree ≤ d*n ∧
      ∀ t, q.eval t = multiPartial (basisFn i.val) α (ray z t x) := by
  let l := fun j : Fin d => X * C (x j - z j) + C (z j)
  let q := fun j : Fin d => C ((i.val.count j).descFactorial (α.count j) : ℝ) *
    l j ^ (i.val.count j - α.count j) * C ((i.val.count j).factorial : ℝ)⁻¹
  refine ⟨∏ j, q j, (natDegree_prod_le _ _).trans ?_, ?_⟩
  · calc
      _ ≤ ∑ _ : Fin d, n := by
        apply Finset.sum_le_sum
        intro j _
        have hl : (l j).natDegree ≤ 1 := (natDegree_add_le _ _).trans
          (max_le ((natDegree_mul_C_le _ _).trans (by simp)) (by simp))
        unfold q
        refine (natDegree_mul_C_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
        rw [natDegree_pow]
        exact (Nat.mul_le_mul_left _ hl).trans (by
          rw [Nat.mul_one]
          exact (Nat.sub_le _ _).trans ((Multiset.count_le_card _ _).trans i.property))
      _ = _ := by simp
  · intro t
    rw [basisPartial, eval_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp [q, l, ray, div_eq_mul_inv]

def weight {N : ℕ} (t : Fin N → ℝ) (j : Fin N) :=
  (Lagrange.basis Finset.univ t j).eval 1

lemma rayExpansion (z : Space d) (c : Coeff d n 𝕜) (α : MultiIndex d)
    (t : Fin (d*n+1) → ℝ) (ht : Function.Injective t) :
    multiPartial (polynomial c) α =
      ∑ j, weight t j • (multiPartial (polynomial c) α ∘ ray z (t j)) := by
  funext x
  have h (i : SobolevIndex d n) : multiPartial (basisFn i.val) α x =
      ∑ j, weight t j * multiPartial (basisFn i.val) α (ray z (t j) x) := by
    obtain ⟨q,hq,he⟩ := basisRay z x i α
    have hd : q.degree < ((Finset.univ : Finset (Fin (d*n+1))).card : WithBot ℕ) := by
      apply degree_le_natDegree.trans_lt
      exact_mod_cast (by simpa using Nat.lt_succ_of_le hq :
        q.natDegree < (Finset.univ : Finset (Fin (d*n+1))).card)
    have H := congrArg (Polynomial.eval 1) (Lagrange.eq_interpolate ht.injOn hd)
    rw [Lagrange.interpolate_apply, eval_finsetSum, he, show ray z 1 x = x by simp [ray]] at H
    refine H.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [eval_mul, eval_C, he, mul_comm]
    rfl
  rw [polyPartial, Finset.sum_apply]
  simp only [Pi.smul_apply, Function.comp_apply, polyPartial, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => weight t j • (multiPartial (basisFn i.val) α (ray z (t j) x) • c i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i, Finset.sum_smul]
  simp only [mul_smul]

def jac (d : ℕ) (t : ℝ) := ENNReal.ofReal |(t ^ d)⁻¹|

lemma rayMeasure (z : Space d) {t : ℝ} (ht : 0 < t) :
    Measure.map (ray z t) volume = jac d t • volume := by
  have he : ray z t = (fun y => y + z) ∘ (fun y => t • y) ∘ (fun y => y + -z) := by
    funext x
    simp [ray, sub_eq_add_neg]
  have h1 : Measurable (fun y : Space d => y + z) := by fun_prop
  have h2 : Measurable (fun y : Space d => t • y) := by fun_prop
  have h3 : Measurable (fun y : Space d => y + -z) := by fun_prop
  rw [he, ← Measure.map_map h1 (h2.comp h3), ← Measure.map_map h2 h3,
    map_add_right_eq_self volume (-z), Measure.map_addHaar_smul _ ht.ne', Measure.map_smul,
    map_add_right_eq_self, finrank_euclideanSpace_fin]
  rfl
  exact h1.aemeasurable

lemma rayNorm {U : Opens (Space d)} (z : Space d) {t : ℝ} (ht : 0 < t)
    (hm : MapsTo (ray z t) (U : Set (Space d)) S)
    {f : Space d → 𝕜} (hf : Continuous f) (p : ℝ≥0∞) :
    eLpNorm (f ∘ ray z t) p (volume.restrict (U : Set (Space d))) ≤
      (jac d t) ^ (1 / p).toReal * eLpNorm f p μ := by
  have hr : Measurable (ray z t) := by unfold ray; fun_prop
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable hr.aemeasurable]
  apply eLpNorm_le_of_measure_le_smul
  rw [← Measure.restrict_smul, ← rayMeasure z ht, Measure.restrict_map hr Ω.isOpen.measurableSet]
  exact Measure.map_mono (Measure.restrict_mono hm le_rfl) hr

lemma rayMaps {U : Opens (Space d)} {z w : Space d} {A r t : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hΩ : AtScale Ω z r A) (hU : AtScale U w r A)
    (hw : dist z w ≤ A*r) (ht : t ∈ Ioo 0 (1 / (2*A*A))) :
    MapsTo (ray z t) (U : Set (Space d)) S := by
  intro x hx
  apply hΩ.2.1
  rw [Metric.mem_ball, ray, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht.1, ← dist_eq_norm]
  have hxw := Metric.mem_ball.mp (hU.2.2 hx)
  have hxz : dist x z < 2*A*r := by
    have := dist_triangle x w z
    rw [dist_comm w z] at this
    linarith
  calc
    _ < (1 / (2*A*A)) * (2*A*r) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ht.2.le hxz dist_nonneg (by positivity)
    _ = _ := by field_simp

/-- Interpolate at finitely many contractions mapping U into Ω. Each contraction
has a constant Jacobian independent of the boxes and the polynomial. -/
theorem comparison : Expected.Comparison := by
  intro d n K inst p hp A hA
  have hA0 : 0 < A := by linarith
  let I := Ioo (0 : ℝ) (1 / (2*A*A))
  let : Infinite I := Set.Ioo.infinite (by positivity)
  let t := fun j : Fin (d*n+1) => ((Infinite.natEmbedding I) j.val).val
  have ht (j) : t j ∈ I := ((Infinite.natEmbedding I) j.val).property
  have hinj : Function.Injective t := fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding I).injective (Subtype.ext h))
  let D := ∑ j, ‖weight t j‖ₑ * (jac d (t j)) ^ (1 / p).toReal
  have hD : D ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro j _
    exact ENNReal.mul_ne_top enorm_ne_top (ENNReal.rpow_lt_top_of_nonneg
      ENNReal.toReal_nonneg ENNReal.ofReal_ne_top).ne
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro Ω U z w r hr hΩ hU hw c α
  let f := multiPartial (polynomial c) α
  have hf : Continuous f := (partialWord_contDiff (polySmooth c) _).continuous
  let ν := volume.restrict (U : Set (Space d))
  let ρ := volume.restrict (Ω : Set (Space d))
  have hle : D ≤ ENNReal.ofReal (D.toReal + 1) :=
    (ENNReal.ofReal_toReal hD).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine le_trans ?_ (mul_le_mul_left hle (eLpNorm f p ρ))
  change eLpNorm f p ν ≤ D * eLpNorm f p ρ
  have he : f = ∑ j, weight t j • (f ∘ ray z (t j)) := rayExpansion z c α t hinj
  calc
    _ = eLpNorm (∑ j, weight t j • (f ∘ ray z (t j))) p ν := congrArg (eLpNorm · p ν) he
    _ ≤ _ := by
      unfold D
      rw [Finset.sum_mul]
      refine (eLpNorm_sum_le hp.out).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [eLpNorm_const_smul, mul_assoc]
      exact mul_le_mul_right (rayNorm z (ht j).1 (rayMaps hA0 hr hΩ hU hw (ht j)) hf p) _

end JointAnalysis.AN11.BoxPoly
