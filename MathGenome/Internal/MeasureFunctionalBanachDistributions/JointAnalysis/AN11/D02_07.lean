import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TraceSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VerticalProfiles
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSynthesis
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap FourierTransform RealInnerProductSpace
open P102.Specs.U3 (Euclidean WeakTempered Test)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.PowerModel
open Specs.JointAnalysis.AN11.ScaledKernels Specs.JointAnalysis.AN11.WeightedBlocks
open Specs.JointAnalysis.AN11.TraceSeries Specs.JointAnalysis.AN11.Threshold
open Specs.JointAnalysis.AN11.VerticalProfiles
namespace JointAnalysis.AN11.Threshold
open private splitPoint split_eq split_vol from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VerticalProfiles
open private profile from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries
set_option maxHeartbeats 800000
variable {n : ℕ} {t : Bool} {a : Axis (n+1)} {γ s : ℝ} {p q : ℝ≥0∞}

theorem endpoint : endpointType := by
  intro n t a γ p q hp h ht hu φ hφ
  have hr : Range t a γ (sigma a γ p) p q := ⟨h,ht,.inr ⟨rfl,hu⟩⟩
  let b : ContDiffBump (0 : Euclidean n) := ⟨1,2,by norm_num,by norm_num⟩
  let m : Symbol n := ⟨Complex.ofReal ∘ b, Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hm : Admissible (tangentialAxis a) (cutoffSymbols (tangentialAxis a) m) := by
    refine .inl ⟨m,?_,rfl⟩
    filter_upwards [b.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self b.rIn_pos)] with x hx
    change b x = 1 at hx
    exact congrArg Complex.ofReal hx |>.trans Complex.ofReal_one
  obtain ⟨C,hC,H⟩ := TraceSeries.bounds hr hφ hm
  refine ⟨⟨C,hC,?_⟩,TraceSeries.schwartz h.1 h.2.1 hφ p⟩
  intro f M hf
  obtain ⟨v,hv,⟨h₁,H₁⟩,_,hb⟩ := H f hf
  obtain ⟨w,hw⟩ := TraceSeries.independent hr hφ f hf
  obtain ⟨h₂,H₂⟩ := hw φ hφ
  have e : v = w := H₁.unique H₂
  exact ⟨v,hv,hb rfl,e.symm ▸ hw⟩

private lemma bump {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : E) :
    ∃ f : SchwartzMap E ℂ, (𝓕⁻ f) 0 = 1 ∧ ∀ x, f x ≠ 0 → dist x c < 1 := by
  let b : ContDiffBump c := ⟨1/2,1,by norm_num,by norm_num⟩
  have h := (b.hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero
  refine ⟨h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff_normed),?_,?_⟩
  · rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
    simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
    change (∫ x, (b.normed volume x : ℂ)) = 1
    rw [integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]
  intro x hx
  have hx' : x ∈ Function.support (b.normed volume) :=
    fun e => hx ((congrArg Complex.ofReal e).trans Complex.ofReal_zero)
  rw [b.support_normed_eq] at hx'
  exact hx'

private def splitLin : Euclidean (n+1) ≃L[ℝ] ℝ × Euclidean n :=
  let L : Euclidean (n+1) →ₗ[ℝ] ℝ × Euclidean n :=
    { toFun := splitPoint
      map_add' := by intro x y; rw [split_eq,split_eq,split_eq]; rfl
      map_smul' := by intro c x; rw [split_eq,split_eq]; rfl }
  (LinearEquiv.ofBijective L splitPoint.bijective).toContinuousLinearEquiv

private lemma makePacket (B : SchwartzMap ℝ ℂ) (D : Test n)
    (hb : ∀ x, B x ≠ 0 → dist x 2 < 1) (hd : ∀ x, D x ≠ 0 → dist x 0 < 1)
    (r : ℝ) (hr : 0 < r) :
    ∃ F : Test (n+1), ∀ x, F x = (r⁻¹ : ℝ) •
      (B (r⁻¹ * vertical x) * D (tangential x)) := by
  let G := fun z : ℝ × Euclidean n => r⁻¹ • (B (r⁻¹ * z.1) * D z.2)
  have hg : HasCompactSupport G := by
    apply exists_compact_iff_hasCompactSupport.mp
    refine ⟨_,(isCompact_Icc (a := r) (b := 3*r)).prod (isCompact_closedBall (0 : Euclidean n) 1),?_⟩
    intro z hz
    by_contra h
    apply hz
    have h₁ := hb (r⁻¹ * z.1) (by intro e; apply h; simp [G,e])
    have h₂ := hd z.2 (by intro e; apply h; simp [G,e])
    rw [Real.dist_eq, abs_lt, inv_mul_eq_div] at h₁
    exact ⟨⟨by linarith [(lt_div_iff₀ hr).mp (show 1 < z.1 / r by linarith)],
      ((div_lt_iff₀ hr).mp (show z.1 / r < 3 by linarith)).le⟩,h₂.le⟩
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) G :=
    (contDiff_const (c := r⁻¹)).smul ((B.smooth (⊤ : ℕ∞) |>.comp ((contDiff_const (c := r⁻¹)).mul contDiff_fst)).mul
      ((D.smooth (⊤ : ℕ∞)).comp contDiff_snd))
  refine ⟨(hg.comp_homeomorph splitLin.toHomeomorph).toSchwartzMap (hs.comp splitLin.contDiff),?_⟩
  intro x
  change G (splitPoint x) = _
  rw [split_eq]

private lemma packetValue (B : SchwartzMap ℝ ℂ) (D : Test n) (r : ℝ) (hr : 0 < r)
    (F : Test (n+1)) (hF : ∀ x, F x = (r⁻¹ : ℝ) •
      (B (r⁻¹ * vertical x) * D (tangential x))) (x : Euclidean (n+1)) :
    (𝓕⁻ F) x = (𝓕⁻ B) (r * vertical x) * (𝓕⁻ D) (tangential x) := by
  let b := fun v : ℝ => Complex.exp ((↑(2 * Real.pi * ⟪v,r * vertical x⟫) * Complex.I)) * B v
  let d := fun v : Euclidean n =>
    Complex.exp ((↑(2 * Real.pi * ⟪v,tangential x⟫) * Complex.I)) * D v
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq', Real.fourierInv_eq', Real.fourierInv_eq']
  change _ = (∫ v, b v) * ∫ v, d v
  have e : (∫ v : ℝ, r⁻¹ • b (r⁻¹ * v)) = ∫ v, b v := by
    rw [integral_smul,Measure.integral_comp_inv_mul_left,abs_of_pos hr,inv_smul_smul₀ hr.ne']
  rw [← e,← integral_prod_mul]
  refine Eq.trans ?_ (split_vol.integral_comp splitPoint.measurableEmbedding (fun z : ℝ × Euclidean n => (r⁻¹ • b (r⁻¹ * z.1)) * d z.2))
  apply integral_congr_ae
  filter_upwards with y
  have hi : ⟪y,x⟫ = ⟪r⁻¹ * vertical y,r * vertical x⟫ + ⟪tangential y,tangential x⟫ := by
    rw [PiLp.inner_apply,Fin.sum_univ_castSucc,PiLp.inner_apply]
    simp only [tangential,vertical,WithLp.ofLp_toLp,
      RCLike.inner_apply,conj_trivial]
    field_simp
    ring
  rw [split_eq,hF,hi,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  simp only [b,d,smul_eq_mul,Complex.real_smul]
  ring

private lemma supportPacket {d : ℕ} (F : Test d) (S : Set (Euclidean d))
    (h : ∀ x, F x ≠ 0 → x ∈ S) : Supported ((𝓕⁻ F : Test d) : WeakTempered d) S := by
  intro g hg
  change (𝓕 ((𝓕⁻ F : Test d) : WeakTempered d)) g = 0
  rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq, FourierTransform.fourier_fourierInv_eq]
  refine (SchwartzMap.toTemperedDistributionCLM_apply_apply volume F g).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change _ = (0 : ℂ)
  by_cases e : F x = 0
  · rw [e,smul_zero]
  rw [(hg x (h x e)).self_of_nhds,zero_smul]

private lemma packets (ha : Valid a) :
    ∃ (η : SchwartzMap ℝ ℂ) (A : Test n) (G : ℕ → Test (n+1)) (C : ℝ),
      η 0 = 1 ∧ A 0 = 1 ∧ 0 < C ∧ ∀ j : ℕ,
      (∀ x, G j x = η ((2 : ℝ)^((j : ℝ)*a (Fin.last n)) * vertical x) * A (tangential x)) ∧
      Supported (G j : WeakTempered (n+1))
        {x | rho a x ≤ C * 2^j ∧ (j ≠ 0 → 1 * 2^j ≤ rho a x)} := by
  obtain ⟨B,hB,hb⟩ := bump (2 : ℝ)
  obtain ⟨D,hD,hd⟩ := bump (0 : Euclidean n)
  let k := Fin.last n
  let r := fun j : ℕ => (2 : ℝ)^((j : ℝ)*a k)
  have hr (j) : 0 < r j := by unfold r; positivity
  choose F hF using fun j => makePacket B D hb hd (r j) (hr j)
  let C := (3 : ℝ)^(1/a k)
  have hp (i) : 0 < a i := zero_lt_one.trans_le (ha i)
  have hC : 1 ≤ C := Real.one_le_rpow (by norm_num) (by have := hp k; positivity)
  refine ⟨𝓕⁻ B,𝓕⁻ D,fun j => 𝓕⁻ (F j),C,hB,hD,zero_lt_one.trans_le hC,fun j =>
    ⟨packetValue B D _ (hr j) _ (hF j),supportPacket _ _ ?_⟩⟩
  intro x hx
  have hv := hb ((r j)⁻¹ * vertical x) (by intro e; apply hx; rw [hF,e,zero_mul,smul_zero])
  have hh := hd (tangential x) (by intro e; apply hx; rw [hF,e,mul_zero,smul_zero])
  rw [Real.dist_eq,abs_lt,inv_mul_eq_div] at hv
  have lo : r j ≤ vertical x := by
    simpa using ((lt_div_iff₀ (hr j)).mp (show 1 < vertical x / r j by linarith)).le
  have hi := (div_lt_iff₀ (hr j)).mp (show vertical x / r j < 3 by linarith)
  have e : (r j) ^ (1 / a k) = (2 : ℝ)^j := by
    rw [show r j = ((2 : ℝ)^j)^(a k) by rw [← Real.rpow_natCast_mul (by norm_num)],
      ← Real.rpow_mul (by positivity),mul_one_div_cancel (hp k).ne',Real.rpow_one]
  have ab : |x k| = vertical x := abs_of_pos ((hr j).trans_le lo)
  constructor
  · apply ciSup_le
    intro i
    cases i using Fin.lastCases with
    | last =>
      change |x k| ^ (1/a k) ≤ _
      rw [ab]
      refine (Real.rpow_le_rpow ((hr j).le.trans lo) hi.le (by have := hp k; positivity)).trans ?_
      rw [Real.mul_rpow (by norm_num) (hr j).le,e]
    | cast i =>
      have ht : |x i.castSucc| ≤ ‖tangential x‖ := PiLp.norm_apply_le (tangential x) i
      rw [dist_zero_right] at hh
      exact (Real.rpow_le_one (abs_nonneg _) (ht.trans hh.le)
        (by have := hp i.castSucc; positivity)).trans (one_le_mul_of_one_le_of_one_le hC
          (one_le_pow₀ (by norm_num)))
  · intro _
    refine le_trans ?_ (le_ciSup (Set.finite_range (fun i => |x i| ^ (1/a i))).bddAbove k)
    rw [one_mul,ab,← e]
    exact Real.rpow_le_rpow (hr j).le lo (by have := hp k; positivity)

open AN06.Fourier.Tempered in
private lemma reg {d : ℕ} (g : Test d) :
    regularFunction g.hasTemperateGrowth = (g : WeakTempered d) := by
  rw [← regularLp_toLp (p := 1),regularFunction_eq_iff]
  intro η
  rw [regularLp_apply]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp 1 volume] with x hx
  rw [hx]

private def scalarSize (b : ℝ) (u : ℝ≥0∞) (c : ℕ → ℂ) :=
  eLpNorm (fun j => factor b j * ‖c j‖ₑ) u Measure.count

private lemma profileBound (h : besovRange a γ p q) (ht : t = true → p < ∞)
    (η : SchwartzMap ℝ ℂ) (A : Test n) (s : ℝ) :
    ∃ L : ℝ≥0∞, L < ∞ ∧ ∀ c : ℕ → ℂ,
      size t (weight γ) s p q (Specs.JointAnalysis.AN11.VerticalProfiles.profile a η
        (fun j => c j • (A : Euclidean n → ℂ))) ≤
      L * scalarSize (s - sigma a γ p) (if t then p else q) c := by
  have eq (u : ℝ≥0∞) (hu : 1 ≤ u) (c : ℕ → ℂ) :
      inputSize (s - sigma a γ p) p u (fun j => c j • (A : Euclidean n → ℂ)) =
      eLpNorm A p volume * scalarSize (s - sigma a γ p) u c := by
    unfold inputSize scalarSize
    rw [← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hu)]
    congr 1
    funext j
    rw [eLpNorm_const_smul]
    ac_rfl
  have hm (c : ℕ → ℂ) (j) : AEStronglyMeasurable (c j • (A : Euclidean n → ℂ)) volume :=
    (A.continuous.const_smul _).aestronglyMeasurable
  cases t
  · obtain ⟨hL,H⟩ := VerticalProfiles.besov h η
    refine ⟨_,ENNReal.mul_lt_top hL (A.memLp p volume),fun c => ?_⟩
    simp only [size,Bool.false_eq_true,ite_false,H s _ (hm c),eq q h.2.2.2.2,mul_assoc,le_refl]
  · obtain ⟨L,hL,H⟩ := VerticalProfiles.triebel ⟨h,ht rfl⟩ η
    refine ⟨_,ENNReal.mul_lt_top hL (A.memLp p volume),fun c => ?_⟩
    simpa only [size,ite_true,eq p h.2.2.2.1,mul_assoc] using H s _ (hm c)

private lemma combine (h : besovRange a γ p q) (ht : t = true → p < ∞)
    {φ} (hφ : Admissible a φ) (s : ℝ) :
    ∃ (A : Test n) (M : ℝ≥0∞), A 0 = 1 ∧ M < ∞ ∧
      ∀ (I : Finset ℕ) (c : ℕ → ℂ), (∀ j ∉ I, c j = 0) → ∑ j ∈ I, c j = 1 →
      scalarSize (s - sigma a γ p) (if t then p else q) c < ∞ →
      ∃ f : Test (n+1), slice f = ⇑A ∧ size t (weight γ) s p q
        (blockFun φ (f : WeakTempered (n+1))) ≤
          M * scalarSize (s - sigma a γ p) (if t then p else q) c := by
  obtain ⟨η,A,G,C,hη,hA,hC,hG⟩ := packets h.2.1
  obtain ⟨L,hL,H⟩ := profileBound h ht η A s
  obtain ⟨K,hK,W⟩ := WeightedSynthesis.synthesis h.2.1 hφ (PowerModel.allowed a h.2.2.1)
    s (zero_lt_one.trans_le h.2.2.2.1) (zero_lt_one.trans_le h.2.2.2.2) t
    (fun e => (ht e).ne) 1 C one_pos hC φ (profile hφ)
  refine ⟨A,K*L,hA,ENNReal.mul_lt_top hK hL,?_⟩
  intro I c hc hsum hf
  let g := fun j => c j • G j
  let f := ∑ j ∈ I, g j
  have eg (j) (x) : g j x = c j * G j x := rfl
  refine ⟨f,?_,?_⟩
  · funext y
    change (∑ j ∈ I, g j) (joinPoint y 0) = A y
    rw [sum_apply]
    have ey : tangential (joinPoint y 0) = y := by ext i; simp [tangential,joinPoint]
    have ev : vertical (joinPoint y 0) = 0 := by simp [vertical,joinPoint]
    simp_rw [eg,fun j => (hG j).1,ev,mul_zero,hη,one_mul,ey]
    rw [← Finset.sum_mul,hsum,one_mul]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (H c) K)
  refine W (fun j => (g j : WeakTempered (n+1))) _ ?_ ?_
    ((H c).trans_lt (ENNReal.mul_lt_top hL hf)) _ (.inl ?_)
  · intro j
    have e : Specs.JointAnalysis.AN11.VerticalProfiles.profile a η
        (fun j => c j • (A : Euclidean n → ℂ)) j = ⇑(g j) := by
      funext x
      rw [eg,(hG j).1]
      exact mul_left_comm _ _ _
    rw [e]
    exact ⟨_,reg _⟩
  · intro j ξ hξ
    change (AN06.Fourier.Tempered.fourier _ (SchwartzMap.toTemperedDistributionCLM _ ℂ volume
      (c j • G j))) ξ = 0
    rw [map_smul,map_smul]
    change c j * _ = 0
    exact mul_eq_zero_of_right _ ((hG j).2 ξ hξ)
  · intro ξ
    have e : (f : WeakTempered (n+1)) ξ = ∑ j ∈ I, (g j : WeakTempered (n+1)) ξ := by
      unfold f
      rw [map_sum]
      simp
    rw [e]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp [g,hc j hj]

private lemma small {u : ℝ≥0∞} {b : ℝ} (h : b < 0 ∨ (b = 0 ∧ 1 < u))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (I : Finset ℕ) (c : ℕ → ℂ), (∀ j ∉ I, c j = 0) ∧ ∑ j ∈ I, c j = 1 ∧
      scalarSize b u c < δ := by
  rcases h with hb | ⟨rfl,hu⟩
  · have ht : Tendsto (factor b) atTop (𝓝 0) := by
      have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (2 : ℝ)^b)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hb)
      unfold factor
      simpa only [factor,mul_comm b,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.tendsto_ofReal hh)
    obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
    let I : Finset ℕ := {j}
    refine ⟨I,(I : Set ℕ).indicator (fun _ => 1),fun i hi => Set.indicator_of_notMem hi _,
      by simp [I],?_⟩
    have e : (fun i => factor b i * ‖(I : Set ℕ).indicator (fun _ => (1 : ℂ)) i‖ₑ) =
        (I : Set ℕ).indicator (fun _ => factor b j) := by
      funext i
      by_cases he : i = j <;> simp [I,he]
    unfold scalarSize
    rw [e]
    refine (eLpNorm_indicator_const_le _ u (I.measurableSet.nullMeasurableSet)).trans_lt ?_
    rw [Measure.count_apply_finset]
    simpa [I] using hj
  · have hu' : 1 / u.toReal < 1 := by
      by_cases e : u = ∞
      · simp [e]
      have h₁ : 1 < u.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top e).mpr hu
      exact (div_lt_self one_pos h₁)
    have ht := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop (sub_pos.mpr hu')).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [ENNReal.ofReal_zero] at ht
    obtain ⟨N,hN,hN'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (ht.eventually (gt_mem_nhds hδ))).exists
    let I := Finset.range N
    let z : ℂ := (N : ℂ)⁻¹
    refine ⟨I,(I : Set ℕ).indicator (fun _ => z),fun i hi => Set.indicator_of_notMem hi _,
      ?_,?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => z) (fun i hi => Set.indicator_of_mem hi _)]
      simp [I,z,hN.ne']
    have e : (fun i => factor 0 i * ‖(I : Set ℕ).indicator (fun _ => z) i‖ₑ) =
        (I : Set ℕ).indicator (fun _ => ‖z‖ₑ) := by
      funext i
      by_cases hi : i ∈ I <;> simp [factor,Set.indicator,hi]
    unfold scalarSize
    rw [e]
    refine (eLpNorm_indicator_const_le _ u (I.measurableSet.nullMeasurableSet)).trans_lt ?_
    rw [Measure.count_apply_finset,Finset.card_range,enorm_eq_self,← ofReal_norm]
    have hn : 0 < (N : ℝ) := by positivity
    rw [show ‖z‖ = (N : ℝ)⁻¹ by simp [z],← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_pos hn,← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_neg_one,← Real.rpow_add hn,show -1 + 1 / u.toReal = -(1 - 1/u.toReal) by ring]
    exact hN'

theorem failure : failureType := by
  intro n t a γ s p q h ht hs φ hφ
  obtain ⟨A,M,hA,hM,H⟩ := combine h ht hφ s
  have test : ∃ ψ : Euclidean n → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ ∧ HasCompactSupport ψ ∧
      (∫ y, ψ y • A y) ≠ 0 := by
    by_contra! he
    have ha : ⇑A =ᵐ[volume] (fun _ => (0 : ℂ)) :=
      ae_eq_zero_of_integral_contDiff_smul_eq_zero A.integrable.locallyIntegrable he
    have e := (Continuous.ae_eq_iff_eq volume A.continuous continuous_const).mp ha
    exact one_ne_zero (hA.symm.trans (congrFun e 0))
  obtain ⟨ψ,hψ,hc,hz⟩ := test
  refine ⟨ψ,hψ,hc,_,hz,?_⟩
  intro δ hδ
  obtain ⟨ε,hε,he⟩ := ENNReal.exists_nnreal_pos_mul_lt hM.ne hδ.ne'
  have hb : s - sigma a γ p < 0 ∨ (s - sigma a γ p = 0 ∧ 1 < if t then p else q) :=
    hs.imp sub_neg.mpr (fun e => ⟨sub_eq_zero.mpr e.1,e.2⟩)
  obtain ⟨I,c,hc',hsum,hsmall⟩ := small hb (ENNReal.coe_pos.mpr hε)
  obtain ⟨f,ef,hf⟩ := H I c hc' hsum (hsmall.trans_le le_top)
  refine ⟨f,hf.trans_lt ?_,by rw [ef]⟩
  rw [mul_comm]
  exact lt_of_le_of_lt (by gcongr) he

theorem noExtension : noExtensionType := by
  intro n t a γ s p q h ht hs φ hφ N
  rintro ⟨T,hT,hcont⟩
  obtain ⟨ψ,hψ,hc,z,hz,H⟩ := failure h ht hs hφ
  let χ : P102.U4.TestSpace (d := n) ℂ ⊤ :=
    ⟨Complex.ofReal ∘ ψ,Complex.ofRealCLM.contDiff.comp hψ,
      hc.comp_left Complex.ofReal_zero,Set.subset_univ _⟩
  obtain ⟨δ,hδ,hb⟩ := hcont χ ‖z‖ (norm_pos_iff.mpr hz)
  obtain ⟨f,hf,he⟩ := H δ hδ
  have hn : N f < ∞ := hf.trans_le le_top
  have bad := hb ⟨f,hn⟩ hf
  rw [hT f hn χ] at bad
  simp only [Complex.real_smul] at he
  exact (lt_irrefl ‖z‖) ((congrArg norm he).symm.trans_lt bad)

end JointAnalysis.AN11.Threshold
