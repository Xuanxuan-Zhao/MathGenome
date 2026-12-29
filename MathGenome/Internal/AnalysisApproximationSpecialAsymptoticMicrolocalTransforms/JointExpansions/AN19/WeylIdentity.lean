import Mathlib.Topology.MetricSpace.UniformConvergence
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeylIdentity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeylOscillation
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.WeylIdentity
open PacketEstimate PacketResolution
open WeylOscillation (Family)
variable {d : ℕ}
set_option maxHeartbeats 800000

def UniformBounds (s : ℕ → Phase d → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ n z, ‖iteratedFDeriv ℝ k (s n) z‖ ≤ C

variable {s : ℕ → Phase d → ℂ} {a : Family d}

lemma frozen (hs : ∀ n, ContDiff ℝ ∞ (s n)) (hb : UniformBounds s) (n : ℕ) :
    IsSemiSymbol (fun _ => s n) := by
  refine ⟨fun _ => hs n, fun k => ?_⟩
  obtain ⟨C,hC⟩ := hb k
  exact ⟨C,fun _ => hC n⟩

lemma uniformSum (hb : UniformBounds s) (m : ℕ) :
    ∃ D : ℝ, ∀ n, derivativeSum m (s n) ≤ D := by
  unfold UniformBounds at hb
  choose C hC using hb
  refine ⟨∑ k ∈ Finset.range (m+1), ∑ J : Fin k → Fin d ⊕ Fin d,
    C k * ∏ j, ‖axis (J j)‖,fun n => ?_⟩
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro J _
  apply ciSup_le
  intro x
  exact ((iteratedFDeriv ℝ k (s n) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC k n x) (by positivity))

lemma testInt (h : SemiParam) (u v : SchwartzMap (E d) ℂ) :
    Integrable (weylTest h u v) (volume.prod volume) := by
  have ho : IsSemiSymbol (d:=d) (fun _ _ => 1) := by
    refine ⟨fun _ => contDiff_const,fun k => ?_⟩
    cases k with
    | zero => exact ⟨1,by simp⟩
    | succ k => exact ⟨0,by simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]⟩
  simpa using ((SemiPairing.pairing ho h).1 u v).2

lemma pairingLimit (h : SemiParam) (hs : ∀ n, ContDiff ℝ ∞ (s n)) (hb : UniformBounds s)
    (ha : ∀ z, Tendsto (fun n => s n z) atTop (𝓝 (a h z)))
    (u v : SchwartzMap (E d) ℂ) :
    Tendsto (fun n => weylPairing h (s n) u v) atTop (𝓝 (weylPairing h (a h) u v)) := by
  obtain ⟨C,hC⟩ := hb 0
  simp only [norm_iteratedFDeriv_zero] at hC
  unfold weylPairing
  apply tendsto_const_nhds.mul
  refine tendsto_integral_of_dominated_convergence (fun z => C * ‖weylTest h u v z‖)
    (fun n => (((SemiPairing.pairing (frozen hs hb n) h).1 u v).2.aestronglyMeasurable))
    ((testInt h u v).norm.const_mul C)    (fun n => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => (ha z).mul tendsto_const_nhds)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC n z) (norm_nonneg _)

def g (h : SemiParam) (w : Phase d) : L2 d := (packet_mem h w).toLp

lemma matrix (h : SemiParam) (ha : IsSemiSymbol a) (w z : Phase d) :
    coefficient h (boundedWeyl h (a h) (g h w)) z =
      weylPairing h (a h) (packetMap h w) (packetMap h z) := by
  rw [coeff_inner]
  exact (D02_02.extension ha h).1 (packetMap h w) (packetMap h z)


lemma packetLimit (h : SemiParam) (ha : IsSemiSymbol a)
    (hs : ∀ n, ContDiff ℝ ∞ (s n)) (hb : UniformBounds s)
    (hp : ∀ z, Tendsto (fun n => s n z) atTop (𝓝 (a h z))) (w : Phase d) :
    Tendsto (fun n => boundedWeyl h (s n) (g h w)) atTop
      (𝓝 (boundedWeyl h (a h) (g h w))) := by
  let N := d + 1
  obtain ⟨C,hC,dec⟩ := decay d N
  obtain ⟨D,hD⟩ := uniformSum hb (2*N)
  obtain ⟨R,_,sch⟩ := schur d N (Nat.lt_succ_self d)
  let x := fun n => boundedWeyl h (s n) (g h w) - boundedWeyl h (a h) (g h w)
  let B := C * D + C * derivativeSum (2*N) (a h)
  have e (n z) : coefficient h (x n) z =
      weylPairing h (s n) (packetMap h w) (packetMap h z) -
      weylPairing h (a h) (packetMap h w) (packetMap h z) := by
    rw [← matrix h ha, ← matrix h (frozen hs hb n) w z]
    simp only [coeff_inner,x,inner_sub_right]
  have bd (n z) : ‖coefficient h (x n) z‖ ^ 2 ≤ B^2 * weight N h z w := by
    have hh := h.property.1
    have hw : 0 ≤ weight N h z w := by unfold weight lengthSq; positivity
    have hw' : weight N h z w ≤ 1 := by
      unfold weight lengthSq
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    have aux : ‖coefficient h (x n) z‖ ≤ B * weight N h z w := by
      unfold B; rw [e,add_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (dec a ha h z w _ _ rfl rfl))
      exact (dec _ (frozen hs hb n) h z w (packetMap h w) (packetMap h z) rfl rfl).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD n) hC.le) hw)
    refine (pow_le_pow_left₀ (norm_nonneg _) aux 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hw hw' (by decide)) (sq_nonneg _)
  have t : Tendsto (fun n => ∫ z, ‖coefficient h (x n) z‖^2 ∂packetMeasure d h)
      atTop (𝓝 (∫ _ : Phase d, (0 : ℝ) ∂packetMeasure d h)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((coeff_meas h (x n)).measurable.norm.pow_const 2).aestronglyMeasurable)
      (((sch h w).2.1).const_mul (B^2)) (fun n => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact bd n z
    · simp only [e]
      simpa using ((pairingLimit h hs hb hp (packetMap h w) (packetMap h z)).sub
        (tendsto_const_nhds (x := weylPairing h (a h) (packetMap h w) (packetMap h z)))).norm.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [(coeff_energy h _).2,integral_zero] at t
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using t.sqrt

theorem strong : Expected.strong := by
  intro d h s a ha hs hb hp
  obtain ⟨C,hC,bd⟩ := D02_02.bound d (d+1) (Nat.lt_succ_self d)
  obtain ⟨D,hD⟩ := uniformSum hb (2*(d+1))
  let T := fun n => boundedWeyl h (s n)
  let A := boundedWeyl h (a h)
  have eq : Equicontinuous (fun n => ⇑(T n)) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ ⟨|C*D|,abs_nonneg _⟩
    intro n
    apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
    exact (bd _ (frozen hs hb n) h).trans
      ((mul_le_mul_of_nonneg_left (hD n) hC.le).trans (le_abs_self _))
  let K : Submodule ℂ (L2 d) := {
    carrier := {x | Tendsto (fun n => T n x) atTop (𝓝 (A x))}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq,map_add] at *
      exact hx.add hy
    smul_mem' := by
      intro c x hx
      simp only [Set.mem_ofPred_eq,map_smul] at *
      exact tendsto_const_nhds.smul hx }
  have hc : IsClosed (K : Set (L2 d)) := eq.isClosed_setOfPred_tendsto A.continuous
  let : CompleteSpace K := hc.completeSpace_coe
  have top : K = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hz (w : Phase d) : coefficient h x w = 0 := by
      rw [coeff_inner]
      exact (K.mem_orthogonal x).mp hx (g h w) (packetLimit h ha hs hb hp w)
    have he := (coeff_energy h x).2
    simp [hz] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  intro u
  change u ∈ K
  rw [top]
  trivial

open WeylOscillation
open Module

def windowAt (c : Phase d → ℂ) (R : ℝ) (z : Phase d) := c (R⁻¹ • z)

structure Bump (c : Phase d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ c
  compact : HasCompactSupport c
  one : c =ᶠ[𝓝 0] fun _ => 1

lemma bumpExists (d : ℕ) : ∃ c : Phase d → ℂ, Bump c := by
  let e := @toEuclidean (Phase d) _ _ _
  let c : ContDiffBump (e 0) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨Complex.ofRealCLM ∘ c ∘ e, Complex.ofRealCLM.contDiff.comp
    (c.contDiff.comp e.contDiff),
    (c.hasCompactSupport.comp_homeomorph e.toHomeomorph).comp_left rfl, ?_⟩
  filter_upwards [c.eventuallyEq_one.comp_tendsto (e.continuous.tendsto 0)] with x hx
  change c (e x) = 1 at hx
  simp [hx]

variable {c : Phase d → ℂ}

lemma Bump.smoothAt (hc : Bump c) (R : ℝ) : ContDiff ℝ ∞ (windowAt c R) :=
  hc.smooth.comp (show ContDiff ℝ ∞ (fun p : Phase d => R⁻¹ • p) by fun_prop)

lemma Bump.bounds (hc : Bump c) (k : ℕ) : ∃ C : ℝ, ∀ R ≥ (1:ℝ),
    BoundedThrough k (fun _ => windowAt c R) C := by
  obtain ⟨C,_,hC⟩ := hc.compact.exists_bound_iteratedFDeriv hc.smooth k
  refine ⟨C,fun R hR j hj _ p => ?_⟩
  let L := R⁻¹ • ContinuousLinearMap.id ℝ (Phase d)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖R⁻¹ • x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR) (norm_nonneg _)
  change ‖iteratedFDeriv ℝ j (c ∘ L) p‖ ≤ C
  rw [L.iteratedFDeriv_comp_right hc.smooth p (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply le_trans _ (hC j hj (L p))
  exact mul_le_of_le_one_right (norm_nonneg _) (by simp only [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL)

lemma Bump.symbol (hc : Bump c) {R : ℝ} (hr : 1 ≤ R) :
    IsSemiSymbol (fun _ => windowAt c R) := by
  refine ⟨fun _ => hc.smoothAt R,fun k => ?_⟩
  obtain ⟨C,hC⟩ := hc.bounds k
  exact ⟨C,hC R hr k le_rfl⟩

def turn (d : ℕ) : Phase d ≃ₜ Phase d where
  toFun := Jt
  invFun := fun p => (-p.2,p.1)
  left_inv := by intro p; simp [Jt]
  right_inv := by intro p; simp [Jt]
  continuous_toFun := by unfold Jt; fun_prop
  continuous_invFun := by fun_prop

def changeVars (h : SemiParam) (z : Phase d) : PairSpace d ≃ₜ PairSpace d :=
  (Homeomorph.addLeft z).prodCongr (((turn d).trans
    (Homeomorph.smulOfNeZero (h.val/2) (by have := h.property.1; positivity))).trans
      (Homeomorph.addLeft z))

lemma Bump.cut (hc : Bump c) (h : SemiParam) (z : Phase d) :
    IsCutoff (fun R => amplitude (fun _ => windowAt c R) (fun _ => windowAt c R) h z) := by
  refine ⟨fun R hr => ⟨amplitude_smooth (hc.symbol hr) (hc.symbol hr) h z,?_⟩,?_,?_⟩
  · exact (double_support (hc.compact.comp_smul (inv_ne_zero (by linarith : R ≠ 0)))).comp_homeomorph
      (changeVars h z)
  · intro k
    obtain ⟨C,hC⟩ := hc.bounds k
    exact ⟨_,fun R hr p => amplitude_jet (hc.symbol hr) (hc.symbol hr)
      (hC R hr) (hC R hr) h z p k le_rfl⟩
  · intro k p
    let e := changeVars h z
    have ht : Tendsto (fun R : ℝ => R⁻¹ • e p) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.smul_const (e p) : Tendsto
        (fun R : ℝ => R⁻¹ • e p) atTop (𝓝 ((0 : ℝ) • e p)))
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (double_one hc.one).eventuallyEq_nhds] with R hR
    have he : (fun q => double c (R⁻¹ • e q)) =ᶠ[𝓝 p] fun _ => 1 :=
      hR.comp_tendsto ((e.continuous.const_smul R⁻¹).tendsto p)
    exact (he.iteratedFDeriv ℝ k).eq_of_nhds.symm

def rad (n : ℕ) : ℝ := n + 1
lemma rad_ge (n : ℕ) : 1 ≤ rad n := by unfold rad; simp
lemma rad_top : Tendsto rad atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

def approx (c : Phase d → ℂ) (a : Family d) (n : ℕ) : Family d :=
  fun h => windowAt c (rad n) * a h

lemma approxBound (hc : Bump c) (ha : IsSemiSymbol a) (k : ℕ) :
    ∃ C : ℝ, ∀ n, BoundedThrough k (approx c a n) C := by
  obtain ⟨A,hA⟩ := hc.bounds k
  obtain ⟨B,hB⟩ := symbol_bound ha k
  refine ⟨∑ i ∈ Finset.range (k+1), (2^k : ℝ) * |A| * |B|,fun n j hj h p => ?_⟩
  apply (norm_iteratedFDeriv_mul_le (hc.smoothAt (rad n)) (ha.1 h) p (n:=j) (by simp)).trans
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
    (fun _ _ _ => by positivity) |>.trans' ?_
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
  have hchoose : (j.choose i : ℝ) ≤ 2^k := by
    exact_mod_cast (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right (by decide) hj)
  exact mul_le_mul (mul_le_mul hchoose
    ((hA _ (rad_ge n) i hi' h p).trans (le_abs_self _)) (norm_nonneg _) (by positivity))
    ((hB _ ((Nat.sub_le j i).trans hj) h p).trans (le_abs_self _)) (norm_nonneg _) (by positivity)

lemma approxSymbol (hc : Bump c) (ha : IsSemiSymbol a) (n : ℕ) :
    IsSemiSymbol (approx c a n) := by
  refine ⟨fun h => (hc.smoothAt _).mul (ha.1 h), fun k => ?_⟩
  obtain ⟨C,hC⟩ := approxBound hc ha k
  exact ⟨C,hC n k le_rfl⟩

lemma approxUniform (hc : Bump c) (ha : IsSemiSymbol a) (h : SemiParam) :
    UniformBounds (fun n => approx c a n h) := by
  intro k
  obtain ⟨C,hC⟩ := approxBound hc ha k
  exact ⟨C,fun n => hC n k le_rfl h⟩

lemma approxStrong (hc : Bump c) (ha : IsSemiSymbol a) (h : SemiParam) (u : L2 d) :
    Tendsto (fun n => boundedWeyl h (approx c a n h) u) atTop (𝓝 (boundedWeyl h (a h) u)) := by
  refine strong h _ a ha (fun n => (approxSymbol hc ha n).1 h) (approxUniform hc ha h) ?_ u
  intro z
  have ht : Tendsto (fun R : ℝ => R⁻¹ • z) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.smul_const z : Tendsto
      (fun R : ℝ => R⁻¹ • z) atTop (𝓝 ((0 : ℝ) • z)))
  apply tendsto_const_nhds.congr'
  filter_upwards [(ht.comp rad_top).eventually hc.one] with n hn
  change c ((rad n)⁻¹ • z) = 1 at hn
  simp [approx,windowAt,hn]

variable {b : Family d}

lemma productUniform (hc : Bump c) (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    (h : SemiParam) :
    UniformBounds (fun n => product (approx c a n) (approx c b n) h) := by
  intro k
  obtain ⟨N,C,_,he⟩ := estimate d 0 k
  obtain ⟨A,hA⟩ := approxBound hc ha N
  obtain ⟨B,hB⟩ := approxBound hc hb N
  refine ⟨C*A*B,fun n z => ?_⟩
  have er (f g : Family d) : remainder 0 f g = product f g := by funext t x; simp [remainder,polynomial]
  simpa only [er] using he _ _ (approxSymbol hc ha n) (approxSymbol hc hb n)
    A B (hA n) (hB n) h z

def raw (h : SemiParam) (f g : Phase d → ℂ) (z : Phase d) :=
  truncated f g h z (fun _ => 1)

lemma approxLimit (hc : Bump c) (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    (h : SemiParam) (z : Phase d) :
    Tendsto (fun n => raw h (approx c a n h) (approx c b n h) z) atTop
      (𝓝 (product a b h z)) := by
  apply ((((convergence d).2 a b ha hb).1 _ (hc.cut h z) h z).comp rad_top).congr
  intro n
  simp only [Function.comp_apply,raw,truncated]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [amplitude,approx,Pi.mul_apply,WeylOscillation.kernel]
  ring

lemma compactAmp (h : SemiParam) (ca : HasCompactSupport (a h)) (cb : HasCompactSupport (b h))
    (z : Phase d) : HasCompactSupport (amplitude a b h z) := by
    have hu : HasCompactSupport (fun p : PairSpace d => a h p.1 * b h p.2) := by
      apply HasCompactSupport.intro (ca.isCompact.prod cb.isCompact)
      intro p hp
      by_cases h₁ : p.1 ∈ tsupport (a h)
      · have h₂ : p.2 ∉ tsupport (b h) := fun h₂ => hp ⟨h₁,h₂⟩
        simp [image_eq_zero_of_notMem_tsupport h₂]
      · simp [image_eq_zero_of_notMem_tsupport h₁]
    exact hu.comp_homeomorph (changeVars h z)

lemma compactProduct (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    (h : SemiParam) (ca : HasCompactSupport (a h)) (cb : HasCompactSupport (b h)) :
    product a b h = raw h (a h) (b h) := by
  funext z
  have hs := amplitude_smooth ha hb h z
  have hf := compactAmp h ca cb z
  obtain ⟨χ,hχ⟩ := exists_cutoff d
  obtain ⟨C,hC⟩ := hχ.2.1 0
  simp only [norm_iteratedFDeriv_zero] at hC
  have ht := oscillatory_limit [] [] _ hs χ hχ _
    ((hs.continuous.integrable_of_hasCompactSupport (μ := volume.prod volume) hf).norm.const_mul C)
    (fun R hr p => by
      change ‖χ R p * amplitude a b h z p‖ ≤ C * ‖amplitude a b h z p‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC R hr p) (norm_nonneg _))
    (both_tendsto [] [] _ hs χ hχ)
  have lim := ((convergence d).2 a b ha hb).1 χ hχ h z
  simp only [truncated_eq] at lim
  unfold raw
  rw [truncated_eq]
  change product a b h z = _ * oscillatory (1 * amplitude a b h z)
  rw [one_mul]
  exact tendsto_nhds_unique lim (ht.const_mul _)

lemma composeLimit (hc : Bump c) (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    (h : SemiParam) (u : L2 d) :
    Tendsto (fun n => boundedWeyl h (approx c a n h) (boundedWeyl h (approx c b n h) u))
      atTop (𝓝 (boundedWeyl h (a h) (boundedWeyl h (b h) u))) := by
  obtain ⟨C,hC,bd⟩ := D02_02.bound d (d+1) (Nat.lt_succ_self d)
  obtain ⟨D,hD⟩ := uniformSum (approxUniform hc ha h) (2*(d+1))
  apply (approxStrong hc ha h (boundedWeyl h (b h) u)).congr_dist
  have ht := (tendsto_const_nhds (x:=boundedWeyl h (b h) u)).sub (approxStrong hc hb h u)
  apply squeeze_zero (fun n => dist_nonneg) _ (show Tendsto
    (fun n => C*D*‖boundedWeyl h (b h) u - boundedWeyl h (approx c b n h) u‖)
    atTop (𝓝 0) by simpa using ht.norm.const_mul (C*D))
  intro n
  rw [dist_eq_norm,← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((bd _ (approxSymbol hc ha n) h).trans (mul_le_mul_of_nonneg_left (hD n) hC.le))
    (norm_nonneg _))

def CompactIdentity (d : ℕ) : Prop :=
  ∀ (a b : Family d), IsSemiSymbol a → IsSemiSymbol b → ∀ h : SemiParam,
    HasCompactSupport (a h) → HasCompactSupport (b h) →
    RepresentsWeyl h (raw h (a h) (b h)) ((boundedWeyl h (a h)).comp (boundedWeyl h (b h)))

theorem composition_of_compact (compact : ∀ d, CompactIdentity d) : Expected.composition := by
  intro d a b ha hb h
  obtain ⟨c,hc⟩ := bumpExists d
  have ca (f : Family d) (n : ℕ) : HasCompactSupport (approx c f n h) :=
    (hc.compact.comp_smul (inv_ne_zero (by linarith [rad_ge n] : rad n ≠ 0))).mul_right
  let p := fun n => product (approx c a n) (approx c b n)
  have sp (n) : IsSemiSymbol (p n) :=
    ((convergence d).2 _ _ (approxSymbol hc ha n) (approxSymbol hc hb n)).2
  have ep (n) := compactProduct (approxSymbol hc ha n) (approxSymbol hc hb n) h (ca a n) (ca b n)
  have hp (z) : Tendsto (fun n => p n h z) atTop (𝓝 (product a b h z)) := by
    apply (approxLimit hc ha hb h z).congr
    intro n
    exact congrFun (ep n).symm z
  have cp (n) : (boundedWeyl h (approx c a n h)).comp (boundedWeyl h (approx c b n h)) =
      boundedWeyl h (p n h) := by
    apply (D02_02.extension (sp n) h).2.1
    unfold p
    rw [ep]
    exact compact d _ _ (approxSymbol hc ha n) (approxSymbol hc hb n) h (ca a n) (ca b n)
  apply ContinuousLinearMap.ext
  intro u
  apply tendsto_nhds_unique (strong h _ _ ((convergence d).2 a b ha hb).2
    (fun n => (sp n).1 h) (productUniform hc ha hb h) hp u)
  exact (composeLimit hc ha hb h u).congr fun n => DFunLike.congr_fun (cp n) u

open Complex
open private unit formula rep compose from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_01
open private dense embed from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_02

def plane (l z : Phase d) : ℂ := exp (I * ↑(WeylOscillation.phaseDot l z))
def factor (d : ℕ) : ℂ := ((2 * (Real.pi : ℂ)) ^ (2*d))⁻¹
def spectrum (f : Phase d → ℂ) (l : Phase d) :=
  factor d * ∫ z, wave (z,l) * f z

lemma planeNorm (l z : Phase d) : ‖plane l z‖ = 1 := by
  simp [plane, Complex.norm_exp]

lemma invert {f : Phase d → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (spectrum f) ∧ ∀ z, f z = ∫ l, spectrum f l * plane l z := by
  let u : E (d+d) ≃ₗᵢ[ℝ] WithLp 2 (Phase d) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))
  let e := u.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Phase d)).symm
  let L := u.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ (E d) (E d))
  have he : MeasurePreserving e := (WithLp.volume_preserving_ofLp _ _).comp u.measurePreserving
  have hd (x y) : dot x y = WeylOscillation.phaseDot (e x) (e y) :=
    (u.inner_map_map x y).symm.trans (WithLp.prod_inner_apply _ _)
  let F := (hc.comp_homeomorph L.toHomeomorph).toSchwartzMap (hs.comp L.contDiff)
  have eq (x) : spectrum f (e x) = factor d * fourier F x := by
    unfold spectrum fourier euclideanVolume
    rw [← he.integral_comp' (fun z => wave (z,e x) * f z)]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [hd y x] <;> rfl
  obtain ⟨⟨G,hG⟩,_,hi,_⟩ := FourierScale.schwartz F
  constructor
  · rw [← he.integrable_comp_emb e.measurableEmbedding] 
    simp only [Function.comp_def,eq,← hG]
    exact G.integrable.const_mul _
  · intro z
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [← he.integral_comp' (fun l => spectrum f l * plane l (e x))]
    change F x = _
    conv_lhs => rw [← hi]
    unfold inverseFourier euclideanVolume
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [eq,show plane (e y) (e x) = exp (I * ↑(dot x y)) by
      rw [show dot x y = dot y x from real_inner_comm _ _,hd]; rfl]
    unfold factor
    rw [two_mul]
    ring

local notation "S" => SchwartzMap (E d) ℂ
lemma planePair (h : SemiParam) (l : Phase d) (u v : S) :
    weylPairing h (plane l) u v = inner ℂ (embed d v) (unit h l (embed d u)) := by
  rw [show weylPairing h (plane l) u v = _ from formula h l u v, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rep h l (embed d u), v.coeFn_toLp 2 volume,
    (measurePreserving_add_right volume (h.val • l.2)).quasiMeasurePreserving.ae
      (u.coeFn_toLp 2 volume)] with x hx hy hu
  change (embed d v : E d → ℂ) x = v x at hy
  change (embed d u : E d → ℂ) (x + h.val • l.2) = u (x + h.val • l.2) at hu
  change ((unit h l (embed d u)) : E d → ℂ) x =
    exp (I * ↑(dot l.1 (x + (h.val / 2) • l.2))) * (embed d u : E d → ℂ) (x + h.val • l.2) at hx
  rw [hx,hy,hu]
  rfl

lemma superpose (h : SemiParam) {F : Phase d → ℂ} (hi : Integrable F)
    (K : Phase d → Phase d → ℂ) (hk : Continuous (Function.uncurry K))
    (M : ℝ) (hb : ∀ l z, ‖K l z‖ ≤ M) (u v : S) :
    weylPairing h (fun z => ∫ l, F l * K l z) u v =
      ∫ l, F l * weylPairing h (K l) u v := by
  let W := weylTest h u v
  have iw : Integrable W := by rw [Measure.volume_eq_prod]; exact testInt h u v
  have hi' : Integrable (fun p : Phase d × Phase d => F p.1 * K p.1 p.2 * W p.2)
      (volume.prod volume) := by
    refine ((hi.norm.mul_const M).mul_prod iw.norm).mono' ?_ ?_
    · exact ((hi.aestronglyMeasurable.comp_fst.mul hk.aestronglyMeasurable).mul
        iw.aestronglyMeasurable.comp_snd)
    filter_upwards with p
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)) (norm_nonneg _)
  unfold weylPairing euclideanVolume
  rw [← Measure.volume_eq_prod]
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hi',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with l
  rw [mul_left_comm,← integral_const_mul (F l)]
  simp only [mul_assoc]

lemma planeCont : Continuous (Function.uncurry (plane (d:=d))) := by
  unfold Function.uncurry plane WeylOscillation.phaseDot dot
  fun_prop

open private wtmeas from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiPairing
lemma matrixMeas (h : SemiParam) (u v : S) :
    StronglyMeasurable (fun l : Phase d => inner ℂ (embed d v) (unit h l (embed d u))) := by
  simp_rw [← planePair]
  unfold weylPairing euclideanVolume
  rw [← Measure.volume_eq_prod]
  exact stronglyMeasurable_const.mul
      (planeCont.stronglyMeasurable.mul ((wtmeas h u v).comp_measurable measurable_snd)).integral_prod_right'

lemma seqDense (x : L2 d) : ∃ u : ℕ → S, Tendsto (fun n => embed d (u n)) atTop (𝓝 x) := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (dense d x)
  choose u hu using hf
  exact ⟨u,by simpa only [hu] using ht⟩

lemma opExpansion (ha : IsSemiSymbol a) (h : SemiParam) (ca : HasCompactSupport (a h))
    (x y : L2 d) :
    inner ℂ y (boundedWeyl h (a h) x) =
    ∫ l, spectrum (a h) l * inner ℂ y (unit h l x) := by
  obtain ⟨hi,he⟩ := invert (ha.1 h) ca
  obtain ⟨u,hu⟩ := seqDense x
  obtain ⟨v,hv⟩ := seqDense y
  have eq (n : ℕ) : inner ℂ (embed d (v n)) (boundedWeyl h (a h) (embed d (u n))) =
      ∫ l, spectrum (a h) l * inner ℂ (embed d (v n)) (unit h l (embed d (u n))) := by
    refine ((D02_02.extension ha h).1 (u n) (v n)).trans ?_
    conv_lhs => rw [funext he]
    rw [superpose h hi plane planeCont 1 (fun l z => (planeNorm l z).le)]
    simp_rw [planePair]
  have ht := Filter.Tendsto.inner (𝕜:=ℂ) hv (((boundedWeyl h (a h)).continuous.tendsto x).comp hu)
  simp only [Function.comp_def,eq] at ht
  apply tendsto_nhds_unique ht
  refine tendsto_integral_filter_of_dominated_convergence
    (fun l => ‖spectrum (a h) l‖ * ((‖y‖+1)*(‖x‖+1)))
    (Eventually.of_forall fun n => hi.aestronglyMeasurable.mul (matrixMeas h (u n) (v n)).aestronglyMeasurable)
    ?_ (hi.norm.mul_const _) ?_
  · filter_upwards [hu.norm.eventually (ge_mem_nhds (lt_add_one _)),
      hv.norm.eventually (ge_mem_nhds (lt_add_one _))] with n hn hm
    filter_upwards with l
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_inner_le_norm _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul hm hn (norm_nonneg _) (by positivity)
  · filter_upwards with l
    exact tendsto_const_nhds.mul (hv.inner (((unit h l).continuous.tendsto x).comp hu))

def offset (h : SemiParam) (l : Phase d) := (h.val / 2) • Jt l

lemma translateWave (l z v : Phase d) :
    wave (v,l) = wave (z+v,l) * plane l z := by
  unfold wave plane WeylOscillation.phaseDot dot
  simp only [Prod.fst_add,Prod.snd_add,inner_add_left,← exp_add]
  rw [real_inner_comm l.1 z.1,real_inner_comm l.2 z.2]
  congr 1
  push_cast
  ring

lemma rawExpansion (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    (h : SemiParam) (ca : HasCompactSupport (a h)) (cb : HasCompactSupport (b h))
    (z : Phase d) :
    raw h (a h) (b h) z =
      ∫ l, spectrum (a h) l * (plane l z * b h (z + offset h l)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  unfold raw
  rw [truncated_eq]
  change factor d * oscillatory (1 * amplitude a b h z) = _
  rw [one_mul,oscillatory,integral_prod_symm _ (wave_integrable (amplitude_smooth ha hb h z)
    (compactAmp h ca cb z)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with l
  unfold spectrum
  rw [mul_assoc (factor d),← integral_mul_const,
    ← integral_add_left_eq_self (fun v => wave (v,l) * a h v * (plane l z * b h (z + offset h l))) z]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  rw [translateWave l z v]
  unfold amplitude offset
  ring

def twist (h : SemiParam) (l m : Phase d) : ℂ :=
  exp (I * ↑(h.val * (dot l.2 m.1 - dot l.1 m.2) / 2))

lemma planeProduct (h : SemiParam) (l m z : Phase d) :
    plane l z * plane m (z + offset h l) = twist h l m * plane (l+m) z := by
  unfold plane offset Jt WeylOscillation.phaseDot twist dot
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,inner_add_left,
    inner_add_right, real_inner_smul_right, inner_neg_right, ← exp_add]
  rw [real_inner_comm m.1 l.2,real_inner_comm m.2 l.1]
  congr 1
  push_cast
  ring

lemma pairScale (h : SemiParam) (f : Phase d → ℂ) (r : ℂ) (u v : S) :
    weylPairing h (fun z => r * f z) u v = r * weylPairing h f u v := by
  unfold weylPairing
  simp_rw [mul_assoc r,integral_const_mul]
  ring

lemma shiftedPair (hb : IsSemiSymbol b) (h : SemiParam) (cb : HasCompactSupport (b h))
    (u v : S) (l : Phase d) :
    weylPairing h (fun z => plane l z * b h (z + offset h l)) u v =
      inner ℂ (embed d v) (unit h l (boundedWeyl h (b h) (embed d u))) := by
  obtain ⟨hi,he⟩ := invert (hb.1 h) cb
  let K := fun m z => plane l z * plane m (z + offset h l)
  have eq : (fun z => plane l z * b h (z + offset h l)) =
      fun z => ∫ m, spectrum (b h) m * K m z := by
    funext z
    rw [he,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with m
    unfold K
    ring
  have hk : Continuous (Function.uncurry K) := by
    unfold Function.uncurry K plane WeylOscillation.phaseDot dot
    fun_prop
  have bound (m z) : ‖K m z‖ ≤ 1 := by simp [K,norm_mul,planeNorm]
  have adj (x : L2 d) : inner ℂ (embed d v) (unit h l x) =
      inner ℂ ((unit h l).symm (embed d v)) x :=
    ((unit h l).symm.inner_map_eq_flip _ _).symm
  rw [eq,superpose h hi K hk 1 bound,adj,opExpansion hb h cb]
  apply integral_congr_ae
  filter_upwards with m
  have ec : unit h l (unit h m (embed d u)) = twist h l m • unit h (l+m) (embed d u) :=
    compose h l m _
  have ek : K m = fun z => twist h l m * plane (l+m) z := funext (planeProduct h l m)
  rw [← adj,ec,inner_smul_right,ek,pairScale,planePair]

theorem compactIdentity (d : ℕ) : CompactIdentity d := by
  intro a b ha hb h ca cb u v
  let K := fun (l z : Phase d) => plane l z * b h (z + offset h l)
  have hk : Continuous (Function.uncurry K) := by
    have hc := (hb.1 h).continuous
    unfold Function.uncurry K plane WeylOscillation.phaseDot dot offset Jt
    fun_prop
  obtain ⟨M,hM⟩ := hb.2 0
  simp only [norm_iteratedFDeriv_zero] at hM
  have bound (l z) : ‖K l z‖ ≤ M := by
    unfold K
    rw [norm_mul,planeNorm,one_mul]
    exact hM _ _
  change inner ℂ (embed d v) (boundedWeyl h (a h) (boundedWeyl h (b h) (embed d u))) = _
  rw [opExpansion ha h ca,funext (rawExpansion ha hb h ca cb),
    superpose h (invert (ha.1 h) ca).1 K hk M bound]
  apply integral_congr_ae
  filter_upwards with l
  exact congrArg (spectrum (a h) l * ·) (shiftedPair hb h cb u v l).symm

theorem composition : Expected.composition := composition_of_compact compactIdentity

end JointExpansions.AN19.WeylIdentity
