import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveStepBandEstimate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZSieveStepBandEstimate

noncomputable section

open scoped BigOperators ContDiff
open Classical SieveKernelSpec SieveNormSpec SeparationSpec SieveStepBandEstimateSpec

local notation "bandLogWindow" => SieveStepBandEstimateSpec.logWindow

open private quadratic_sq_on_unit entry_zero_of_common_prime unit_of_coprime ideal_odd
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
open private quadratic_num_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic
open private mobius_eq_factors from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private idealMul idealNorm_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private q_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel

@[simp] theorem rowProduct_val (a b : NonzeroIdeal) :
    (rowProduct a b).val = a.val * b.val := by
  unfold rowProduct
  have h : a.val * b.val ≠ ⊥ := mul_ne_zero a.property b.property
  rw [dite_eq_left h]

private theorem q_rowProduct (a b : NonzeroIdeal) :
    q (rowProduct a b).val = q a.val * q b.val := by
  have h : rowProduct a b = idealMul (a, b) := Subtype.ext (rowProduct_val a b)
  rw [h]
  change (idealNorm (idealMul (a, b)) : ℝ) = (idealNorm a : ℝ) * (idealNorm b : ℝ)
  exact_mod_cast idealNorm_mul (a, b)

private theorem q_ge_one (a : NonzeroIdeal) : 1 ≤ q a.val := by
  change (1 : ℝ) ≤ (idealNorm a : ℝ)
  exact_mod_cast ZCount.ideal_norm_pos a

theorem norm_quadratic_le_one
    {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) {I m : NonzeroIdeal} (hI : IsGood S I.val) :
    ‖quadraticSymbol I (normalizedGenerator m)‖ ≤ 1 := by
  by_cases h : I.val ⊔ m.val = ⊤
  · have hsq := quadratic_sq_on_unit hs hI (normalizedGenerator m) (unit_of_coprime h)
    rcases eq_or_eq_neg_of_sq_eq_sq _ (1 : ℂ) (hsq.trans (one_pow _).symm) with h₁ | h₁
    all_goals simp [h₁]
  · simp [entry_zero_of_common_prime hs hI h]


/-- The two contributions from the induction bound, before summing the
dyadic row bands of the dual kernel. The same inequality can be multiplied
by any nonnegative rapid-decay factor for the unretained bands. -/
theorem dual_band_cost {M N' E T A β : ℝ} (hM : 0 < M) (hN' : 0 < N')
    (hE : 1 ≤ E) (hT : 1 ≤ T) (hA : 0 < A) :
    (M / (E * N') * min 1 (Real.sqrt (N' ^ 2 * E / (M * T * A)))) *
      (N' + A ^ β) ≤ M + Real.sqrt M * A ^ (β - 1 / 2) := by
  have hE0 : 0 < E := by linarith
  have hT0 : 0 < T := by linarith
  have hleft : (M / (E * N') * min 1 (Real.sqrt (N' ^ 2 * E / (M * T * A)))) *
      N' ≤ M := by
    calc
      _ ≤ M / (E * N') * 1 * N' := by gcongr; exact min_le_left ..
      _ = M / E := by field_simp
      _ ≤ M := div_le_self hM.le hE
  have hright : (M / (E * N') * min 1 (Real.sqrt (N' ^ 2 * E / (M * T * A)))) *
      A ^ β ≤ Real.sqrt M * A ^ (β - 1 / 2) := by
    have hfactor : M / (E * N') * Real.sqrt (N' ^ 2 * E / (M * T * A)) =
        Real.sqrt M / (Real.sqrt (E * T) * Real.sqrt A) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg N'),
        Real.sqrt_sq hN'.le, Real.sqrt_mul (by positivity : 0 ≤ M * T),
        Real.sqrt_mul hM.le, Real.sqrt_mul hE0.le]
      field_simp
      nlinarith only [Real.sq_sqrt hM.le, Real.sq_sqrt hE0.le]
    have hET : 1 ≤ Real.sqrt (E * T) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      exact hT.trans (le_mul_of_one_le_left (by positivity : 0 ≤ T) hE)
    calc
      _ ≤ (M / (E * N') * Real.sqrt (N' ^ 2 * E / (M * T * A))) * A ^ β := by
        gcongr
        exact min_le_right ..
      _ = Real.sqrt M / (Real.sqrt (E * T) * Real.sqrt A) * A ^ β := by rw [hfactor]
      _ ≤ Real.sqrt M / Real.sqrt A * A ^ β := by
        gcongr
        exact le_mul_of_one_le_left (Real.sqrt_nonneg A) hET
      _ = _ := by rw [Real.rpow_sub hA, ← Real.sqrt_eq_rpow]; ring
  rw [mul_add]
  exact add_le_add hleft hright

theorem direct_band_cost {M N' A K β : ℝ} (hN' : N' ≤ M)
    (hA : 0 < A) (hAK : A ≤ K) (hKM : K ≤ M) (hβ : (1 / 2 : ℝ) ≤ β) :
    N' + A ^ β ≤ M + Real.sqrt M * K ^ (β - 1 / 2) := by
  apply add_le_add hN'
  calc
    A ^ β = Real.sqrt A * A ^ (β - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA]
      congr 1
      ring
    _ ≤ Real.sqrt M * K ^ (β - 1 / 2) :=
      mul_le_mul (Real.sqrt_le_sqrt (hAK.trans hKM))
        (Real.rpow_le_rpow hA.le hAK (sub_nonneg.mpr hβ))
        (Real.rpow_nonneg hA.le _) (Real.sqrt_nonneg _)

theorem retained_dual_band_cost {M N' E T A K β : ℝ} (hM : 0 < M) (hN' : 0 < N')
    (hE : 1 ≤ E) (hT : 1 ≤ T) (hA : 0 < A) (hAK : A ≤ K) (hβ : (1 / 2 : ℝ) ≤ β) :
    (M / (E * N') * min 1 (Real.sqrt (N' ^ 2 * E / (M * T * A)))) *
      (N' + A ^ β) ≤ M + Real.sqrt M * K ^ (β - 1 / 2) := by
  apply (dual_band_cost hM hN' hE hT hA).trans
  exact add_le_add (le_refl M) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hA.le hAK (sub_nonneg.mpr hβ)) (Real.sqrt_nonneg M))

/-- Radial decay with bounded scale and bounded squared scale times `A/K`. -/
private theorem raw_radial_decay_bounded (hRadial : radialSumStatement) (W : ℝ → ℝ) (hW : IsWeight W)
    (H : ℝ) (hH : 1 ≤ H) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (u x : ℝ), 0 ≤ x →
      Real.exp u ≤ H → (Real.exp u) ^ 2 * x ≤ H →
      ‖iteratedDeriv k (fun v => radialSum (dualWeight W) (Real.exp v)) u‖ ≤
        C * min 1 (Real.exp u) / (1 + x) ^ 4 := by
  let f := fun v => radialSum (dualWeight W) (Real.exp v)
  obtain ⟨_, hcont, _, hsmall⟩ := hRadial W hW (dualWeight W) (Or.inr rfl)
  obtain ⟨c, hc, hs⟩ := hsmall k 9 (by norm_num)
  have hc' : Continuous (fun u => ‖iteratedDeriv k f u‖) :=
    (hcont.continuous_iteratedDeriv k (by simp)).norm
  have hlog : 0 ≤ Real.log H := Real.log_nonneg hH
  obtain ⟨u₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hlog) hc'.continuousOn
  let D := max c ‖iteratedDeriv k f u₀‖
  have hD : 0 < D := hc.trans_le (le_max_left ..)
  refine ⟨D * (1 + H) ^ 4, by positivity, ?_⟩
  intro u x hx hu hux
  let Z := Real.exp u
  have hZ : 0 < Z := Real.exp_pos _
  have hx' : 0 < (1 + x) ^ 4 := by positivity
  apply (le_div_iff₀ hx').2
  by_cases h : u < 0
  · have hZ1 : Z ≤ 1 := Real.exp_le_one_iff.mpr h.le
    have hZ2 : Z ^ 2 ≤ 1 := by nlinarith
    have hs' : ‖iteratedDeriv k f u‖ ≤ c * Z ^ 9 := by
      simpa only [f, Z, show (9 : ℝ) * u = (9 : ℕ) * u by norm_num, Real.exp_nat_mul] using hs u h
    rw [min_eq_right hZ1]
    calc
      _ ≤ (c * Z ^ 9) * (1 + x) ^ 4 :=
        mul_le_mul_of_nonneg_right hs' hx'.le
      _ = c * Z * (Z ^ 2 * (1 + x)) ^ 4 := by ring
      _ ≤ D * Z * (1 + H) ^ 4 := by
        gcongr
        · exact le_max_left ..
        · change Z ^ 2 * x ≤ H at hux
          nlinarith
      _ = _ := by ring
  · have hZ1 : 1 ≤ Z := Real.one_le_exp_iff.mpr (le_of_not_gt h)
    have hx4 : x ≤ H := calc
      x ≤ Z ^ 2 * x := le_mul_of_one_le_left hx (by nlinarith)
      _ ≤ H := hux
    have hlogu : u ≤ Real.log H := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hH)).2 hu
    have hb : ‖iteratedDeriv k f u‖ ≤ D :=
      (hmax (show u ∈ Set.Icc 0 (Real.log H) from ⟨le_of_not_gt h, hlogu⟩)).trans
        (le_max_right ..)
    rw [min_eq_left hZ1, mul_one]
    exact mul_le_mul hb (pow_le_pow_left₀ (by positivity) (by linarith) 4) hx'.le hD.le

/-- Restricting the input and output bands preserves the squared norm bound. -/
private theorem restricted_matrix_rows {S : Set (Ideal Integer)} {A N' : ℝ}
    (hA : 1 ≤ A) (hN' : 1 ≤ N') (rows : Finset (Band S A))
    (cols : Finset (Band S N')) :
    MatrixRows rows cols entry (Real.sqrt (sieveBoundValue S A N')) := by
  classical
  let : Finite (Band S A) := ZSieveNorm.finite_band S A
  let : Finite (Band S N') := ZSieveNorm.finite_band S N'
  let := Fintype.ofFinite (Band S A)
  let := Fintype.ofFinite (Band S N')
  have hb : IsBound S A N' (sieveBoundValue S A N') :=
    (ZSieveNorm.least_bound S A N' hA hN').1
  refine ⟨Real.sqrt_nonneg _, fun z => ?_⟩
  let z₀ := fun n => if n ∈ cols then z n else 0
  have hz := hb.2 z₀
  simp only [outputMass, mass, finsum_eq_sum_of_fintype] at hz
  have hc (m : Band S A) : ∑ n, z₀ n * entry m n = ∑ n ∈ cols, entry m n * z n := by
    simp [z₀, ite_mul, mul_comm]
  have hm : ∑ n, ‖z₀ n‖ ^ 2 = ∑ n ∈ cols, ‖z n‖ ^ 2 := by
    simp [z₀, apply_ite (fun w : ℂ => ‖w‖ ^ 2)]
  simp_rw [hc, hm] at hz
  unfold rowNorm
  rw [← Real.sqrt_mul hb.1]
  apply Real.sqrt_le_sqrt
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ rows) (fun _ _ _ => sq_nonneg _)).trans hz

/-- Four-variable separation on one band, with both divisor sums inside the
kernel and a squared mass restricted to the common column set. -/
private theorem divisor_band_bound
    (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (F : Window V) (G : Window W)
    (hdim : Module.finrank ℝ V + Module.finrank ℝ W < 6) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : Set (Ideal Integer)} {A N' : ℝ}, 1 ≤ A → 1 ≤ N' →
      ∀ {δ η : Type} (rows : Finset (Band S A)) (cols : Finset (Band S N'))
        (divs : Band S N' → Finset δ) (divs' : Band S N' → Finset η)
        (z z' : Band S N' → ℂ)
        (w : Band S N' → δ → ℂ) (w' : Band S N' → η → ℂ)
        (x : Band S N' → δ → V) (y : Band S N' → η → W)
        (K : Band S A → Joint V W → ℂ) (U : ℝ) (τ : Band S N' → ℝ),
        0 ≤ U →
        (∀ i ∈ cols, ∀ d ∈ divs i, x i d ∈ F.core) →
        (∀ i ∈ cols, ∀ e ∈ divs' i, y i e ∈ G.core) →
        (∀ h ∈ rows, HasCjBound 6 (jointOuter F G) (K h) U) →
        (∀ i ∈ cols, divisorSum divs w i ≤ τ i ∧ divisorSum divs' w' i ≤ τ i ∧
          ‖z' i‖ ≤ ‖z i‖) →
        (∑ h ∈ rows, ‖∑ i ∈ cols, ∑ k ∈ cols, ∑ d ∈ divs i, ∑ e ∈ divs' k,
          (entry h i * z i * w i d) * (entry h k * z' k * w' k e) *
            K h (join (x i d) (y k e))‖) ≤
          C * U * sieveBoundValue S A N' * ∑ i ∈ cols, (‖z i‖ * τ i) ^ 2 := by
  obtain ⟨C, hC, hsep⟩ := Separation.divisor V W F G 6 hdim
  refine ⟨C, hC, ?_⟩
  intro S A N' hA hN' δ η rows cols divs divs' z z' w w' x y K U τ hU hx hy hK hτ
  let B := sieveBoundValue S A N'
  let H := ∑ i ∈ cols, (‖z i‖ * τ i) ^ 2
  have hB : 0 ≤ B := (ZSieveNorm.least_bound S A N' hA hN').1.1
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm := restricted_matrix_rows hA hN' rows cols
  have hn {ι : Type} (f : Band S N' → ℂ) (D : Band S N' → Finset ι)
      (w₀ : Band S N' → ι → ℂ) (hf : ∀ i ∈ cols, ‖f i‖ ≤ ‖z i‖)
      (hw : ∀ i ∈ cols, divisorSum D w₀ i ≤ τ i) :
      rowNorm cols (fun i => f i * (divisorSum D w₀ i : ℂ)) ≤ Real.sqrt H := by
    unfold rowNorm H
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i hi
    have hd : 0 ≤ divisorSum D w₀ i := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    gcongr
    · exact hf i hi
    · exact hw i hi
  apply (hsep rows cols cols divs divs' entry entry z z' w w' x y K U _ _
    hU hx hy hK hm hm).trans
  calc
    _ ≤ C * U * (Real.sqrt B * Real.sqrt H) *
          (Real.sqrt B * Real.sqrt H) := by
      have hn₁ := hn z divs w (fun _ _ => le_rfl) (fun i hi => (hτ i hi).1)
      have hn₂ := hn z' divs' w' (fun i hi => (hτ i hi).2.2) (fun i hi => (hτ i hi).2.1)
      have hr₂ : 0 ≤ rowNorm cols (fun i => z' i * (divisorSum divs' w' i : ℂ)) :=
        Real.sqrt_nonneg _
      change 0 ≤ B at hB
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn₁ (Real.sqrt_nonneg B))
          (mul_nonneg hC.le hU)
      · exact mul_le_mul_of_nonneg_left hn₂ (Real.sqrt_nonneg B)
      · exact mul_nonneg (Real.sqrt_nonneg B) hr₂
      · positivity
    _ = _ := by
      change C * U * (Real.sqrt B * Real.sqrt H) * (Real.sqrt B * Real.sqrt H) = C * U * B * H
      rw [show C * U * (Real.sqrt B * Real.sqrt H) * (Real.sqrt B * Real.sqrt H) =
        C * U * (Real.sqrt B * Real.sqrt B) * (Real.sqrt H * Real.sqrt H) by ring,
        Real.mul_self_sqrt hB, Real.mul_self_sqrt hH]


/-- Pull a one-variable logarithmic derivative estimate back to the
normalized log coordinates of the column and divisor variables. -/
private theorem norm_iteratedFDeriv_affine_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] ℝ) (a : ℝ) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => f (a + L y)) x‖ ≤
      ‖iteratedDeriv k f (a + L x)‖ * ‖L‖ ^ k := by
  let g := fun u : ℝ => f (a + u)
  have hg : ContDiff ℝ ∞ g :=
    hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ k (g ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg x (by simp : k ≤ (∞ : ℕ∞ω))]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k g (L x)) (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans_eq ?_
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- Bounds for all logarithmic derivatives up to order six give the
required joint bound on any outer window in the four log coordinates. -/
private theorem affine_log_hasCjBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] ℝ) (a : ℝ) (s : Set E)
    {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ x ∈ s, ∀ k ≤ (6 : ℕ), ‖iteratedDeriv k f (a + L x)‖ ≤ U) :
    HasCjBound 6 s (fun y => f (a + L y)) (U * (max 1 ‖L‖) ^ 6) := by
  have hcomp : ContDiff ℝ ∞ (fun y => f (a + L y)) :=
    hf.comp (contDiff_const.add L.contDiff)
  intro x hx
  refine ⟨(hcomp.of_le (by simp)).contDiffAt, fun k hk => ?_⟩
  apply (norm_iteratedFDeriv_affine_log hf L a x k).trans
  refine mul_le_mul (h x hx k hk) ?_ (by positivity) hU
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _).trans
    (pow_le_pow_right₀ (le_max_left ..) hk)

private theorem hasCjBound_six_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {s : Set E} {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h₁ : HasCjBound 6 s f U) (h₂ : HasCjBound 6 s g V) :
    HasCjBound 6 s (fun x => f x * g x) (64 * U * V) := by
  intro x hx
  refine ⟨(hf.mul hg).of_le (by simp) |>.contDiffAt, fun k hk => ?_⟩
  apply (norm_iteratedFDeriv_mul_le hf hg x (by simp : k ≤ (∞ : ℕ∞ω))).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * U * V := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left ((h₁ x hx).2 i (hi'.trans hk)) (by positivity))
        ((h₂ x hx).2 (k - i) ((Nat.sub_le ..).trans hk)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ k * U * V := by
      simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      have hk' : (2 : ℝ) ^ k ≤ 64 :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk).trans_eq (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hU) hV

private theorem sizeLogs_mem (b r : NonzeroIdeal) {N' R : ℝ}
    (hN : 0 < N') (hR : 0 < R)
    (hb : N' ≤ q b.val ∧ q b.val ≤ 2 * N') (hr : R ≤ q r.val ∧ q r.val ≤ 2 * R) :
    sizeLogs b r N' R ∈ (bandLogWindow).core := by
  have hlog (I : NonzeroIdeal) (L : ℝ) (hL : 0 < L)
      (h : L ≤ q I.val ∧ q I.val ≤ 2 * L) :
      Real.log (q I.val / L) ∈ Set.Icc 0 1 := by
    have hl : 1 ≤ q I.val / L := (le_div_iff₀ hL).2 (by simpa using h.1)
    have hu : q I.val / L ≤ 2 := (div_le_iff₀ hL).2 h.2
    refine ⟨Real.log_nonneg hl, ?_⟩
    have ht := Real.log_le_log (div_pos (q_pos I) hL) hu
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hlog b N' hN hb, hlog r R hR hr⟩

private theorem logWindow_coords {x : LogPair}
    (hx : x ∈ SeparationSpec.jointOuter bandLogWindow bandLogWindow) :
    (WithLp.ofLp x.fst).1 ∈ Set.Ioo (-1 : ℝ) 2 ∧
    (WithLp.ofLp x.fst).2 ∈ Set.Ioo (-1 : ℝ) 2 ∧
    (WithLp.ofLp x.snd).1 ∈ Set.Ioo (-1 : ℝ) 2 ∧
    (WithLp.ofLp x.snd).2 ∈ Set.Ioo (-1 : ℝ) 2 := by
  exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩

private theorem logWindow_shifts {x : LogPair}
    (hx : x ∈ SeparationSpec.jointOuter bandLogWindow bandLogWindow) :
    directLog x ≤ 3 ∧ dualLog x ≤ 4 ∧ -(1 / 2 : ℝ) * columnLog x ≤ 1 := by
  obtain ⟨h1,h2,h3,h4⟩ := logWindow_coords hx
  have hc : columnLog x = (WithLp.ofLp x.fst).1 + (WithLp.ofLp x.snd).1 := rfl
  have hr : divisorLog x = (WithLp.ofLp x.fst).2 + (WithLp.ofLp x.snd).2 := rfl
  have hd : directLog x = -divisorLog x := rfl
  have hu : dualLog x = (1 / 2 : ℝ) * columnLog x - divisorLog x := rfl
  rw [hd, hu, hc, hr]
  constructor
  · linarith [h2.1, h4.1]
  · exact ⟨by linarith [h1.2, h2.1, h3.2, h4.1], by linarith [h1.1, h3.1]⟩

private theorem bound_six_log_derivatives {f : ℝ → ℂ} {w : ℝ → ℝ} {s : Set ℝ}
    (hw : ∀ u ∈ s, 0 ≤ w u)
    (hf : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ u ∈ s, ‖iteratedDeriv k f u‖ ≤ C * w u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ 6 → ∀ u ∈ s, ‖iteratedDeriv k f u‖ ≤ C * w u := by
  choose c hc h using hf
  let C := 1 + ∑ k ∈ Finset.range 7, c k
  refine ⟨C, by
    have : 0 ≤ ∑ k ∈ Finset.range 7, c k := Finset.sum_nonneg (fun k _ => (hc k).le)
    dsimp only [C]
    linarith, ?_⟩
  intro k hk u hu
  have hC : c k ≤ C := by
    apply (Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_range.mpr (by omega : k < 7))).trans
    dsimp only [C]
    linarith
  exact (h k u hu).trans (mul_le_mul_of_nonneg_right hC (hw u hu))

private theorem min_one_mul_le {x c : ℝ} (hc : 1 ≤ c) (_hx : 0 ≤ x) :
    min 1 (c * x) ≤ c * min 1 x := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    exact min_le_right .. 
  · rw [min_eq_left h, mul_one]
    exact (min_le_left ..).trans hc

private theorem log_affine_scale_bound {L : LogPair →L[ℝ] ℝ} {x : LogPair} {Z D : ℝ}
    (hZ : 0 < Z) (h : L x ≤ D) :
    Real.exp (Real.log Z + L x) ≤ Real.exp D * Z := by
  rw [Real.exp_add, Real.exp_log hZ, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hZ.le

local notation "radialError" => (fun U Z => radialSum U Z - radialMain U Z)

private theorem radialRemainder_contDiff (hRadial : radialSumStatement)
    (W : ℝ → ℝ) (hW : IsWeight W) (U : ℝ → ℂ)
    (hU : U = (fun x => (W x : ℂ)) ∨ U = dualWeight W) :
    ContDiff ℝ ∞ (fun u => radialError U (Real.exp u)) := by
  have hmain : ContDiff ℝ ∞ fun u => radialMain U (Real.exp u) := by
    unfold radialMain
    fun_prop
  exact (hRadial W hW U hU).2.1.sub hmain

/-- The radial error on the whole outer window has a uniform derivative bound
at the central scale. Applies to the direct and the retained dual errors. -/
private theorem radialRemainder_log_bound (hRadial : radialSumStatement)
    (W : ℝ → ℝ) (hW : IsWeight W) (U : ℝ → ℂ)
    (hU : U = (fun x => (W x : ℂ)) ∨ U = dualWeight W)
    (L : LogPair →L[ℝ] ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hL : ∀ x ∈ SeparationSpec.jointOuter bandLogWindow bandLogWindow, L x ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z > 0,
      HasCjBound 6 (SeparationSpec.jointOuter bandLogWindow bandLogWindow)
        (fun x => radialError U (Real.exp (Real.log Z + L x))) (C * min 1 Z) := by
  let f := fun u => radialError U (Real.exp u)
  have hf : ContDiff ℝ ∞ f := radialRemainder_contDiff hRadial W hW U hU
  obtain ⟨C, hC, hb⟩ := bound_six_log_derivatives (f := f) (s := Set.univ)
    (w := fun u => min 1 (Real.exp u)) (fun _ _ => by positivity) (by
      intro k
      obtain ⟨c, hc, h⟩ := (hRadial W hW U hU).2.2.1 k
      exact ⟨c, hc, fun u _ => h u⟩)
  let R := (max 1 ‖L‖) ^ 6
  refine ⟨C * Real.exp D * R, by
    have : 0 < max 1 ‖L‖ := zero_lt_one.trans_le (le_max_left ..)
    positivity, ?_⟩
  intro Z hZ
  have hz : 0 ≤ C * Real.exp D * min 1 Z := by positivity
  have hbd (x : LogPair) (hx : x ∈ SeparationSpec.jointOuter bandLogWindow bandLogWindow) (k : ℕ)
      (hk : k ≤ 6) :
      ‖iteratedDeriv k f (Real.log Z + L x)‖ ≤ C * Real.exp D * min 1 Z := by
    refine (hb k hk _ (Set.mem_univ _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact (min_le_min_left _ (log_affine_scale_bound hZ (hL x hx))).trans
      (min_one_mul_le (Real.one_le_exp_iff.mpr hD) hZ.le)
  have hbound := affine_log_hasCjBound hf L (Real.log Z) _ hz hbd
  have he : (C * Real.exp D * min 1 Z) * R = (C * Real.exp D * R) * min 1 Z := by ring
  rw [← he]
  exact hbound

/-- Transfer raw radial decay to the entire logarithmic window. -/
private theorem dualTail_log_bound (hRadial : radialSumStatement)
    (W : ℝ → ℝ) (hW : IsWeight W) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z x : ℝ, 0 < Z → 0 ≤ x → Z ≤ 2 → Z ^ 2 * x ≤ 4 →
      HasCjBound 6 (SeparationSpec.jointOuter bandLogWindow bandLogWindow)
        (fun y => radialSum (dualWeight W) (Real.exp (Real.log Z + dualLog y)))
        (C * min 1 Z / (1 + x) ^ 4) := by
  let B := Real.exp 4
  have hB : 1 ≤ B := Real.one_le_exp_iff.mpr (by norm_num)
  let H := 4 * B ^ 2
  have hH : 1 ≤ H := by
    have hh : 1 ≤ B ^ 2 := one_le_pow₀ hB
    dsimp only [H]
    linarith
  let f := fun u => radialSum (dualWeight W) (Real.exp u)
  have hf : ContDiff ℝ ∞ f := (hRadial W hW _ (Or.inr rfl)).2.1
  choose c hc hb using fun k => raw_radial_decay_bounded hRadial W hW H hH k
  let C := 1 + ∑ k ∈ Finset.range 7, c k
  have hC : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range 7, c k := Finset.sum_nonneg (fun k _ => (hc k).le)
    dsimp only [C]; linarith
  let R := (max 1 ‖dualLog‖) ^ 6
  refine ⟨C * B * R, by
    have := zero_lt_one.trans_le hB
    have : 0 < max 1 ‖dualLog‖ := zero_lt_one.trans_le (le_max_left ..)
    positivity, ?_⟩
  intro Z x hZ hx hZ2 hx4
  have hbd (y : LogPair) (hy : y ∈ SeparationSpec.jointOuter bandLogWindow bandLogWindow) (k : ℕ)
      (hk : k ≤ 6) :
      ‖iteratedDeriv k f (Real.log Z + dualLog y)‖ ≤ (C * B * min 1 Z) / (1 + x) ^ 4 := by
    let u := Real.log Z + dualLog y
    have hsc : Real.exp u ≤ B * Z := log_affine_scale_bound hZ (logWindow_shifts hy).2.1
    have hsc₁ : Real.exp u ≤ H := by
      have h1 := mul_le_mul_of_nonneg_left hZ2 (zero_le_one.trans hB)
      have h2 := mul_le_mul_of_nonneg_left hB (zero_le_one.trans hB)
      dsimp only [H]
      nlinarith
    have hsc₂ : Real.exp u ^ 2 * x ≤ H := by
      calc
        _ ≤ (B * Z) ^ 2 * x :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hsc _) hx
        _ = B ^ 2 * (Z ^ 2 * x) := by ring
        _ ≤ H := by
          change _ ≤ 4 * B ^ 2
          rw [mul_comm (4 : ℝ)]
          exact mul_le_mul_of_nonneg_left hx4 (sq_nonneg _)
    have hCk : c k ≤ C := by
      apply (Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_range.mpr (by omega : k < 7))).trans
      dsimp only [C]; linarith
    have hsc' := (min_le_min_left 1 hsc).trans (min_one_mul_le hB hZ.le)
    refine (hb k u x hx hsc₁ hsc₂).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul hCk hsc' (by positivity) hC.le
  have ht : 0 ≤ (C * B * min 1 Z) / (1 + x) ^ 4 := by
    have := zero_le_one.trans hB
    positivity
  have he : (C * B * min 1 Z) / (1 + x) ^ 4 * R =
      (C * B * R) * min 1 Z / (1 + x) ^ 4 := by ring
  rw [← he]
  exact affine_log_hasCjBound hf dualLog (Real.log Z) _ ht hbd

private theorem logWindow_dim :
    Module.finrank ℝ LogSide + Module.finrank ℝ LogSide < 6 := by
  have he := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearEquiv.finrank_eq
  rw [he, Module.finrank_prod, Module.finrank_self]
  norm_num

private theorem logWindow_uniform_smooth {f : LogPair → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 < C ∧ HasCjBound 6 (SeparationSpec.jointOuter bandLogWindow bandLogWindow) f C := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let A : Set LogSide := e ⁻¹' (Set.Icc (-1) 2 ×ˢ Set.Icc (-1) 2)
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ LogSide LogSide
  let K : Set LogPair := E ⁻¹' (A ×ˢ A)
  have hA : IsCompact A := e.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have hK : IsCompact K := E.toHomeomorph.isCompact_preimage.mpr (hA.prod hA)
  have hsub : SeparationSpec.jointOuter bandLogWindow bandLogWindow ⊆ K := by
    intro x hx
    obtain ⟨h1,h2,h3,h4⟩ := logWindow_coords hx
    exact ⟨⟨⟨h1.1.le,h1.2.le⟩, ⟨h2.1.le,h2.2.le⟩⟩,
      ⟨⟨h3.1.le,h3.2.le⟩, ⟨h4.1.le,h4.2.le⟩⟩⟩
  have hk (k : ℕ) : ∃ c : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ c := by
    obtain ⟨c,h⟩ := hK.bddAbove_image
      (f := fun x => ‖iteratedFDeriv ℝ k f x‖)
      (hf.continuous_iteratedFDeriv (by simp) |>.norm.continuousOn)
    exact ⟨c, fun x hx => h ⟨x,hx,rfl⟩⟩
  choose c hc using hk
  let C := 1 + ∑ k ∈ Finset.range 7, |c k|
  have hC : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range 7, |c k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [C]; linarith
  refine ⟨C, hC, fun x hx => ⟨(hf.of_le (by simp)).contDiffAt, fun k hk' => ?_⟩⟩
  have he : |c k| ≤ ∑ j ∈ Finset.range 7, |c j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_range.mpr (by omega : k < 7))
  exact (hc k x (hsub hx)).trans ((le_abs_self _).trans (he.trans (by dsimp only [C]; linarith)))

/-- Logarithmic derivative bounds, including the dual prefactor, on the open window. -/
theorem logKernel_bounds : logKernelBoundsStatement := by
  intro W hW
  have hRadial := ZSieveKernel.radialSum
  obtain ⟨C₁, h₁, hb₁⟩ := radialRemainder_log_bound hRadial W hW (fun t => (W t : ℂ))
    (Or.inl rfl) directLog (D := 3) (by norm_num) (fun _ hx => (logWindow_shifts hx).1)
  obtain ⟨C₂, h₂, hb₂⟩ := radialRemainder_log_bound hRadial W hW (dualWeight W) (Or.inr rfl)
    dualLog (D := 4) (by norm_num) (fun _ hx => (logWindow_shifts hx).2.1)
  obtain ⟨C₃, h₃, hb₃⟩ := dualTail_log_bound hRadial W hW
  have hp : ContDiff ℝ ∞ dualPrefactor :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul columnLog.contDiff))
  obtain ⟨D, hD, hDp⟩ := logWindow_uniform_smooth hp
  unfold directLogKernel retainedLogKernel rawLogKernel
  refine ⟨C₁, 64 * D * C₂, 64 * D * C₃, h₁, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro Z hZ x hx
    have h := hb₁ Z hZ x hx
    exact ⟨h.1, fun k hk => (h.2 k hk).trans (mul_le_of_le_one_right h₁.le (min_le_left ..))⟩
  · intro Z hZ
    have hz : ContDiff ℝ ∞ (fun x => radialError (dualWeight W) (Real.exp (Real.log Z + dualLog x))) :=
      (radialRemainder_contDiff hRadial W hW _ (Or.inr rfl)).comp (contDiff_const.add dualLog.contDiff)
    rw [mul_assoc (64 * D)]
    exact hasCjBound_six_mul hp hz hD.le (by positivity) hDp (hb₂ Z hZ)
  · intro Z x hZ hx hZ2 hZ4
    have hz : ContDiff ℝ ∞ (fun x => radialSum (dualWeight W) (Real.exp (Real.log Z + dualLog x))) :=
      ((hRadial W hW _ (Or.inr rfl)).2.1).comp (contDiff_const.add dualLog.contDiff)
    have he : (64 * D * C₃) * min 1 Z / (1 + x) ^ 4 =
        64 * D * (C₃ * min 1 Z / (1 + x) ^ 4) := by ring
    rw [he]
    exact hasCjBound_six_mul hp hz hD.le (by positivity) hDp (hb₃ Z x hZ hx hZ2 hZ4)

private theorem exp_half_log (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.exp ((1 / 2 : ℝ) * (Real.log x + Real.log y)) = Real.sqrt (x * y) := by
  rw [show (1 / 2 : ℝ) * (Real.log x + Real.log y) = (Real.log x + Real.log y) / 2 by ring,
    Real.exp_half, Real.exp_add, Real.exp_log hx, Real.exp_log hy]

private theorem directLog_scale (b c r s : NonzeroIdeal) {Z N' R T : ℝ}
    (hZ : 0 < Z) (hR : 0 < R) (hT : 0 < T) :
    Real.exp (Real.log Z + directLog (SeparationSpec.join (sizeLogs b r N' R) (sizeLogs c s N' T))) =
      Z / (q r.val / R * (q s.val / T)) := by
  change Real.exp (Real.log Z + -(Real.log (q r.val / R) + Real.log (q s.val / T))) = _
  rw [Real.exp_add, Real.exp_log hZ, Real.exp_neg, Real.exp_add,
    Real.exp_log (div_pos (q_pos r) hR), Real.exp_log (div_pos (q_pos s) hT)]
  rfl

private theorem dualLog_scale (b c r s : NonzeroIdeal) {Z N' R T : ℝ}
    (hZ : 0 < Z) (hN : 0 < N') (hR : 0 < R) (hT : 0 < T) :
    Real.exp (Real.log Z + dualLog (SeparationSpec.join (sizeLogs b r N' R) (sizeLogs c s N' T))) =
      Z * (Real.sqrt (q b.val * q c.val) / N') / (q r.val / R * (q s.val / T)) := by
  change Real.exp (Real.log Z + ((1 / 2 : ℝ) * (Real.log (q b.val / N') +
    Real.log (q c.val / N')) - (Real.log (q r.val / R) + Real.log (q s.val / T)))) = _
  rw [Real.exp_add, Real.exp_log hZ, Real.exp_sub, exp_half_log _ _ (div_pos (q_pos b) hN)
    (div_pos (q_pos c) hN), Real.exp_add, Real.exp_log (div_pos (q_pos r) hR),
    Real.exp_log (div_pos (q_pos s) hT)]
  rw [show q b.val / N' * (q c.val / N') = (q b.val * q c.val) / N' ^ 2 by ring,
    Real.sqrt_div (mul_nonneg (q_pos b).le (q_pos c).le), Real.sqrt_sq hN.le]
  ring

private theorem dualPrefactor_sizeLogs (b c r s : NonzeroIdeal) {N' R T : ℝ} (hN : 0 < N') :
    dualPrefactor (SeparationSpec.join (sizeLogs b r N' R) (sizeLogs c s N' T)) =
      ((N' / Real.sqrt (q b.val * q c.val) : ℝ) : ℂ) := by
  unfold dualPrefactor
  congr 1
  change Real.exp (-(1 / 2 : ℝ) * (Real.log (q b.val / N') + Real.log (q c.val / N'))) = _
  rw [neg_mul, Real.exp_neg, exp_half_log _ _ (div_pos (q_pos b) hN) (div_pos (q_pos c) hN)]
  rw [show q b.val / N' * (q c.val / N') = (q b.val * q c.val) / N' ^ 2 by ring,
    Real.sqrt_div (mul_nonneg (q_pos b).le (q_pos c).le), Real.sqrt_sq hN.le, inv_div]

private theorem norm_mobius (r : NonzeroIdeal) : ‖(idealMobius r : ℂ)‖ ≤ 1 := by
  rw [mobius_eq_factors]
  split_ifs
  · simp
  · simp


private theorem logBand_induction
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {β : ℝ} (hInd : EpsilonBound
      (fun X : Set.Ici (1 : ℝ) × Set.Ici (1 : ℝ) => 2 * X.1.val * X.2.val)
      (fun X => sieveBoundValue S X.1.val X.2.val)
      (fun X => X.1.val + X.2.val ^ β))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A N' R T U : ℝ},
      1 ≤ A → 1 ≤ N' → 0 < R → 0 < T → 0 ≤ U →
      ∀ (rows : Finset (Band S A)) (cols : Finset (Band S N'))
        (D₁ : DivisorBand (S := S) (N' := N') R) (D₂ : DivisorBand (S := S) (N' := N') T)
        (z z' : Band S N' → ℂ) (F : Band S A → LogPair → ℂ),
        (∀ i ∈ cols, ‖z' i‖ ≤ ‖z i‖) →
        (∀ h ∈ rows, HasCjBound 6 (jointOuter bandLogWindow bandLogWindow) (F h) U) →
        (∑ h ∈ rows, ‖∑ i ∈ cols, ∑ j ∈ cols,
          ∑ r ∈ D₁.family i, ∑ s ∈ D₂.family j,
            (entry h i * z i * (idealMobius r : ℂ)) *
              (entry h j * z' j * (idealMobius s : ℂ)) *
              F h (SeparationSpec.join (sizeLogs i.val r N' R) (sizeLogs j.val s N' T))‖) ≤
          C * U * (2 * A * N') ^ ε * (N' + A ^ β) *
            ∑ i ∈ cols, (‖z i‖ * (idealDivisorCount i.val : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hsep⟩ := divisor_band_bound LogSide LogSide bandLogWindow bandLogWindow logWindow_dim
  obtain ⟨C₀, hC₀, hrec⟩ := ZSieveNorm.symmetry moduli S hs
  obtain ⟨C₁, hC₁, hind⟩ := hInd.2 ε hε
  refine ⟨C * C₀ * C₁, by positivity, ?_⟩
  intro A N' R T U hA hN hR hT hU rows cols D₁ D₂ z z' F hz hF
  have hn : 0 < N' := lt_of_lt_of_le zero_lt_one hN
  have hsample {x : ℝ} (D : DivisorBand (S := S) (N' := N') x)
      (i : Band S N') (hx : 0 < x) (r : NonzeroIdeal)
      (hr : r ∈ D.family i) : sizeLogs i.val r N' x ∈ (bandLogWindow).core :=
    sizeLogs_mem i.val r hn hx
      ⟨i.property.2.2.1, i.property.2.2.2.le⟩
      ⟨(D.norms i r hr).1, (D.norms i r hr).2.le⟩
  have hdiv {x : ℝ} (D : DivisorBand (S := S) (N' := N') x) (i : Band S N') :
      divisorSum D.family (fun _ r => (idealMobius r : ℂ)) i ≤ (idealDivisorCount i.val : ℝ) := by
    refine (Separation.divisorSum_le_card _ _ i (fun r _ => norm_mobius r)).trans ?_
    exact_mod_cast D.card_le i
  apply (hsep hA hN rows cols
    D₁.family D₂.family z z'
    (fun _ r => (idealMobius r : ℂ)) (fun _ s => (idealMobius s : ℂ))
    (fun i r => sizeLogs i.val r N' R) (fun j s => sizeLogs j.val s N' T)
    F U (fun i => (idealDivisorCount i.val : ℝ)) hU
    (fun i _ r hr => hsample D₁ i hR r hr) (fun j _ s hmem => hsample D₂ j hT s hmem) hF
    (fun i hi => ⟨hdiv D₁ i, hdiv D₂ i, hz i hi⟩)).trans
  let X : Set.Ici (1 : ℝ) × Set.Ici (1 : ℝ) := ⟨⟨N', hN⟩, ⟨A,hA⟩⟩
  have hD : 2 ≤ 2 * N' * A := by nlinarith
  have hh := (hrec A N' hA hN).trans
    (mul_le_mul_of_nonneg_left (hind X hD) hC₀.le)
  change sieveBoundValue S A N' ≤ C₀ * (C₁ * (2 * N' * A) ^ ε * (N' + A ^ β)) at hh
  rw [show 2 * N' * A = 2 * A * N' by ring] at hh
  have hm : 0 ≤ ∑ i ∈ cols, (‖z i‖ * (idealDivisorCount i.val : ℝ)) ^ 2 := by positivity
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (mul_nonneg hC.le hU)) hm
  refine he.trans_eq ?_
  ring

theorem twistedLogBand_induction : twistedLogBandStatement := by
  intro moduli S hs β hInd ε hε
  obtain ⟨C,hC,hh⟩ := logBand_induction hs hInd ε hε
  refine ⟨C,hC,?_⟩
  intro A N' R T U hA hN hR hT hU a rows cols D₁ D₂ z z' F hz hF
  let w := fun i : Band S N' => quadraticSymbol i.val (normalizedGenerator a)
  let zw := fun i => z i * w i
  let zw' := fun i => z' i * w i
  have hzw (i : Band S N') (hi : i ∈ cols) : ‖zw' i‖ ≤ ‖zw i‖ := by
    dsimp only [zw, zw']
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (hz i hi) (norm_nonneg _)
  have hww (i : Band S N') : ‖zw i‖ ≤ ‖z i‖ := by
    simp only [zw, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_quadratic_le_one hs i.property.1)
  have he := hh hA hN hR hT hU rows cols D₁ D₂ zw zw' F hzw hF
  have hpair (i j : Band S N') (h : Band S A) :
      pairCharacter i.val j.val (rowProduct a h.val) = (w i * entry h i) * (w j * entry h j) := by
    unfold pairCharacter w entry
    rw [Eis.normalized_generator_mul a h.val _ (rowProduct_val a h.val),
      quadratic_num_mul i.val (ideal_odd hs i.property.1),
      quadratic_num_mul j.val (ideal_odd hs j.property.1)]
  unfold bandSum divisorMass
  simp_rw [hpair]
  refine le_trans ?_ (he.trans ?_)
  · apply Finset.sum_le_sum
    intro h _
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [zw, zw']
    ring
  · gcongr
    exact hww _

private theorem directCenteredScale_pos {M R T : ℝ} (hM : 0 < M) (hR : 0 < R) (hT : 0 < T)
    (a v : NonzeroIdeal) : 0 < directCenteredScale M a v R T :=
  div_pos (Real.sqrt_pos.2 (div_pos hM (q_pos a))) (mul_pos (mul_pos (q_pos v) hR) hT)

private theorem dualCenteredScale_pos {M N' R T : ℝ}
    (hM : 0 < M) (hN : 0 < N') (hR : 0 < R) (hT : 0 < T) (a e : NonzeroIdeal) :
    0 < dualCenteredScale M N' a e R T :=
  div_pos (Real.sqrt_pos.2 (div_pos (div_pos (mul_pos (sq_pos_of_pos hN) (q_pos e)) hM)
    (q_pos a))) (mul_pos hR hT)

private theorem directCenteredScale_eval {M N' R T : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hT : 0 < T) (a v b c r s : NonzeroIdeal) :
    Real.exp (Real.log (directCenteredScale M a v R T) +
      directLog (SeparationSpec.join (sizeLogs b r N' R) (sizeLogs c s N' T))) =
      Real.sqrt (M / q a.val) / (q r.val * q s.val * q v.val) := by
  rw [directLog_scale b c r s (directCenteredScale_pos hM hR hT a v) hR hT, directCenteredScale]
  field_simp [hR.ne', hT.ne', (q_pos v).ne', (q_pos r).ne', (q_pos s).ne']

private theorem dualCenteredScale_eval {M N' R T : ℝ}
    (hM : 0 < M) (hN : 0 < N') (hR : 0 < R) (hT : 0 < T) (a e b c r s : NonzeroIdeal) :
    Real.exp (Real.log (dualCenteredScale M N' a e R T) +
      dualLog (SeparationSpec.join (sizeLogs b r N' R) (sizeLogs c s N' T))) =
      Real.sqrt (dualScale M b c e / q a.val) / (q r.val * q s.val) := by
  rw [dualLog_scale b c r s (dualCenteredScale_pos hM hN hR hT a e) hN hR hT, dualCenteredScale]
  have hprod : Real.sqrt (N' ^ 2 * q e.val / M / q a.val) *
      (Real.sqrt (q b.val * q c.val) / N') = Real.sqrt (dualScale M b c e / q a.val) := by
    have hqc := q_pos c
    have hqb := q_pos b
    have hqe := q_pos e
    have hqa := q_pos a
    unfold dualScale
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp [hN.ne', hM.ne', hqa.ne']
  rw [← hprod]
  field_simp [hR.ne', hT.ne', hN.ne', (q_pos r).ne', (q_pos s).ne']

/-- The central dual scale satisfies the two conditions for the uniform
raw-tail estimate whenever the dual squarefree part is unretained. -/
private theorem dual_tail_center_constraints {M N K E Q A R T : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hK : 0 < K) (hE : 1 ≤ E)
    (hA : 0 ≤ A) (hAQ : A ≤ Q) (hQ : K / E < Q) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hJ : N ^ 2 * E / M ≤ 4 * K / E) :
    let Z := Real.sqrt (N ^ 2 * E / M / Q) / (R * T)
    Z ≤ 2 ∧ Z ^ 2 * (A / K) ≤ 4 := by
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hQ0 : 0 < Q := (div_pos hK hE0).trans hQ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  let J := N ^ 2 * E / M
  let B := Real.sqrt (J / Q)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBs : B ^ 2 = J / Q := Real.sq_sqrt (by positivity)
  have hRT : 1 ≤ R * T := hT.trans (le_mul_of_one_le_left hT0.le hR)
  have hZ : B / (R * T) ≤ B := div_le_self hB hRT
  change B / (R * T) ≤ 2 ∧ (B / (R * T)) ^ 2 * (A / K) ≤ 4
  constructor
  · apply hZ.trans
    have hl : J / Q ≤ 4 := (div_le_iff₀ hQ0).mpr
      (hJ.trans (by simpa only [← mul_div_assoc] using
        mul_le_mul_of_nonneg_left hQ.le (by norm_num : (0 : ℝ) ≤ 4)))
    nlinarith
  · have hA' : A / K ≤ Q / K := div_le_div_of_nonneg_right hAQ hK.le
    have hz0 : 0 ≤ B / (R * T) := by positivity
    calc
      _ ≤ B ^ 2 * (Q / K) := mul_le_mul (pow_le_pow_left₀ hz0 hZ _) hA' (by positivity) (sq_nonneg _)
      _ = J / K := by rw [hBs]; field_simp [hQ0.ne', hK.ne']
      _ ≤ 4 := by
        apply (div_le_iff₀ hK).mpr
        exact hJ.trans (div_le_self (by linarith) hE)


private theorem hasCjBound_smul_mono {F : LogPair → ℂ} {c U V : ℝ} (hc : 0 ≤ c)
    (h : HasCjBound 6 (jointOuter bandLogWindow bandLogWindow) F U) (hUV : c * U ≤ V) :
    HasCjBound 6 (jointOuter bandLogWindow bandLogWindow) (fun x => c • F x) V := by
  intro x hx
  obtain ⟨hs, hd⟩ := h x hx
  refine ⟨hs.const_smul c, fun k hk => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by exact_mod_cast hk)),
    norm_smul, Real.norm_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (hd k hk) hc).trans hUV

private theorem dualRow_norm_lower {S : Set (Ideal Integer)} {A : ℝ}
    (t f : NonzeroIdeal) (h : Band S A) :
    q t.val * A ≤ q (rowProduct (rowProduct t f) h.val).val := by
  rw [q_rowProduct, q_rowProduct]
  calc
    _ ≤ q t.val * q h.val.val := mul_le_mul_of_nonneg_left h.property.2.2.1 (q_pos t).le
    _ = q t.val * 1 * q h.val.val := by ring
    _ ≤ q t.val * q f.val * q h.val.val := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q_ge_one f) (q_pos t).le)
        (q_pos h.val).le

private theorem dualCenteredScale_le {S : Set (Ideal Integer)} {M N' A R₁ R₂ : ℝ}
    (hM : 0 < M) (hN : 0 < N') (hA : 0 < A) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    (e t f : NonzeroIdeal) (h : Band S A) :
    dualCenteredScale M N' (rowProduct (rowProduct t f) h.val) e R₁ R₂ ≤
      Real.sqrt (N' ^ 2 * q e.val / (M * q t.val * A)) := by
  unfold dualCenteredScale
  have he := q_pos e
  have ht := q_pos t
  have hprod : 1 ≤ R₁ * R₂ :=
    hR₂.trans (le_mul_of_one_le_left (zero_le_one.trans hR₂) hR₁)
  apply (div_le_self (Real.sqrt_nonneg _) hprod).trans
  apply Real.sqrt_le_sqrt
  rw [div_div, show M * q t.val * A = M * (q t.val * A) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (dualRow_norm_lower t f h) hM.le)

private theorem dualPrefactor_rescale {M N' R₁ R₂ : ℝ} (hN : 0 < N')
    (e b c r s : NonzeroIdeal) :
    (M / (q e.val * N') : ℝ) • dualPrefactor (join (sizeLogs b r N' R₁) (sizeLogs c s N' R₂)) =
      ((M / (q e.val * Real.sqrt (q b.val * q c.val)) : ℝ) : ℂ) := by
  rw [dualPrefactor_sizeLogs b c r s hN, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have hsqrt : 0 < Real.sqrt (q b.val * q c.val) :=
    Real.sqrt_pos.2 (mul_pos (q_pos b) (q_pos c))
  field_simp [(q_pos e).ne', hN.ne', hsqrt.ne']

theorem direct_band : directBandStatement := by
  intro moduli S hs β hInd δ hδ W hW
  obtain ⟨C, hC, hband⟩ := twistedLogBand_induction hs hInd δ hδ
  obtain ⟨Cd, _, _, hCd, _, _, hdirect, _, _⟩ := logKernel_bounds W hW
  refine ⟨C * Cd, mul_pos hC hCd, ?_⟩
  intro M A N' R₁ R₂ hM hA hN hR₁ hR₂ f v rows cols D₁ D₂ z z' hz
  let F := fun (h : Band S A) =>
    directLogKernel W (directCenteredScale M (rowProduct f h.val) v R₁ R₂)
  have hb := hband hA hN hR₁ hR₂ hCd.le f rows cols D₁ D₂ z z' F hz
    (fun h _ => hdirect _ (directCenteredScale_pos hM hR₁ hR₂ _ _))
  have he (h : Band S A) (b c r s : NonzeroIdeal) :
      F h (join (sizeLogs b r N' R₁) (sizeLogs c s N' R₂)) =
        directErrorKernel W M (rowProduct f h.val) v b c r s := by
    dsimp only [F, directLogKernel, directErrorKernel]
    rw [directCenteredScale_eval hM hR₁ hR₂]
  simpa only [he] using hb

theorem retained_dual_band : retainedDualBandStatement := by
  intro moduli S hs β hInd δ hδ W hW
  obtain ⟨C, hC, hband⟩ := twistedLogBand_induction hs hInd δ hδ
  obtain ⟨_, Cd, _, _, hCd, _, _, hdual, _⟩ := logKernel_bounds W hW
  refine ⟨C * Cd, mul_pos hC hCd, ?_⟩
  intro M A N' R₁ R₂ hM hA hN hR₁ hR₂ e t f rows cols D₁ D₂ z z' hz
  have hn := zero_lt_one.trans_le hN
  have ha := zero_lt_one.trans_le hA
  have hr₁ := zero_lt_one.trans_le hR₁
  have hr₂ := zero_lt_one.trans_le hR₂
  let m := M / (q e.val * N')
  have hm : 0 ≤ m := div_nonneg hM.le (mul_nonneg (q_pos e).le hn.le)
  let a := fun (h : Band S A) => rowProduct (rowProduct t f) h.val
  let Z := fun (h : Band S A) => dualCenteredScale M N' (a h) e R₁ R₂
  let F := fun (h : Band S A) (x : LogPair) => m • retainedLogKernel W (Z h) x
  have hU : 0 ≤ Cd * dualEnvelope M N' A e t := by unfold dualEnvelope; positivity
  have hF (h : Band S A) :
      HasCjBound 6 (jointOuter bandLogWindow bandLogWindow) (F h) (Cd * dualEnvelope M N' A e t) := by
    apply hasCjBound_smul_mono hm (hdual _ (dualCenteredScale_pos hM hn hr₁ hr₂ (a h) e))
    calc
      _ ≤ m * (Cd * min 1 (Real.sqrt (N' ^ 2 * q e.val / (M * q t.val * A)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (min_le_min_left 1 (dualCenteredScale_le hM hn ha hR₁ hR₂ e t f h)) hCd.le) hm
      _ = _ := by unfold dualEnvelope m; ring
  have hb := hband hA hN hr₁ hr₂ hU (rowProduct (rowProduct e t) f)
    rows cols D₁ D₂ z z' F hz (fun h _ => hF h)
  have he (h : Band S A) (b c r s : NonzeroIdeal) :
      F h (join (sizeLogs b r N' R₁) (sizeLogs c s N' R₂)) =
        retainedErrorKernel W M (a h) e b c r s := by
    dsimp only [F, Z, retainedLogKernel, retainedErrorKernel]
    rw [dualCenteredScale_eval hM hn hr₁ hr₂, ← smul_mul_assoc,
      show m = M / (q e.val * N') from rfl, dualPrefactor_rescale hn,
      Complex.real_smul]
  rw [mul_assoc C Cd]
  simpa only [he, a] using hb

theorem raw_tail_band : rawTailBandStatement := by
  intro moduli S hs β hInd δ hδ W hW
  obtain ⟨C, hC, hband⟩ := twistedLogBand_induction hs hInd δ hδ
  obtain ⟨_, _, Cd, _, _, hCd, _, _, hraw⟩ := logKernel_bounds W hW
  refine ⟨C * Cd, mul_pos hC hCd, ?_⟩
  intro M A N' R₁ R₂ K hM hA hN hR₁ hR₂ hK e t f rows cols D₁ D₂ z z' hz hJ htail
  have hn := zero_lt_one.trans_le hN
  have ha := zero_lt_one.trans_le hA
  have hr₁ := zero_lt_one.trans_le hR₁
  have hr₂ := zero_lt_one.trans_le hR₂
  let m := M / (q e.val * N')
  have hm : 0 ≤ m := div_nonneg hM.le (mul_nonneg (q_pos e).le hn.le)
  let a := fun (h : Band S A) => rowProduct (rowProduct t f) h.val
  let Z := fun (h : Band S A) => dualCenteredScale M N' (a h) e R₁ R₂
  let F := fun (h : Band S A) (x : LogPair) => m • rawLogKernel W (Z h) x
  have hU : 0 ≤ Cd * dualEnvelope M N' A e t * tailDecay A K := by
    unfold dualEnvelope tailDecay
    positivity
  have hF (h : Band S A) (hh : h ∈ rows) :
      HasCjBound 6 (jointOuter bandLogWindow bandLogWindow) (F h)
        (Cd * dualEnvelope M N' A e t * tailDecay A K) := by
    have hAq : A ≤ q (a h).val := (le_mul_of_one_le_left ha.le (q_ge_one t)).trans
      (dualRow_norm_lower t f h)
    obtain ⟨hz₂, hz₄⟩ :=
      dual_tail_center_constraints hM hn hK (q_ge_one e) ha.le hAq (htail h hh) hR₁ hR₂ hJ
    apply hasCjBound_smul_mono hm
      (hraw _ _ (dualCenteredScale_pos hM hn hr₁ hr₂ (a h) e) (by positivity) hz₂ hz₄)
    calc
      _ ≤ m * (Cd * min 1 (Real.sqrt (N' ^ 2 * q e.val / (M * q t.val * A))) / (1 + A / K) ^ 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (min_le_min_left 1 (dualCenteredScale_le hM hn ha hR₁ hR₂ e t f h)) hCd.le)
          (by positivity)) hm
      _ = _ := by unfold dualEnvelope tailDecay m; ring
  have hb := hband hA hN hr₁ hr₂ hU (rowProduct (rowProduct e t) f)
    rows cols D₁ D₂ z z' F hz hF
  have he (h : Band S A) (b c r s : NonzeroIdeal) :
      F h (join (sizeLogs b r N' R₁) (sizeLogs c s N' R₂)) =
        rawTailKernel W M (a h) e b c r s := by
    dsimp only [F, Z, rawLogKernel, rawTailKernel]
    rw [dualCenteredScale_eval hM hn hr₁ hr₂, ← smul_mul_assoc,
      show m = M / (q e.val * N') from rfl, dualPrefactor_rescale hn,
      Complex.real_smul]
  rw [mul_assoc C Cd, mul_assoc C (Cd * dualEnvelope M N' A e t)]
  simpa only [he, a] using hb

end

end LocalUniformity.Eisenstein.ZSieveStepBandEstimate
