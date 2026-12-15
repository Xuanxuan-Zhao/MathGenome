import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticDualTail
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticReflectedBlocks
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticQuadraticKernel
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CompletedSquare
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticDualTail

open LocalUniformity LocalUniformity.Eisenstein
open CompletedSpec SieveNormSpec ZMaskSpec ZExtractSpec
open scoped BigOperators
noncomputable section

private theorem idealNorm_pos (j : NonzeroIdeal) : 0 < (idealNorm j : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos j

private theorem bandMass {S : Set (Ideal Integer)} {N : ℝ}
    (ns : Finset (Band S N)) :
    ∑ n ∈ ns, (idealNorm n.val : ℝ)⁻¹ ≤
      ∑ᶠ n : SexticIdealSizes.Spec.idealBand 1 2 N, (idealNorm n.val : ℝ)⁻¹ := by
  classical
  let e : Band S N ↪ SexticIdealSizes.Spec.idealBand 1 2 N :=
    ⟨fun n => ⟨n.val, by simpa [SexticIdealSizes.Spec.idealBand] using
      show N ≤ (idealNorm n.val : ℝ) ∧ (idealNorm n.val : ℝ) ≤ 2 * N from
        ⟨n.property.2.2.1, n.property.2.2.2.le⟩⟩,
      fun _ _ h => Subtype.ext (congrArg (fun q : SexticIdealSizes.Spec.idealBand 1 2 N => q.val) h)⟩
  let := ((ZCount.ideals_up_to_finite (2 * N)).subset
    (show SexticIdealSizes.Spec.idealBand 1 2 N ⊆ idealsUpTo (2 * N) from
      fun _ h => h.2)).fintype
  rw [finsum_eq_sum_of_fintype]
  calc
    _ = ∑ n ∈ ns.map e, (idealNorm n.val : ℝ)⁻¹ := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro n _ _; positivity)

private theorem quadratic_factor {moduli S} (D₀ : ResidueData moduli S)
    (m : GoodIdeal S) (x y z w : Integer) :
    quadraticSymbol m.val (x * (y * z) * w) =
      quadraticSymbol m.val (x * y * w) * quadraticSymbol m.val z := by
  rw [show x * (y * z) * w = (x * y * w) * z by ring, ZExtract.quadratic_mul D₀ m]

theorem block_estimate : Spec.blockEstimate := by
  classical
  intro moduli S D₀ I ε hε
  obtain ⟨C, hC, hkernel⟩ := SexticQuadraticKernel.estimate moduli S D₀.valid I ε hε
  obtain ⟨B, hB, hband⟩ := SexticIdealSizes.band_reciprocal 1 2 (by norm_num) (by norm_num)
  refine ⟨C * Real.sqrt B, by positivity, ?_⟩
  intro M N Y κ K F J hM hN hY hκ hκK hF hJ V hV u l j e ms ns r a ha Z
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hq := idealNorm_pos j
  have hK : 0 < K := by
    by_contra! h
    have hprod : K * F ^ 2 * J ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg F)) (by positivity)
    linarith
  let A : ℝ := Real.sqrt (F * Real.sqrt J) * (3 : ℝ) ^ (-(l : ℝ) / 3) / (idealNorm j : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  -- The sieve sees this argument multiplied by the two normalized norm ratios.
  let T : ℝ := 3 ^ l * N * (idealNorm j : ℝ) ^ 3 * Y / (κ * M ^ 2)
  have hT : 0 < T := by dsimp [T]; positivity
  let P : ℝ := 3 ^ l * N * (idealNorm j : ℝ) ^ 3 / Z
  have hP : 0 < P := by dsimp [P, Z]; positivity
  have hPT : P ≤ T := by
    dsimp [P, T, Z]
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc
      κ * M ^ 2 ≤ (K * F ^ 2 * J) * M ^ 2 :=
        mul_le_mul_of_nonneg_right hκK (sq_nonneg _)
      _ = _ := by ring
  have hdecay : (1 + T)⁻¹ ^ (6 : ℕ) ≤ (1 + P)⁻¹ ^ (6 : ℕ) :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) _
  let fixed : Integer := (u : Integer) * ramifiedInteger ^ l *
    normalizedGenerator e * normalizedGenerator j ^ 3
  let r' (m : Band S M) := r m * quadraticSymbol m.val fixed
  have hr (m : Band S M) : ‖r' m‖ ≤ ‖r m‖ := by
    rw [show ‖r' m‖ = ‖r m‖ * ‖quadraticSymbol m.val fixed‖ by simp [r']]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (ZExtract.quadratic_norm_le_one D₀ ⟨m.val, m.property.1⟩ fixed)
  have hrSum : (∑ m ∈ ms, ‖r' m‖ ^ 2) ≤ ∑ m ∈ ms, ‖r m‖ ^ 2 :=
    Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hr m) _
  have haSum : (∑ n ∈ ns, ‖a n‖ ^ 2) ≤ A ^ 2 * B := by
    calc
      _ ≤ ∑ n ∈ ns, A ^ 2 * (idealNorm n.val : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hqn := idealNorm_pos n.val
        have hs := Real.sqrt_pos.2 hqn
        have hb := ha n hn
        rw [show Real.sqrt (F * Real.sqrt J) * (3 : ℝ) ^ (-(l : ℝ) / 3) /
            (Real.sqrt (idealNorm n.val : ℝ) * idealNorm j) =
            A / Real.sqrt (idealNorm n.val : ℝ) by dsimp [A]; field_simp] at hb
        rw [← div_eq_mul_inv, ← Real.sq_sqrt hqn.le, ← div_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((bandMass ns).trans (hband N hN₀)) (sq_nonneg _)
  have haRoot : Real.sqrt (∑ n ∈ ns, ‖a n‖ ^ 2) ≤ A * Real.sqrt B := by
    simpa only [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA] using Real.sqrt_le_sqrt haSum
  have hterm (m : Band S M) (n : Band S N) :
      r m * a n * quadraticSymbol m.val
        ((u : Integer) * ramifiedInteger ^ l *
          (normalizedGenerator e * normalizedGenerator n.val) * normalizedGenerator j ^ 3) *
        ZGammaSpec.sharp V.val
          ((3 : ℝ) ^ l * idealNorm n.val * (idealNorm j : ℝ) ^ 3 * Y /
            (κ * (idealNorm m.val : ℝ) ^ 2)) =
      r' m * a n * residueSymbolPower 6 m.val 3 (normalizedGenerator n.val) *
        ZGammaSpec.sharp V.val
          (T * ((idealNorm n.val : ℝ) / N) / ((idealNorm m.val : ℝ) / M) ^ 2) := by
    have hqm := idealNorm_pos m.val
    have harg : T * ((idealNorm n.val : ℝ) / N) / ((idealNorm m.val : ℝ) / M) ^ 2 =
        (3 : ℝ) ^ l * idealNorm n.val * (idealNorm j : ℝ) ^ 3 * Y /
          (κ * (idealNorm m.val : ℝ) ^ 2) := by dsimp [T]; field_simp
    rw [harg, (SexticIdeals.sextic_good_powers moduli S m.val D₀.valid
      m.property.1 _).2, quadratic_factor D₀ ⟨m.val, m.property.1⟩]
    dsimp only [r', fixed]
    ring
  simp_rw [hterm]
  refine (hkernel M N T hM hN hT V hV ms ns r' a).trans ?_
  calc
    _ ≤ C * (2 * M * N) ^ ε * Real.sqrt (M + N) * (1 + P)⁻¹ ^ (6 : ℕ) *
        Real.sqrt (∑ m ∈ ms, ‖r m‖ ^ 2) * (A * Real.sqrt B) := by gcongr
    _ = _ := by dsimp only [A, P]; ring


open CompletedSquare (DualBandLabel CubeIdeal)
open private bandLength dualBandIndex dualBandEquiv finite_units summable_mul_product
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CompletedSquare

/-- The sixth-power decay pays for small inverse powers of both the column
length and the cube norm, giving a summable bound on the full dual indexing set. -/
private def tailWeight (δ : ℝ) (a : DualBandLabel) : ℝ :=
  (3 : ℝ) ^ (-(a.2.1 : ℝ) / 3) *
    (idealNorm a.2.2.1.val : ℝ) ^ (-1 - δ) * bandLength a.2.2.2 ^ (-δ)

private theorem tailWeight_nonneg (δ : ℝ) (a : DualBandLabel) : 0 ≤ tailWeight δ a := by
  unfold tailWeight bandLength
  positivity

private theorem tailWeight_summable {δ : ℝ} (hδ : 0 < δ) : Summable (tailWeight δ) := by
  let := finite_units
  let := Fintype.ofFinite Integerˣ
  let r := (3 : ℝ) ^ (-(1 : ℝ) / 3)
  let s := (2 : ℝ) ^ (-δ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hs₁ : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ)
  let w (b : CubeIdeal) := (idealNorm b.val : ℝ) ^ (-1 - δ)
  have hw : Summable w :=
    (CompletedSquare.summable_ideal_norm_rpow (by linarith : -1 - δ < -1)).comp_injective
      Subtype.val_injective
  have h₁ := summable_mul_product hw (summable_geometric_of_lt_one hs.le hs₁)
    (fun b => by dsimp [w]; positivity) (fun _ => by positivity)
  have h₂ := summable_mul_product (summable_geometric_of_lt_one hr.le hr₁) h₁
    (fun _ => by positivity) (fun _ => by dsimp [w]; positivity)
  convert summable_mul_product ((hasSum_fintype (fun _ : Integerˣ => (1 : ℝ))).summable)
    h₂ (fun _ => zero_le_one) (fun _ => by dsimp [w]; positivity) using 1
  funext a
  have hr' (l : ℕ) : r ^ l = (3 : ℝ) ^ (-(l : ℝ) / 3) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hs' (n : ℕ) : s ^ n = bandLength n ^ (-δ) := by
    dsimp [s, bandLength]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  simp only [tailWeight, w, one_mul, hr', hs']
  ring

private theorem decay_majorant {M Z δ : ℝ} (hM : 1 ≤ M) (hZ : 0 < Z)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (a : DualBandLabel) :
    let N := bandLength a.2.2.2
    let q := (idealNorm a.2.2.1.val : ℝ)
    (2 * M * N) ^ δ * (3 : ℝ) ^ (-(a.2.1 : ℝ) / 3) / q *
        Real.sqrt (M + N) * (1 + 3 ^ a.2.1 * N * q ^ 3 / Z)⁻¹ ^ (6 : ℕ) ≤
      ((2 * M) ^ δ * (max 1 Z) ^ (2 * δ) * Real.sqrt (M + max 1 Z)) * tailWeight δ a := by
  intro N q
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hq : 1 ≤ q := by
    change (1 : ℝ) ≤ idealNorm a.2.2.1.val
    exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos a.2.2.1.val)
  have hd := CompletedSquare.dyadic_decay_bound (by linarith : 0 ≤ M) hN hq hZ
    (show (1 : ℝ) ≤ 3 ^ a.2.1 from one_le_pow₀ (by norm_num)) hδ hδ₁
  rw [Real.mul_rpow (by positivity) (by positivity), inv_pow]
  calc
    _ = ((2 * M) ^ δ * ((3 : ℝ) ^ (-(a.2.1 : ℝ) / 3) / q)) *
        (N ^ δ * Real.sqrt (M + N) / (1 + (3 : ℝ) ^ a.2.1 * N * q ^ 3 / Z) ^ 6) := by ring
    _ ≤ ((2 * M) ^ δ * ((3 : ℝ) ^ (-(a.2.1 : ℝ) / 3) / q)) *
        ((max 1 Z) ^ (2 * δ) * Real.sqrt (M + max 1 Z) * (N ^ δ)⁻¹ * (q ^ δ)⁻¹) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by
      unfold tailWeight
      change _ = _ * (_ * q ^ (-1 - δ) * N ^ (-δ))
      rw [Real.rpow_sub (by positivity : 0 < q), Real.rpow_neg_one,
        Real.rpow_neg (by positivity : 0 ≤ N), div_eq_mul_inv]
      ring

private def reflectedTerm {S : Set (Ideal Integer)} {M : ℝ} {I : CompactRatios}
    (V : Test I) (Y κ : ℝ) (e : NonzeroIdeal) (a : DualIndex S → ℂ)
    (m : Band S M) (z : DualIndex S) : ℂ :=
  a z * quadraticSymbol m.val
    ((z.unit : Integer) * ramifiedInteger ^ z.ramification *
      (normalizedGenerator e * normalizedGenerator z.n.val.val) *
      normalizedGenerator z.b ^ 3) *
    ZGammaSpec.sharp V.val (dualNorm z * Y / (κ * (idealNorm m.val : ℝ) ^ 2))

private theorem summable_band {S : Set (Ideal Integer)} {f : DualIndex S → ℂ}
    (hf : Summable f) :
    Summable (fun a : DualBandLabel =>
      ∑ᶠ n : Band S (bandLength a.2.2.2), f (dualBandIndex a n)) := by
  have hs := (hf.comp_injective (dualBandEquiv S).injective).sigma
  convert hs using 1
  funext a
  let := ZSieveNorm.finite_band S (bandLength a.2.2.2)
  let := Fintype.ofFinite (Band S (bandLength a.2.2.2))
  rw [finsum_eq_sum_of_fintype, tsum_fintype]
  rfl

private theorem packet_bound {moduli S} (D₀ : ResidueData moduli S)
    (I : CompactRatios) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M Y κ K F J A : ℝ), 1 ≤ M → 0 < Y → 0 < κ → 0 < K →
        κ ≤ K * F ^ 2 * J → 1 ≤ F → 1 ≤ J → 0 < A →
        ∀ (V : Test I), SexticRows.Spec.testBoundValue V →
        ∀ (e : NonzeroIdeal) (ms : Finset (Band S M))
          (r : Band S M → ℂ) (a : DualIndex S → ℂ),
          (∀ z, ‖a z‖ ≤ A * Real.sqrt (F * Real.sqrt J) * dualWeight z) →
          (∀ m ∈ ms, Summable (reflectedTerm V Y κ e a m)) →
          let W := max 1 (K * M ^ 2 * F ^ 2 * J / Y)
          ‖∑ m ∈ ms, r m * ∑' z, reflectedTerm V Y κ e a m z‖ ≤
            C * A * Real.sqrt (F * Real.sqrt J) * (2 * M) ^ δ *
              W ^ (2 * δ) * Real.sqrt (M + W) * Real.sqrt (∑ m ∈ ms, ‖r m‖ ^ 2) := by
  classical
  obtain ⟨B, hB, hb⟩ := block_estimate D₀ I δ hδ
  have hs := tailWeight_summable hδ
  let L := ∑' a : DualBandLabel, tailWeight δ a
  have hL : 0 ≤ L := tsum_nonneg (tailWeight_nonneg δ)
  refine ⟨B * (L + 1), by positivity, ?_⟩
  intro M Y κ K F J A hM hY hκ hK hκK hF hJ hA V hV e ms r a ha hsum W
  let Z := K * M ^ 2 * F ^ 2 * J / Y
  have hZ : 0 < Z := by dsimp [Z]; positivity
  let Q := B * A * Real.sqrt (F * Real.sqrt J) * (2*M)^δ * W^(2*δ) *
    Real.sqrt (M+W) * Real.sqrt (∑ m ∈ ms, ‖r m‖^2)
  have hQ : 0 ≤ Q := by dsimp [Q, W]; positivity
  let T (b : DualBandLabel) :=
    ∑ m ∈ ms, r m * ∑ᶠ n : Band S (bandLength b.2.2.2),
      reflectedTerm V Y κ e a m (dualBandIndex b n)
  have ht (b : DualBandLabel) : ‖T b‖ ≤ Q * tailWeight δ b := by
    let N := bandLength b.2.2.2
    let j := b.2.2.1.val
    have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hq := idealNorm_pos j
    let := ZSieveNorm.finite_band S N
    let := Fintype.ofFinite (Band S N)
    let a' (n : Band S N) := a (dualBandIndex b n) / (A : ℂ)
    have ha' (n : Band S N) (_ : n ∈ Finset.univ) :
        ‖a' n‖ ≤ Real.sqrt (F * Real.sqrt J) * 3 ^ (-(b.2.1 : ℝ) / 3) /
          (Real.sqrt (idealNorm n.val : ℝ) * idealNorm j) := by
      dsimp only [a']
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, div_le_iff₀ hA]
      refine (ha _).trans_eq ?_
      change A * Real.sqrt (F * Real.sqrt J) *
        ((3 : ℝ) ^ (-(b.2.1 : ℝ) / 3) / (Real.sqrt (idealNorm n.val : ℝ) * idealNorm j)) = _
      ring
    have hh := hb M N Y κ K F J hM hN hY hκ hκK hF hJ V hV b.1 b.2.1 j e ms
      Finset.univ r a' ha'
    let U := ∑ m ∈ ms, ∑ n : Band S N,
      r m * a' n * quadraticSymbol m.val
        ((b.1 : Integer) * ramifiedInteger ^ b.2.1 *
          (normalizedGenerator e * normalizedGenerator n.val) * normalizedGenerator j ^ 3) *
        ZGammaSpec.sharp V.val
          ((3 : ℝ)^b.2.1 * idealNorm n.val * (idealNorm j : ℝ)^3 * Y /
            (κ * (idealNorm m.val : ℝ)^2))
    change ‖U‖ ≤ _ at hh
    have he : T b = (A : ℂ) * U := by
      simp only [T, U, Finset.mul_sum, finsum_eq_sum_of_fintype]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [reflectedTerm, dualNorm, dualBandIndex, CompletedSquare.squarefreeOfBand, a']
      have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
      change _ = (A : ℂ) * (r m * (a (dualBandIndex b n) / (A : ℂ)) * _ * _)
      field_simp
      dsimp only [dualBandIndex, j, CompletedSquare.squarefreeOfBand]
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
    refine (mul_le_mul_of_nonneg_left hh hA.le).trans ?_
    have hd := decay_majorant hM hZ hδ.le hδ₁ b
    dsimp only at hd
    change _ ≤ _ * tailWeight δ b at hd
    dsimp only [Q, W]
    calc
      _ = (B * A * Real.sqrt (F * Real.sqrt J) * Real.sqrt (∑ m ∈ ms, ‖r m‖ ^ 2)) *
          ((2*M*N)^δ * (3 : ℝ)^(-(b.2.1 : ℝ)/3) / (idealNorm j : ℝ) *
            Real.sqrt (M+N) * (1 + 3^b.2.1 * N * (idealNorm j : ℝ)^3 / Z)⁻¹ ^ (6 : ℕ)) := by
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)
  have hsum_eq : (∑ m ∈ ms, r m * ∑' z, reflectedTerm V Y κ e a m z) = ∑' b, T b := by
    rw [show (∑' b, T b) = ∑' b, ∑ m ∈ ms, r m *
        ∑ᶠ n : Band S (bandLength b.2.2.2), reflectedTerm V Y κ e a m (dualBandIndex b n) from rfl,
      Summable.tsum_finsetSum (fun m hm => (summable_band (hsum m hm)).mul_left _)]
    apply Finset.sum_congr rfl
    intro m hm
    rw [tsum_mul_left, CompletedSquare.tsum_dualBand (hsum m hm)]
  rw [hsum_eq]
  calc
    _ ≤ ∑' b, ‖T b‖ := norm_tsum_le_tsum_norm ((hs.mul_left Q).of_nonneg_of_le
      (fun _ => norm_nonneg _) ht)
    _ ≤ ∑' b, Q * tailWeight δ b :=
      ((hs.mul_left Q).of_nonneg_of_le (fun _ => norm_nonneg _) ht).tsum_le_tsum ht (hs.mul_left Q)
    _ = Q * L := tsum_mul_left
    _ ≤ _ := by dsimp [Q]; linarith [hQ]


open private dyadicIndex dyadic_band_count sum_by_dyadic_band
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveStepErrorSum

private theorem fixedRowFinite {S : Set (Ideal Integer)} {f u t d H} :
    Finite (Spec.FixedRows (S := S) f u t d H) := by
  let getRow (k : Spec.FixedRows (S := S) f u t d H) : CompletedSquareSpec.Rows H :=
    ⟨k.val.val, k.val.property.2⟩
  let := CompletedSquare.finiteRows H
  exact Finite.of_injective getRow fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun k : CompletedSquareSpec.Rows H => k.val) h))

private theorem reflected_band_bound {moduli S} (D₀ : ResidueData moduli S)
    (ξ : ResidueCharacter D₀) (ratios I : CompactRatios) (hUpper δ : ℝ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ (f : SquarefreeGoodIdeal S) (D R F H : ℝ),
      SexticRows.Spec.rangeValue ratios hUpper f D R F H →
      R < D ^ (1 / 100 : ℝ) → F < D ^ (1 / 100 : ℝ) →
      ∀ (u : Integerˣ) (t d : NonzeroIdeal) (J M : ℝ), 1 ≤ J → 1 ≤ M →
        M ≤ H / J → t ∈ SexticPowerfulRows.Spec.powerfulBand J →
        ∀ (V : Test I), SexticRows.Spec.testBoundValue V →
        ∀ (Y : PositiveScale) (ι : Type) [Fintype ι]
          (p : ι → SexticReflectedBlocks.Spec.BlockRows (S := S) f.val.val u t d H M),
          Function.Injective p → ∀ c : ι → ℂ,
          let W := max 1 (K * M ^ 2 * F ^ 2 * J / Y.val)
          ‖∑ k, c k * SexticRows.Spec.tValue D₀ ξ (p k).val.1.val f.val V Y‖ ≤
            C * D ^ δ * Real.sqrt (F * Real.sqrt J) * (2 * M) ^ δ *
              W ^ (2 * δ) * Real.sqrt (M + W) * Real.sqrt (∑ k, ‖c k‖ ^ 2) := by
  classical
  obtain ⟨K, hK, href⟩ := SexticReflectedBlocks.blocks D₀ ξ ratios hUpper δ hδ
  obtain ⟨B, hB, hpkt⟩ := packet_bound D₀ I δ hδ hδ₁
  refine ⟨B * K ^ 3, K, by positivity, hK, ?_⟩
  intro f D R F H hrange hR hFsmall u t d J M hJ hM hMH ht V hV Y ι inst p hp c W
  have hD : 0 < D := by linarith [hrange.1]
  have hF := hrange.2.2.1
  have hW : 1 ≤ W := le_max_left _ _
  obtain ⟨N, e, κ, a, s, hN, ha, hs, hformula⟩ :=
    href f D R F H hrange hR hFsmall u t d J M hJ hM hMH ht
  have hm (k : ι) : SexticPowerfulRows.Spec.RowSplit S f.val.val
      (elementIdeal (p k).val.1.val.val (p k).val.1.val.property)
      (p k).val.1.val.val (u,t,d,(p k).val.2) := (p k).property.1
  have hprops (k : ι) := SexticPowerfulRows.split_properties S f.val.val (p k).val.1.val
    _ (u,t,d,(p k).val.2) (fun P hP => D₀.valid.2.2.1 P hP) rfl (hm k)
  -- With the other factors fixed, each residual ideal determines the original row.
  let row (k : ι) : Band S M :=
    ⟨(p k).val.2, (hprops k).2.2.2.1, (hprops k).2.2.1, (p k).property.2⟩
  have hrow : Function.Injective row := by
    intro k k' h
    have hh : (p k).val.2 = (p k').val.2 := congrArg (fun m : Band S M => m.val) h
    apply hp
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) hh
    exact (hm k).1.trans (by rw [hh]; exact (hm k').1.symm)
  let emb : ι ↪ Band S M := ⟨row, hrow⟩
  let ms := Finset.univ.map emb
  let r (i : Fin N) := Function.extend row (fun k => c k * s i (p k)) (fun _ => 0)
  have hr (i : Fin N) (k : ι) : r i (row k) = c k * s i (p k) :=
    hrow.extend_apply _ _ _
  have hmass (i : Fin N) : Real.sqrt (∑ m ∈ ms, ‖r i m‖ ^ 2) ≤
      K * Real.sqrt (∑ k, ‖c k‖ ^ 2) := by
    rw [show (∑ m ∈ ms, ‖r i m‖ ^ 2) = ∑ k, ‖c k * s i (p k)‖ ^ 2 by
      simp only [ms, Finset.sum_map, emb, Function.Embedding.coeFn_mk, hr]]
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [norm_mul, mul_comm (K^2), mul_pow]
      gcongr
      exact hs i (p k)
  let G (i : Fin N) : ℂ :=
    ∑ m ∈ ms, r i m * ∑' z, reflectedTerm V Y.val (κ i) (e i) (a i) m z
  have hG (i : Fin N) : ‖G i‖ ≤ B * K ^ 2 *
      Real.sqrt (F * Real.sqrt J) * (2*M)^δ * W^(2*δ) * Real.sqrt (M+W) *
      Real.sqrt (∑ k, ‖c k‖^2) := by
    have hsum (m : Band S M) (hm : m ∈ ms) :
        Summable (reflectedTerm V Y.val (κ i) (e i) (a i) m) := by
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hm
      exact (hformula (p k) I V Y).1 i
    have hi := ha i
    refine (hpkt M Y.val (κ i) K F J K hM Y.property hi.2.2.1 hK hi.2.2.2.1 hF hJ hK
      V hV (e i) ms (r i) (a i) hi.2.2.2.2 hsum).trans ?_
    calc
      _ ≤ B * K * Real.sqrt (F * Real.sqrt J) * (2 * M) ^ δ * W ^ (2 * δ) *
          Real.sqrt (M + W) * (K * Real.sqrt (∑ k, ‖c k‖ ^ 2)) := by gcongr; exact hmass i
      _ = _ := by ring
  have hformula' (k : ι) :
      SexticRows.Spec.tValue D₀ ξ (p k).val.1.val f.val V Y =
        ∑ i : Fin N, s i (p k) * ∑' z, reflectedTerm V Y.val (κ i) (e i) (a i) (row k) z :=
    (hformula (p k) I V Y).2
  have hsum : (∑ k, c k * SexticRows.Spec.tValue D₀ ξ (p k).val.1.val f.val V Y) =
      ∑ i, G i := by
    simp only [hformula', Finset.mul_sum, G, ms, Finset.sum_map, emb, Function.Embedding.coeFn_mk, hr]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
  rw [hsum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hG i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ (K * D ^ δ) * (B * K ^ 2 * Real.sqrt (F * Real.sqrt J) * (2*M)^δ *
        W^(2*δ) * Real.sqrt (M+W) * Real.sqrt (∑ k, ‖c k‖^2)) := by
      gcongr
    _ = _ := by ring


private theorem small_cube_scale {D R F q Y : ℝ} (hD : 2 ≤ D)
    (hR : 1 ≤ R) (hF : 1 ≤ F) (hq : 1 ≤ q)
    (hRs : R ≤ D ^ (1 / 100 : ℝ)) (hFs : F ≤ D ^ (1 / 100 : ℝ))
    (hqs : q ≤ D ^ (1 / 50 : ℝ))
    (hY : Y = SexticRows.Spec.xValue D R F / q ^ 3) : 1 ≤ Y := by
  have hD₀ : 0 < D := by linarith
  have hden : R * F * q ^ 3 ≤ D := calc
    _ ≤ D ^ (1 / 100 : ℝ) * D ^ (1 / 100 : ℝ) * (D ^ (1 / 50 : ℝ)) ^ 3 := by gcongr
    _ = D ^ (2 / 25 : ℝ) := by
      rw [← Real.rpow_natCast (D ^ (1 / 50 : ℝ)), ← Real.rpow_mul hD₀.le,
        ← Real.rpow_add hD₀, ← Real.rpow_add hD₀]
      congr 1
      norm_num
    _ ≤ D := by
      conv_rhs => rw [← Real.rpow_one D]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [hY]
  change 1 ≤ D / R / F / q ^ 3
  rw [div_div, div_div, le_div_iff₀ (by positivity), one_mul]
  simpa only [mul_assoc] using hden

private theorem idealNorm_one_le (I : NonzeroIdeal) : 1 ≤ (idealNorm I : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos I)

open private split_norm from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPowerfulRows

theorem total_estimate : Spec.totalEstimate := by
  classical
  intro moduli S D₀ ξ ratios I hUpper ε hε
  let δ := min (ε / 30) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδε : 26 * δ ≤ ε := by
    have := min_le_left (ε / 30) (1 : ℝ)
    linarith
  obtain ⟨B, K, hB, hK, hb⟩ := reflected_band_bound D₀ ξ ratios I hUpper δ hδ hδ₁
  obtain ⟨A, hA, hcount⟩ := dyadic_band_count δ hδ
  let U := max 1 hUpper
  let L := max 1 K
  have hU : 1 ≤ U := le_max_left _ _
  have hL : 1 ≤ L := le_max_left _ _
  let P := B * (2 * U)^δ * (L * U^3)^(2*δ) * Real.sqrt (1 + L)
  let C := A * U^δ * P
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro f D R F H hrange hRsmall hFsmall b hbq u t d J hJ ht V hV Y hY c
  rcases hrange with ⟨hD, hR, hF, hflow, hfup, hUpper₀, hH, hHup⟩
  have hD₀ : 0 < D := by linarith
  have hD₁ : 1 ≤ D := by linarith
  have hFup : F ≤ D := hFsmall.le.trans (by
    conv_rhs => rw [← Real.rpow_one D]
    exact Real.rpow_le_rpow_of_exponent_le hD₁ (by norm_num))
  have hHup' : H ≤ U * D := by
    refine hHup.trans ?_
    have hR₂ : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR
    calc
      hUpper * (D / R ^ 2) ≤ hUpper * D :=
        mul_le_mul_of_nonneg_left (div_le_self hD₀.le hR₂) hUpper₀.le
      _ ≤ U * D := mul_le_mul_of_nonneg_right (le_max_right _ _) hD₀.le
  have hY₁ : 1 ≤ Y.val := small_cube_scale hD hR hF (idealNorm_one_le b.val)
    hRsmall.le hFsmall.le hbq hY
  let Rows := Spec.FixedRows (S := S) f.val.val u t d H
  let : Finite Rows := fixedRowFinite
  let : Fintype Rows := Fintype.ofFinite _
  let m (k : Rows) := Classical.choose k.property
  have hm (k : Rows) := Classical.choose_spec k.property
  let q (k : Rows) : ℝ := idealNorm (m k)
  have hq (k : Rows) : 1 ≤ q k := idealNorm_one_le _
  have hqH (k : Rows) : q k ≤ H := by
    have h := split_norm (I := elementIdeal k.val.val.val k.val.val.property) rfl (hm k)
    refine le_trans ?_ (h.trans_le k.val.property.2)
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (idealNorm_one_le t) (idealNorm_one_le d))
  let X := H / J
  let Z := H ^ 2 * F ^ 2 / (J * Y.val)
  let G := F * Real.sqrt J
  let v (k : Rows) := c k * SexticRows.Spec.tValue D₀ ξ k.val.val f.val V Y
  let mass := ∑ k : Rows, ‖c k‖ ^ 2
  have hmass : 0 ≤ mass := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hX : 0 < X := by dsimp [X]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  let Target := P * D ^ (12 * δ) * Real.sqrt G * Real.sqrt (X + Z) * Real.sqrt mass
  have hTarget : 0 ≤ Target := by dsimp only [Target]; positivity
  have hband (i : ℕ) :
      ‖∑ k ∈ (Finset.univ : Finset Rows).filter (fun k => InDyadicBand ((2 : ℝ)^i) (q k)), v k‖
        ≤ Target := by
    let M := (2 : ℝ)^i
    let ks := (Finset.univ : Finset Rows).filter (fun k => InDyadicBand M (q k))
    have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
    change ‖∑ k ∈ ks, v k‖ ≤ Target
    by_cases hks : ks.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hks
      have hmem (k : ks) : InDyadicBand M (q k.val) :=
        (Finset.mem_filter.mp k.property).2
      let p (k : ks) : SexticReflectedBlocks.Spec.BlockRows (S := S) f.val.val u t d H M :=
        ⟨(k.val.val, m k.val), hm k.val, hmem k⟩
      have hp : Function.Injective p := fun _ _ he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : SexticReflectedBlocks.Spec.BlockRows
          (S := S) f.val.val u t d H M => z.val.1) he))
      have hMX : M ≤ X := SexticPowerfulRows.block_bound S f.val.val H k₀.val _ _ J M rfl
        (hm k₀) hJ ht.2 hM (hmem ⟨k₀,hk₀⟩)
      have hX₁ := hM.trans hMX
      have hMH : M ≤ H := hMX.trans (div_le_self (by positivity) hJ)
      have hJH : J ≤ H := by
        have hh := (le_div_iff₀ (show 0 < J by positivity)).mp hX₁
        linarith
      let W := max 1 (K * M ^ 2 * F ^ 2 * J / Y.val)
      have hW : 1 ≤ W := le_max_left _ _
      -- The polynomial scale bound allows the summation losses to be charged to D.
      have hWpoly : W ≤ (L * U^3) * D^5 := by
        refine max_le (by
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hU)) (one_le_pow₀ hD₁)) ?_
        calc
          _ ≤ K * M ^ 2 * F ^ 2 * J := div_le_self (by positivity) hY₁
          _ ≤ L * (U * D)^2 * D^2 * (U * D) := by
            gcongr
            · exact le_max_right _ _
            · exact hMH.trans hHup'
            · exact hJH.trans hHup'
          _ = _ := by ring
      have hMpow : (2 * M)^δ ≤ (2 * U)^δ * D^δ := by
        rw [← Real.mul_rpow (by positivity) hD₀.le]
        apply Real.rpow_le_rpow (by positivity) _ hδ.le
        linarith [hMH.trans hHup']
      have hWpow : W ^ (2 * δ) ≤ (L * U^3)^(2*δ) * D^(10*δ) := by
        refine (Real.rpow_le_rpow (by positivity) hWpoly (by positivity)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast D,
          ← Real.rpow_mul hD₀.le]
        congr 2
        push_cast
        ring
      have hWshape : M + W ≤ (1 + L) * (X + Z) := by
        have hfirst : K * M^2 * F^2 * J / Y.val ≤ L * Z := calc
          _ ≤ L * X^2 * F^2 * J / Y.val := by
            gcongr
            exact le_max_right _ _
          _ = _ := by dsimp [X, Z]; field_simp
        have hWle : W ≤ X + L * Z :=
          max_le (by linarith [show 0 ≤ L * Z by positivity]) (by linarith)
        have hs : X ≤ L * X := le_mul_of_one_le_left hX.le hL
        linarith [show (1 + L) * (X + Z) = X + L * X + Z + L * Z by ring]
      have hmass' : (∑ k : ks, ‖c k.val‖ ^ 2) ≤ mass := by
        calc
          _ = ∑ k ∈ ks, ‖c k‖ ^ 2 := by
            rw [← Finset.sum_attach ks (fun k : Rows => ‖c k‖ ^ 2), Finset.attach_eq_univ]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ks)
            fun k _ _ => sq_nonneg ‖c k‖
      have h := hb f D R F H ⟨hD,hR,hF,hflow,hfup,hUpper₀,hH,hHup⟩ hRsmall hFsmall
        u t d J M hJ hM hMX ht V hV Y ks p hp (fun k => c k.val)
      rw [← Finset.sum_attach ks v, Finset.attach_eq_univ]
      refine h.trans ?_
      have hroot : Real.sqrt (M + W) ≤ Real.sqrt (1 + L) * Real.sqrt (X + Z) :=
        (Real.sqrt_le_sqrt hWshape).trans_eq (Real.sqrt_mul (by positivity) _)
      calc
        _ ≤ B * D^δ * Real.sqrt G * ((2*U)^δ * D^δ) *
            ((L*U^3)^(2*δ) * D^(10*δ)) *
            (Real.sqrt (1+L) * Real.sqrt (X+Z)) * Real.sqrt mass := by
          gcongr
        _ = Target := by
          have hpow : D^δ * D^δ * D^(10*δ) = D^(12*δ) := by
            rw [← Real.rpow_add hD₀, ← Real.rpow_add hD₀]
            congr 1
            ring
          dsimp only [Target, P]
          rw [← hpow]
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hks, Finset.sum_empty, norm_zero]
      exact hTarget
  have hsum : (∑ k : Rows, v k) =
      ∑ i ∈ Finset.range (dyadicIndex H + 1),
        ∑ k ∈ (Finset.univ : Finset Rows).filter (fun k => InDyadicBand ((2 : ℝ)^i) (q k)),
          v k :=
    sum_by_dyadic_band Finset.univ v q H (fun k _ => ⟨hq k, hqH k⟩)
  have hWcount : ((dyadicIndex H + 1 : ℕ) : ℝ) ≤ A * U^δ * D^δ := by
    push_cast
    refine (hcount H hH).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by positivity) hD₀.le]
    gcongr
  have hn : ‖∑ k : Rows, v k‖ ≤ C * D^(13*δ) * Real.sqrt G *
      Real.sqrt (X+Z) * Real.sqrt mass := by
    rw [hsum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hband i).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hWcount hTarget).trans_eq ?_
    have hpow : D ^ δ * D^(12*δ) = D^(13*δ) := by
      rw [← Real.rpow_add hD₀]
      congr 1
      ring
    dsimp only [C, Target]
    rw [← hpow]
    ring
  simp only [tsum_fintype]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hmass, Real.sq_sqrt (by positivity : 0 ≤ X+Z), Real.sq_sqrt hG.le,
    ← Real.rpow_natCast (D ^ (13 * δ)) 2, ← Real.rpow_mul hD₀.le]
  have hd : D ^ (13 * δ * ((2 : ℕ) : ℝ)) ≤ D ^ ε := by
    apply Real.rpow_le_rpow_of_exponent_le hD₁
    simpa only [Nat.cast_ofNat, mul_comm _ (2 : ℝ), ← mul_assoc, show (2 : ℝ) * 13 = 26 by norm_num] using hδε
  change _ ≤ C ^ 2 * D ^ ε * G * (X + Z) * mass
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (sq_nonneg C)) hG.le) (by positivity)) hmass

end
end OrdinaryV89.SexticDualTail
