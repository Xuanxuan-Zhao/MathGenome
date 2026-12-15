import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BToU
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubePrefix
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBlockMixed
import Mathlib.Algebra.Order.Chebyshev
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec (position cornerProduct conjugateAt intervalCubeMean)

open private norm_conjugateAt from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs

private theorem local_cube_bounds {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) (n : ℕ) :
    0 ≤ A s m b n ∧ A s m b n ≤ 1 :=
  AffineCubeCs.intervalGowers_bounds (blockInterval m)
    (fun i => zeroExtend b ((n : ℤ) + i)) (by omega) (fun i _ => zeroExtend_mem_K b hb _)

theorem local_cube_subdivision : BToUSpec.subdivisionStatement := by
  classical
  intro s hs
  obtain ⟨C, hC, hblock⟩ := AffineBlockMixed.norm_blockMixed_le s hs
  refine ⟨C, hC, fun b hb m H n hm hmH _ => ?_⟩
  let x : IntegerSequence := fun i => zeroExtend b ((n : ℤ) + i)
  have hx (i : ℤ) : ‖x i‖ ≤ 1 := zeroExtend_mem_K b hb _
  have h := hblock m H x (fun ω i => conjugateAt ω (x i)) hm hmH
    (fun i _ _ => hx i) (fun ω _ i _ _ => (norm_conjugateAt ω _).trans_le (hx i))
  have hterm (c : CubeTuple s) :
      x c.1 * (∏ ω ∈ Finset.univ.erase ∅, conjugateAt ω (x (position c.1 c.2 ω))) =
        cornerProduct (fun _ => x) c.1 c.2 := by
    unfold cornerProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex s))]
    simp [position, conjugateAt]
  have hword (a : ℕ) :
      blockGowers s m (fun j => x ((a : ℤ) * (m : ℤ) + j)) = A s m b (n + a * m) := by
    unfold A x
    push_cast
    simp only [add_assoc]
  simp only [hterm, hword] at h
  have hmean : intervalCubeMean (blockInterval H) (fun _ : CubeVertex s => x) =
      ((A s H b n ^ (2 ^ s : ℕ) : ℝ) : ℂ) :=
    (AffineCubeCs.intervalCube_power (blockInterval H) x (by omega)).2.2
  rw [intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card] at hmean
  change (∑ c ∈ cubes s H, cornerProduct (fun _ => x) c.1 c.2) /
    ((cubes s H).card : ℂ) = _ at hmean
  rw [hmean, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (local_cube_bounds hs hb n).1 _)] at h
  have htail : H - m * (H / m) ≤ m := by
    rw [← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt _ hm).le
  have htailR : ((H - m * (H / m) : ℕ) : ℝ) / (H : ℝ) ≤ (m : ℝ) / (H : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast htail) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right htailR _) hC.le)

private theorem mean_power_le {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) {X L : ℝ} (hX : 0 < X)
    (hcard : (S.card : ℝ) ≤ L * X) {d : ℕ} (hd : d ≠ 0) :
    ((∑ i ∈ S, f i) / X) ^ d ≤ L ^ (d - 1) * ((∑ i ∈ S, f i ^ d) / X) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos hX _)).2
  calc
    (∑ i ∈ S, f i) ^ (k + 1) ≤ (S.card : ℝ) ^ k * ∑ i ∈ S, f i ^ (k + 1) :=
      pow_sum_le_card_mul_sum_pow hf k
    _ ≤ (L * X) ^ k * ∑ i ∈ S, f i ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard _) (Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi) _)
    _ = _ := by
      rw [mul_pow, pow_succ X]
      field_simp
      simp only [Nat.succ_sub_one, mul_comm]

private theorem prefix_card_le {X : ℝ} (hX : 0 ≤ X) :
    ((prefixIndices X).card : ℝ) ≤ X := by
  have heq : prefixIndices X = Finset.Ioc 0 ⌊X⌋₊ := by
    ext n
    rw [mem_prefixIndices, Finset.mem_Ioc, Nat.le_floor_iff hX]
  rw [heq, Nat.card_Ioc, Nat.sub_zero]
  exact Nat.floor_le hX

private theorem dyadic_card_le {X : ℝ} (hX : 0 ≤ X) :
    ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) ≤ 2 * X :=
  (Nat.cast_le.mpr (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)).trans
    (Nat.floor_le (by positivity))

-- Translation by at most the cutoff sends the dyadic window into the prefix up to `3 * X`.
private theorem shifted_dyadic_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {X : ℝ} (hX : 0 ≤ X) {t : ℕ} (ht : (t : ℝ) ≤ X) :
    (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f (n + t)) ≤
      ∑ n ∈ prefixIndices (3 * X), f n := by
  rw [← Finset.sum_image (f := f) (g := fun n : ℕ => n + t)
    (fun a _ b _ h => Nat.add_right_cancel h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hf n)
  intro j hj
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ioc.mp hn
  rw [mem_prefixIndices]
  refine ⟨by omega, ?_⟩
  push_cast
  have : (n : ℝ) ≤ 2 * X :=
    (Nat.le_floor_iff (by positivity : 0 ≤ 2 * X)).mp hnhi
  linarith

private noncomputable def dyadicPower (s : ℕ) (b : ArithmeticSequence) (X : ℝ) (H : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, A s H b n ^ (2 ^ s : ℕ)) / X

private theorem dyadic_power_bounds {s : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) {X : ℝ} (hX : 0 < X) (H : ℕ) :
    0 ≤ dyadicPower s b X H ∧ dyadicPower s b X H ≤ 2 := by
  unfold dyadicPower
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun n _ => pow_nonneg (local_cube_bounds hs hb n).1 _) hX.le
  · apply (div_le_iff₀ hX).mpr
    calc
      _ ≤ ∑ _n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => pow_le_one₀ (local_cube_bounds hs hb n).1
          (local_cube_bounds hs hb n).2
      _ ≤ 2 * X := by simpa using dyadic_card_le hX.le

private theorem eventually_prefix_mean_le {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) {D : ℝ} (hD : 0 < D) (hm : 0 < m)
    (hlim : limsup (cubePrefixAverage s m b) atTop ≤ D / (m : ℝ)) :
    ∀ᶠ Y : ℝ in atTop, (∑ n ∈ prefixIndices Y, A s m b n) / Y ≤
      ((2 * D) * (m : ℝ)⁻¹) ^ ((2 ^ s : ℝ)⁻¹) := by
  have hbounded : IsBoundedUnder (· ≤ ·) atTop (cubePrefixAverage s m b) := by
    refine ⟨1, ?_⟩
    change ∀ᶠ Y : ℝ in atTop, cubePrefixAverage s m b Y ≤ 1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    unfold cubePrefixAverage
    apply (div_le_iff₀ hY).mpr
    calc
      _ ≤ ∑ _n ∈ prefixIndices Y, (1 : ℝ) := Finset.sum_le_sum fun n _ =>
        pow_le_one₀ (local_cube_bounds hs hb n).1 (local_cube_bounds hs hb n).2
      _ ≤ 1 * Y := by simpa using prefix_card_le hY.le
  have hlt : D / (m : ℝ) < (2 * D) * (m : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    gcongr
    linarith
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hlt) hbounded,
    eventually_gt_atTop (0 : ℝ)] with Y hpow hY
  have hmean := mean_power_le (prefixIndices Y) (A s m b)
    (fun n _ => (local_cube_bounds hs hb n).1) hY (L := 1)
    (by simpa using prefix_card_le hY.le) (d := 2 ^ s) (by positivity)
  simp only [one_pow, one_mul] at hmean
  have hnonneg : 0 ≤ (∑ n ∈ prefixIndices Y, A s m b n) / Y :=
    div_nonneg (Finset.sum_nonneg fun n _ => (local_cube_bounds hs hb n).1) hY.le
  calc
    _ = (((∑ n ∈ prefixIndices Y, A s m b n) / Y) ^ (2 ^ s : ℕ)) ^
        ((2 ^ s : ℝ)⁻¹) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (Real.pow_rpow_inv_natCast hnonneg (n := 2 ^ s) (by positivity)).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hnonneg _) (hmean.trans hpow.le) (by positivity)

private theorem dyadic_subdivision_bound {s : ℕ} {b : ArithmeticSequence} {C : ℝ}
    (hs : 2 ≤ s) (hb : OneBounded b) (hC : 0 < C)
    (hsub : ∀ (m H n : ℕ), 0 < m → m ≤ H → 0 < n →
      A s H b n ^ (2 ^ s : ℕ) ≤
        C * ((m : ℝ) / (H : ℝ) * (∑ a ∈ Finset.range (H / m), A s m b (n + a * m)) +
          (m : ℝ) / (H : ℝ)))
    {X : ℝ} {m H : ℕ} (hm : 0 < m) (hmH : m ≤ H) (hHX : (H : ℝ) ≤ X) :
    dyadicPower s b X H ≤
      C * (3 * ((∑ n ∈ prefixIndices (3 * X), A s m b n) / (3 * X)) +
        2 * ((m : ℝ) / (H : ℝ))) := by
  let I := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  let J := Finset.range (H / m)
  let P := ∑ n ∈ prefixIndices (3 * X), A s m b n
  let r := (m : ℝ) / (H : ℝ)
  have hH : 0 < (H : ℝ) := by exact_mod_cast hm.trans_le hmH
  have hX := hH.trans_le hHX
  have hP : 0 ≤ P := Finset.sum_nonneg fun n _ => (local_cube_bounds hs hb n).1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hshift (a : ℕ) (ha : a ∈ J) : (∑ n ∈ I, A s m b (n + a * m)) ≤ P := by
    have ha' : a < H / m := Finset.mem_range.mp ha
    have ham : a * m ≤ H :=
      (Nat.mul_le_mul_right m ha'.le).trans (Nat.div_mul_le_self H m)
    exact shifted_dyadic_sum_le _ (fun n => (local_cube_bounds hs hb n).1)
      hX.le ((by exact_mod_cast ham : (↑(a * m) : ℝ) ≤ H).trans hHX)
  have hrJ : r * (J.card : ℝ) ≤ 1 := by
    dsimp [r, J]
    rw [Finset.card_range, div_mul_eq_mul_div, div_le_iff₀ hH, one_mul, mul_comm]
    exact_mod_cast Nat.div_mul_le_self H m
  unfold dyadicPower
  apply (div_le_iff₀ hX).mpr
  calc
    _ ≤ ∑ n ∈ I, C * (r * (∑ a ∈ J, A s m b (n + a * m)) + r) :=
      Finset.sum_le_sum fun n hn =>
        hsub m H n hm hmH ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1)
    _ = C * (r * (∑ a ∈ J, ∑ n ∈ I, A s m b (n + a * m)) + (I.card : ℝ) * r) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      simp
    _ ≤ C * (P + (2 * X) * r) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply add_le_add
      · calc
          _ ≤ r * ∑ _a ∈ J, P := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift) hr
          _ = (r * (J.card : ℝ)) * P := by simp [mul_assoc]
          _ ≤ P := by simpa using mul_le_mul_of_nonneg_right hrJ hP
      · exact mul_le_mul_of_nonneg_right (dyadic_card_le hX.le) hr
    _ = _ := by
      change C * (P + (2 * X) * r) = C * (3 * (P / (3 * X)) + 2 * r) * X
      field_simp

private theorem ordinaryWindows_neBot : NeBot ordinaryWindows := by
  rw [Filter.neBot_iff]
  intro heq
  have hfalse : ∀ᶠ _p : ℝ × ℕ in ordinaryWindows, False := by simp [heq]
  obtain ⟨X₀, H₀, _, h⟩ := (eventually_ordinaryWindows fun _ _ => False).mp hfalse
  exact h (max X₀ (H₀ : ℝ)) H₀ (le_max_left _ _) le_rfl (le_max_right _ _)

theorem dyadic_cube_power_limsup : BToUSpec.dyadicPowerLimsupStatement := by
  intro s hs
  obtain ⟨C, hC, hsub⟩ := local_cube_subdivision s hs
  obtain ⟨D, hD, hprefix⟩ := cube_prefix_bound s hs
  let e : ℝ := (2 ^ s : ℝ)⁻¹
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨C * (3 * (2 * D) ^ e + 2), by positivity, fun b hb hB m hm => ?_⟩
  -- At this fixed short length, the incomplete-block error is eventually at most this scale.
  let r : ℝ := (m : ℝ)⁻¹ ^ e
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr hmR) _
  change limsup (fun p : ℝ × ℕ => dyadicPower s b p.1 p.2) ordinaryWindows ≤
    C * (3 * (2 * D) ^ e + 2) * r
  have := ordinaryWindows_neBot
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_eventually_le ordinaryWindows (x := 0)
    apply (eventually_ordinaryWindows (fun X H => 0 ≤ dyadicPower s b X H)).mpr
    refine ⟨1, 1, le_rfl, fun X H hX _ _ => ?_⟩
    exact (dyadic_power_bounds hs hb (zero_lt_one.trans_le hX) H).1
  · have hsmall := eventually_prefix_mean_le hs hb hD hm (hprefix b hb hB m hm)
    obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hsmall
    obtain ⟨H₀, hH₀⟩ := exists_nat_ge ((m : ℝ) / r)
    apply (eventually_ordinaryWindows
      (fun X H => dyadicPower s b X H ≤ C * (3 * (2 * D) ^ e + 2) * r)).mpr
    refine ⟨Y₀ / 3, max m H₀, (show 1 ≤ m from hm).trans (le_max_left _ _), fun X H hX hH hHX => ?_⟩
    have hmH := (le_max_left m H₀).trans hH
    have hHpos : 0 < (H : ℝ) := hmR.trans_le (by exact_mod_cast hmH)
    have hratio : (m : ℝ) / (H : ℝ) ≤ r := by
      have h' := hH₀.trans (show (H₀ : ℝ) ≤ H by exact_mod_cast (le_max_right m H₀).trans hH)
      rw [div_le_iff₀ hr] at h'
      exact (div_le_iff₀ hHpos).mpr (by simpa [mul_comm] using h')
    have hmean := hY₀ (3 * X) (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hmean
    change (∑ n ∈ prefixIndices (3 * X), A s m b n) / (3 * X) ≤ (2 * D) ^ e * r at hmean
    calc
      _ ≤ C * (3 * ((∑ n ∈ prefixIndices (3 * X), A s m b n) / (3 * X)) +
          2 * ((m : ℝ) / (H : ℝ))) :=
        dyadic_subdivision_bound hs hb hC (hsub b hb) hm hmH hHX
      _ ≤ C * (3 * ((2 * D) ^ e * r) + 2 * r) := by gcongr
      _ = _ := by ring

theorem b_to_u : BToUSpec.bToUStatement := by
  intro b hb hB s hs
  obtain ⟨C, hC, hlim⟩ := dyadic_cube_power_limsup s hs
  let d : ℕ := 2 ^ s
  let e : ℝ := (2 ^ s : ℝ)⁻¹
  let K : ℝ := 2 ^ (d - 1)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hvanish : Tendsto (fun m : ℕ => C * ((m : ℝ)⁻¹ ^ e)) atTop (𝓝 0) := by
    have hroot := (Real.continuousAt_rpow_const 0 e (.inr he.le)).tendsto.comp
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def, Real.zero_rpow he.ne'] using hroot.const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := hvanish.eventually_lt_const (show 0 < ε ^ d / K by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hsmall
  let m := max m₀ 1
  have hm : 0 < m := (le_max_right m₀ 1)
  have hlt : limsup (fun p : ℝ × ℕ => dyadicPower s b p.1 p.2) ordinaryWindows <
      ε ^ d / K := (hlim b hb hB m hm).trans_lt (hm₀ m (le_max_left _ _))
  have hwindow : ∀ᶠ p : ℝ × ℕ in ordinaryWindows, 0 < p.1 :=
    (eventually_ordinaryWindows _).mpr ⟨1, 1, le_rfl, fun _ _ hX _ _ => zero_lt_one.trans_le hX⟩
  have hbounded : IsBoundedUnder (· ≤ ·) ordinaryWindows
      (fun p : ℝ × ℕ => dyadicPower s b p.1 p.2) :=
    ⟨2, hwindow.mono fun p hX => (dyadic_power_bounds hs hb hX p.2).2⟩
  filter_upwards [hwindow, eventually_lt_of_limsup_lt hlt hbounded] with p hX hpow
  have hpow' : K * dyadicPower s b p.1 p.2 < ε ^ d := by
    simpa only [mul_comm K] using (lt_div_iff₀ hK).mp hpow
  have hmean := mean_power_le (Finset.Ioc ⌊p.1⌋₊ ⌊2 * p.1⌋₊) (A s p.2 b)
    (fun n _ => (local_cube_bounds hs hb n).1) hX
    (dyadic_card_le hX.le) hd
  have hnn : 0 ≤ dyadicCubeAverage s p.2 b p.1 :=
    div_nonneg (Finset.sum_nonneg fun n _ => (local_cube_bounds hs hb n).1) hX.le
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (pow_lt_pow_iff_left₀ hnn hε.le hd).mp (hmean.trans_lt hpow')

end OrdinaryV89
