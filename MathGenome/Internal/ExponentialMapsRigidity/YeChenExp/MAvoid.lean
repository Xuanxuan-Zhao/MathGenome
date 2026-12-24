import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoTriple
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDisplace

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoTriple
noncomputable section

open Filter Function Asymptotics
open scoped Topology Asymptotics

namespace YeChenExp

private theorem littleO_le {F : Filter ℕ} {u v : ℕ → ℝ}
    (h : u =o[F] v) (hu : ∀ᶠ i in F, 0 ≤ u i) (hv : ∀ᶠ i in F, 0 ≤ v i)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in F, u i ≤ ε * v i := by
  filter_upwards [h.def hε, hu, hv] with i hi hui hvi
  simpa only [Real.norm_of_nonneg hui, Real.norm_of_nonneg hvi] using hi

/-- A geometric mean splits a little-o scale separation into two. -/
private theorem geometricMean_littleO {F : Filter ℕ} {u v : ℕ → ℝ}
    (hu : ∀ᶠ i in F, 0 ≤ u i) (hv : ∀ᶠ i in F, 0 ≤ v i) (h : u =o[F] v) :
    let w := fun i => Real.sqrt (u i * v i)
    u =o[F] w ∧ w =o[F] v := by
  dsimp only
  constructor <;> apply Asymptotics.isLittleO_iff.mpr <;> intro ε hε
  · filter_upwards [hu, hv, littleO_le h hu hv (sq_pos_of_pos hε)] with i hui hvi hi
    have hw := Real.sqrt_nonneg (u i * v i)
    rw [Real.norm_of_nonneg hui, Real.norm_of_nonneg hw, ← sq_le_sq₀ hui (mul_nonneg hε.le hw),
      mul_pow, Real.sq_sqrt (mul_nonneg hui hvi)]
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hi hui
  · filter_upwards [hu, hv, littleO_le h hu hv (sq_pos_of_pos hε)] with i hui hvi hi
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hvi,
      Real.sqrt_le_iff, mul_pow]
    exact ⟨mul_nonneg hε.le hvi, by
      simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hi hvi⟩

private theorem log_gap_tendsto {F : Filter ℕ} {s M : ℕ → ℝ}
    (hs : ∀ᶠ i in F, 0 < s i) (hM : ∀ᶠ i in F, 0 < M i) (h : s =o[F] M) :
    Tendsto (fun i => Real.log (M i / s i)) F atTop := by
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [hs, hM, littleO_le h (hs.mono fun _ hi => hi.le)
    (hM.mono fun _ hi => hi.le) (inv_pos.mpr (Real.exp_pos K))] with i hsi hMi hi
  have hratio : Real.exp K ≤ M i / s i := (le_div_iff₀ hsi).mpr (by
    rwa [mul_comm, ← le_div_iff₀ (Real.exp_pos K), div_eq_inv_mul])
  calc
    K = Real.log (Real.exp K) := (Real.log_exp K).symm
    _ ≤ Real.log (M i / s i) := Real.log_le_log (Real.exp_pos K) hratio

private theorem norm_bounds_of_radius_error {v : ℂ} {r : ℝ} (hr : 0 < r)
    (h : |‖v‖ / r - 1| < 1 / 8) :
    7 / 8 * r ≤ ‖v‖ ∧ ‖v‖ ≤ 9 / 8 * r := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  exact ⟨(le_div_iff₀ hr).mp (by linarith), (div_le_iff₀ hr).mp (by linarith)⟩

private theorem asymp_of_bounds {F : Filter ℕ} {u v : ℕ → ℝ}
    (h : ∀ᶠ i in F, v i / 2 ≤ u i ∧ u i ≤ 4 * v i) :
    Specs.YeChenExp.Limits.Asymp F u v :=
  ⟨⟨4, by norm_num, h.mono fun _ hi => hi.2⟩,
    ⟨2, by norm_num, h.mono fun _ hi => by linarith [hi.1]⟩⟩

open Specs.YeChenExp.MThreeData in
private theorem marked_orbits_of_small_return {c : ℂ} {μ : ℂ → ℂ}
    (hc : Specs.YeChenExp.MRegime.MRegime c μ) {N j : ℕ → ℕ} {z : ℕ → ℂ}
    (hj : ∀ i, 1 ≤ j i ∧ j i ≤ N i) :
    let M := fun i => (Specs.YeChenExp.Exp.b c (N i)).toReal
    let A := fun i => max ‖z i‖ ‖(Specs.YeChenExp.Exp.f c)^[j i] (z i)‖
    (∀ i, 0 < M i) → (∀ i, 0 < A i) → A =o[atTop] M →
    ∃ data : ℕ → ThreeMarkedOrbitData, Admissible ⟨c, hc.1.1⟩ atTop data := by
  intro M A hM hA hAM
  have hj' := Eventually.of_forall (f := (atTop : Filter ℕ)) hj
  have ⟨_, hM0, _⟩ := small_return_limits hc hj' hAM
  -- Choose an intermediate radius and a displacement length in its logarithmic gap.
  let s := fun i => Real.sqrt (A i * M i)
  have hs (i : ℕ) : 0 < s i := Real.sqrt_pos.mpr (mul_pos (hA i) (hM i))
  have hs₀ : ∀ᶠ i in atTop, 0 ≤ s i := Eventually.of_forall fun i => (hs i).le
  have ⟨hAs, hsM⟩ := geometricMean_littleO (Eventually.of_forall fun i => (hA i).le)
    (Eventually.of_forall fun i => (hM i).le) hAM
  let G := fun i => Real.log (M i / s i)
  let L := fun i => Real.sqrt (G i)
  have hG : Tendsto G atTop atTop :=
    log_gap_tendsto (Eventually.of_forall hs) (Eventually.of_forall hM) hsM
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.mpr fun K => ?_
    filter_upwards [tendsto_atTop.mp hG (K ^ 2)] with i hi
    exact Real.le_sqrt_of_sq_le hi
  have hLG : L =o[atTop] G := by
    have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] G :=
      IsLittleO.of_tendsto_div_atTop (by simpa using hG)
    have hG₀ : ∀ᶠ i in atTop, 0 ≤ G i := tendsto_atTop.mp hG 0
    simpa only [one_mul, L] using
      (geometricMean_littleO (Eventually.of_forall fun _ => zero_le_one) hG₀ h1).2
  -- Use a common terminal bound, with the three durations chosen independently.
  let a' := fun i => max (A i) (s i * Real.exp (-L i))
  let b' := fun i => s i / 2
  have ha' (i : ℕ) : 0 < a' i := (hA i).trans_le (le_max_left _ _)
  have hb' (i : ℕ) : 0 < b' i := half_pos (hs i)
  have ha's : a' =o[atTop] s := by
    apply isLittleO_iff.mpr
    intro ε hε
    have hExp : Tendsto (fun i => Real.exp (-L i)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
    filter_upwards [littleO_le hAs (Eventually.of_forall fun i => (hA i).le) hs₀ hε,
      hExp.eventually_lt_const hε] with i hi he
    rw [Real.norm_of_nonneg (ha' i).le, Real.norm_of_nonneg (hs i).le]
    exact max_le hi (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left he.le (hs i).le)
  have ha'b' : a' =o[atTop] b' := by
    simpa only [b', div_eq_mul_inv, mul_comm] using
      ha's.const_mul_right (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
  have hb'0 : Tendsto b' atTop (𝓝 0) := by
    simpa only [b', zero_div] using (hsM.tendsto_zero_of_tendsto hM0).div_const 2
  let Q := fun i => Real.sqrt (a' i * b' i)
  let d := fun i => Real.sqrt (a' i * Q i)
  have hQ (i : ℕ) : 0 < Q i := Real.sqrt_pos.mpr (mul_pos (ha' i) (hb' i))
  have hd (i : ℕ) : 0 < d i := Real.sqrt_pos.mpr (mul_pos (ha' i) (hQ i))
  have ea := Eventually.of_forall (f := (atTop : Filter ℕ)) fun i => (ha' i).le
  have eb := Eventually.of_forall (f := (atTop : Filter ℕ)) fun i => (hb' i).le
  have eQ := Eventually.of_forall (f := (atTop : Filter ℕ)) fun i => (hQ i).le
  have ed := Eventually.of_forall (f := (atTop : Filter ℕ)) fun i => (hd i).le
  have ⟨haQ, hQb⟩ := geometricMean_littleO ea eb ha'b'
  have ⟨had, hdQ⟩ := geometricMean_littleO ea eQ haQ
  have hdisp := displace_small_return (F := atTop) hc hj' hAM (Eventually.of_forall hs)
    hAs hsM hL hLG (1 / 8) (by norm_num)
  let Good := fun (i : ℕ) (v : Fin 3 → ℂ) (k : Fin 3 → ℕ) =>
      (d i / 2 ≤ ‖v 0‖ ∧ ‖v 0‖ ≤ 4 * d i) ∧
      (d i / 2 ≤ ‖v 1‖ ∧ ‖v 1‖ ≤ 4 * d i) ∧
      (d i / 2 ≤ ‖v 0 - v 1‖ ∧ ‖v 0 - v 1‖ ≤ 4 * d i) ∧
      (Q i / 2 ≤ ‖v 2‖ ∧ ‖v 2‖ ≤ 4 * Q i) ∧
      (∀ m : Fin 3, 2 ≤ k m ∧
        (∀ l : ℕ, 1 ≤ l → l < k m → b' i ≤ ‖(Specs.YeChenExp.Exp.f c)^[l] (v m)‖) ∧
        ‖(Specs.YeChenExp.Exp.f c)^[k m] (v m)‖ ≤ a' i)
  have hmarks : ∀ᶠ i in atTop, ∃ v k, Good i v k := by
    filter_upwards [hdisp, littleO_le had ea ed (show 0 < (1 / 2 : ℝ) by norm_num),
      littleO_le hdQ ed eQ (show 0 < (1 / 4 : ℝ) by norm_num),
      littleO_le hQb eQ eb (show 0 < (1 : ℝ) by norm_num)] with i hi hai hdi hQi
    have hzd : ‖z i‖ < d i := calc
      ‖z i‖ ≤ A i := le_max_left _ _
      _ ≤ a' i := le_max_left _ _
      _ ≤ 1 / 2 * d i := hai
      _ < d i := by linarith [hd i]
    have hdQ' : 2 * d i < Q i := by linarith [hQ i]
    have hQs : Q i < s i := by
      dsimp [b'] at hQi
      linarith [hs i]
    obtain ⟨v₀, k₀, hk₀, _, hr₀, hp₀, ht₀⟩ :=
      hi (d i) hzd ((by linarith [hd i] : d i < Q i).trans hQs)
    obtain ⟨v₁, k₁, hk₁, _, hr₁, hp₁, ht₁⟩ :=
      hi (2 * d i) (by linarith [hd i]) (hdQ'.trans hQs)
    obtain ⟨v₂, k₂, hk₂, _, hr₂, hp₂, ht₂⟩ :=
      hi (Q i) (by linarith [hd i]) hQs
    obtain ⟨hl₀, hu₀⟩ := norm_bounds_of_radius_error (hd i) hr₀
    obtain ⟨hl₁, hu₁⟩ := norm_bounds_of_radius_error (mul_pos (by norm_num) (hd i)) hr₁
    obtain ⟨hl₂, hu₂⟩ := norm_bounds_of_radius_error (hQ i) hr₂
    have hsep := norm_sub_norm_le v₁ v₀
    rw [norm_sub_rev v₁ v₀] at hsep
    have hsub := norm_sub_le v₀ v₁
    have hmid : b' i ≤ (1 - 1 / 8) * s i := by
      dsimp [b']
      linarith [hs i]
    have hlast : s i * Real.exp (-L i) ≤ a' i := le_max_right _ _
    refine ⟨![v₀, v₁, v₂], ![k₀, k₁, k₂], ?_, ?_, ?_, ?_, ?_⟩
    · change d i / 2 ≤ ‖v₀‖ ∧ ‖v₀‖ ≤ 4 * d i
      constructor <;> linarith [hd i]
    · change d i / 2 ≤ ‖v₁‖ ∧ ‖v₁‖ ≤ 4 * d i
      constructor <;> linarith [hd i]
    · change d i / 2 ≤ ‖v₀ - v₁‖ ∧ ‖v₀ - v₁‖ ≤ 4 * d i
      constructor
      · linarith
      · linarith [hd i]
    · change Q i / 2 ≤ ‖v₂‖ ∧ ‖v₂‖ ≤ 4 * Q i
      constructor <;> linarith [hQ i]
    · intro m
      fin_cases m
      · exact ⟨hk₀, fun l h₁ h₂ => hmid.trans (hp₀ l h₁ h₂), ht₀.trans hlast⟩
      · exact ⟨hk₁, fun l h₁ h₂ => hmid.trans (hp₁ l h₁ h₂), ht₁.trans hlast⟩
      · exact ⟨hk₂, fun l h₁ h₂ => hmid.trans (hp₂ l h₁ h₂), ht₂.trans hlast⟩
  classical
  have htotal (i : ℕ) : ∃ v k, (∃ v' k', Good i v' k') → Good i v k := by
    by_cases hi : ∃ v k, Good i v k
    · obtain ⟨v, k, hvk⟩ := hi
      exact ⟨v, k, fun _ => hvk⟩
    · exact ⟨0, 0, fun h => (hi h).elim⟩
  choose v k hvk using htotal
  have he := hmarks.mono hvk
  let data := fun i => (⟨a' i, b' i, v i, k i⟩ : ThreeMarkedOrbitData)
  exact ⟨data, hb'0, Eventually.of_forall fun i => ⟨ha' i, hb' i⟩, ha'b',
    asymp_of_bounds (he.mono fun _ hi => hi.1),
    asymp_of_bounds (he.mono fun _ hi => hi.2.1),
    asymp_of_bounds (he.mono fun _ hi => hi.2.2.1),
    asymp_of_bounds (he.mono fun _ hi => hi.2.2.2.1),
    he.mono fun _ hi => hi.2.2.2.2⟩

/-- Disk avoidance given the three-marked-orbit obstruction. -/
theorem disk_avoidance_conditional :
    Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type →
    Specs.YeChenExp.MAvoid.disk_avoidance_type := by
  intro obstruction c μ hc
  by_contra! h
  have hbad (i : ℕ) :
      ∃ N j : ℕ, ∃ z : ℂ, (1 ≤ j ∧ j ≤ N) ∧
        max ‖z‖ ‖(Specs.YeChenExp.Exp.f c)^[j] z‖ <
          (1 / ((i : ℝ) + 1)) * (Specs.YeChenExp.Exp.b c N).toReal := by
    obtain ⟨N, j, h₁, h₂, z, hz⟩ := h (1 / ((i : ℝ) + 1)) (by positivity)
    exact ⟨N, j, z, ⟨h₁, h₂⟩, hz⟩
  choose N j z hj hsmall using hbad
  have hM (i : ℕ) : 0 < (Specs.YeChenExp.Exp.b c (N i)).toReal :=
    ENNReal.toReal_pos (b_positive hc.1.1 (N i)).ne'
      (b_finite c ((hj i).1.trans (hj i).2)).ne
  have hA (i : ℕ) : 0 < max ‖z i‖ ‖(Specs.YeChenExp.Exp.f c)^[j i] (z i)‖ :=
    (norm_pos_iff.mpr (iterate_ne_zero hc.1.1 (hj i).1 (z i))).trans_le (le_max_right _ _)
  have hrate : Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hAM : (fun i => max ‖z i‖ ‖(Specs.YeChenExp.Exp.f c)^[j i] (z i)‖) =o[atTop]
      (fun i => (Specs.YeChenExp.Exp.b c (N i)).toReal) := by
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [hrate.eventually_lt_const hε] with i hi
    rw [Real.norm_of_nonneg (hA i).le, Real.norm_of_nonneg (hM i).le]
    exact (hsmall i).le.trans (mul_le_mul_of_nonneg_right hi.le (hM i).le)
  exact obstruction ⟨c, hc.1.1⟩ μ hc (marked_orbits_of_small_return hc hj hM hA hAM)

end YeChenExp

theorem _root_.«YeChenExp».«disk_avoidance» : _root_.«Specs».«YeChenExp».«MAvoid».«disk_avoidance_type» :=
  @_root_.«YeChenExp».«disk_avoidance_conditional» (@_root_.«YeChenExp».«no_three_marked_orbits»)
