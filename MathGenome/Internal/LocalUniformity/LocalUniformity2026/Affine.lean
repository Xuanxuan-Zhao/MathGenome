import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Affine
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CommonSlope
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Arith
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loglaw

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonSlope
open Finset Filter
open scoped Topology

namespace LocalUniformity.Affine

noncomputable section

private def logarithmicFilter : Filter (ℝ × ℝ) :=
  comap Prod.snd atTop ⊓ 𝓟 {x | LogAdmissible x.1 x.2}

private theorem uniform_iff_tendsto (f : ℝ × ℝ → ℂ) :
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
        (fun x => ‖f x‖) ↔ Tendsto f logarithmicFilter (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [UniformlyVanishesOn, abs_of_nonneg (norm_nonneg _), dist_zero_right,
    logarithmicFilter, eventually_inf_principal, eventually_comap, eventually_atTop,
    Set.mem_ofPred_eq]
  constructor
  · intro h ε hε
    obtain ⟨c, hc⟩ := h ε hε
    exact ⟨c, fun s hs x hx ha => hc x ha (hx ▸ hs)⟩
  · intro h ε hε
    obtain ⟨c, hc⟩ := h ε hε
    exact ⟨c, fun x ha hx => hc x.2 hx x rfl ha⟩

private abbrev expect (x : ℝ × ℝ) (u : ArithmeticSequence) : ℂ :=
  LoglawSpec.harmonicExpectation x.1 x.2 u

private theorem expect_mul (x : ℝ × ℝ) (c : ℂ) (u : ArithmeticSequence) :
    expect x (fun n => c * u n) = c * expect x u := by
  unfold expect LoglawSpec.harmonicExpectation
  rw [← mul_div_assoc, Finset.mul_sum]
  simp only [mul_div_assoc]

private theorem tendsto_zero_of_mass_bound (f : ℝ × ℝ → ℂ) (C : ℝ)
    (hf : ∀ X ω, LogAdmissible X ω →
      ‖f (X, ω)‖ ≤ C / LoglawSpec.harmonicMass X ω) :
    Tendsto f logarithmicFilter (𝓝 0) := by
  apply (uniform_iff_tendsto f).mp
  intro ε hε
  obtain ⟨M, _, hM⟩ := Loglaw.massEstimate
  refine ⟨Real.exp (M + C / ε + 1), ?_⟩
  rintro ⟨X, ω⟩ h hcut
  have hw : 0 < ω := by linarith [h.1]
  have hlog := (Real.le_log_iff_exp_le hw).2 hcut
  have hm := (abs_le.mp (hM X ω h)).1
  have hmass : C / ε < LoglawSpec.harmonicMass X ω := by linarith
  rw [abs_of_nonneg (norm_nonneg _)]
  refine (hf X ω h).trans_lt ((div_lt_iff₀ (Loglaw.probability X ω h).1).2 ?_)
  simpa only [mul_comm] using (div_lt_iff₀ hε).1 hmass

private theorem liouville_product_bounded {k : ℕ} (a b : Fin (k + 1) → ℕ)
    (ha : ∀ i, 0 < a i) :
    OneBounded (fun n => ∏ i, liouville (a i * n + b i)) := by
  intro n hn
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ =>
    Arith.liouville_one_bounded _ (Nat.add_pos_left (Nat.mul_pos (ha i) hn) _))

private theorem progression_tendsto (slope : CommonSlopeSpec.commonSlopeStatement)
    {k q r : ℕ} (hq : 0 < q) (hr : 0 < r) (a b : Fin (k + 1) → ℕ)
    (ha : ∀ i, 0 < a i) (hab : Pairwise (fun i j => a i * b j ≠ a j * b i)) :
    Tendsto (fun x => expect x (fun m => ∏ i, liouville (a i * (q * m + r) + b i)))
      logarithmicFilter (𝓝 0) := by
  classical
  -- A common multiple of the slopes suffices for the Liouville identities.
  let A := ∏ i, q * a i
  have hA : 0 < A := prod_pos fun i _ => Nat.mul_pos hq (ha i)
  let d i := A / (q * a i)
  have hd (i) : (q * a i) * d i = A := Nat.mul_div_cancel' (dvd_prod_of_mem _ (mem_univ i))
  have hdpos (i) : 0 < d i := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hA.ne' (by simpa only [hz, mul_zero] using (hd i).symm)
  let B i := d i * (a i * r + b i)
  have hB (i) : 0 < B i :=
    Nat.mul_pos (hdpos i) (Nat.add_pos_left (Nat.mul_pos (ha i) hr) _)
  have hBi (i) : q * a i * B i = A * (a i * r + b i) := by
    rw [show B i = d i * (a i * r + b i) from rfl, ← mul_assoc, hd]
  have hBinj : Function.Injective B := by
    intro i j hij
    by_contra hne
    apply hab hne
    have he : a j * (A * (a i * r + b i)) = a i * (A * (a j * r + b j)) := by
      rw [← hBi i, ← hBi j, hij]
      ring
    have he' : a j * (a i * r + b i) = a i * (a j * r + b j) := by
      apply Nat.eq_of_mul_eq_mul_left hA
      simpa only [mul_left_comm (a j) A, mul_left_comm (a i) A] using he
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_comm (a j) (a i)] at he'
    exact (Nat.add_left_cancel he').symm
  have hform (i) (m : ℕ) : d i * (a i * (q * m + r) + b i) = A * m + B i := by
    rw [← hd i, show B i = d i * (a i * r + b i) from rfl]
    ring
  have hLiouville (i) (m : ℕ) :
      liouville (a i * (q * m + r) + b i) = liouville (d i) * liouville (A * m + B i) := by
    rw [← hform, Arith.liouville_completely_multiplicative _ _ (hdpos i)
      (Nat.add_pos_left (Nat.mul_pos (ha i) (by omega)) _),
      ← mul_assoc, ← pow_two, Arith.liouville_sq _ (hdpos i), one_mul]
  have ht := (uniform_iff_tendsto _).mp (slope k A B hA hB hBinj)
  have h' := ht.const_mul (∏ i, liouville (d i))
  simpa only [mul_zero, ← expect_mul, ← Finset.prod_mul_distrib, ← hLiouville] using h'

private theorem periodic_mul_add (w : ArithmeticSequence) {q r : ℕ}
    (hw : ∀ n : ℕ, 0 < n → w (n + q) = w n) (hr : 0 < r) (m : ℕ) :
    w (q * m + r) = w r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_right_comm, hw _ (by omega), ih]

private theorem periodic_of_mod (w : ArithmeticSequence) {q n m : ℕ}
    (hq : 0 < q) (hw : ∀ j : ℕ, 0 < j → w (j + q) = w j)
    (hn : 0 < n) (hm : 0 < m)
    (h : n % q = m % q) : w n = w m := by
  have hrepr (j : ℕ) : q * (j / q) + j % q = j := by
    simpa only [add_comm] using Nat.mod_add_div j q
  calc
    w n = w (n + q) := (hw n hn).symm
    _ = w (q * (n / q) + (n % q + q)) := by rw [← add_assoc, hrepr]
    _ = w (q * (m / q) + (m % q + q)) := by
      rw [periodic_mul_add w hw (by omega), periodic_mul_add w hw (by omega), h]
    _ = w (m + q) := by rw [← add_assoc, hrepr]
    _ = w m := hw m hm

private theorem residue_tendsto (slope : CommonSlopeSpec.commonSlopeStatement)
    {k q : ℕ} (hq : 0 < q) (r : Fin q) (a b : Fin (k + 1) → ℕ)
    (ha : ∀ i, 0 < a i) (hab : Pairwise (fun i j => a i * b j ≠ a j * b i)) :
    Tendsto (fun x => expect x (fun n =>
      if n % q = r.val then ∏ i, liouville (a i * n + b i) else 0))
      logarithmicFilter (𝓝 0) := by
  -- Use a positive representative in every residue class, including zero.
  let s := r.val + q
  let u : ArithmeticSequence := fun n => ∏ i, liouville (a i * n + b i)
  let v : ArithmeticSequence := fun n => if n % q = r.val then u n else 0
  let z : ArithmeticSequence := fun m => u (q * m + s)
  let d : ArithmeticSequence := fun n => if q ∣ n then (q : ℂ) * z (n / q) else 0
  have hs : 0 < s := by dsimp [s]; omega
  have hmod : s % q = r.val := by simp [s, Nat.mod_eq_of_lt r.isLt]
  have huv := liouville_product_bounded a b ha
  have hv : OneBounded v := fun n hn => by
    dsimp [v]
    split_ifs
    · exact huv n hn
    · simp
  have hz : OneBounded z := fun m _ => huv _ (by omega)
  have heq (n : ℕ) : v (n + s) = (q : ℂ)⁻¹ * d n := by
    have hiff : (n + s) % q = r.val ↔ q ∣ n := by
      rw [← hmod]
      change n + s ≡ s [MOD q] ↔ q ∣ n
      have he : (n + s ≡ 0 + s [MOD q]) ↔ q ∣ n :=
        ⟨fun h => Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' s h),
          fun h => (Nat.modEq_zero_iff_dvd.mpr h).add_right s⟩
      simpa only [zero_add] using he
    dsimp [v, d]
    by_cases hn : q ∣ n
    · simp only [ite_eq_left hn, ite_eq_left (hiff.mpr hn), z, Nat.mul_div_cancel' hn]
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hq.ne' : (q : ℂ) ≠ 0), one_mul]
    · simp only [ite_eq_right hn, ite_eq_right (fun h => hn (hiff.mp h)), mul_zero]
  -- The shift sends the supported terms to multiples of q for the dilation estimate.
  obtain ⟨Cs, _, hCs⟩ := Loglaw.shift s
  obtain ⟨Cd, _, hCd⟩ := Loglaw.dilation q hq
  have htShift := tendsto_zero_of_mass_bound
    (fun x => expect x (fun n => v (n + s)) - expect x v) Cs
    (fun X ω h => hCs X ω v h hv)
  have htDil := tendsto_zero_of_mass_bound
    (fun x => expect x d - expect x z) Cd (fun X ω h => hCd X ω z h hz)
  have htZ : Tendsto (fun x => expect x z) logarithmicFilter (𝓝 0) :=
    progression_tendsto slope hq hs a b ha hab
  have htD : Tendsto (fun x => expect x d) logarithmicFilter (𝓝 0) := by
    simpa only [sub_add_cancel, add_zero] using htDil.add htZ
  have htVShift : Tendsto (fun x => expect x (fun n => v (n + s))) logarithmicFilter (𝓝 0) := by
    simpa only [heq, expect_mul, mul_zero] using htD.const_mul (q : ℂ)⁻¹
  simpa only [sub_sub_cancel, sub_zero] using htVShift.sub htShift

theorem affine_conditional (slope : CommonSlopeSpec.commonSlopeStatement) :
    AffineSpec.affineStatement := by
  classical
  intro k a b ha hab w hw
  obtain ⟨q, hq, hwq⟩ := hw.2
  let v (r : Fin q) : ArithmeticSequence := fun n =>
    if n % q = r.val then ∏ i, liouville (a i * n + b i) else 0
  let c (r : Fin q) := w (r.val + q)
  let f : ArithmeticSequence := fun n => w n * ∏ i, liouville (a i * n + b i)
  have hsum (n : ℕ) (hn : 0 < n) : (∑ r : Fin q, c r * v r n) = f n := by
    let r₀ : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
    have hc : c r₀ = w n := by
      change w (r₀.val + q) = w n
      apply periodic_of_mod w hq hwq (by omega) hn
      simp [r₀]
    rw [sum_eq_single r₀]
    · simp [v, f, r₀, hc]
    · intro r _ hr
      have hne : n % q ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [v, hne]
    · simp
  have hE (x : ℝ × ℝ) : (∑ r : Fin q, c r * expect x (v r)) = expect x f := by
    simp_rw [← expect_mul]
    simp only [expect, LoglawSpec.harmonicExpectation, ← sum_div]
    rw [sum_comm]
    simp_rw [← sum_div]
    congr 1
    apply sum_congr rfl
    intro n hn
    rw [hsum n ((mem_logWindow _ _ _).mp hn).1]
  have ht : Tendsto (fun x => expect x f) logarithmicFilter (𝓝 0) := by
    have h := tendsto_finsetSum (univ : Finset (Fin q)) fun i _ =>
      (residue_tendsto slope hq i a b ha hab).const_mul (c i)
    simp only [mul_zero, sum_const_zero] at h
    change Tendsto (fun x => ∑ r : Fin q, c r * expect x (v r)) _ _ at h
    simpa only [hE] using h
  have hu := (uniform_iff_tendsto _).mpr ht
  intro ε hε
  obtain ⟨cut, hcut⟩ := hu (ε / 2) (by positivity)
  obtain ⟨M, hM0, hM⟩ := Loglaw.massEstimate
  refine ⟨max cut (Real.exp (M + 1)), ?_⟩
  rintro ⟨X, ω⟩ h hc
  have he := hcut (X, ω) h ((le_max_left ..).trans hc)
  rw [abs_of_nonneg (norm_nonneg _)] at he
  have hwpos : 0 < ω := by linarith [h.1]
  have hlog := (Real.le_log_iff_exp_le hwpos).2 ((le_max_right ..).trans hc)
  have hlogpos : 0 < Real.log ω := by linarith
  have hmass : 0 ≤ LoglawSpec.harmonicMass X ω := (Loglaw.probability X ω h).1.le
  have hratio : LoglawSpec.harmonicMass X ω / Real.log ω ≤ 2 := by
    apply (div_le_iff₀ hlogpos).2
    linarith [(abs_le.mp (hM X ω h)).2]
  have hidentity : logAverage X ω f =
      expect (X, ω) f * ((LoglawSpec.harmonicMass X ω : ℂ) / (Real.log ω : ℂ)) := by
    unfold logAverage expect LoglawSpec.harmonicExpectation
    exact (div_mul_div_cancel₀ (by exact_mod_cast (Loglaw.probability X ω h).1.ne')).symm
  change |‖logAverage X ω f‖| < ε
  rw [abs_of_nonneg (norm_nonneg _), hidentity, norm_mul, norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hmass, abs_of_pos hlogpos]
  calc
    _ ≤ ‖expect (X, ω) f‖ * 2 := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
    _ < ε := by linarith

end
end LocalUniformity.Affine

theorem _root_.«LocalUniformity».«Affine».«affine» : _root_.«LocalUniformity».«AffineSpec».«affineStatement» :=
  @_root_.«LocalUniformity».«Affine».«affine_conditional» (@_root_.«LocalUniformity».«CommonSlope».«commonSlope»)
