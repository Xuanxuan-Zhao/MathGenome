import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RatN
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps

open scoped BigOperators Matrix
open LocalUniformity.InvSizeSpec

namespace LocalUniformity.RatN

open RatNSpec

noncomputable section

private theorem power_one_le {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    1 ≤ power A C := one_le_pow₀ (by linarith)

private theorem q_one_le {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ Q A C :=
  Real.one_le_exp (le_trans zero_le_one (power_one_le hA C))

private theorem q_le {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (h : C ≤ D) :
    Q A C ≤ Q A D := (InvSize.boundsMonotone A C D hA h).2

private theorem count_le {A : ℝ} (hA : 2 ≤ A) {C D n : ℕ} (h : C ≤ D)
    (hn : ControlledCount A C n) : ControlledCount A D n :=
  hn.trans (InvSize.boundsMonotone A C D hA h).1

private theorem q_mul {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    Q A C * Q A C ≤ Q A (C + 1) := by
  unfold Q
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold power
  rw [pow_succ]
  nlinarith [mul_nonneg (show 0 ≤ A - 2 by linarith)
    (show 0 ≤ A ^ C by positivity)]

private theorem small_mono {ι : Type} {b : Bool} {A : ℝ} {C D N j : ℕ} {z : ι → ℝ}
    (h : Q A C ≤ Q A D) : Small b A C N j z → Small b A D N j z := by
  rintro ⟨hN, hj, q, a, e, hq, hqC, ha, he⟩
  exact ⟨hN, hj, q, a, e, hq, hqC.trans h, ha, fun i =>
    ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right h (by positivity))⟩⟩

theorem smallRj : smallRjStatement := by
  intro d A C N j z
  constructor
  · rintro ⟨hN, hj, q, a, e, hq, hqC, _, he⟩
    exact ⟨hN, hj, q, a, e, hq, hqC, he⟩
  · rintro ⟨hN, hj, q, a, e, hq, hqC, he⟩
    exact ⟨hN, hj, q, a, e, hq, hqC, by simp, he⟩

theorem smallError : smallErrorStatement := by
  intro ι A C N j z hA
  constructor
  · rintro ⟨hN, hj, q, a, e, hq, hqC, ha, he⟩
    have ha0 := ha rfl
    subst a
    exact ⟨hN, hj, fun i => by simpa [(he i).1] using (he i).2⟩
  · rintro ⟨hN, hj, he⟩
    exact ⟨hN, hj, 1, 0, z, by decide, by simpa using q_one_le hA C,
      fun _ => rfl, fun i => ⟨by simp, he i⟩⟩

private def heightCap (A : ℝ) (C : ℕ) : ℕ := ⌊Q A C⌋₊

private theorem cap_pos {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ heightCap A C :=
  Nat.le_floor (by simpa using q_one_le hA C)

private theorem cap_le (A : ℝ) (C : ℕ) : (heightCap A C : ℝ) ≤ Q A C :=
  Nat.floor_le (Real.exp_nonneg _)

private theorem budget_le {A : ℝ} {C d M : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d) (hM : 1 ≤ M) (hMC : (M : ℝ) ≤ Q A C) (k : ℕ) :
    (RationalOpsSpec.iteratedBudget d M k : ℝ) ≤ Q A ((C + 3) * (3 * k + 1)) := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog : Real.log (M : ℝ) ≤ power A C := by
    have h := Real.log_le_log (show 0 < (M : ℝ) by positivity) hMC
    simpa only [Q, Real.log_exp] using h
  have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hbase : (d : ℝ) + 2 + Real.log (2 * (M : ℝ)) ≤ power A (C + 3) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h1 := power_one_le hA C
    have h8 : (8 : ℝ) ≤ A ^ 3 := by
      exact_mod_cast (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA 3)
    have hb : (8 : ℝ) * power A C ≤ power A (C + 3) := by
      simp only [power, pow_add]
      rw [mul_comm (8 : ℝ)]
      exact mul_le_mul_of_nonneg_left h8 (by positivity)
    exact (show (d : ℝ) + 2 + (Real.log 2 + Real.log (M : ℝ)) ≤ 8 * power A C by
      have hdc : (d : ℝ) ≤ power A C := hd
      linarith).trans hb
  refine (RationalOps.iteratedGrowth d M k d hM le_rfl).2.trans (Real.exp_le_exp.mpr ?_)
  rw [power, pow_mul, ← power]
  exact pow_le_pow_left₀ (by
    have hh : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
    positivity) hbase _

private theorem budget_start (d M : ℕ) :
    M ≤ RationalOpsSpec.iteratedBudget d M 0 := by
  simp [RationalOpsSpec.iteratedBudget]
  exact Nat.le_mul_of_pos_left M (by omega)

private theorem count_bound {A : ℝ} {C n : ℕ} (hA : 2 ≤ A)
    (hn : ControlledCount A C n) :
    ((((2 * heightCap A C + 1) * heightCap A C) ^ n : ℕ) : ℝ) ≤
      Q A ((C + 3) * 4) := by
  let M := heightCap A C
  let B := RationalOpsSpec.iteratedBudget n M 0
  have hM : 1 ≤ M := cap_pos hA C
  have hB : M ≤ B := budget_start n M
  have h := (RationalOps.iteratedGrowth n M 0 n hM le_rfl).1.2.2.2.2.2.2
  have hb : ((2 * M + 1) * M) ^ n ≤ RationalOpsSpec.iteratedBudget n M 1 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega : 2 * M + 1 ≤ 2 * B + 1) hB) _).trans h
  exact (Nat.cast_le.mpr hb).trans (budget_le hA hn hM (cap_le A C) 1)

theorem count : countStatement := by
  classical
  intro C
  refine ⟨(C + 3) * 4, ?_⟩
  intro A ι _ hA hι
  let M := heightCap A C
  obtain ⟨e⟩ := RationalOps.count (ι := ι) M
  let τ := ι → Fin (2 * M + 1) × Fin M
  let : Fintype τ := inferInstanceAs (Fintype (ι → Fin (2 * M + 1) × Fin M))
  refine ⟨Fintype.card τ, ?_, ⟨?_⟩⟩
  · simpa [τ, M] using count_bound hA hι
  · exact (show {f : ι → ℚ // ∀ i, (rationalHeight (f i) : ℝ) ≤ Q A C} ↪
      {f : ι → ℚ // RationalOpsSpec.Bounded M f} from
      ⟨fun f => ⟨f.val, fun i => Nat.le_floor (f.property i)⟩,
        fun _ _ h => Subtype.ext (congrArg (fun y : {f : ι → ℚ // RationalOpsSpec.Bounded M f} => y.val) h)⟩).trans
        (e.trans (Fintype.equivFin τ).toEmbedding)

private theorem clear {ι : Type} [Fintype ι] {A : ℝ} {C : ℕ}
    (hA : 2 ≤ A) (hι : ControlledCount A C (Fintype.card ι))
    (f : ι → ℚ) (hf : ∀ i, ((f i).den : ℝ) ≤ Q A C) :
    ∃ (D : ℕ) (a : ι → ℤ), 0 < D ∧ (D : ℝ) ≤ Q A ((C + 3) * 4) ∧
      ∀ i, f i = (a i : ℚ) / (D : ℚ) := by
  let M := heightCap A C
  obtain ⟨D, hD, hp, he⟩ := RationalOps.commonDenominator f M (cap_pos hA C)
    (fun i => Nat.le_floor (hf i))
  choose a ha using he
  refine ⟨D, a, hp, ?_, ha⟩
  have hM : M ≤ (2 * M + 1) * M := by
    simpa using Nat.mul_le_mul_right M (show 1 ≤ 2 * M + 1 by omega)
  exact (Nat.cast_le.mpr (hD.trans (Nat.pow_le_pow_left hM _))).trans (count_bound hA hι)

private theorem small_of_points {ι : Type} [Fintype ι] {A : ℝ} {C N j : ℕ}
    {b : Bool} {z : ι → ℝ} (hA : 2 ≤ A) (hι : ControlledCount A C (Fintype.card ι))
    (hN : 0 < N) (hj : 0 < j)
    (hz : ∀ i, ∃ (q : ℕ) (a : ℤ) (e : ℝ), 0 < q ∧ (q : ℝ) ≤ Q A C ∧
      (b = false → a = 0) ∧
      z i = (a : ℝ) / (q : ℝ) + e ∧ |e| ≤ Q A C / (N : ℝ) ^ j) :
    Small b A ((C + 3) * 4) N j z := by
  choose q a e hq hqC hzero he herror using hz
  let f : ι → ℚ := fun i => (a i : ℚ) / (q i : ℚ)
  have hf (i : ι) : ((f i).den : ℝ) ≤ Q A C := by
    have h : ((f i).den : ℤ) ∣ (q i : ℤ) := by
      simpa only [f, Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd (a i) (q i : ℤ)
    have hd : (f i).den ∣ q i := by exact_mod_cast h
    exact (Nat.cast_le.mpr (Nat.le_of_dvd (hq i) hd)).trans (hqC i)
  obtain ⟨D, c, hD, hDC, hc⟩ := clear hA hι f hf
  have hc' (i : ι) : (a i : ℝ) / (q i : ℝ) = (c i : ℝ) / (D : ℝ) := by
    simpa only [f, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg (fun x : ℚ => (x : ℝ)) (hc i)
  refine ⟨hN, hj, D, c, e, hD, hDC, ?_, fun i =>
    ⟨(he i).trans (by rw [hc' i]), (herror i).trans
      (div_le_div_of_nonneg_right (q_le hA (by omega)) (by positivity))⟩⟩
  intro hb
  ext i
  have h := hc' i
  rw [hzero i hb, Int.cast_zero, zero_div, eq_comm, div_eq_zero_iff] at h
  exact_mod_cast h.resolve_right (by positivity)

theorem commonDenominator : commonDenominatorStatement := by
  intro C
  refine ⟨(C + 3) * 4, ?_⟩
  intro A N j d hA hd hN hj z hz
  apply (smallRj A _ N j z).mp
  apply small_of_points hA (by simpa using hd) hN hj
  intro i
  obtain ⟨q, a, e, hq, hqC, he, herr⟩ := hz i
  exact ⟨q, a, e, hq, hqC, by simp, he, herr⟩

private def matrixExponent (C : ℕ) : ℕ := (C + C + 3) * 4 + 1

private theorem map_parts {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : ℝ} {C N j : ℕ} (hA : 2 ≤ A)
    (hi : ControlledCount A C (Fintype.card ι)) (hk : ControlledCount A C (Fintype.card κ))
    (T : Matrix ι κ ℚ) (hT : ∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C)
    (q : ℕ) (a : κ → ℤ) (e : κ → ℝ) (hq : 0 < q) (hqC : (q : ℝ) ≤ Q A C)
    (he : ∀ t, |e t| ≤ Q A C / (N : ℝ) ^ j) :
    ∃ (D : ℕ) (c : ι → ℤ), 0 < D ∧ (D : ℝ) ≤ Q A (matrixExponent C) ∧
      (a = 0 → c = 0) ∧
      realMap T (fun t => (a t : ℝ) / (q : ℝ)) = (fun i => (c i : ℝ) / (D : ℝ)) ∧
      ∀ i, |realMap T e i| ≤ Q A (matrixExponent C) / (N : ℝ) ^ j := by
  have hcard : ControlledCount A (C + C) (Fintype.card (ι × κ)) := by
    change (Fintype.card (ι × κ) : ℝ) ≤ A ^ (C + C)
    rw [Fintype.card_prod, Nat.cast_mul, pow_add]
    exact mul_le_mul hi hk (by positivity) (by positivity)
  obtain ⟨D, v, hD, hDC, hv⟩ := clear hA hcard (fun x : ι × κ => T x.1 x.2)
    (fun x => (Nat.cast_le.mpr (le_max_right _ _)).trans
      ((hT x.1 x.2).trans (q_le hA (by omega))))
  let c : ι → ℤ := fun i => ∑ t, v (i, t) * a t
  refine ⟨D * q, c, Nat.mul_pos hD hq, ?_, ?_, ?_, ?_⟩
  · push_cast
    exact (mul_le_mul hDC (hqC.trans (q_le hA (by omega))) (by positivity)
      (Real.exp_nonneg _)).trans (q_mul hA _)
  · intro ha
    simp [c, ha, Pi.zero_def]
  · ext i
    change ∑ t, ((T i t : ℚ) : ℝ) * ((a t : ℝ) / (q : ℝ)) = _
    simp only [c, Int.cast_sum, Int.cast_mul, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    have h := congrArg (fun x : ℚ => (x : ℝ)) (hv (i,t))
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at h
    rw [h]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro i
    let M := heightCap A C
    have hnorm : ‖e‖ ≤ Q A C / (N : ℝ) ^ j :=
      (pi_norm_le_iff_of_nonneg (r := Q A C / (N : ℝ) ^ j)
        (div_nonneg (Real.exp_nonneg _) (by positivity))).2 (fun t => by simpa using he t)
    have hreal := RationalOps.realSize T M (fun i t => Nat.le_floor (hT i t)) e
    have hdim : (Fintype.card κ : ℝ) ≤ Q A C :=
      hk.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have hm : (M : ℝ) ≤ Q A C := cap_le A C
    have hcoef : (Fintype.card κ : ℝ) * (M : ℝ) ≤ Q A (C+1) :=
      (mul_le_mul hdim hm (by positivity) (Real.exp_nonneg _)).trans (q_mul hA C)
    have hq' : Q A (C + 1) * Q A C ≤ Q A (matrixExponent C) :=
      (mul_le_mul_of_nonneg_left (q_le hA (Nat.le_succ _)) (Real.exp_nonneg _)).trans
        ((q_mul hA _).trans (q_le hA (by unfold matrixExponent; omega)))
    calc
      |realMap T e i| ≤ ‖realMap T e‖ := by simpa using norm_le_pi_norm (realMap T e) i
      _ ≤ ((Fintype.card κ : ℝ) * (M : ℝ)) * ‖e‖ := hreal
      _ ≤ Q A (C+1) * (Q A C / (N : ℝ) ^ j) :=
        mul_le_mul hcoef hnorm (norm_nonneg _) (Real.exp_nonneg _)
      _ = (Q A (C+1) * Q A C) / (N : ℝ) ^ j := by rw [mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right hq' (by positivity)

private theorem small_map {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : ℝ} {C N j : ℕ} {b : Bool} (hA : 2 ≤ A)
    (hi : ControlledCount A C (Fintype.card ι)) (hk : ControlledCount A C (Fintype.card κ))
    (T : Matrix ι κ ℚ) (z : κ → ℝ)
    (hT : ∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C)
    (hz : Small b A C N j z) :
    Small b A (matrixExponent C) N j (realMap T z) := by
  obtain ⟨hN, hj, q, a, e, hq, hqC, ha, he⟩ := hz
  obtain ⟨D, c, hD, hDC, hc, heq, herr⟩ :=
    map_parts hA hi hk T hT q a e hq hqC (fun t => (he t).2)
  have hz : z = (fun t => (a t : ℝ) / (q : ℝ)) + e := funext (fun t => (he t).1)
  have hout : realMap T z = (fun i => (c i : ℝ) / (D : ℝ)) + realMap T e := by
    rw [hz, map_add, heq]
  exact ⟨hN, hj, D, c, realMap T e, hD, hDC, fun hb => hc (ha hb),
    fun i => ⟨congrFun hout i, herr i⟩⟩

theorem matrix : matrixStatement := by
  intro C
  exact ⟨matrixExponent C, fun _ _ _ _ _ _ _ hA hi hk T z _ hT hz =>
    small_map hA hi hk T z hT hz⟩

private theorem realMap_mul {ι κ η : Type} [Fintype κ] [Fintype η]
    (T : Matrix ι κ ℚ) (S : Matrix κ η ℚ) (x : η → ℝ) :
    realMap (T * S) x = realMap T (realMap S x) := by
  change (T * S).map (Rat.castHom ℝ) *ᵥ x =
    T.map (Rat.castHom ℝ) *ᵥ (S.map (Rat.castHom ℝ) *ᵥ x)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

private theorem realMap_one {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    realMap (1 : Matrix ι ι ℚ) x = x := by
  change (1 : Matrix ι ι ℚ).map (Rat.castHom ℝ) *ᵥ x = x
  simp [Matrix.map_one, Matrix.one_mulVec]

private theorem inv_mono (n : ℕ) {M B : ℕ} (h : M ≤ B) :
    RationalOpsSpec.inverseBound n M ≤ RationalOpsSpec.inverseBound n B := by
  unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
  gcongr

private theorem sum_mono (n : ℕ) {M B : ℕ} (h : M ≤ B) :
    RationalOpsSpec.sumBound n M ≤ RationalOpsSpec.sumBound n B := by
  unfold RationalOpsSpec.sumBound
  gcongr

private theorem budget_inc (d M k : ℕ) (hM : 1 ≤ M) :
    RationalOpsSpec.iteratedBudget d M k ≤ RationalOpsSpec.iteratedBudget d M (k+1) :=
  (RationalOps.iteratedGrowth d M k d hM le_rfl).1.1

private theorem controlled_section {ι κ : Type} [Fintype ι] [Fintype κ] {A : ℝ} {C : ℕ}
    (hA : 2 ≤ A) (hk : ControlledCount A C (Fintype.card κ))
    (T : Matrix ι κ ℚ) (hT : ∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C) :
    ∃ S : Matrix κ ι ℚ, (∀ i t, (rationalHeight (S i t) : ℝ) ≤ Q A ((C + 3) * 4)) ∧
      ∀ x, realMap T (realMap S (realMap T x)) = realMap T x := by
  let n := Fintype.card κ
  let M := heightCap A C
  have hM : 1 ≤ M := cap_pos hA C
  obtain ⟨S, hS, hTS, _⟩ := RationalOps.section T M hM (fun i t => Nat.le_floor (hT i t))
  have hB : RationalOpsSpec.inverseBound n M ≤ RationalOpsSpec.iteratedBudget n M 1 :=
    (inv_mono n (budget_start n M)).trans (RationalOps.iteratedGrowth n M 0 n hM le_rfl).1.2.2.2.2.1
  refine ⟨S, fun i t =>
    (Nat.cast_le.mpr ((hS i t).trans hB)).trans (budget_le hA hk hM (cap_le A C) 1), ?_⟩
  intro x
  rw [← realMap_mul, ← realMap_mul, hTS]

private theorem real_kernel_eq_range {ι : Type} [Fintype ι] {d k : ℕ}
    (T : Matrix ι (Fin d) ℚ) (L : Matrix (Fin d) ι ℚ)
    (B : Matrix (Fin d) (Fin k) ℚ) (hTL : T * L * T = T)
    (hker : LinearMap.ker T.mulVecLin = LinearMap.range B.mulVecLin) :
    LinearMap.ker (realMap T) = LinearMap.range (realMap B) := by
  classical
  have hTB : T * B = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx : B.mulVecLin x ∈ LinearMap.range B.mulVecLin := ⟨x,rfl⟩
    rw [← hker] at hx
    have hz := LinearMap.mem_ker.mp hx
    simpa [← Matrix.mulVec_mulVec] using hz
  let P : Matrix (Fin d) (Fin d) ℚ := 1 - L * T
  have hTP : T * P = 0 := by
    simp [P, Matrix.mul_sub, ← Matrix.mul_assoc, hTL]
  have hv (t : Fin d) : ∃ x, B *ᵥ x = P.col t := by
    have hx : P.col t ∈ LinearMap.ker T.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one,
        Matrix.mulVec_mulVec, hTP, Matrix.zero_mulVec]
    rw [hker] at hx
    exact hx
  choose v hv using hv
  let V : Matrix (Fin k) (Fin d) ℚ := fun i t => v t i
  have hBV : B * V = P := by
    ext i t
    exact congrFun (hv t) i
  ext x
  constructor
  · intro hx
    refine ⟨realMap V x, ?_⟩
    rw [← realMap_mul, hBV]
    have hzero := LinearMap.mem_ker.mp hx
    have hsub : realMap P x = x - realMap L (realMap T x) := by
      change P.map (Rat.castHom ℝ) *ᵥ x = _
      have hmap : P.map (Rat.castHom ℝ) =
          (1 : Matrix (Fin d) (Fin d) ℚ).map (Rat.castHom ℝ) -
            (L * T).map (Rat.castHom ℝ) := by
        ext i t
        exact map_sub (Rat.castHom ℝ) _ _
      rw [hmap, Matrix.sub_mulVec]
      change realMap 1 x - realMap (L * T) x = _
      rw [realMap_one, realMap_mul]
    simp [hsub, hzero]
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← realMap_mul, hTB]
    simp [realMap]

private def coordinateExponent (C : ℕ) : ℕ := (C + 3) * 13

private theorem coordinates {A : ℝ} {C d : ℕ} {W : Submodule ℝ (Fin d → ℝ)}
    (hA : 2 ≤ A) (hW : ControlledSubspace A C W) :
    ∃ (m : ℕ) (T : Matrix (Fin m) (Fin d) ℚ),
      IsQuotientCoordinateMap A (coordinateExponent C) W T := by
  classical
  obtain ⟨k, B, hd, hk, hB, _, hW⟩ := hW
  let n := max d k
  let M := heightCap A C
  let H := RationalOpsSpec.iteratedBudget n M
  have hM : 1 ≤ M := cap_pos hA C
  have hb (i t) : RationalOpsSpec.height (B i t) ≤ M := Nat.le_floor (hB i t)
  obtain ⟨m, T, L, hm, hTL, hker, hT, _⟩ := RationalOps.quotient B M hM hb
  simp only [Fintype.card_fin] at hm hT
  have hd' : d ≤ n := le_max_left _ _
  have hk' : k ≤ n := le_max_right _ _
  have hm' : m ≤ n := hm.trans hd'
  have hn : ControlledCount A C n := by
    change ((max d k : ℕ) : ℝ) ≤ power A C
    simpa using (max_le hd hk : max (d : ℝ) (k : ℝ) ≤ power A C)
  have h0 : M ≤ H 0 := budget_start n M
  have h01 : H 0 ≤ H 1 := budget_inc n M 0 hM
  have h12 : H 1 ≤ H 2 := budget_inc n M 1 hM
  have h23 : H 2 ≤ H 3 := budget_inc n M 2 hM
  have hI : RationalOpsSpec.inverseBound k M ≤ H 1 :=
    (inv_mono k h0).trans (RationalOps.iteratedGrowth n M 0 k hM hk').1.2.2.2.2.1
  let P := RationalOpsSpec.projectionBound k M (RationalOpsSpec.inverseBound k M)
  have hP : P ≤ H 2 := by
    refine le_trans ?_ (RationalOps.iteratedGrowth n M 1 k hM hk').1.2.2.2.2.2.1
    exact Nat.mul_le_mul_left 2 (sum_mono k (Nat.mul_le_mul (h0.trans h01) hI))
  have hIP : RationalOpsSpec.inverseBound m P ≤ H 3 :=
    (inv_mono m hP).trans (RationalOps.iteratedGrowth n M 2 m hM hm').1.2.2.2.2.1
  have hBd : RationalOpsSpec.sumBound d (P * RationalOpsSpec.inverseBound m P) ≤ H 4 :=
    (sum_mono d (Nat.mul_le_mul (hP.trans h23) hIP)).trans
      (RationalOps.iteratedGrowth n M 3 d hM hd').1.2.2.1
  have hdim : C ≤ coordinateExponent C := by unfold coordinateExponent; omega
  refine ⟨m, T, count_le hA hdim hd,
    count_le hA hdim ((Nat.cast_le.mpr hm).trans hd), ?_, ?_, ?_⟩
  · intro i t
    exact (Nat.cast_le.mpr ((hT i t).trans hBd)).trans (budget_le hA hn hM (cap_le A C) 4)
  · intro y
    exact ⟨realMap L y, by
      change realMap T (realMap L y) = y
      rw [← realMap_mul, hTL, realMap_one]⟩
  · change LinearMap.ker (realMap T) = W
    rw [real_kernel_eq_range T L B (by rw [hTL, Matrix.one_mul]) hker,
      realMap, Matrix.range_mulVecLin]
    exact hW

private theorem quotient_forward {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : ℝ} {C N j : ℕ} {b : Bool} (hA : 2 ≤ A)
    (hi : ControlledCount A C (Fintype.card ι)) (hk : ControlledCount A C (Fintype.card κ))
    (T : Matrix ι κ ℚ) (hT : ∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C)
    (z : κ → ℝ) (hz : Small b A C N j (realMap T z)) :
    ∃ w ∈ LinearMap.ker (realMap T),
      Small b A (matrixExponent ((C + 3) * 4)) N j (z - w) := by
  let E := (C + 3) * 4
  have hCE : C ≤ E := by dsimp [E]; omega
  obtain ⟨S, hS, hTS⟩ := controlled_section hA hk T hT
  let v := realMap S (realMap T z)
  refine ⟨z - v, LinearMap.mem_ker.mpr (by rw [map_sub, hTS z, sub_self]), ?_⟩
  rw [sub_sub_cancel]
  exact small_map hA (count_le hA hCE hk) (count_le hA hCE hi) S _
    hS (small_mono (q_le hA hCE) hz)

private theorem quotient_backward {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : ℝ} {C N j : ℕ} {b : Bool} (hA : 2 ≤ A)
    (hi : ControlledCount A C (Fintype.card ι)) (hk : ControlledCount A C (Fintype.card κ))
    (T : Matrix ι κ ℚ) (hT : ∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C)
    (z : κ → ℝ) (hz : ∃ w ∈ LinearMap.ker (realMap T), Small b A C N j (z - w)) :
    Small b A (matrixExponent C) N j (realMap T z) := by
  obtain ⟨w, hw, hsmall⟩ := hz
  have he : realMap T (z - w) = realMap T z := by
    rw [map_sub, LinearMap.mem_ker.mp hw, sub_zero]
  exact he ▸ small_map hA hi hk T _ hT hsmall

theorem quotient : quotientStatement := by
  intro C
  let E := (C + 3) * 4
  let D := max (coordinateExponent C) (matrixExponent E)
  refine ⟨D, ?_⟩
  intro A d W hA hW
  constructor
  · obtain ⟨m, T, hd, hm, hT, hs, hk⟩ := coordinates hA hW
    have hCD : coordinateExponent C ≤ D := le_max_left _ _
    exact ⟨m, T, count_le hA hCD hd, count_le hA hCD hm,
      fun i t => (hT i t).trans (q_le hA hCD), hs, hk⟩
  · intro N j m T z b hMap
    obtain ⟨hd, hm, hT, _, hk⟩ := hMap
    change LinearMap.ker (realMap T) = W at hk
    have hi : ControlledCount A C (Fintype.card (Fin m)) := by simpa using hm
    have hj : ControlledCount A C (Fintype.card (Fin d)) := by simpa using hd
    constructor
    · intro hz
      obtain ⟨w, hw, he⟩ := quotient_forward hA hi hj T hT z hz
      exact ⟨w, hk ▸ hw, small_mono (q_le hA (le_max_right _ _)) he⟩
    · intro hz
      rw [← hk] at hz
      have hCD : matrixExponent C ≤ D := le_trans
        (by unfold matrixExponent E; omega) (le_max_right _ _)
      exact small_mono (q_le hA hCD) (quotient_backward hA hi hj T hT z hz)

theorem changeCoordinates : changeCoordinatesStatement := by
  intro C
  let E := matrixExponent ((C + 3) * 4)
  refine ⟨matrixExponent E, ?_⟩
  intro A N j d m n hA W T U z b hT hU hz
  obtain ⟨hd, hm, hTb, _, hTk⟩ := hT
  obtain ⟨_, hn, hUb, _, hUk⟩ := hU
  change LinearMap.ker (realMap T) = W at hTk
  change LinearMap.ker (realMap U) = W at hUk
  have hd' : ControlledCount A C (Fintype.card (Fin d)) := by simpa using hd
  have hm' : ControlledCount A C (Fintype.card (Fin m)) := by simpa using hm
  have hn' : ControlledCount A C (Fintype.card (Fin n)) := by simpa using hn
  have hCE : C ≤ E := by unfold E matrixExponent; omega
  obtain ⟨w, hw, he⟩ := quotient_forward hA hm' hd' T hTb z hz
  exact quotient_backward hA (count_le hA hCE hn') (count_le hA hCE hd') U
    (fun i t => (hUb i t).trans (q_le hA hCE)) z
    ⟨w, hUk.symm ▸ hTk ▸ hw, he⟩

theorem quotientMembership : quotientMembershipStatement := by
  intro C
  let E := coordinateExponent C
  let D := max (matrixExponent ((C + 3) * 4)) (matrixExponent E)
  refine ⟨D, ?_⟩
  intro A N j d hA W z
  constructor
  · rintro ⟨m, T, hT, hz⟩
    obtain ⟨hd, hm, hb, _, hk⟩ := hT
    change LinearMap.ker (realMap T) = W at hk
    obtain ⟨w, hw, he⟩ := quotient_forward hA (by simpa using hm) (by simpa using hd)
      T hb z ((smallRj A C N j _).mpr hz)
    exact ⟨w, hk ▸ hw, (smallRj A D N j _).mp
      (small_mono (q_le hA (le_max_left _ _)) he)⟩
  · intro hW hz
    obtain ⟨m, T, hd, hm, hb, hs, hk⟩ := coordinates hA hW
    have hk' : LinearMap.ker (realMap T) = W := hk
    have hED : E ≤ D := le_trans (by unfold matrixExponent; omega) (le_max_right _ _)
    refine ⟨m, T, ⟨count_le hA hED hd, count_le hA hED hm,
      fun i t => (hb i t).trans (q_le hA hED), hs, hk⟩, (smallRj A D N j _).mp ?_⟩
    apply small_mono (q_le hA (le_max_right _ _))
    apply quotient_backward hA (by simpa using hm) (by simpa using hd) T hb z
    obtain ⟨w, hw, he⟩ := hz
    have hCE : C ≤ E := by unfold E coordinateExponent; omega
    exact ⟨w, hk' ▸ hw, small_mono (q_le hA hCE) ((smallRj A C N j _).mpr he)⟩

private theorem controlled_kernel {ι : Type} [Fintype ι] {A : ℝ} {C d : ℕ}
    (hA : 2 ≤ A) (hi : ControlledCount A C (Fintype.card ι)) (hd : ControlledCount A C d)
    (T : Matrix ι (Fin d) ℚ) (hT : ∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C) :
    ControlledSubspace A ((C + 3) * 7) (LinearMap.ker (realMap T)) := by
  classical
  let n := max (Fintype.card ι) d
  let M := heightCap A C
  let H := RationalOpsSpec.iteratedBudget n M
  have hM : 1 ≤ M := cap_pos hA C
  have hb : RationalOpsSpec.MatrixBounded M T := fun i t => Nat.le_floor (hT i t)
  obtain ⟨r, B, hr, hli, hker, hB⟩ := RationalOps.kernelBasis T M hM hb
  obtain ⟨L, _, hTL, _⟩ := RationalOps.section T M hM hb
  simp only [Fintype.card_fin] at hr hB
  have hd' : d ≤ n := le_max_right _ _
  have hi' : Fintype.card ι ≤ n := le_max_left _ _
  have hn : ControlledCount A C n := by
    change ((max (Fintype.card ι) d : ℕ) : ℝ) ≤ power A C
    simpa using (max_le hi hd : max (Fintype.card ι : ℝ) (d : ℝ) ≤ power A C)
  have h0 : M ≤ H 0 := budget_start n M
  have h01 : H 0 ≤ H 1 := budget_inc n M 0 hM
  have hI : RationalOpsSpec.inverseBound d M ≤ H 1 :=
    (inv_mono d h0).trans (RationalOps.iteratedGrowth n M 0 d hM hd').1.2.2.2.2.1
  have hP : RationalOpsSpec.projectionBound (Fintype.card ι) M
      (RationalOpsSpec.inverseBound d M) ≤ H 2 := by
    refine le_trans ?_ (RationalOps.iteratedGrowth n M 1 _ hM hi').1.2.2.2.2.2.1
    exact Nat.mul_le_mul_left 2 (sum_mono _ (Nat.mul_le_mul (h0.trans h01) hI))
  have hone (i t) : RationalOpsSpec.height (B i t) ≤ H 2 := (hB i t).trans hP
  have hH : 1 ≤ H 2 := hM.trans (h0.trans (h01.trans (budget_inc n M 1 hM)))
  obtain ⟨S, _, hS, _⟩ := RationalOps.section B (H 2) hH hone
  have hinj := Matrix.mulVec_injective_iff.mpr hli
  have hSB : S * B = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    apply hinj
    rw [Matrix.one_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hS]
  have hli' : LinearIndependent ℝ (B.map ((↑) : ℚ → ℝ)).col := by
    apply Matrix.mulVec_injective_iff.mp
    have hinv : Function.LeftInverse (realMap S) (realMap B) := fun y => by
      rw [← realMap_mul, hSB, realMap_one]
    exact hinv.injective
  have hCD : C ≤ (C + 3) * 7 := by omega
  refine ⟨r, B, count_le hA hCD hd, count_le hA hCD ((Nat.cast_le.mpr hr).trans hd),
    fun i t => (Nat.cast_le.mpr (hone i t)).trans (budget_le hA hn hM (cap_le A C) 2), hli', ?_⟩
  rw [real_kernel_eq_range T L B hTL hker.symm, realMap, Matrix.range_mulVecLin]
  rfl

theorem intersection : intersectionStatement := by
  classical
  intro C
  let E := coordinateExponent C
  let F := matrixExponent E
  let J := F + F
  let K := (J + 3) * 4
  refine ⟨matrixExponent ((K + 3) * 4), ?_⟩
  intro A N j d l hA hN hj hd hl W z b hW hz
  have hCE : C ≤ E := by unfold E coordinateExponent; omega
  have hEF : E ≤ F := by unfold F matrixExponent; omega
  have hFJ : F ≤ J := by dsimp [J]; omega
  have hJK : J ≤ K := by dsimp [K]; omega
  choose m T hT using fun i => coordinates hA (hW i)
  let ι := (i : Fin l) × Fin (m i)
  let : Fintype ι := inferInstanceAs (Fintype ((i : Fin l) × Fin (m i)))
  let S : Matrix ι (Fin d) ℚ := fun i t => T i.1 i.2 t
  have hrow (i : Fin l) : ControlledCount A E (m i) := (hT i).2.1
  have hc : ControlledCount A J (Fintype.card ι) := by
    change (Fintype.card ((i : Fin l) × Fin (m i)) : ℝ) ≤ _
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, J, power, pow_add]
    calc
      ∑ i, (m i : ℝ) ≤ ∑ _i : Fin l, A ^ F :=
        Finset.sum_le_sum (fun i _ => count_le hA hEF (hrow i))
      _ = (l : ℝ) * A ^ F := by simp
      _ ≤ A ^ F * A ^ F :=
        mul_le_mul_of_nonneg_right (count_le hA (hCE.trans hEF) hl) (by positivity)
  have hdE : ControlledCount A E (Fintype.card (Fin d)) := by
    simpa using count_le hA hCE hd
  have hvals (i : Fin l) : Small b A F N j (realMap (T i) z) := by
    obtain ⟨_, hm, ht, _, hker⟩ := hT i
    change LinearMap.ker (realMap (T i)) = W i at hker
    apply quotient_backward hA (by simpa using hm) hdE _ ht
    obtain ⟨w, hw, he⟩ := hz i
    exact ⟨w, hker ▸ hw, small_mono (q_le hA hCE) he⟩
  have happ : Small b A K N j (realMap S z) := by
    apply small_of_points hA hc hN hj
    rintro ⟨i, t⟩
    obtain ⟨_, _, q, a, e, hq, hqC, ha, he⟩ := hvals i
    exact ⟨q, a t, e t, hq, hqC.trans (q_le hA hFJ), fun hb => by simp [ha hb],
      (he t).1, (he t).2.trans (div_le_div_of_nonneg_right (q_le hA hFJ) (by positivity))⟩
  have hSK : ∀ i t, (rationalHeight (S i t) : ℝ) ≤ Q A K :=
    fun i t => ((hT i.1).2.2.1 i.2 t).trans (q_le hA (hEF.trans (hFJ.trans hJK)))
  obtain ⟨w, hw, he⟩ := quotient_forward hA (count_le hA hJK hc)
    (count_le hA (hEF.trans (hFJ.trans hJK)) hdE) S hSK z happ
  have hker : LinearMap.ker (realMap S) = ⨅ i, W i := by
    ext x
    rw [Submodule.mem_iInf]
    constructor
    · intro hx i
      have hk := (hT i).2.2.2.2
      change LinearMap.ker (realMap (T i)) = W i at hk
      rw [← hk, LinearMap.mem_ker]
      exact funext (fun t => congrFun (LinearMap.mem_ker.mp hx) ⟨i,t⟩)
    · intro hx
      rw [LinearMap.mem_ker]
      ext ⟨i,t⟩
      have hk := (hT i).2.2.2.2
      change LinearMap.ker (realMap (T i)) = W i at hk
      exact congrFun (LinearMap.mem_ker.mp (hk.symm ▸ hx i)) t
  have hEK : E ≤ K := hEF.trans (hFJ.trans hJK)
  have hsub := controlled_kernel hA (count_le hA hJK hc)
    (count_le hA hEK (count_le hA hCE hd)) S hSK
  rw [hker] at hsub
  obtain ⟨r, B, hdB, hrB, hB, hli, hspan⟩ := hsub
  have hBD : (K + 3) * 7 ≤ matrixExponent ((K + 3) * 4) := by
    unfold matrixExponent
    omega
  exact ⟨⟨r, B, count_le hA hBD hdB, count_le hA hBD hrB,
    fun i t => (hB i t).trans (q_le hA hBD), hli, hspan⟩, w, hker ▸ hw, he⟩

private theorem matrix_height_mul {ι κ η : Type} [Fintype κ]
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A) (hk : ControlledCount A C (Fintype.card κ))
    (T : Matrix ι κ ℚ) (B : Matrix κ η ℚ)
    (hT : ∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C)
    (hB : ∀ i t, (rationalHeight (B i t) : ℝ) ≤ Q A C) :
    ∀ i t, (rationalHeight ((T * B) i t) : ℝ) ≤ Q A ((C + 3) * 4) := by
  let n := Fintype.card κ
  let M := heightCap A C
  have hM : 1 ≤ M := cap_pos hA C
  have h0 := budget_start n M
  have h := RationalOps.matrixProduct T B M M hM hM
    (fun i t => Nat.le_floor (hT i t)) (fun i t => Nat.le_floor (hB i t))
  have he : RationalOpsSpec.sumBound n (M * M) ≤ RationalOpsSpec.iteratedBudget n M 1 :=
    (sum_mono n (Nat.mul_le_mul h0 h0)).trans (RationalOps.iteratedGrowth n M 0 n hM le_rfl).1.2.2.1
  exact fun i t => (Nat.cast_le.mpr ((h i t).trans he)).trans (budget_le hA hk hM (cap_le A C) 1)

theorem liftWithin : liftWithinStatement := by
  intro C
  let E := (C + 3) * 4
  let F := (E + 3) * 4
  let G := (F + 3) * 4
  refine ⟨matrixExponent G, ?_⟩
  intro A N j d m hA U W T z b hU hz hT hsmall
  obtain ⟨k, B, hd, hk, hB, _, hspan⟩ := hU
  obtain ⟨_, hm, hTb, _, hker⟩ := hT
  change LinearMap.ker (realMap T) = W at hker
  have hCE : C ≤ E := by dsimp [E]; omega
  have hEF : E ≤ F := by dsimp [E, F]; omega
  have hFG : F ≤ G := by dsimp [F, G]; omega
  have hCF : C ≤ F := hCE.trans hEF
  have hCG : C ≤ G := hCF.trans hFG
  have hd' : ControlledCount A C (Fintype.card (Fin d)) := by simpa using hd
  have hm' : ControlledCount A C (Fintype.card (Fin m)) := by simpa using hm
  have hk' : ControlledCount A C (Fintype.card (Fin k)) := by simpa using hk
  have hU : LinearMap.range (realMap B) = U := by
    rw [realMap, Matrix.range_mulVecLin]
    exact hspan
  have hz' : z ∈ LinearMap.range (realMap B) := hU ▸ hz
  obtain ⟨x, hx⟩ := hz'
  let P := T * B
  have hP := matrix_height_mul hA hd' T B hTb hB
  obtain ⟨S, hS, hPS⟩ := controlled_section hA (count_le hA hCE hk') P hP
  let R := B * S
  have hR := matrix_height_mul hA (count_le hA hCF hk') B S
    (fun i t => (hB i t).trans (q_le hA hCF)) hS
  have hfix : realMap T (realMap R (realMap T z)) = realMap T z := by
    simpa only [P, R, realMap_mul, hx] using hPS x
  have hRmem (y : Fin m → ℝ) : realMap R y ∈ U := by
    rw [← hU, realMap_mul]
    exact ⟨_, rfl⟩
  obtain ⟨_, _, q, a, e, hq, hqC, ha, he⟩ := hsmall
  obtain ⟨D, c, hD, hDC, hc, hrat, herr⟩ := map_parts hA
    (count_le hA hCG hd') (count_le hA hCG hm') R hR q a e hq
    (hqC.trans (q_le hA hCG))
    (fun i => (he i).2.trans (div_le_div_of_nonneg_right (q_le hA hCG) (by positivity)))
  let w := z - realMap R (realMap T z)
  have hw : w ∈ W := by
    rw [← hker, LinearMap.mem_ker]
    change realMap T (z - realMap R (realMap T z)) = 0
    rw [map_sub, hfix, sub_self]
  refine ⟨w, D, c, realMap R e, ⟨U.sub_mem hz (hRmem _), hw⟩, hrat ▸ hRmem _,
    hRmem _, hD, hDC, fun hb => hc (ha hb), fun i => ⟨?_, herr i⟩⟩
  have hv : realMap T z = (fun i => (a i : ℝ) / (q : ℝ)) + e :=
    funext (fun i => (he i).1)
  have hv' (i : Fin d) : realMap R (realMap T z) i =
      (c i : ℝ) / (D : ℝ) + realMap R e i := by
    rw [hv, map_add, hrat]
    rfl
  change z i = z i - realMap R (realMap T z) i + (c i : ℝ) / (D : ℝ) + realMap R e i
  rw [hv']
  ring

end

end LocalUniformity.RatN
