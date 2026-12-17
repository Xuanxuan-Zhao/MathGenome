import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PartitionPacking
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AffineSignCount
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace ArithmeticShiftLaws.PartitionPacking

open AffineSignCount

private abbrev Exponents (a D : ℕ) := Fin a → Fin (D + 1)

private noncomputable def monomialCoordinates {a : ℕ} (D : ℕ)
    (x : Point a) : Exponents a D → ℝ :=
  fun e => ∏ b, x b ^ (e b : ℕ)

private theorem eval_monomialCoordinates {n a D : ℕ} (j : Fin n)
    (p : MvPolynomial (Fin n × Fin a) ℝ) (hp : p.totalDegree ≤ D)
    (y : OtherPoints n a j) :
    ∃ L : (Exponents a D → ℝ) →ₗ[ℝ] ℝ, ∀ x : Point a,
      L (monomialCoordinates D x) =
        MvPolynomial.eval (fun i => if h : i.1 = j then x i.2 else y ⟨i.1, h⟩ i.2) p := by
  classical
  let e (s : p.support) : Exponents a D := fun b =>
    ⟨s.val (j, b), Nat.lt_succ_of_le
      ((MvPolynomial.le_degreeOf_of_mem_support _ s.property).trans
        ((p.degreeOf_le_totalDegree _).trans hp))⟩
  let coeff (s : p.support) : ℝ :=
    p.coeff s.val * ∏ i : Fin n, if h : i = j then 1 else
      ∏ b : Fin a, y ⟨i, h⟩ b ^ s.val (i, b)
  refine ⟨∑ s : p.support, LinearMap.smulRight (LinearMap.proj (e s)) (coeff s), ?_⟩
  intro x
  rw [MvPolynomial.eval_eq']
  conv_rhs => rw [← Finset.sum_attach]
  simp only [Finset.univ_eq_attach, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.prod_prod_type]
  have hs : (∏ i : Fin n, ∏ b : Fin a,
      (if h : i = j then x b else y ⟨i, h⟩ b) ^ s.val (i, b)) =
      (∏ i : Fin n, if i = j then ∏ b : Fin a, x b ^ s.val (j, b) else 1) *
        (∏ i : Fin n, if h : i = j then 1 else
          ∏ b : Fin a, y ⟨i, h⟩ b ^ s.val (i, b)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi]
  rw [hs]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true, monomialCoordinates, e, coeff]
  ring

theorem polynomialTraces : Specs.PolynomialTraces := by
  classical
  intro n a r D
  let h := Fintype.card (Exponents a D)
  let K := (h + 1) * (2 * r + 1) ^ h
  refine ⟨K + h, ?_⟩
  intro j p hp rule q ys
  let := Classical.decEq (Fin q × Fin r)
  choose L hL using fun z : Fin q × Fin r =>
    eval_monomialCoordinates j (p z.2) (hp z.2) (ys z.1)
  let f (z : Fin q × Fin r) := (L z).toAffineMap
  let signs (v : Exponents a D → ℝ) (z : Fin q × Fin r) := threeWaySign (f z v)
  let decode (s : Fin q × Fin r → Bool × Bool) (i : Fin q) := rule fun k => s (i, k)
  have hs (x : Point a) : (fun i => booleanSection j p rule x (ys i)) =
      decode (signs (monomialCoordinates D x)) := by
    funext i
    unfold booleanSection decode signs
    congr 1
    funext k
    congr 1
    exact (hL (i, k) x).symm
  have hincl : traces (fun _ => True) (fun x i => booleanSection j p rule x (ys i)) ⊆
      (traces (fun _ => True) signs).image decode := by
    intro b hb
    simp only [traces, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨x, rfl⟩ := hb
    rw [hs]
    apply Finset.mem_image_of_mem
    simp only [traces, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨monomialCoordinates D x, rfl⟩
  have hcount : (traces (fun _ => True) signs).card ≤ (h + 1) * (2 * (q * r) + 1) ^ h := by
    simpa [signs, h, Fintype.card_prod] using threeWaySigns f
  refine ((Finset.card_le_card hincl).trans Finset.card_image_le).trans (hcount.trans ?_)
  have hqr : 2 * (q * r) + 1 ≤ (2 * r + 1) * (q + 1) := by
    calc
      2 * (q * r) + 1 = (2 * r) * q + 1 := by ring
      _ ≤ (2 * r) * q + 2 * r + q + 1 := by omega
      _ = (2 * r + 1) * (q + 1) := by ring
  calc
    (h + 1) * (2 * (q * r) + 1) ^ h ≤ (h + 1) * ((2 * r + 1) * (q + 1)) ^ h :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqr _)
    _ = K * (q + 1) ^ h := by rw [mul_pow, ← mul_assoc]
    _ ≤ (K + h) * (q + 1) ^ (K + h) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega) (by omega))


private theorem agreement_sum_pow {Y : Type} [Fintype Y] (w : Y → ℝ)
    (f g : Y → Bool) (q : ℕ) :
    (∑ ys : Fin q → Y, if ∀ t, f (ys t) = g (ys t) then ∏ t, w (ys t) else 0) =
      (∑ y, if f y = g y then w y else 0) ^ q := by
  classical
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro ys _
  by_cases h : ∀ t, f (ys t) = g (ys t)
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨t, ht⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm

private theorem agreement_pow_le {m : ℕ} {δ u : ℝ}
    (hδ : 0 < δ) (hu : 0 ≤ u) (hub : u ≤ 1 - δ) :
    u ^ sampleSize m δ ≤ ((m : ℝ) + 1)⁻¹ ^ 3 := by
  have hbase : u ≤ Real.exp (-δ) := hub.trans (by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ))
  have hceil := (div_le_iff₀ hδ).mp (Nat.le_ceil (3 * Real.log ((m : ℝ) + 1) / δ))
  change 3 * Real.log ((m : ℝ) + 1) ≤ (sampleSize m δ : ℝ) * δ at hceil
  calc
    u ^ sampleSize m δ ≤ Real.exp (-δ) ^ sampleSize m δ :=
      pow_le_pow_left₀ hu hbase _
    _ = Real.exp ((sampleSize m δ : ℝ) * (-δ)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-(3 * Real.log ((m : ℝ) + 1))) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = ((m : ℝ) + 1)⁻¹ ^ 3 := by
      have he := Real.exp_nat_mul (Real.log ((m : ℝ) + 1)) 3
      norm_num at he
      rw [Real.exp_neg, he, Real.exp_log (by positivity), inv_pow]

theorem separatingSample : Specs.SeparatingSample := by
  classical
  intro Y M _ _ w hw hw₁ δ hδ f hsep
  let m := Fintype.card M
  let q := sampleSize m δ
  let W (ys : Fin q → Y) := ∏ t, w (ys t)
  let bad (ij : M × M) (ys : Fin q → Y) : ℝ :=
    if ij.1 ≠ ij.2 ∧ ∀ t, f ij.1 (ys t) = f ij.2 (ys t) then W ys else 0
  have hW (ys : Fin q → Y) : 0 ≤ W ys := Finset.prod_nonneg fun t _ => hw (ys t)
  have hbad (ij : M × M) (ys : Fin q → Y) : 0 ≤ bad ij ys := by
    unfold bad
    split
    · exact hW ys
    · exact le_rfl
  have hmass : ∑ ys, W ys = 1 := by
    rw [← Fintype.sum_pow, hw₁, one_pow]
  have hpair (ij : M × M) : ∑ ys, bad ij ys ≤ ((m : ℝ) + 1)⁻¹ ^ 3 := by
    by_cases hij : ij.1 = ij.2
    · simp [bad, hij]
      positivity
    have hij' : ij.1 ≠ ij.2 := hij
    have heq (ys : Fin q → Y) : bad ij ys =
        (if ∀ t, f ij.1 (ys t) = f ij.2 (ys t) then ∏ t, w (ys t) else 0) := by
      by_cases hh : ∀ t, f ij.1 (ys t) = f ij.2 (ys t) <;> simp [bad, hij', hh, W]
    simp_rw [heq]
    rw [agreement_sum_pow]
    let u := ∑ y, if f ij.1 y = f ij.2 y then w y else 0
    have hu : 0 ≤ u := Finset.sum_nonneg fun y _ => by
      split
      · exact hw y
      · exact le_rfl
    have hunder : u + disagreement w (f ij.1) (f ij.2) = 1 := by
      rw [disagreement, show u = _ from rfl, ← Finset.sum_add_distrib, ← hw₁]
      apply Finset.sum_congr rfl
      intro y _
      by_cases he : f ij.1 y = f ij.2 y <;> simp [he]
    exact agreement_pow_le hδ hu (by linarith [hsep ij.1 ij.2 hij])
  by_contra! hnone
  have hunion (ys : Fin q → Y) : W ys ≤ ∑ ij, bad ij ys := by
    by_cases hinj : Function.Injective (fun i t => f i (ys t))
    · exact (le_of_not_gt fun hp => hnone ys hp hinj).trans (Finset.sum_nonneg fun ij _ => hbad ij ys)
    obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hinj
    have hbij : bad (i, j) ys = W ys := ite_eq_left ⟨hij, congrFun he⟩
    rw [← hbij]
    exact Finset.single_le_sum (fun ij _ => hbad ij ys) (Finset.mem_univ (i, j))
  have hnum : (m : ℝ) * m * (((m : ℝ) + 1)⁻¹ ^ 3) < 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), one_mul]
    have hm : 0 ≤ (m : ℝ) := by positivity
    nlinarith [sq_nonneg (m : ℝ), pow_nonneg hm 3]
  have htotal : (∑ ys, W ys) < 1 := calc
    _ ≤ ∑ ys, ∑ ij, bad ij ys := Finset.sum_le_sum fun ys _ => hunion ys
    _ = ∑ ij, ∑ ys, bad ij ys := Finset.sum_comm
    _ ≤ ∑ _ij : M × M, ((m : ℝ) + 1)⁻¹ ^ 3 :=
      Finset.sum_le_sum fun ij _ => hpair ij
    _ < 1 := by simpa [Fintype.card_prod, m] using hnum
  linarith


private theorem bounded_of_sample_growth (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ m, m ≤ C * (sampleSize m δ + 1) ^ C → m ≤ B := by
  let K : ℝ := 3 / δ + 2
  let A : ℝ := C * K ^ C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hden : 0 < 2 * (A + 1) := by positivity
  have hnat : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have he := (Real.isLittleO_pow_log_id_atTop (n := C)).bound
    (show 0 < (2 * (A + 1))⁻¹ by positivity)
  have hev := hnat.eventually (he.and (Filter.eventually_ge_atTop (Real.exp 1)))
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max b 2, ?_⟩
  intro m hm
  by_contra! hlarge
  obtain ⟨hlog, hx⟩ := hb m ((le_max_left b 2).trans hlarge.le)
  have hlog₁ : 1 ≤ Real.log ((m : ℝ) + 1) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  change ‖Real.log ((m : ℝ) + 1) ^ C‖ ≤ (2 * (A + 1))⁻¹ * ‖(m : ℝ) + 1‖ at hlog
  have hlog₀ : 0 ≤ Real.log ((m : ℝ) + 1) := by linarith
  rw [Real.norm_of_nonneg (pow_nonneg hlog₀ _),
    Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)] at hlog
  have hq : (sampleSize m δ : ℝ) + 1 ≤ K * Real.log ((m : ℝ) + 1) := by
    have harg : 0 ≤ 3 * Real.log ((m : ℝ) + 1) / δ := by positivity
    have hceil := Nat.ceil_lt_add_one harg
    change (sampleSize m δ : ℝ) < 3 * Real.log ((m : ℝ) + 1) / δ + 1 at hceil
    calc
      _ ≤ 3 * Real.log ((m : ℝ) + 1) / δ + 2 := by linarith
      _ = (3 / δ) * Real.log ((m : ℝ) + 1) + 2 := by ring
      _ ≤ K * Real.log ((m : ℝ) + 1) := by dsimp [K]; nlinarith
  have hcoef : A * (2 * (A + 1))⁻¹ ≤ (1 : ℝ) / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hden]
    linarith
  have hm₂ : (2 : ℝ) ≤ m := by
    exact_mod_cast (le_max_right b 2).trans hlarge.le
  have hcast : (m : ℝ) ≤ C * ((sampleSize m δ : ℝ) + 1) ^ C := by exact_mod_cast hm
  have hcontr : (m : ℝ) < m := calc
    (m : ℝ) ≤ C * ((sampleSize m δ : ℝ) + 1) ^ C := hcast
    _ ≤ C * (K * Real.log ((m : ℝ) + 1)) ^ C :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)
    _ = A * Real.log ((m : ℝ) + 1) ^ C := by rw [mul_pow, ← mul_assoc]
    _ ≤ A * ((2 * (A + 1))⁻¹ * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlog hA
    _ ≤ (1 / 2) * ((m : ℝ) + 1) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ < m := by linarith
  exact lt_irrefl _ hcontr

theorem polynomialPacking : Specs.PolynomialPacking := by
  classical
  intro n a r D δ hδ
  obtain ⟨C, hC⟩ := polynomialTraces n a r D
  obtain ⟨B, hB⟩ := bounded_of_sample_growth C hδ
  refine ⟨B, ?_⟩
  intro j p hp rule Y M _ _ w hw hw₁ y x hsep
  obtain ⟨ys, _, hinj⟩ := separatingSample w hw hw₁ δ hδ
    (fun i t => booleanSection j p rule (x i) (y t)) hsep
  let T := traces (fun _ => True)
    (fun z t => booleanSection j p rule z (y (ys t)))
  have hmem (i : M) : (fun t => booleanSection j p rule (x i) (y (ys t))) ∈ T := by
    simp only [T, traces, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x i, rfl⟩
  let encode (i : M) : T := ⟨_, hmem i⟩
  refine hB _ ((Fintype.card_le_of_injective encode ?_).trans ?_)
  · intro i l he
    exact hinj (congrArg Subtype.val he)
  · simpa [T] using hC j p hp rule _ (y ∘ ys)

end ArithmeticShiftLaws.PartitionPacking
