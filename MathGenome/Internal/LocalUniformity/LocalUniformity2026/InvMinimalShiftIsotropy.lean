import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMinimalShiftIsotropy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.DenseRecurrence
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvBracketSlice
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.InvMinimalShiftIsotropy

open InvPairSpec InvPolySpec InvSizeSpec InvHitsSpec InvVerticalSpec InvLatticeSpec
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

open private q_square_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair
open private controlled_kernel quotient_forward matrixExponent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private controlled_section small_of_points clear q_le small_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private matrix_height_mul realMap_mul small_map power_one_le q_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private norm_le_sum_abs double_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvBracketSlice
open private height_abs height_mono height_sum_mul power_le_Q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical

noncomputable abbrev unitIndex {r k : ℕ} := @InvMinimalShiftIsotropySpec.unitIndex r k
noncomputable abbrev linearMonomialCoefficient {k r : ℕ} := @InvMinimalShiftIsotropySpec.linearMonomialCoefficient k r

theorem unitIndex_degree {r k : ℕ} (hk : 1 ≤ k) (i : Fin r) :
    totalDegree (unitIndex hk i).val = 1 := by
  classical
  simp [unitIndex, InvMinimalShiftIsotropySpec.unitIndex, totalDegree, Pi.single_apply, Finset.sum_ite_eq']

theorem unitIndex_injective {r k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (unitIndex (r := r) hk) := by
  classical
  intro i j h
  by_contra hne
  have hh := congrArg (fun β : MultiIndex r k => β.val i) h
  simp [unitIndex, InvMinimalShiftIsotropySpec.unitIndex, hne] at hh

theorem exists_unitIndex_of_degree_one {r k : ℕ} (hk : 1 ≤ k) (β : MultiIndex r k)
    (hβ : totalDegree β.val = 1) : ∃ i, β = unitIndex hk i := by
  classical
  have hex : ∃ i, 0 < β.val i := by
    by_contra! h
    have hz : ∀ i, β.val i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    simp [totalDegree, hz] at hβ
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
  have hh := Finset.sum_erase_add (s := Finset.univ) β.val (Finset.mem_univ i)
  change _ + β.val i = totalDegree β.val at hh
  have hsum : ∑ j ∈ Finset.univ.erase i, β.val j = 0 := by omega
  by_cases hij : j = i
  · subst j
    have h : β.val i = 1 := by omega
    simpa [unitIndex, InvMinimalShiftIsotropySpec.unitIndex] using h
  · have hb := Finset.single_le_sum (f := β.val) (fun j _ => Nat.zero_le (β.val j))
      (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
    have h : β.val j = 0 := by omega
    simpa [unitIndex, InvMinimalShiftIsotropySpec.unitIndex, Pi.single_apply, hij, Ne.symm hij] using h

theorem monomial_unitIndex {r k : ℕ} (hk : 1 ≤ k) (x : Fin r → ℝ) (i : Fin r) :
    monomial (unitIndex hk i).val x = x i := by
  classical
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp [unitIndex, InvMinimalShiftIsotropySpec.unitIndex]
  · intro j _ hj
    simp [unitIndex, InvMinimalShiftIsotropySpec.unitIndex, hj]
  · simp

theorem sum_linear_indices {r k : ℕ} {E : Type*} [AddCommMonoid E]
    (hk : 1 ≤ k) (f : MultiIndex r k → E) :
    (∑ β, if totalDegree β.val = 1 then f β else 0) = ∑ i, f (unitIndex hk i) := by
  classical
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun β : MultiIndex r k => totalDegree β.val = 1) =
      Finset.univ.image (unitIndex hk) := by
    ext β
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := exists_unitIndex_of_degree_one hk β (Finset.mem_filter.mp h).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · rintro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      simp [unitIndex_degree]
  rw [hset, Finset.sum_image]
  exact fun _ _ _ _ h => unitIndex_injective hk h

/-- A varying denominator on the set of shifts can be fixed before applying
dense polynomial recurrence. The resulting bounds are uniform in the order. -/
theorem recurrenceOfSmall (r k C : ℕ) : ∃ D L : ℕ,
    ∀ (A : ℝ) (N j : ℕ), 2 ≤ A → LongEnough A L N → 0 < j →
    ∀ (c : Exponent r k → ℝ) (H : Finset (Point r)),
      (∀ h ∈ H, InBox N h) →
      (N : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
      (∀ h ∈ H, Rj A C N j (fun _ : Fin 1 => evaluate c h)) →
      ∀ β, Rj A D N (j + weight β) (fun _ : Fin 1 => c β) := by
  classical
  obtain ⟨E, hchoose⟩ := InvPair.commonChoices r C
  let K := max E (C + 1)
  obtain ⟨F, L, hrec⟩ := DenseRecurrence.recurrence r k K
  let D := max C F + 1
  refine ⟨D, L, ?_⟩
  intro A N j hA hN hj c H hbox hd hh β
  have hqmono {a b : ℕ} (hab : a ≤ b) : Q A a ≤ Q A b :=
    (InvSize.boundsMonotone A a b hA hab).2
  have hqpos (a : ℕ) : 0 < Q A a := Real.exp_pos _
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN.1
  choose q a err hq hqbd happrox using fun h : H => (hh h h.property).2.2
  let t := ⌊Q A C⌋₊
  have ht : (t : ℝ) ≤ Q A C := Nat.floor_le (hqpos C).le
  let ix (h : H) : Fin t := ⟨q h - 1, by
    have hb : q h ≤ t := Nat.le_floor (hqbd h)
    have hp := hq h
    omega⟩
  have hcard : 0 < (H.card : ℝ) := (div_pos (pow_pos hNpos r) (hqpos C)).trans_le hd
  obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by exact_mod_cast hcard)
  let f (h : Point r) : Fin t := if hh' : h ∈ H then ix ⟨h, hh'⟩ else ix ⟨h₀, hh₀⟩
  obtain ⟨b, hb⟩ := hchoose A N hA hN.1 H t f ht hd
  let U := H.filter (fun h => f h = b)
  let q₀ := b.val + 1
  have hq₀ : 0 < (q₀ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hq₀bd : (q₀ : ℝ) ≤ Q A C := (Nat.cast_le.mpr b.isLt).trans ht
  have hU (h : Point r) (hh' : h ∈ U) :
      ScalarLeadingSpec.integerDistance (evaluate (fun α => (q₀ : ℝ) * c α) h) ≤
        Q A K / (N : ℝ) ^ j := by
    obtain ⟨hh'', hf⟩ := Finset.mem_filter.mp hh'
    dsimp [f] at hf
    rw [dite_eq_left hh''] at hf
    have hqeq : q ⟨h, hh''⟩ = q₀ := by
      have he := congrArg Fin.val hf
      change q ⟨h, hh''⟩ - 1 = b.val at he
      have hp := hq ⟨h, hh''⟩
      omega
    obtain ⟨he, herr⟩ := happrox ⟨h, hh''⟩ (0 : Fin 1)
    change evaluate c h = (a ⟨h, hh''⟩ 0 : ℝ) / _ + err ⟨h, hh''⟩ 0 at he
    rw [hqeq] at he
    have hmul : evaluate (fun α => (q₀ : ℝ) * c α) h = (q₀ : ℝ) * evaluate c h := by
      simp only [evaluate, Finset.mul_sum, mul_assoc]
    have hdiff : (q₀ : ℝ) * evaluate c h - (a ⟨h, hh''⟩ 0 : ℝ) =
        (q₀ : ℝ) * err ⟨h, hh''⟩ 0 := by
      rw [he, mul_add, mul_div_cancel₀ _ hq₀.ne']
      ring
    rw [hmul, ScalarLeadingSpec.integerDistance]
    refine (round_le _ (a ⟨h, hh''⟩ 0)).trans ?_
    rw [hdiff, abs_mul, abs_of_pos hq₀]
    calc
      (q₀ : ℝ) * |err ⟨h, hh''⟩ 0| ≤ Q A C * (Q A C / (N : ℝ) ^ j) :=
        mul_le_mul hq₀bd herr (abs_nonneg _) (hqpos C).le
      _ = Q A C ^ 2 / (N : ℝ) ^ j := by ring
      _ ≤ Q A K / (N : ℝ) ^ j := div_le_div_of_nonneg_right
        ((q_square_le A C hA).trans (hqmono (le_max_right _ _))) (by positivity)
  have hden : (N : ℝ) ^ r / Q A K ≤ (U.card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (hqpos E) (hqmono (le_max_left _ _))).trans hb
  obtain ⟨_, hj', q', a', e', hqp, hq', he'⟩ :=
    hrec A N j hA hN hj (fun α => (q₀ : ℝ) * c α) U
      (fun h hh' => hbox h (Finset.mem_filter.mp hh').1) hden hU β
  refine ⟨hN.1, hj', q' * q₀, a', (fun i => e' i / (q₀ : ℝ)),
    Nat.mul_pos hqp (Nat.succ_pos _), ?_, ?_⟩
  · rw [Nat.cast_mul]
    calc
      (q' : ℝ) * q₀ ≤ Q A (max C F) * Q A (max C F) :=
        mul_le_mul (hq'.trans (hqmono (le_max_right _ _)))
          (hq₀bd.trans (hqmono (le_max_left _ _))) hq₀.le (hqpos _).le
      _ ≤ Q A D := by rw [← pow_two]; exact q_square_le A _ hA
  · intro i
    obtain ⟨hei, hEi⟩ := he' i
    have hq₁ : 1 ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
    change (q₀ : ℝ) * c β = _ at hei
    constructor
    · rw [Nat.cast_mul, ← div_div, ← add_div, ← hei, mul_div_cancel_left₀ _ hq₀.ne']
    · rw [abs_div, abs_of_pos hq₀]
      refine (div_le_self (abs_nonneg _) hq₁).trans (hEi.trans ?_)
      exact div_le_div_of_nonneg_right (hqmono (by dsimp [D]; omega)) (by positivity)

/-- Passing from a system of small rational residuals to the exact kernel of the
rational equations. Surjectivity and independence of the rows are unnecessary. -/
theorem controlledKernelApproximation (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N j d : ℕ) (ι : Type) [Fintype ι],
      2 ≤ A → ControlledCount A C d → ControlledCount A C (Fintype.card ι) →
      ∀ (T : Matrix ι (Fin d) ℚ), (∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C) →
      ControlledSubspace A D (LinearMap.ker (RatNSpec.realMap T)) ∧
      ∀ z, RatNSpec.Small true A C N j (RatNSpec.realMap T z) →
        ∃ w ∈ LinearMap.ker (RatNSpec.realMap T), Rj A D N j (z - w) := by
  let E := (C + 3) * 7
  let F := matrixExponent ((C + 3) * 4)
  let D := max E F
  refine ⟨D, ?_⟩
  intro A N j d ι _ hA hd hι T hT
  have hg {a b : ℕ} (hab : a ≤ b) := InvSize.boundsMonotone A a b hA hab
  obtain ⟨m, B, hdd, hdm, hB, hli, hW⟩ := controlled_kernel hA hι
    (by simpa only [Fintype.card_fin] using hd : ControlledCount A C d) T hT
  refine ⟨⟨m, B, hdd.trans (hg (le_max_left E F)).1, hdm.trans (hg (le_max_left E F)).1,
    fun i t => (hB i t).trans (hg (le_max_left E F)).2, hli, hW⟩, ?_⟩
  intro z hz
  obtain ⟨w, hw, hsmall⟩ := quotient_forward hA hι
    (by simpa only [Fintype.card_fin] using hd : ControlledCount A C (Fintype.card (Fin d)))
    T hT z hz
  obtain ⟨hn, hj, q, a, e, hqp, hq, -, he⟩ := hsmall
  refine ⟨w, hw, hn, hj, q, a, e, hqp, hq.trans (hg (le_max_right E F)).2, ?_⟩
  intro i
  exact ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right (hg (le_max_right E F)).2
    (by positivity))⟩

private theorem small_of_nat_mul {A : ℝ} {C N j m : ℕ} {x : ℝ}
    (hA : 2 ≤ A) (hm : 0 < m) (hmQ : (m : ℝ) ≤ Q A C)
    (h : Rj A C N j (fun _ : Fin 1 => (m : ℝ) * x)) :
    Rj A (C + 1) N j (fun _ : Fin 1 => x) := by
  obtain ⟨hn, hj, q, a, e, hqp, hq, he⟩ := h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  refine ⟨hn, hj, q * m, a, fun i => e i / m, Nat.mul_pos hqp hm, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hq hmQ hm'.le (Real.exp_nonneg _)).trans
      (by rw [← pow_two]; exact q_square_le A C hA)
  · intro i
    obtain ⟨heq, hEi⟩ := he i
    change (m : ℝ) * x = _ at heq
    constructor
    · rw [Nat.cast_mul, ← div_div, ← add_div, ← heq, mul_div_cancel_left₀ _ hm'.ne']
    · rw [abs_div, abs_of_pos hm']
      exact (div_le_self (abs_nonneg _) hm₁).trans (hEi.trans (div_le_div_of_nonneg_right
        (InvSize.boundsMonotone A C (C + 1) hA (by omega)).2 (by positivity)))

/-- The higher coefficient step for the shift polynomial. Taking one unit from
the original index lets the proof use just the linear coefficient in that shift. -/
theorem higherPolynomialCoefficients (r k C : ℕ) : ∃ D L : ℕ,
    ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A L N →
      ∀ (Y : Exponent r k → ℝ) (c : Exponent r k → Exponent r k → ℝ)
        (H : Finset (Point r)),
        (∀ h ∈ H, InBox N h) → (N : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
        (∀ β, 2 ≤ weight β → ∀ h ∈ H,
          Rj A C N (weight β) (fun _ : Fin 1 => evaluate (c β) h)) →
        (∀ (α β γ : Exponent r k) (i : Fin r),
          (∀ j, (α j).val = (β j).val + (γ j).val) →
          (∀ j, (γ j).val = if j = i then 1 else 0) →
          c β γ = (α i).val * Y α) →
        ∀ α, 3 ≤ weight α → Rj A D N (weight α) (fun _ : Fin 1 => Y α) := by
  classical
  obtain ⟨F, L, hrec⟩ := recurrenceOfSmall r k C
  let E := max k F
  refine ⟨E + 1, L, ?_⟩
  intro A N hA hn Y c H hbox hd hsmall hcoeff α hα
  have hex : ∃ i : Fin r, 0 < (α i).val := by
    by_contra! h
    have hzero : weight α = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i))
    omega
  obtain ⟨i, hi⟩ := hex
  have hk : 0 < k := by
    have hp := (α i).isLt
    omega
  let β : Exponent r k := fun j => ⟨(α j).val - (if j = i then 1 else 0),
    (Nat.sub_le _ _).trans_lt (α j).isLt⟩
  let γ : Exponent r k := fun j => ⟨if j = i then 1 else 0, by split <;> omega⟩
  have ha (j : Fin r) : (α j).val = (β j).val + (γ j).val := by
    change _ = _ - (if j = i then 1 else 0) + (if j = i then 1 else 0)
    split
    · subst j
      omega
    · simp
  have hsum : weight α = weight β + weight γ := by
    simp only [weight, ← Finset.sum_add_distrib, ← ha]
  have hγ : weight γ = 1 := by simp [γ, weight]
  have hβ : 2 ≤ weight β := by omega
  have hz := hrec A N (weight β) hA hn (by omega) (c β) H hbox hd (hsmall β hβ) γ
  rw [hcoeff α β γ i ha (fun _ => rfl), ← hsum] at hz
  have hFE := (InvSize.boundsMonotone A F E hA (le_max_right k F)).2
  obtain ⟨hN, hj, q, a, e, hp, hq, he⟩ := hz
  refine small_of_nat_mul hA hi ?_ ⟨hN, hj, q, a, e, hp, hq.trans hFE,
    fun i => ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right hFE (by positivity))⟩⟩
  have hpow (k : ℕ) : (k : ℝ) ≤ power A k := by
    induction k with
    | zero => simp [power]
    | succ k ih =>
      rw [Nat.cast_succ, power, pow_succ]
      have hp : 1 ≤ A ^ k := one_le_pow₀ (by linarith)
      change (k : ℝ) ≤ A ^ k at ih
      have hle := mul_le_mul_of_nonneg_left hA (zero_le_one.trans hp)
      linarith
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (α i).isLt)).trans
    ((hpow k).trans ((power_le_Q hA k).trans
      (InvSize.boundsMonotone A k E hA (le_max_left _ _)).2))


/-- From approximate slice equations on a controlled basis of a common space,
obtain an exact common isotropic subspace. The input matrix consists of the
rational rows obtained by holding the first entry of each form at a basis vector. -/
theorem isotropicSubspace (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N d l m r : ℕ), 2 ≤ A → 0 < N →
      ControlledCount A C l → ControlledCount A C m →
      ∀ (W : Submodule ℝ (Fin d → ℝ)) (x : Fin m → (Fin d → ℝ))
        (v : Fin r → (Fin d → ℝ))
        (B : Fin l → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ)
        (T : Matrix (Fin l × Fin m) (Fin d) ℚ),
        ControlledSubspace A C W → Submodule.span ℝ (Set.range x) = W →
        (∀ b j z, RatNSpec.realMap T z (b, j) = B b (x j) z) →
        (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) →
        (∀ i, ∃ w ∈ W, Rj A C N 1 (v i - w)) →
        (∀ i b j, Rj A C N 1 (fun _ : Fin 1 => B b (x j) (v i))) →
        ∃ W' : Submodule ℝ (Fin d → ℝ), W' ≤ W ∧ ControlledSubspace A D W' ∧
          (∀ i, ∃ w ∈ W', Rj A D N 1 (v i - w)) ∧
          ∀ b y z, y ∈ W' → z ∈ W' → B b y z = 0 := by
  classical
  let E := C + C
  let F := (E + 3) * 4
  obtain ⟨K, hK⟩ := controlledKernelApproximation F
  let P := max 1 (max F K)
  obtain ⟨D, hD⟩ := RatN.intersection P
  refine ⟨D, ?_⟩
  intro A N d l m r hA hN hl hm W x v B T hW hspan hT hht hv hsmall
  have hmono {a b : ℕ} (h : a ≤ b) := InvSize.boundsMonotone A a b hA h
  have hCE : C ≤ E := by dsimp [E]; omega
  have hEF : E ≤ F := by dsimp [F]; omega
  have hCF := hCE.trans hEF
  have hCP := hCF.trans ((le_max_left F K).trans (le_max_right 1 _))
  have hKP : K ≤ P := (le_max_right F K).trans (le_max_right 1 _)
  have hcount : ControlledCount A E (Fintype.card (Fin l × Fin m)) := by
    simp only [ControlledCount, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    change (l : ℝ) * m ≤ A ^ (C + C)
    rw [pow_add]
    exact mul_le_mul hl hm (Nat.cast_nonneg _) (by positivity)
  obtain ⟨e, U, hd, he, hU, hLI, hUS⟩ := hW
  have hW : ControlledSubspace A C W := ⟨e, U, hd, he, hU, hLI, hUS⟩
  obtain ⟨hker, hclose⟩ := hK A N 1 d (Fin l × Fin m) hA
    (hd.trans (hmono hCF).1) (hcount.trans (hmono hEF).1) T
    (fun i j => (hht i j).trans (hmono hCF).2)
  let L := LinearMap.ker (RatNSpec.realMap T)
  have hL (i : Fin r) : ∃ w ∈ L, Rj A K N 1 (v i - w) := by
    apply hclose
    apply small_of_points hA hcount hN (by decide)
    rintro ⟨b, j⟩
    obtain ⟨_, _, q, a, err, hq, hqb, hv⟩ := hsmall i b j
    refine ⟨q, a 0, err 0, hq, hqb.trans (hmono hCE).2, (fun h => by cases h), ?_, ?_⟩
    · rw [hT]
      exact (hv 0).1
    · exact (hv 0).2.trans (div_le_div_of_nonneg_right (hmono hCE).2 (by positivity))
  let sub (i : Fin 2) : Submodule ℝ (Fin d → ℝ) := Fin.cases W (fun _ => L) i
  have hsub : (⨅ i, sub i) = W ⊓ L := by
    apply le_antisymm
    · exact le_inf (iInf_le sub 0) (iInf_le sub 1)
    · refine le_iInf (fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · exact inf_le_left
      · exact inf_le_right
  have hcontrol {C' : ℕ} {W' : Submodule ℝ (Fin d → ℝ)} (hC' : C' ≤ P)
      (hW' : ControlledSubspace A C' W') : ControlledSubspace A P W' := by
    obtain ⟨e, U, hd, he, hu, hi, hs⟩ := hW'
    exact ⟨e, U, hd.trans (hmono hC').1, he.trans (hmono hC').1,
      fun i j => (hu i j).trans (hmono hC').2, hi, hs⟩
  have hmm {C' : ℕ} {z : Fin d → ℝ} (hC' : C' ≤ P) (hz : Rj A C' N 1 z) :
      RatNSpec.Small true A P N 1 z := by
    obtain ⟨hN, hj, q, a, e, hq, hqb, hze⟩ := hz
    exact ⟨hN, hj, q, a, e, hq, hqb.trans (hmono hC').2, (fun h => by cases h),
      fun i => ⟨(hze i).1, (hze i).2.trans
        (div_le_div_of_nonneg_right (hmono hC').2 (by positivity))⟩⟩
  have htwo : ControlledCount A P 2 := by
    exact hA.trans (by simpa [power] using (hmono (le_max_left 1 _)).1)
  have hi (z : Fin d → ℝ)
      (hz : ∀ i, ∃ w ∈ sub i, RatNSpec.Small true A P N 1 (z - w)) :=
    hD A N 1 d 2 hA hN (by decide) (hd.trans (hmono hCP).1) htwo
      sub z true (fun i => Fin.cases (hcontrol hCP hW) (fun _ => hcontrol hKP hker) i) hz
  have hv' (i : Fin r) := hi (v i) (fun j => Fin.cases
    (by obtain ⟨w, hw, hh⟩ := hv i; exact ⟨w, hw, hmm hCP hh⟩)
    (fun _ => by obtain ⟨w, hw, hh⟩ := hL i; exact ⟨w, hw, hmm hKP hh⟩) j)
  have hzero : RatNSpec.Small true A P N 1 (0 : Fin d → ℝ) := by
    refine ⟨hN, by decide, 1, 0, 0, by decide, ?_, (fun h => by cases h), ?_⟩
    · simp only [Nat.cast_one]
      exact Real.one_le_exp (pow_nonneg (by linarith) _)
    · intro i
      simp [show 0 ≤ Q A P / (N : ℝ) by unfold Q; positivity]
  have hctrl := (hi 0 (fun j => ⟨0, (sub j).zero_mem, by simpa using hzero⟩)).1
  rw [hsub] at hctrl
  refine ⟨W ⊓ L, inf_le_left, hctrl, ?_, ?_⟩
  · intro i
    obtain ⟨w, hw, hh⟩ := (hv' i).2
    exact ⟨w, hsub ▸ hw, (RatN.smallRj A D N 1 _).mp hh⟩
  · intro b y z hy hz
    have hgen : ∀ j, B b (x j) z = 0 := by
      intro j
      rw [← hT]
      exact congrFun (LinearMap.mem_ker.mp hz.2) (b, j)
    let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => B b x z
        map_add' := fun x y => by rw [map_add]; rfl
        map_smul' := fun t x => by rw [map_smul]; rfl }
    have hle : W ≤ LinearMap.ker f := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact LinearMap.mem_ker.mpr (hgen j)
    exact LinearMap.mem_ker.mp (hle hy.1)

/-- For an integer multiplier of polynomial size, lowering the order by its
degree leaves the same rational denominator. A whole finite sum still has a
controlled common denominator. -/
private theorem smallWeightedSum (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N : ℕ) (ι : Type) [Fintype ι], 2 ≤ A → 0 < N →
      ControlledCount A C (Fintype.card ι) →
      ∀ (j : ι → ℕ) (a : ι → ℝ), (∀ i, Rj A C N (j i + 1) (fun _ : Fin 1 => a i)) →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A D ∧
        ∀ m : ι → ℤ, (∀ i, |(m i : ℝ)| ≤ Q A C * (N : ℝ) ^ j i) →
          ∃ z : ℤ, |∑ i, (m i : ℝ) * a i - (z : ℝ) / q| ≤ Q A D / (N : ℝ) := by
  classical
  let D := (C + 3) * 4 + 3
  refine ⟨D, ?_⟩
  intro A N ι _ hA hn hi j a ha
  choose q num err hq hqb hrep using fun i => (ha i).2.2
  let rat (i : ι) : ℚ := (num i 0 : ℚ) / q i
  have hden (i : ι) : ((rat i).den : ℝ) ≤ Q A C := by
    have hd : ((rat i).den : ℤ) ∣ (q i : ℤ) := by
      simpa only [rat, Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd (num i 0) (q i : ℤ)
    have hd' : (rat i).den ∣ q i := by exact_mod_cast hd
    exact (Nat.cast_le.mpr (Nat.le_of_dvd (hq i) hd')).trans (hqb i)
  obtain ⟨p, n, hp, hpb, hn'⟩ := clear hA hi rat hden
  refine ⟨p, hp, hpb.trans (q_le hA (by dsimp [D]; omega)), ?_⟩
  intro m hm
  refine ⟨∑ i, m i * n i, ?_⟩
  have he (i : ι) : a i = (n i : ℝ) / p + err i 0 := by
    have hr := (hrep i 0).1
    change a i = _ at hr
    rw [hr]
    have h := congrArg (fun t : ℚ => (t : ℝ)) (hn' i)
    simpa only [rat, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, add_left_inj] using h
  have hsum : (∑ i, (m i : ℝ) * a i) - ((∑ i, m i * n i : ℤ) : ℝ) / p =
      ∑ i, (m i : ℝ) * err i 0 := by
    simp only [he, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul,
      Finset.sum_div, ← mul_div_assoc, add_sub_cancel_left]
  rw [hsum]
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ ≤ ∑ i, |(m i : ℝ) * err i 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (Q A C * Q A C) / (N : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      refine (mul_le_mul (hm i) (hrep i 0).2 (abs_nonneg _) (by unfold Q; positivity)).trans ?_
      rw [pow_succ]
      field_simp; rfl
    _ = ((Fintype.card ι : ℝ) * (Q A C * Q A C)) / (N : ℝ) := by simp [mul_div_assoc]
    _ ≤ Q A D / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN.le
      have hqc := (hi.trans (power_le_Q hA C)).trans (q_le hA (by omega : C ≤ C + 1))
      have hq₂ : Q A C * Q A C ≤ Q A (C + 1) := by
        rw [← pow_two]
        exact q_square_le A C hA
      calc
        _ ≤ Q A (C + 1) * Q A (C + 1) := mul_le_mul hqc hq₂ (by unfold Q; positivity) (by unfold Q; positivity)
        _ ≤ Q A (C + 2) := by rw [← pow_two]; exact q_square_le A (C + 1) hA
        _ ≤ _ := q_le hA (by dsimp [D]; omega)

/-- The denominator in a small modulo rational residual can vary with the
shift. On a dense subset a single denominator makes that residual close to
an integer. -/
private theorem fixShiftDenominator (r C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N : ℕ), 2 ≤ A → 0 < N → ∀ (H : Finset (Point r)) (f : Point r → ℝ),
      (N : ℝ) ^ r / Q A C ≤ H.card →
      (∀ h ∈ H, Rj A C N 1 (fun _ : Fin 1 => f h)) →
      ∃ (H' : Finset (Point r)) (q : ℕ), H' ⊆ H ∧
        (N : ℝ) ^ r / Q A D ≤ H'.card ∧ 0 < q ∧ (q : ℝ) ≤ Q A C ∧
        ∀ h ∈ H', ∃ z : ℤ, |(q : ℝ) * f h - z| ≤ Q A D / N := by
  classical
  obtain ⟨E, hE⟩ := InvPair.commonChoices r C
  let D := max E (C + 1)
  refine ⟨D, ?_⟩
  intro A N hA hN H f hH hf
  choose q num err hq hqb hrep using fun h : H => (hf h h.property).2.2
  let t := ⌊Q A C⌋₊
  have ht : (t : ℝ) ≤ Q A C := Nat.floor_le (Real.exp_nonneg _)
  let ix (h : H) : Fin t := ⟨q h - 1, by
    have := Nat.le_floor (hqb h)
    have := hq h
    omega⟩
  have hcard : 0 < (H.card : ℝ) := (div_pos (pow_pos (Nat.cast_pos.mpr hN) r)
      (Real.exp_pos _)).trans_le hH
  obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by exact_mod_cast hcard)
  let g (h : Point r) : Fin t := if hh : h ∈ H then ix ⟨h, hh⟩ else ix ⟨h₀, hh₀⟩
  obtain ⟨b, hb⟩ := hE A N hA hN H t g ht hH
  let H' := H.filter (fun h => g h = b)
  let q' := b.val + 1
  have hq'p : 0 < (q' : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hq'b : (q' : ℝ) ≤ Q A C := (Nat.cast_le.mpr b.isLt).trans ht
  refine ⟨H', q', Finset.filter_subset _ _, ?_, Nat.succ_pos _, hq'b, ?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
      (q_le hA (le_max_left _ _))).trans hb
  · intro h hh
    obtain ⟨hh', hg⟩ := Finset.mem_filter.mp hh
    have hv : q ⟨h, hh'⟩ = q' := by
      dsimp [g] at hg
      rw [dite_eq_left hh'] at hg
      have hh := congrArg Fin.val hg
      change q ⟨h, hh'⟩ - 1 = b.val at hh
      have := hq ⟨h, hh'⟩
      omega
    obtain ⟨he, he'⟩ := hrep ⟨h, hh'⟩ (0 : Fin 1)
    change f h = _ at he
    rw [hv] at he
    refine ⟨num ⟨h, hh'⟩ 0, ?_⟩
    rw [he, mul_add, mul_div_cancel₀ _ hq'p.ne', add_sub_cancel_left, abs_mul, abs_of_pos hq'p]
    have hq₂ : Q A C * Q A C ≤ Q A D := by
      rw [← pow_two]
      exact (q_square_le A C hA).trans (q_le hA (le_max_right _ _))
    calc
      _ ≤ Q A C * (Q A C / (N : ℝ)) := mul_le_mul hq'b (by simpa using he') (abs_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hq₂ (by positivity)


/-- Remove the higher-order terms in a linear coefficient on a dense subset.
Their rational parts have one denominator on all integer shifts. -/
private theorem discardHigherTerms (r C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N : ℕ) (ι : Type) [Fintype ι], 2 ≤ A → 0 < N →
      ControlledCount A C (Fintype.card ι) →
      ∀ (j : ι → ℕ) (a : ι → ℝ) (m : Point r → ι → ℤ)
        (H : Finset (Point r)) (f : Point r → ℝ),
        (∀ i, Rj A C N (j i + 1) (fun _ : Fin 1 => a i)) →
        (N : ℝ) ^ r / Q A C ≤ H.card →
        (∀ h ∈ H, ∀ i, |(m h i : ℝ)| ≤ Q A C * (N : ℝ) ^ j i) →
        (∀ h ∈ H, Rj A C N 1 (fun _ : Fin 1 => f h + ∑ i, (m h i : ℝ) * a i)) →
        ∃ (H' : Finset (Point r)) (q : ℕ), H' ⊆ H ∧
          (N : ℝ) ^ r / Q A D ≤ H'.card ∧ 0 < q ∧ (q : ℝ) ≤ Q A D ∧
          ∀ h ∈ H', ∃ z : ℤ, |(q : ℝ) * f h - z| ≤ Q A D / N := by
  obtain ⟨E, hE⟩ := smallWeightedSum C
  obtain ⟨F, hF⟩ := fixShiftDenominator r C
  let G := max C (max E F)
  let D := G + 3
  refine ⟨D, ?_⟩
  intro A N ι _ hA hN hi j a m H f ha hd hm hf
  obtain ⟨q₀, hq₀, hq₀b, he₀⟩ := hE A N ι hA hN hi j a ha
  obtain ⟨H', q₁, hsub, hd', hq₁, hq₁b, he₁⟩ := hF A N hA hN H _ hd hf
  have hb₀ : (q₀ : ℝ) ≤ Q A G := hq₀b.trans (q_le hA ((le_max_left E F).trans (le_max_right C _)))
  have hb₁ : (q₁ : ℝ) ≤ Q A G := hq₁b.trans (q_le hA (le_max_left C _))
  have h₀p : 0 < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have h₁p : 0 < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hqg : 0 < Q A G := Real.exp_pos _
  have hsq : Q A G * Q A G ≤ Q A (G + 1) := by rw [← pow_two]; exact q_square_le A G hA
  have hprod : (q₀ : ℝ) * q₁ ≤ Q A (G + 1) :=
    (mul_le_mul hb₀ hb₁ h₁p.le hqg.le).trans hsq
  have hFD : F ≤ D := ((le_max_right E F).trans (le_max_right C _)).trans (by dsimp [D]; omega)
  refine ⟨H', q₀ * q₁, hsub,
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (q_le hA hFD)).trans hd',
    Nat.mul_pos hq₀ hq₁, by rw [Nat.cast_mul]; exact hprod.trans (q_le hA (by dsimp [D]; omega)), ?_⟩
  intro h hh
  obtain ⟨z₀, hz₀⟩ := he₀ (m h) (hm h (hsub hh))
  obtain ⟨z₁, hz₁⟩ := he₁ h hh
  let u := ∑ i, (m h i : ℝ) * a i
  refine ⟨(q₀ : ℤ) * z₁ - (q₁ : ℤ) * z₀, ?_⟩
  have heq : ((q₀ * q₁ : ℕ) : ℝ) * f h - (((q₀ : ℤ) * z₁ - (q₁ : ℤ) * z₀ : ℤ) : ℝ) =
      (q₀ : ℝ) * ((q₁ : ℝ) * (f h + u) - z₁) -
        ((q₀ : ℝ) * q₁) * (u - (z₀ : ℝ) / q₀) := by
    push_cast
    field_simp
    ring
  rw [heq]
  have hbound₀ : (q₀ : ℝ) * |(q₁ : ℝ) * (f h + u) - z₁| ≤ Q A (G + 2) / N := by
    calc
      _ ≤ Q A G * (Q A G / (N : ℝ)) :=
        mul_le_mul hb₀ (hz₁.trans (div_le_div_of_nonneg_right
          (q_le hA ((le_max_right E F).trans (le_max_right C _))) hN'.le)) (abs_nonneg _) hqg.le
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hsq.trans (q_le hA (by omega))) hN'.le
  have hbound₁ : ((q₀ : ℝ) * q₁) * |u - (z₀ : ℝ) / q₀| ≤ Q A (G + 2) / N := by
    calc
      _ ≤ Q A (G + 1) * (Q A (G + 1) / (N : ℝ)) :=
        mul_le_mul hprod (hz₀.trans (div_le_div_of_nonneg_right
          (q_le hA (((le_max_left E F).trans (le_max_right C _)).trans (by omega))) hN'.le))
          (abs_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← mul_div_assoc, ← pow_two]
        exact div_le_div_of_nonneg_right (q_square_le A (G + 1) hA) hN'.le
  refine (show |(q₀ : ℝ) * ((q₁ : ℝ) * (f h + u) - z₁) -
      ((q₀ : ℝ) * q₁) * (u - (z₀ : ℝ) / q₀)| ≤ _ by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
      ((q₀ : ℝ) * ((q₁ : ℝ) * (f h + u) - z₁))
      (-(((q₀ : ℝ) * q₁) * (u - (z₀ : ℝ) / q₀)))).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos h₀p, abs_of_pos (mul_pos h₀p h₁p)]
  refine (add_le_add hbound₀ hbound₁).trans ?_
  rw [← add_div, ← two_mul]
  exact div_le_div_of_nonneg_right (double_bound hA (G + 2)) hN'.le

private theorem sum_unit_coordinates {d : ℕ} (x : Fin d → ℝ) :
    (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
  classical
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp

private theorem linearFormInner {d : ℕ} (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) :
    ⟪WithLp.toLp 2 (fun j => f (Pi.single j 1)), WithLp.toLp 2 x⟫_ℝ = f x := by
  classical
  calc
    _ = ∑ j, x j * f (Pi.single j 1) := by simp [PiLp.inner_apply]
    _ = f (∑ j, x j • Pi.single j 1) := by simp [map_sum, map_smul, smul_eq_mul]
    _ = f x := by rw [sum_unit_coordinates]

/-- A fractional-linear phase forces a rational space on which its original,
unscaled, fractional functional is small modulo rationals. -/
private theorem linearPhaseSlice (r C : ℕ) : ∃ D L : ℕ,
    ∀ (A : ℝ) (N d : ℕ), 2 ≤ A → LongEnough A L N → ControlledCount A C d →
      ∀ (v : Fin r → Fin d → ℝ) (f : (Fin d → ℝ) →ₗ[ℝ] ℝ)
        (c : ℝ) (u : Fin r → ℝ) (H : Finset (Point r)) (q : ℕ),
        0 < q → (q : ℝ) ≤ Q A C →
        (∀ j, |f (Pi.single j 1)| ≤ Q A C) →
        (N : ℝ) ^ r / Q A C ≤ H.card →
        (∀ h ∈ H, InBox N h) →
        (∀ h ∈ H, ∃ z : ℤ, |(q : ℝ) * (c + ∑ i, u i * (h i : ℝ) +
          f (fun j => Int.fract (∑ i, (h i : ℝ) * v i j))) - z| ≤ Q A C / N) →
        ∃ (W : Submodule ℝ (Fin d → ℝ)) (m : ℕ) (T : Matrix (Fin d) (Fin m) ℚ),
          ControlledCount A D d ∧ ControlledCount A D m ∧
          (∀ j i, (rationalHeight (T j i) : ℝ) ≤ Q A D) ∧
          LinearIndependent ℝ (fun i j => (T j i : ℝ)) ∧
          Submodule.span ℝ (Set.range (fun i j => (T j i : ℝ))) = W ∧
          (∀ i, ∃ z ∈ W, Rj A D N 1 (v i - z)) ∧
          ∀ i, Rj A D N 1 (fun _ : Fin 1 => f (fun j => (T j i : ℝ))) := by
  classical
  let C' := C + 2
  obtain ⟨E, L, hslice⟩ := InvBracketSlice.bracketSlice r C'
  let D₀ := max C E
  let D := D₀ + 1
  refine ⟨D, L, ?_⟩
  intro A N d hA hN hd v f c u H q hq hqb hf hh hbox hp
  let g : (Fin d → ℝ) →ₗ[ℝ] ℝ := (q : ℝ) • f
  let av : CoordinateSpace d := WithLp.toLp 2 (fun j => g (Pi.single j 1))
  let vv (i : Fin r) : CoordinateSpace d := WithLp.toLp 2 (v i)
  have hq₂ : Q A C * Q A C ≤ Q A (C + 1) := by
    rw [← pow_two]
    exact q_square_le A C hA
  have ha : ‖av‖ ≤ Q A C' := by
    refine (norm_le_sum_abs av).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, Q A (C + 1) := by
        apply Finset.sum_le_sum
        intro j _
        change |(q : ℝ) * f (Pi.single j 1)| ≤ _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact (mul_le_mul hqb (hf j) (abs_nonneg _) (Real.exp_nonneg _)).trans hq₂
      _ = (d : ℝ) * Q A (C + 1) := by simp
      _ ≤ Q A C' := by
        have hb := (hd.trans (power_le_Q hA C)).trans (q_le hA (by omega : C ≤ C + 1))
        refine (mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)).trans ?_
        change Q A (C + 1) * Q A (C + 1) ≤ Q A C'
        rw [← pow_two]
        exact q_square_le A (C + 1) hA
  obtain ⟨W, m, T, hd', hm, hT, hi, hs, hv, hT'⟩ := hslice A N d hA hN
    (hd.trans (InvSize.boundsMonotone A C C' hA (by dsimp [C']; omega)).1)
    vv av (q * c) (fun i => q * u i) H ha
    ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (q_le hA (by dsimp [C']; omega))).trans hh)
    (fun h hh i => abs_le.mpr (hbox h hh i)) (by
      intro h hh
      obtain ⟨z, hz⟩ := hp h hh
      refine ⟨z, ?_⟩
      have he (j : Fin d) : (∑ i, (h i : ℝ) • vv i) j = ∑ i, (h i : ℝ) * v i j := by
        simp [vv, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
      simp only [he, av, linearFormInner]
      change |(q : ℝ) * c + (∑ i, (q * u i) * (h i : ℝ)) +
        (q : ℝ) * f (fun j => Int.fract (∑ i, (h i : ℝ) * v i j)) - (z : ℝ)| ≤ _
      have heq : (∑ i, ((q : ℝ) * u i) * (h i : ℝ)) =
          (q : ℝ) * (∑ i, u i * (h i : ℝ)) := by simp [Finset.mul_sum, mul_assoc]
      rw [heq, ← mul_add, ← mul_add]
      exact hz.trans (div_le_div_of_nonneg_right (q_le hA (by dsimp [C']; omega)) (by positivity)))
  have hED₀ : E ≤ D₀ := le_max_right _ _
  have hED : E ≤ D := hED₀.trans (Nat.le_succ _)
  have hmon := InvSize.boundsMonotone A E D hA hED
  refine ⟨W, m, T, hd'.trans hmon.1, hm.trans hmon.1, fun j i => (hT j i).trans hmon.2,
    hi, hs, ?_, ?_⟩
  · intro i
    obtain ⟨w, hw, ha⟩ := hv i
    exact ⟨w, hw, (RatN.smallRj A D N 1 _).mp
      (small_mono hmon.2 ((RatN.smallRj A E N 1 _).mpr ha))⟩
  · intro i
    have hh := hT' i
    simp only [av, linearFormInner] at hh
    apply small_of_nat_mul hA hq (hqb.trans (q_le hA (le_max_left _ _)))
    exact (RatN.smallRj A D₀ N 1 _).mp
      (small_mono (q_le hA hED₀) ((RatN.smallRj A E N 1 _).mpr hh))

private theorem realMap_sum_columns {d m : ℕ} (T : Matrix (Fin d) (Fin m) ℚ)
    (x : Fin m → ℝ) :
    RatNSpec.realMap T x = ∑ i, x i • (fun j => (T j i : ℝ)) := by
  funext j
  change (∑ i, (T j i : ℝ) * x i) = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem range_realMap {d m : ℕ} (T : Matrix (Fin d) (Fin m) ℚ) :
    LinearMap.range (RatNSpec.realMap T) =
      Submodule.span ℝ (Set.range (fun i j => (T j i : ℝ))) := by
  rw [RatNSpec.realMap, Matrix.range_mulVecLin]
  rfl

/-- A controlled rational change of basis transfers small functional values
to the basis of a contained rational space. -/
private theorem restrictSmallFunctional (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N d l m : ℕ), 2 ≤ A → 0 < N →
      ControlledCount A C d → ControlledCount A C l → ControlledCount A C m →
      ∀ (T : Matrix (Fin d) (Fin l) ℚ) (U : Matrix (Fin d) (Fin m) ℚ)
        (f : (Fin d → ℝ) →ₗ[ℝ] ℝ),
        (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) →
        (∀ i j, (rationalHeight (U i j) : ℝ) ≤ Q A C) →
        LinearMap.range (RatNSpec.realMap U) ≤ LinearMap.range (RatNSpec.realMap T) →
        (∀ j, Rj A C N 1 (fun _ : Fin 1 => f (fun i => (T i j : ℝ)))) →
        ∀ j, Rj A D N 1 (fun _ : Fin 1 => f (fun i => (U i j : ℝ))) := by
  classical
  let K := (C + 3) * 4
  let E := (K + 3) * 4
  let D := matrixExponent E
  refine ⟨D, ?_⟩
  intro A N d l m hA hN hd hl hm T U f hT hU hle hsmall j
  have hCK : C ≤ K := by dsimp [K]; omega
  have hKE : K ≤ E := by dsimp [E]; omega
  have hCE := hCK.trans hKE
  have hpow {a b : ℕ} (h : a ≤ b) := (InvSize.boundsMonotone A a b hA h).1
  obtain ⟨S, hS, hsec⟩ := controlled_section hA
    (by simpa only [Fintype.card_fin] using hl : ControlledCount A C (Fintype.card (Fin l))) T hT
  let R : Matrix (Fin 1) (Fin l) ℚ := fun _ i => (S * U) i j
  have hR : ∀ a b, (rationalHeight (R a b) : ℝ) ≤ Q A E := fun a b =>
    matrix_height_mul hA (by simpa only [Fintype.card_fin] using (show ControlledCount A K d from hd.trans (hpow hCK)))
      S U hS (fun i j => (hU i j).trans (q_le hA hCK)) b j
  let x (i : Fin l) := f (fun a => (T a i : ℝ))
  have hx : RatNSpec.Small true A K N 1 x := by
    apply small_of_points hA
      (by simpa only [Fintype.card_fin] using hl : ControlledCount A C (Fintype.card (Fin l)))
      hN (by decide)
    intro i
    obtain ⟨_, _, q, a, e, hq, hqb, he⟩ := hsmall i
    have hz : true = false → a 0 = 0 := fun h => by cases h
    exact ⟨q, a 0, e 0, hq, hqb, hz, (he 0).1, (he 0).2⟩
  have hsmall' : RatNSpec.Small true A D N 1 (RatNSpec.realMap R x) :=
    small_map hA
      (by simpa only [Fintype.card_fin, ControlledCount, Nat.cast_one] using
        (power_one_le hA E) : ControlledCount A E (Fintype.card (Fin 1)))
      (by simpa only [Fintype.card_fin] using (show ControlledCount A E l from hl.trans (hpow hCE))) R x hR
      (small_mono (q_le hA hKE) hx)
  apply (RatN.smallRj A D N 1 _).mp
  have hcol : RatNSpec.realMap U (Pi.single j 1) = (fun i => (U i j : ℝ)) := by
    funext i
    change ∑ k, (U i k : ℝ) * ((Pi.single j (1 : ℝ) : Fin m → ℝ) k) = _
    simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  have hsec' : RatNSpec.realMap T (RatNSpec.realMap S (RatNSpec.realMap U (Pi.single j 1))) =
      RatNSpec.realMap U (Pi.single j 1) := by
    obtain ⟨y, hy⟩ := hle ⟨_, rfl⟩
    rw [← hy]
    exact hsec y
  have hRS : (fun i => ((S * U) i j : ℝ)) =
      RatNSpec.realMap S (RatNSpec.realMap U (Pi.single j 1)) := by
    rw [← realMap_mul]
    funext i
    change _ = ∑ k, ((S * U) i k : ℝ) * ((Pi.single j (1 : ℝ) : Fin m → ℝ) k)
    simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  have heq : RatNSpec.realMap R x = (fun _ : Fin 1 => f (fun i => (U i j : ℝ))) := by
    funext b
    calc
      RatNSpec.realMap R x b = ∑ i, ((S * U) i j : ℝ) * f (fun a => (T a i : ℝ)) := rfl
      _ = f (RatNSpec.realMap T (fun i => ((S * U) i j : ℝ))) := by
        rw [realMap_sum_columns, map_sum]
        simp [map_smul]
      _ = _ := by rw [hRS, hsec', hcol]
  rwa [heq] at hsmall'

private theorem rj_mono {A : ℝ} {C D N j d : ℕ} {x : Fin d → ℝ}
    (hA : 2 ≤ A) (h : C ≤ D) (hx : Rj A C N j x) : Rj A D N j x :=
  (RatN.smallRj A D N j _).mp (small_mono (q_le hA h) ((RatN.smallRj A C N j _).mpr hx))

private theorem nat_le_power {A : ℝ} (hA : 2 ≤ A) (n : ℕ) : (n : ℝ) ≤ power A n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [Nat.cast_succ, power, pow_succ]
    have hp : 1 ≤ A ^ n := one_le_pow₀ (by linarith)
    have hm := mul_le_mul_of_nonneg_left hA (zero_le_one.trans hp)
    change (n : ℝ) ≤ A ^ n at ih
    linarith

/-- Intersect the slice spaces and impose exact bilinear equations on a common
basis. All of the original column vectors remain close at order one. -/
private theorem commonIsotropicSubspace (r C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N d l : ℕ), 2 ≤ A → 0 < N →
      ControlledCount A C d → ControlledCount A C l →
      ∀ (v : Fin r → Fin d → ℝ)
        (B : Fin l → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ),
        (∀ b j k, RationalEntryHeightAtMost (B b (Pi.single j 1) (Pi.single k 1)) (Q A C)) →
        (∀ b i, ∃ (W : Submodule ℝ (Fin d → ℝ)) (m : ℕ) (T : Matrix (Fin d) (Fin m) ℚ),
          ControlledCount A C m ∧
          (∀ j t, (rationalHeight (T j t) : ℝ) ≤ Q A C) ∧
          LinearIndependent ℝ (fun t j => (T j t : ℝ)) ∧
          Submodule.span ℝ (Set.range (fun t j => (T j t : ℝ))) = W ∧
          (∀ j, ∃ w ∈ W, Rj A C N 1 (v j - w)) ∧
          ∀ t, Rj A C N 1 (fun _ : Fin 1 => B b (fun j => (T j t : ℝ)) (v i))) →
        ∃ W : Submodule ℝ (Fin d → ℝ), ControlledSubspace A D W ∧
          (∀ i, ∃ w ∈ W, Rj A D N 1 (v i - w)) ∧
          ∀ b y z, y ∈ W → z ∈ W → B b y z = 0 := by
  classical
  let C₀ := C + r
  obtain ⟨K, hK⟩ := RatN.intersection C₀
  let E := max K C
  obtain ⟨F, hF⟩ := restrictSmallFunctional E
  let E₁ := (E + 3) * 4
  let G := max E₁ (max F E)
  obtain ⟨D, hD⟩ := isotropicSubspace G
  refine ⟨D, ?_⟩
  intro A N d l hA hN hd hl v B hBracket hslice
  have hpow {a b : ℕ} (h : a ≤ b) := (InvSize.boundsMonotone A a b hA h).1
  have hCC₀ : C ≤ C₀ := by dsimp [C₀]; omega
  have hCE : C ≤ E := le_max_right _ _
  have hKE : K ≤ E := le_max_left _ _
  have hEG : E ≤ G := (le_max_right F E).trans (le_max_right E₁ _)
  have hFG : F ≤ G := (le_max_left F E).trans (le_max_right E₁ _)
  let n := Fintype.card (Fin l × Fin r)
  let e := (Fintype.equivFin (Fin l × Fin r)).symm
  have hn : ControlledCount A C₀ n := by
    change ((Fintype.card (Fin l × Fin r)) : ℝ) ≤ A ^ (C + r)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_add]
    exact mul_le_mul hl (nat_le_power hA r) (Nat.cast_nonneg _) (by positivity)
  choose W m T hm ht hli hspan hv hres using fun i : Fin n => hslice (e i).1 (e i).2
  have hWi (i : Fin n) : ControlledSubspace A C₀ (W i) :=
    ⟨m i, T i, hd.trans (hpow hCC₀), (hm i).trans (hpow hCC₀),
      fun j t => (ht i j t).trans (q_le hA hCC₀), hli i, hspan i⟩
  have hI (x : Fin d → ℝ)
      (hx : ∀ i, ∃ w ∈ W i, RatNSpec.Small true A C₀ N 1 (x - w)) :=
    hK A N 1 d n hA hN (by decide) (hd.trans (hpow hCC₀)) hn W x true hWi hx
  have hzero : RatNSpec.Small true A C₀ N 1 (0 : Fin d → ℝ) :=
    ⟨hN, by decide, 1, 0, 0, by decide, by simpa using q_one_le hA C₀,
      (fun h => by cases h), fun i => by
        simp [show 0 ≤ Q A C₀ / (N : ℝ) by unfold Q; positivity]⟩
  let W' := ⨅ i, W i
  obtain ⟨t, U, hd', ht', hU, hli', hUS⟩ := (hI 0
    (fun i => ⟨0, (W i).zero_mem, by simpa using hzero⟩)).1
  let x (i : Fin t) (j : Fin d) := (U j i : ℝ)
  have hv' (j : Fin r) : ∃ y ∈ W', Rj A G N 1 (v j - y) := by
    obtain ⟨w, hw, hsmall⟩ := (hI (v j) (fun i => by
      obtain ⟨w, hw, he⟩ := hv i j
      exact ⟨w, hw, (RatN.smallRj A C₀ N 1 _).mpr (rj_mono hA hCC₀ he)⟩)).2
    exact ⟨w, hw, rj_mono hA (hKE.trans hEG) ((RatN.smallRj A K N 1 _).mp hsmall)⟩
  have hres' (b : Fin l) (i : Fin r) (j : Fin t) :
      Rj A G N 1 (fun _ : Fin 1 => B b (x j) (v i)) := by
    let k := e.symm (b, i)
    have hk : e k = (b, i) := e.apply_symm_apply _
    let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => B b y (v i)
        map_add' := fun a b => by rw [map_add]; rfl
        map_smul' := fun a b => by rw [map_smul]; rfl }
    have hrange : LinearMap.range (RatNSpec.realMap U) ≤ LinearMap.range (RatNSpec.realMap (T k)) := by
      rw [range_realMap, range_realMap, hUS, hspan]
      exact iInf_le _ k
    apply rj_mono hA hFG
    apply hF A N d (m k) t hA hN (hd.trans (hpow hCE))
      ((hm k).trans (hpow hCE)) (ht'.trans (hpow hKE)) (T k) U f
      (fun j t => (ht k j t).trans (q_le hA hCE)) (fun j t => (hU j t).trans (q_le hA hKE)) hrange
    intro j
    apply rj_mono hA hCE
    simpa only [hk, f, LinearMap.coe_mk, AddHom.coe_mk] using hres k j
  have hrow (b : Fin l) (i : Fin t) (j : Fin d) :
      RationalEntryHeightAtMost (B b (x i) (Pi.single j 1)) (Q A E₁) := by
    let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => B b y (Pi.single j 1)
        map_add' := fun a b => by rw [map_add]; rfl
        map_smul' := fun a b => by rw [map_smul]; rfl }
    have hform : B b (x i) (Pi.single j 1) =
        ∑ a, x i a * B b (Pi.single a 1) (Pi.single j 1) := by
      change f (x i) = _
      calc
        f (x i) = f (∑ a, x i a • Pi.single a 1) := by rw [sum_unit_coordinates]
        _ = _ := by simp only [map_sum, map_smul, f, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [hform]
    apply height_sum_mul hA (hd.trans (hpow hCE))
    · exact fun a => ⟨U a i, rfl, (hU a i).trans (q_le hA hKE)⟩
    · exact fun a => height_mono (hBracket b a j) (q_le hA hCE)
  choose row hrowEq hrowHt using hrow
  let T' : Matrix (Fin l × Fin t) (Fin d) ℚ := fun i j => row i.1 i.2 j
  have heq (b : Fin l) (i : Fin t) (z : Fin d → ℝ) :
      RatNSpec.realMap T' z (b, i) = B b (x i) z := by
    change ∑ j, (row b i j : ℝ) * z j = _
    simp only [hrowEq]
    have h := congrArg (B b (x i)) (sum_unit_coordinates z)
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h
  obtain ⟨Wf, _, hWf, hvf, hBf⟩ := hD A N d l t r hA hN
    (hl.trans (hpow (hCE.trans hEG))) (ht'.trans (hpow (hKE.trans hEG))) W' x v B T'
    ⟨t, U, hd'.trans (hpow (hKE.trans hEG)), ht'.trans (hpow (hKE.trans hEG)),
      fun i j => (hU i j).trans (q_le hA (hKE.trans hEG)), hli', hUS⟩ hUS heq
    (fun i j => (hrowHt i.1 i.2 j).trans (q_le hA (le_max_left _ _))) hv' (fun i b j => hres' b i j)
  exact ⟨Wf, hWf, hvf, hBf⟩

private theorem small_neg {A : ℝ} {C N j d : ℕ} {x : Fin d → ℝ}
    (h : Rj A C N j x) : Rj A C N j (-x) := by
  obtain ⟨hN, hj, q, a, e, hq, hqb, hrep⟩ := h
  refine ⟨hN, hj, q, -a, -e, hq, hqb, fun i => ?_⟩
  simp only [Pi.neg_apply, Int.cast_neg, neg_div, abs_neg]
  exact ⟨by rw [(hrep i).1, neg_add], (hrep i).2⟩

private noncomputable def fractionalLinearPart {r d : ℕ} (v : Fin r → Fin d → ℝ) (h : Point r) : Fin d → ℝ :=
  fun j => Int.fract (∑ i, (h i : ℝ) * v i j)

/-- The linear-coefficient argument for a system of horizontal equations,
including removal of higher terms and transport of the slice estimates to
one common isotropic space. -/
private theorem isotropicFromLinearCoefficients (r C : ℕ) : ∃ D L : ℕ,
    ∀ (A : ℝ) (N d l : ℕ) (ι : Type) [Fintype ι],
      2 ≤ A → LongEnough A L N →
      ControlledCount A C d → ControlledCount A C l → ControlledCount A C (Fintype.card ι) →
      ∀ (v : Fin r → Fin d → ℝ)
        (B : Fin l → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ)
        (H : Finset (Point r)),
        (∀ b j k, RationalEntryHeightAtMost (B b (Pi.single j 1) (Pi.single k 1)) (Q A C)) →
        (∀ b i j, |B b (Pi.single j 1) (v i)| ≤ Q A C) →
        (N : ℝ) ^ r / Q A C ≤ H.card →
        (∀ h ∈ H, InBox N h) →
        (∀ b i, ∃ (c : ℝ) (u : Fin r → ℝ) (j : ι → ℕ) (a : ι → ℝ) (m : Point r → ι → ℤ),
          (∀ t, Rj A C N (j t + 1) (fun _ : Fin 1 => a t)) ∧
          (∀ h ∈ H, ∀ t, |(m h t : ℝ)| ≤ Q A C * (N : ℝ) ^ j t) ∧
          ∀ h ∈ H, Rj A C N 1 (fun _ : Fin 1 =>
            c + ∑ k, u k * (h k : ℝ) - B b (fractionalLinearPart v h) (v i) +
              ∑ t, (m h t : ℝ) * a t)) →
        ∃ W : Submodule ℝ (Fin d → ℝ), ControlledSubspace A D W ∧
          (∀ i, ∃ w ∈ W, Rj A D N 1 (v i - w)) ∧
          ∀ b y z, y ∈ W → z ∈ W → B b y z = 0 := by
  obtain ⟨E, hE⟩ := discardHigherTerms r C
  let K := max C E
  obtain ⟨F, L, hF⟩ := linearPhaseSlice r K
  let G := max C F
  obtain ⟨D, hD⟩ := commonIsotropicSubspace r G
  refine ⟨D, L, ?_⟩
  intro A N d l ι _ hA hN hd hl hi v B H hBracket hSize hH hbox hpoly
  have hCK : C ≤ K := le_max_left _ _
  have hEK : E ≤ K := le_max_right _ _
  have hCG : C ≤ G := le_max_left _ _
  have hFG : F ≤ G := le_max_right _ _
  have hpow {a b : ℕ} (h : a ≤ b) := (InvSize.boundsMonotone A a b hA h).1
  apply hD A N d l hA hN.1 (hd.trans (hpow hCG)) (hl.trans (hpow hCG)) v B
    (fun b i j => height_mono (hBracket b i j) (q_le hA hCG))
  intro b i
  obtain ⟨c, u, j, a, m, ha, hm, hcoeff⟩ := hpoly b i
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => -B b x (v i)
      map_add' := fun x y => by rw [map_add]; simp [add_comm]
      map_smul' := fun t x => by rw [map_smul]; simp [mul_neg] }
  let core (h : Point r) := c + ∑ k, u k * (h k : ℝ) + f (fractionalLinearPart v h)
  obtain ⟨H', q, hsub, hH', hq, hqb, hnear⟩ := hE A N ι hA hN.1 hi j a m H core ha hH hm
    (fun h hh => by
      simpa only [core, f, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg] using hcoeff h hh)
  obtain ⟨W, t, T, _, ht, hT, hLI, hspan, hv, hTf⟩ := hF A N d hA hN
    (hd.trans (hpow hCK)) v f c u H' q hq (hqb.trans (q_le hA hEK))
    (fun k => by
      change |-B b (Pi.single k 1) (v i)| ≤ _
      rw [abs_neg]
      exact (hSize b i k).trans (q_le hA hCK))
    ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (q_le hA hEK)).trans hH')
    (fun h hh => hbox h (hsub hh)) (fun h hh => by
      obtain ⟨z, hz⟩ := hnear h hh
      exact ⟨z, hz.trans (div_le_div_of_nonneg_right (q_le hA hEK) (by positivity))⟩)
  refine ⟨W, t, T, ht.trans (hpow hFG), (fun j k => (hT j k).trans (q_le hA hFG)), hLI, hspan,
    ?_, ?_⟩
  · intro j
    obtain ⟨w, hw, hnear⟩ := hv j
    exact ⟨w, hw, rj_mono hA hFG hnear⟩
  · intro j
    have hh := small_neg (hTf j)
    change Rj A F N 1 (fun _ : Fin 1 => -(-B b (fun k => (T k j : ℝ)) (v i))) at hh
    simpa only [neg_neg] using rj_mono hA hFG hh

private theorem degree_add_weight {r k : ℕ} (β : MultiIndex r k) (γ : Exponent r k) :
    totalDegree (fun i => β.val i + (γ i).val) = totalDegree β.val + weight γ :=
  Finset.sum_add_distrib

private def addShiftIndex {r k : ℕ} (β : MultiIndex r k) (γ : Exponent r k)
    (h : totalDegree β.val + weight γ ≤ k) : MultiIndex r k :=
  ⟨fun i => β.val i + (γ i).val, (degree_add_weight β γ).trans_le h⟩

private def shiftBinomial {r k : ℕ} (β : MultiIndex r k) (γ : Exponent r k) : ℕ :=
  ∏ i, (β.val i + (γ i).val).choose (β.val i)

private noncomputable def shiftTerm {r k : ℕ} (Y : MultiIndex r k → ℝ)
    (β : MultiIndex r k) (γ : Exponent r k) : ℝ :=
  if h : totalDegree β.val + weight γ ≤ k then
    (shiftBinomial β γ : ℝ) * Y (addShiftIndex β γ h)
  else 0

private noncomputable def shiftCoefficient {r k : ℕ} (a : ℝ)
    (Y : MultiIndex r k → ℝ) (β : MultiIndex r k) (γ : Exponent r k) : ℝ :=
  (if γ = 0 then a - Y β else 0) + shiftTerm Y β γ

private theorem coordinate_le_degree {r k : ℕ} (α : MultiIndex r k) (i : Fin r) :
    α.val i ≤ k :=
  (Finset.single_le_sum (f := α.val) (fun j _ => Nat.zero_le (α.val j))
    (Finset.mem_univ i)).trans α.property

private def subtractShiftIndex {r k : ℕ} (α β : MultiIndex r k) : Exponent r k :=
  fun i => ⟨α.val i - β.val i,
    Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (coordinate_le_degree α i))⟩

private theorem weight_subtractShiftIndex {r k : ℕ} {α β : MultiIndex r k}
    (h : ∀ i, β.val i ≤ α.val i) :
    totalDegree β.val + weight (subtractShiftIndex α β) = totalDegree α.val := by
  simp only [totalDegree, weight, ← Finset.sum_add_distrib, subtractShiftIndex]
  exact Finset.sum_congr rfl (fun i _ => Nat.add_sub_of_le (h i))

private theorem evaluate_shiftCoefficient {r k : ℕ} (a : ℝ)
    (Y : MultiIndex r k → ℝ) (β : MultiIndex r k) (h : Point r) :
    evaluate (shiftCoefficient a Y β) h = a + translatedCoefficients h Y β - Y β := by
  classical
  have hc : (∑ γ : Exponent r k, (if γ = 0 then a - Y β else 0) *
      ∏ i, (h i : ℝ) ^ (γ i).val) = a - Y β := by
    simp [ite_mul, Finset.sum_ite_eq']
  unfold evaluate shiftCoefficient
  simp only [add_mul, Finset.sum_add_distrib, hc]
  suffices he : (∑ γ : Exponent r k, shiftTerm Y β γ *
      ∏ i, (h i : ℝ) ^ (γ i).val) = translatedCoefficients h Y β by rw [he]; ring
  let S := Finset.univ.filter (fun γ : Exponent r k => totalDegree β.val + weight γ ≤ k)
  let T := Finset.univ.filter (fun α : MultiIndex r k => ∀ i, β.val i ≤ α.val i)
  let f (α : MultiIndex r k) :=
    (∏ i, ((α.val i).choose (β.val i) : ℝ) * (h i : ℝ) ^ (α.val i - β.val i)) * Y α
  let g (γ : Exponent r k) := shiftTerm Y β γ * ∏ i, (h i : ℝ) ^ (γ i).val
  change ∑ γ, g γ = ∑ α, f α
  have hf : ∑ α ∈ T, f α = ∑ α, f α := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro α _ hn
    have hna : ¬ ∀ i, β.val i ≤ α.val i := fun hp => hn (by simp [hp])
    obtain ⟨i, hi⟩ := not_forall.mp hna
    have hp : (∏ j, ((α.val j).choose (β.val j) : ℝ) *
        (h j : ℝ) ^ (α.val j - β.val j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)])
    simp [f, hp]
  have hg : ∑ γ ∈ S, g γ = ∑ γ, g γ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro γ _ hn
    have hn' : ¬ totalDegree β.val + weight γ ≤ k := fun hp => hn (by simp [hp])
    simp [g, shiftTerm, hn']
  rw [← hg, ← hf]
  have hs (γ : Exponent r k) (hγ : γ ∈ S) : totalDegree β.val + weight γ ≤ k :=
    (Finset.mem_filter.mp hγ).2
  refine Finset.sum_bij (fun γ hγ => addShiftIndex β γ (hs γ hγ)) ?_ ?_ ?_ ?_
  · intro γ hγ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Nat.le_add_right _ _⟩
  · intro γ _ δ _ heq
    funext i
    apply Fin.ext
    have h' := congrArg (fun α : MultiIndex r k => α.val i) heq
    exact Nat.add_left_cancel h'
  · intro α hα
    have hle : ∀ i, β.val i ≤ α.val i := (Finset.mem_filter.mp hα).2
    let γ := subtractShiftIndex α β
    have hγ : γ ∈ S := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (weight_subtractShiftIndex hle).trans_le α.property⟩
    refine ⟨γ, hγ, Subtype.ext (funext fun i => ?_)⟩
    exact Nat.add_sub_of_le (hle i)
  · intro γ hγ
    simp only [g, f, shiftTerm, dite_eq_left (hs γ hγ), addShiftIndex, Nat.add_sub_cancel_left,
      Finset.prod_mul_distrib, shiftBinomial, Nat.cast_prod]
    ring

private theorem shiftCoefficient_at_unit {r k : ℕ} (a : ℝ)
    (Y : MultiIndex r k → ℝ) (α β : MultiIndex r k) (γ : Exponent r k) (i : Fin r)
    (ha : ∀ j, α.val j = β.val j + (γ j).val)
    (hg : ∀ j, (γ j).val = if j = i then 1 else 0) :
    shiftCoefficient a Y β γ = (α.val i : ℝ) * Y α := by
  classical
  have hfit : totalDegree β.val + weight γ ≤ k := by
    rw [← degree_add_weight, ← show α.val = _ from funext ha]
    exact α.property
  have hne : γ ≠ 0 := by
    intro he
    have h := hg i
    simp [he] at h
  have hindex : addShiftIndex β γ hfit = α := Subtype.ext (funext fun j => (ha j).symm)
  have hchoose : shiftBinomial β γ = α.val i := by
    unfold shiftBinomial
    rw [Finset.prod_eq_single i]
    · rw [ha i, hg i, ite_eq_left rfl, Nat.choose_succ_self_right]
    · intro j _ hj
      rw [hg, ite_eq_right hj, Nat.add_zero, Nat.choose_self]
    · simp
  simp [shiftCoefficient, shiftTerm, hne, hfit, hindex, hchoose]

private theorem linearMonomialCoefficient_of_unit {r k : ℕ} (hk : 1 ≤ k)
    (u : Fin r → ℝ) (i : Fin r) :
    linearMonomialCoefficient hk u (unitIndex hk i) = u i := by
  classical
  simp [linearMonomialCoefficient, InvMinimalShiftIsotropySpec.linearMonomialCoefficient,
    (unitIndex_injective hk).eq_iff, Finset.sum_ite_eq']

private theorem linearMonomialCoefficient_of_higher {r k : ℕ} (hk : 1 ≤ k)
    (u : Fin r → ℝ) (β : MultiIndex r k) (hβ : 2 ≤ totalDegree β.val) :
    linearMonomialCoefficient hk u β = 0 := by
  classical
  have hh (i : Fin r) : unitIndex hk i ≠ β := by
    intro he
    rw [← he, unitIndex_degree] at hβ
    omega
  simp [linearMonomialCoefficient, InvMinimalShiftIsotropySpec.linearMonomialCoefficient, hh]

private def unitExponent {r k : ℕ} (hk : 1 ≤ k) (i : Fin r) : Exponent r k :=
  fun j => ⟨if j = i then 1 else 0, by split <;> omega⟩

private theorem weight_unitExponent {r k : ℕ} (hk : 1 ≤ k) (i : Fin r) :
    weight (unitExponent hk i) = 1 := by
  classical
  simp [unitExponent, weight, Finset.sum_ite_eq']

private theorem unitExponent_injective {r k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (unitExponent (r := r) hk) := by
  intro i j he
  by_contra hn
  have h := congrArg (fun γ : Exponent r k => (γ i).val) he
  simp [unitExponent, hn] at h

private theorem exists_unitExponent {r k : ℕ} (hk : 1 ≤ k)
    (γ : Exponent r k) (hγ : weight γ = 1) : ∃ i, γ = unitExponent hk i := by
  let β : MultiIndex r k := ⟨fun i => (γ i).val, hγ.trans_le hk⟩
  obtain ⟨i, he⟩ := exists_unitIndex_of_degree_one hk β hγ
  refine ⟨i, funext fun j => Fin.ext ?_⟩
  have h := congrArg (fun α : MultiIndex r k => α.val j) he
  simpa [β, unitIndex, InvMinimalShiftIsotropySpec.unitIndex, unitExponent, Pi.single_apply] using h

private theorem monomial_unitExponent {r k : ℕ} (hk : 1 ≤ k) (h : Point r) (i : Fin r) :
    (∏ j, (h j : ℝ) ^ ((unitExponent hk i) j).val) = h i := by
  classical
  simp [unitExponent]

private theorem evaluate_split {r k : ℕ} (hk : 1 ≤ k) (c : Exponent r k → ℝ) (h : Point r) :
    evaluate c h = c 0 + (∑ i, c (unitExponent hk i) * (h i : ℝ)) +
      ∑ γ : Exponent r k, if 2 ≤ weight γ then c γ * ∏ i, (h i : ℝ) ^ (γ i).val else 0 := by
  classical
  let f (γ : Exponent r k) := c γ * ∏ i, (h i : ℝ) ^ (γ i).val
  have hz (γ : Exponent r k) : weight γ = 0 ↔ γ = 0 := by
    constructor
    · intro hg
      funext i
      apply Fin.ext
      have hi := Finset.single_le_sum (f := fun j => (γ j).val)
        (fun j _ => Nat.zero_le (γ j).val) (Finset.mem_univ i)
      change (γ i).val ≤ weight γ at hi
      simpa [hg, Fin.val_zero] using hi
    · rintro rfl
      simp [weight]
  have hlin : (∑ γ, if weight γ = 1 then f γ else 0) =
      ∑ i, c (unitExponent hk i) * (h i : ℝ) := by
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun γ : Exponent r k => weight γ = 1) =
        Finset.univ.image (unitExponent hk) := by
      ext γ
      constructor
      · intro hh
        obtain ⟨i, rfl⟩ := exists_unitExponent hk γ (Finset.mem_filter.mp hh).2
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · intro hh
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
        simp [weight_unitExponent]
    rw [he, Finset.sum_image (fun _ _ _ _ hh => unitExponent_injective hk hh)]
    exact Finset.sum_congr rfl fun i _ => by simp [f, monomial_unitExponent]
  have hsum (γ : Exponent r k) : f γ =
      ((if γ = 0 then f γ else 0) + (if weight γ = 1 then f γ else 0)) +
      (if 2 ≤ weight γ then f γ else 0) := by
    by_cases h₀ : weight γ = 0
    · simp [(hz γ).mp h₀, weight]
    have hne : γ ≠ 0 := fun h => h₀ ((hz γ).mpr h)
    by_cases h₁ : weight γ = 1
    · simp [h₁, hne]
    · simp [hne, h₁, show 2 ≤ weight γ by omega]
  change ∑ γ, f γ = _
  calc
    ∑ γ, f γ = ∑ γ, _ := Finset.sum_congr rfl (fun γ _ => hsum γ)
    _ = _ := by
      simp [Finset.sum_add_distrib, hlin, Finset.sum_ite_eq', f]

private theorem shiftBinomial_unitIndex {r k : ℕ} (hk : 1 ≤ k)
    (i : Fin r) (γ : Exponent r k) :
    shiftBinomial (unitIndex hk i) γ = (γ i).val + 1 := by
  classical
  unfold shiftBinomial
  rw [Finset.prod_eq_single i]
  · simp [unitIndex, InvMinimalShiftIsotropySpec.unitIndex, Nat.choose_one_right, Nat.add_comm]
  · intro j _ hj
    simp [unitIndex, InvMinimalShiftIsotropySpec.unitIndex, hj]
  · simp

private theorem rj_zero {A : ℝ} {C N j d : ℕ} (hA : 2 ≤ A) (hN : 0 < N) (hj : 0 < j) :
    Rj A C N j (0 : Fin d → ℝ) := by
  refine ⟨hN, hj, 1, 0, 0, by decide, by simpa using q_one_le hA C, fun t => ?_⟩
  simp [show 0 ≤ Q A C / (N : ℝ) ^ j by unfold Q; positivity]

private theorem functional_bound {A : ℝ} {C d : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d) (f : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (x : Fin d → ℝ) (hf : ∀ j, |f (Pi.single j 1)| ≤ Q A C)
    (hx : ∀ j, |x j| ≤ Q A C) : |f x| ≤ Q A (C + 2) := by
  have hp := (InvSize.boundsMonotone A C (C + 1) hA (by omega)).2
  calc
    |f x| = |∑ j, x j * f (Pi.single j 1)| := by
      conv_lhs => rw [← sum_unit_coordinates x]
      simp [map_sum, map_smul]
    _ ≤ ∑ j, |x j * f (Pi.single j 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, Q A C * Q A C := by
      gcongr with j
      rw [abs_mul]
      exact mul_le_mul (hx j) (hf j) (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Q A (C + 1) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [pow_two]
      exact mul_le_mul (hd.trans ((power_le_Q hA C).trans hp))
        (by rw [← pow_two]; exact q_square_le A C hA)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Q A (C + 2) := q_square_le A (C + 1) hA

private theorem linearShiftPhase {r k d : ℕ} (hk : 1 ≤ k)
    (v : Fin r → Fin d → ℝ) (B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (a : ℝ) (Y : MultiIndex r k → ℝ) (i : Fin r) (h : Point r) :
    let β := unitIndex hk i
    let c := shiftCoefficient a Y β
    let u := fun j => c (unitExponent hk j) + (1 / 2 : ℝ) * B (v j) (v i)
    let y := fun γ => if hfit : totalDegree β.val + weight γ ≤ k
      then Y (addShiftIndex β γ hfit) else 0
    let m := fun (γ : Exponent r k) =>
      if 2 ≤ weight γ then (shiftBinomial β γ : ℤ) * ∏ j, h j ^ (γ j).val else 0
    a + translatedCoefficients h Y β - Y β +
      linearMonomialCoefficient hk (fun t =>
        B ((1 / 2 : ℝ) • (∑ j, (h j : ℝ) • v j) - (fractionalLinearPart v h)) (v t)) β =
      c 0 + (∑ j, u j * (h j : ℝ)) - B (fractionalLinearPart v h) (v i) +
        ∑ γ, (m γ : ℝ) * y γ := by
  dsimp only
  rw [linearMonomialCoefficient_of_unit, ← evaluate_shiftCoefficient, evaluate_split hk]
  have hhalf : B ((1 / 2 : ℝ) • (∑ j, (h j : ℝ) • v j) - fractionalLinearPart v h) (v i) =
      (∑ j, (1 / 2 : ℝ) * B (v j) (v i) * (h j : ℝ)) - B (fractionalLinearPart v h) (v i) := by
    simp only [map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hhalf]
  have hsum : (∑ γ : Exponent r k,
      if 2 ≤ weight γ then
        shiftCoefficient a Y (unitIndex hk i) γ * ∏ j, (h j : ℝ) ^ (γ j).val else 0) =
      ∑ γ : Exponent r k,
        ((if 2 ≤ weight γ then
          (shiftBinomial (unitIndex hk i) γ : ℤ) * ∏ j, h j ^ (γ j).val else 0 : ℤ) : ℝ) *
          (if hf : totalDegree (unitIndex hk i).val + weight γ ≤ k then
            Y (addShiftIndex (unitIndex hk i) γ hf) else 0) := by
    apply Finset.sum_congr rfl
    intro γ _
    split_ifs with hg hf hf
    · have hn : γ ≠ 0 := by
        rintro rfl
        simp [weight] at hg
      simp [shiftCoefficient, shiftTerm, hn, hf]
      ring
    · have hn : γ ≠ 0 := by
        rintro rfl
        simp [weight] at hg
      simp [shiftCoefficient, shiftTerm, hn, hf]
    · simp
    · simp
  rw [hsum]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

private theorem shiftMultiplier_bound {r k : ℕ} (hk : 1 ≤ k)
    {A : ℝ} {C N : ℕ} (hA : 2 ≤ A) (hC : k + 1 ≤ C)
    (i : Fin r) (γ : Exponent r k) (h : Point r) (hbox : InBox N h) :
    |((if 2 ≤ weight γ then (shiftBinomial (unitIndex hk i) γ : ℤ) *
        ∏ j, h j ^ (γ j).val else 0 : ℤ) : ℝ)| ≤ Q A C * (N : ℝ) ^ weight γ := by
  have hQ : 0 < Q A C := Real.exp_pos _
  split_ifs with hw
  · push_cast
    rw [abs_mul, Finset.abs_prod, abs_of_nonneg (Nat.cast_nonneg _), shiftBinomial_unitIndex]
    have hm : (((γ i).val + 1 : ℕ) : ℝ) ≤ Q A C :=
      (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.le_of_lt_succ (γ i).isLt))).trans
        ((nat_le_power hA (k + 1)).trans ((power_le_Q hA _).trans (q_le hA hC)))
    apply mul_le_mul hm _ (by positivity) hQ.le
    simp only [abs_pow]
    rw [weight, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (by intro j _; positivity)
    intro j _
    exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast abs_le.mpr (hbox j)) _
  · simp only [Int.cast_zero, abs_zero]
    positivity

/-- Recover the higher coefficients and a single rational space isotropic for all the rows. -/
theorem shiftIsotropy : InvMinimalShiftIsotropySpec.shiftIsotropyStatement := by
  classical
  intro k r C hk
  obtain ⟨E, L₀, hE⟩ := higherPolynomialCoefficients r k C
  let P := max E (max (C + 2) (max (Fintype.card (Exponent r k)) (k + 1)))
  obtain ⟨F, L₁, hF⟩ := isotropicFromLinearCoefficients r P
  refine ⟨max E F, max L₀ L₁, ?_⟩
  intro A N d l hA hN hd hl v B a Y H hv hB hbox hH hsmall
  have hlong {L : ℕ} (hL : L ≤ max L₀ L₁) : LongEnough A L N :=
    ⟨hN.1, ((InvSize.boundsMonotone A L _ hA hL).1).trans hN.2⟩
  have hhigh (b : Fin l) (α : MultiIndex r k) (hα : 3 ≤ totalDegree α.val) :
      Rj A E N (totalDegree α.val) (fun _ : Fin 1 => Y b α) := by
    let encode (β : MultiIndex r k) : Exponent r k :=
      fun i => ⟨β.val i, Nat.lt_succ_of_le (coordinate_le_degree β i)⟩
    let coeff (β : Exponent r k) (γ : Exponent r k) :=
      if hb : weight β ≤ k then shiftCoefficient (a b ⟨_, hb⟩) (Y b) ⟨_, hb⟩ γ else 0
    let y (α : Exponent r k) := if ha : weight α ≤ k then Y b ⟨_, ha⟩ else 0
    have hcoeff (α β γ : Exponent r k) (i : Fin r)
        (ha : ∀ j, (α j).val = (β j).val + (γ j).val)
        (hg : ∀ j, (γ j).val = if j = i then 1 else 0) :
        coeff β γ = (α i).val * y α := by
      have hw : weight α = weight β + weight γ := by
        simp only [weight, ← Finset.sum_add_distrib, ← ha]
      by_cases hα' : weight α ≤ k
      · have hβ : weight β ≤ k := by omega
        simp only [coeff, y, dite_eq_left hβ, dite_eq_left hα']
        exact shiftCoefficient_at_unit _ _ ⟨fun j => (α j).val, hα'⟩
          ⟨fun j => (β j).val, hβ⟩ γ i ha hg
      · have hy : y α = 0 := dite_eq_right hα'
        rw [hy, mul_zero]
        by_cases hβ : weight β ≤ k
        · have hn : ¬ weight β + weight γ ≤ k := by omega
          have hγ : γ ≠ 0 := by
            rintro rfl
            have h := hg i
            simp at h
          simp [coeff, hβ, shiftCoefficient, shiftTerm, hγ, show ¬
            totalDegree (fun j => (β j).val) + weight γ ≤ k from hn]
        · exact dite_eq_right hβ
    have hnear (β : Exponent r k) (hβ : 2 ≤ weight β) (h : Point r) (hh : h ∈ H) :
        Rj A C N (weight β) (fun _ : Fin 1 => evaluate (coeff β) h) := by
      by_cases hfit : weight β ≤ k
      · let β' : MultiIndex r k := ⟨fun j => (β j).val, hfit⟩
        have hn := hsmall b β' (by change 0 < weight β; omega) h hh
        have hz := linearMonomialCoefficient_of_higher hk
          (fun i => B b ((1 / 2 : ℝ) • (∑ j, (h j : ℝ) • v j) -
            (fun t => Int.fract ((∑ j, (h j : ℝ) • v j) t))) (v i)) β' hβ
        have he : coeff β = shiftCoefficient (a b β') (Y b) β' := by
          funext γ
          exact dite_eq_left hfit
        rw [he, evaluate_shiftCoefficient]
        have hdg : totalDegree β'.val = weight β := rfl
        simpa only [hdg, hz, add_zero] using hn
      · have he : coeff β = 0 := funext fun _ => dite_eq_right hfit
        have hzero : evaluate (coeff β) h = 0 := by simp [he, evaluate]
        rw [hzero]
        exact rj_zero (C := C) (d := 1) hA hN.1 (show 0 < weight β by omega)
    have hresult := hE A N hA (hlong (le_max_left _ _)) y coeff H hbox hH hnear hcoeff (encode α) hα
    have hy : y (encode α) = Y b α := dite_eq_left α.property
    rwa [hy] at hresult
  constructor
  · intro b α hα
    exact rj_mono hA (le_max_left _ _) (hhigh b α hα)
  have hEP : E ≤ P := le_max_left _ _
  have hCP : C ≤ P := (Nat.le_add_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hsizeP : C + 2 ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have hcardP : Fintype.card (Exponent r k) ≤ P :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hkP : k + 1 ≤ P := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hp {c e : ℕ} (he : c ≤ e) := (InvSize.boundsMonotone A c e hA he).1
  have hbnd (b : Fin l) (i : Fin r) (j : Fin d) :
      |B b (Pi.single j 1) (v i)| ≤ Q A P :=
    (functional_bound hA hd (B b (Pi.single j 1)) (v i)
      (fun t => height_abs (hB b j t)) (hv i)).trans (q_le hA hsizeP)
  obtain ⟨W, hW, hw, hz⟩ := hF A N d l (Exponent r k) hA (hlong (le_max_right _ _))
    (hd.trans (hp hCP)) (hl.trans (hp hCP))
    ((nat_le_power hA _).trans (hp hcardP)) v B H
    (fun b j t => height_mono (hB b j t) (q_le hA hCP)) hbnd
    ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (q_le hA hCP)).trans hH)
    hbox (by
      intro b i
      let β := unitIndex hk i
      let c := shiftCoefficient (a b β) (Y b) β
      let u := fun j => c (unitExponent hk j) + (1 / 2 : ℝ) * B b (v j) (v i)
      let y (γ : Exponent r k) := if hfit : totalDegree β.val + weight γ ≤ k then
        Y b (addShiftIndex β γ hfit) else 0
      let m (h : Point r) (γ : Exponent r k) := if 2 ≤ weight γ then
        (shiftBinomial β γ : ℤ) * ∏ j, h j ^ (γ j).val else 0
      -- Terms of shift degree zero and one were already put into the affine phase.
      refine ⟨c 0, u, weight, (fun γ => if 2 ≤ weight γ then y γ else 0), m, ?_, ?_, ?_⟩
      · intro γ
        change Rj A P N (weight γ + 1) (fun _ : Fin 1 =>
          if 2 ≤ weight γ then
            if hfit : totalDegree β.val + weight γ ≤ k then
              Y b (addShiftIndex β γ hfit) else 0
          else 0)
        split_ifs with hg hfit
        · have he := (addShiftIndex β γ hfit).property
          have hdegree := degree_add_weight β γ
          have hβ : totalDegree β.val = 1 := unitIndex_degree hk i
          have hdeg : totalDegree (addShiftIndex β γ hfit).val = weight γ + 1 := by
            change totalDegree (fun i => β.val i + (γ i).val) = _
            omega
          have hh := hhigh b (addShiftIndex β γ hfit) (by omega)
          rw [hdeg] at hh
          exact rj_mono hA hEP hh
        all_goals exact rj_zero hA hN.1 (Nat.succ_pos _)
      · intro h hh γ
        exact shiftMultiplier_bound hk hA hkP i γ h (hbox h hh)
      · intro h hh
        have hnear := hsmall b β (by simp [β, unitIndex_degree]) h hh
        rw [show totalDegree β.val = 1 from unitIndex_degree hk i] at hnear
        have hphase := linearShiftPhase hk v (B b) (a b β) (Y b) i h
        have hf : (fun t => Int.fract ((∑ j, (h j : ℝ) • v j) t)) =
            fractionalLinearPart v h := by
          funext t
          simp [fractionalLinearPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp only [hf] at hnear
        have hphase' :
            a b β + translatedCoefficients h (Y b) β - Y b β +
              InvMinimalShiftIsotropySpec.linearMonomialCoefficient hk (fun t =>
                B b ((1 / 2 : ℝ) • (∑ j, (h j : ℝ) • v j) -
                  fractionalLinearPart v h) (v t)) β =
            c 0 + (∑ j, u j * (h j : ℝ)) - B b (fractionalLinearPart v h) (v i) +
              ∑ γ, (m h γ : ℝ) * y γ := hphase
        rw [hphase'] at hnear
        have he : ∑ γ, (m h γ : ℝ) * (if 2 ≤ weight γ then y γ else 0) =
            ∑ γ, (m h γ : ℝ) * y γ := by
          apply Finset.sum_congr rfl
          intro γ _
          by_cases hg : 2 ≤ weight γ <;> simp [m, hg]
        rw [he]
        exact rj_mono hA hCP hnear)
  obtain ⟨t, T, hd', ht, hT, hli, hspan⟩ := hW
  have hFD : F ≤ max E F := le_max_right _ _
  exact ⟨W, ⟨t, T, hd'.trans (hp hFD), ht.trans (hp hFD),
    fun j i => (hT j i).trans (q_le hA hFD), hli, hspan⟩,
    fun i => by obtain ⟨w, hm, he⟩ := hw i; exact ⟨w, hm, rj_mono hA hFD he⟩, hz⟩

end LocalUniformity.InvMinimalShiftIsotropy
