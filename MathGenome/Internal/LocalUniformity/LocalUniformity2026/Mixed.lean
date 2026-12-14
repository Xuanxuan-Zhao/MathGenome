import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Mixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvIsolate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.MeanInequalitiesPow

open scoped BigOperators ComplexConjugate

namespace LocalUniformity.Mixed

noncomputable section

universe u v

open InvSizeSpec InvRankDataSpec InvMixedDataSpec InvShiftSpec InvIsolateSpec
open InvRectangleSpec (interval)

open private Q_mono Q_mul_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvShift
open private observable_norm q_ge_two q_pow q_mono_precision
  conj_expect eraseWeight selectLarge natCastEmbedding map_initialSegment
  interval_card truncate_support truncate_bounded intCorrelation_eq unit_phase
  mem_shifts shifts_card wideShifts translate_sum from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvIsolate

private lemma precision_pos (A : ℝ) (C : ℕ) : 0 < precision A C := by
  unfold precision Q
  positivity

private lemma precision_pow_le (A : ℝ) (hA : 2 ≤ A) (C k : ℕ) :
    precision A (C + k) ≤ precision A C ^ (2 ^ k) := by
  rw [precision, precision, div_pow, one_pow]
  exact one_div_le_one_div_of_le (by unfold Q; positivity) (q_pow A C k hA)

private lemma mean_pow_le {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (k : ℕ) :
    (𝔼 i ∈ S, f i) ^ k ≤ 𝔼 i ∈ S, f i ^ k := by
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  simpa only [Finset.expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul,
    mul_comm (S.card : ℝ)⁻¹] using
    Real.pow_arith_mean_le_arith_mean_pow S (fun _ => (S.card : ℝ)⁻¹) f
      (fun _ _ => by positivity) (by simp [hc.ne']) hf k

private lemma shortInterval_integers (N : ℕ) :
    (⟨0, (N : ℝ)⟩ : ShortInterval).integers = interval N := by
  ext n
  simp only [ShortInterval.integers, zero_add, Int.floor_zero, Int.floor_natCast,
    Finset.mem_Ioc, interval, Finset.mem_Icc]
  omega

/-- Either vertex parity gives the same real, nonnegative diagonal cube mean. -/
private lemma norm_mixedCubeMean {j : ℕ} (hj : 0 < j) (N : ℕ)
    (φ : ℤ → ℤ → ℂ) (h z y₀ y₀' : ℤ) :
    ‖mixedCubeMean j N φ h z y₀ y₀'‖ =
      𝔼 p ∈ (shifts N ×ˢ shifts N),
        CubeSpec.intervalGowers j ⟨0, (N : ℝ)⟩
          (mixedDifference φ h z y₀ y₀' p.1 p.2) ^ (2 ^ j) := by
  classical
  let I : ShortInterval := ⟨0, (N : ℝ)⟩
  let S := shifts N ×ˢ shifts N
  let B (p : ℤ × ℤ) := mixedDifference φ h z y₀ y₀' p.1 p.2
  let M (p : ℤ × ℤ) := CubeSpec.intervalCubeMean (j := j) I (fun _ => B p)
  have hM p : (M p).im = 0 ∧ 0 ≤ (M p).re := Box.intervalCube_nonneg I (B p) hj
  have hpar (ω : CubeVertex j) :
      Even (j - ω.card) ↔ (Even j ↔ Even ω.card) := by
    have hc : ω.card ≤ j := by simpa using Finset.card_le_univ ω
    simp only [Nat.even_iff]
    omega
  have hcube p (n : ℤ) (a : Fin j → ℤ) :
      mixedCubeProduct (B p) n a =
        if Even j then CubeSpec.cornerProduct (fun _ => B p) n a
        else conj (CubeSpec.cornerProduct (fun _ => B p) n a) := by
    unfold mixedCubeProduct CubeSpec.cornerProduct CubeSpec.conjugateAt
    by_cases he : Even j
    · simp [hpar, he, conjugate]
    · rw [ite_eq_right he, map_prod]
      apply Finset.prod_congr rfl
      intro ω _
      by_cases hw : Even ω.card <;> simp [hpar, he, hw, conjugate]
  have hreal p : ((M p).re : ℂ) = M p := by
    apply Complex.ext <;> simp [(hM p).1]
  have heq p :
      (𝔼 c ∈ CubeSpec.intervalCubes j I, mixedCubeProduct (B p) c.1 c.2) =
        ((M p).re : ℂ) := by
    simp only [hcube]
    rw [hreal]
    by_cases he : Even j
    · simp [he, M, CubeSpec.intervalCubeMean, finiteAverage]
    · simp only [he, ite_false, ← conj_expect]
      change conj (M p) = M p
      rw [← hreal]
      simp
  change ‖𝔼 i ∈ S ×ˢ CubeSpec.intervalCubes j I,
    mixedCubeProduct (B i.1) i.2.1 i.2.2‖ = _
  rw [Finset.expect_product]
  simp only [heq, ← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.expect_nonneg fun p _ => (hM p).2)]
  apply Finset.expect_congr rfl
  intro p _
  change (M p).re = ((M p).re ^ ((2 ^ j : ℝ)⁻¹)) ^ (2 ^ j : ℕ)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hM p).2]
  push_cast
  rw [inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ j ≠ 0), Real.rpow_one]

private lemma cube_one_mean (I : ShortInterval) (B : IntegerSequence) :
    CubeSpec.intervalGowers 1 I B = ‖finiteAverage I.integers B‖ := by
  classical
  let S := I.integers
  let J := CubeSpec.intervalCubes 1 I
  let top : CubeVertex 1 := {0}
  have corners (ω : CubeVertex 1) : ω = ∅ ∨ ω = top := by
    by_cases ho : (0 : Fin 1) ∈ ω
    · right
      ext i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simp [ho, top]
    · left
      ext i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simp [ho]
  have memJ (n : ℤ) (a : Fin 1 → ℤ) :
      (n,a) ∈ J ↔ n ∈ S ∧ n + a 0 ∈ S := by
    rw [Cube.mem_intervalCubes]
    constructor
    · intro h
      exact ⟨by simpa [CubeSpec.position] using h ∅,
        by simpa [CubeSpec.position, top] using h top⟩
    · rintro ⟨hn, hm⟩ ω
      rcases corners ω with rfl | rfl
      · simpa [CubeSpec.position] using hn
      · simpa [CubeSpec.position, top] using hm
  have hc (n : ℤ) (a : Fin 1 → ℤ) :
      CubeSpec.cornerProduct (fun _ => B) n a = B n * conj (B (n + a 0)) := by
    have hu : (Finset.univ : Finset (CubeVertex 1)) = {∅,top} := by
      ext ω
      simpa using corners ω
    unfold CubeSpec.cornerProduct
    rw [hu, Finset.prod_insert (by simp [top])]
    simp [CubeSpec.conjugateAt, CubeSpec.position, top, conjugate]
  have he :
      (𝔼 c ∈ J, CubeSpec.cornerProduct (fun _ => B) c.1 c.2) =
        𝔼 p ∈ S ×ˢ S, B p.1 * conj (B p.2) := by
    apply Finset.expect_nbij' (fun c : ℤ × (Fin 1 → ℤ) => (c.1, c.1 + c.2 0))
      (fun p => (p.1, fun _ => p.2 - p.1))
    · rintro ⟨n,a⟩ ha
      exact Finset.mem_product.mpr ((memJ n a).mp ha)
    · rintro ⟨n,m⟩ hp
      obtain ⟨hn, hm⟩ := Finset.mem_product.mp hp
      exact (memJ _ _).mpr ⟨hn, by simpa using hm⟩
    · rintro ⟨n,a⟩ _
      congr 1
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      simp
    · rintro ⟨n,m⟩ _
      simp
    · rintro ⟨n,a⟩ _
      exact hc n a
  simp only [Finset.expect_product] at he
  rw [← Finset.expect_mul_expect, ← conj_expect] at he
  change ((𝔼 c ∈ J, CubeSpec.cornerProduct (fun _ => B) c.1 c.2).re ^ ((2 ^ 1 : ℝ)⁻¹)) = _
  rw [he, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_re]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- Normalize the residual observable to the unit ball for forward duality. -/
private lemma bounded_model {k C : ℕ} {A : ℝ} (F : IntegerSequence)
    (hA : 2 ≤ A) (hk : 0 < k) (hr : ControlledTest.{u,v} A C k F) :
    ControlledSpec.HasTestBounds.{u,v} k (power A C) (Q A C) (Q A C)
      (fun n => (Q A C : ℂ)⁻¹ * F n) := by
  unfold ControlledTest at hr
  rw [ite_eq_right hk.ne'] at hr
  obtain ⟨G, d, M, basis, p, g, hmodel, hobs, he⟩ := hr
  obtain ⟨s,l,hs,hl,hsl,hg,hLip⟩ := hobs
  let q := Q A C
  have hq : 0 < q := Real.exp_pos _
  let g' (x : M.Quotient) := (q : ℂ)⁻¹ * g x
  have hn : ‖(q : ℂ)⁻¹‖ = q⁻¹ := by simp [abs_of_pos hq]
  have hg' x : ‖g' x‖ ≤ q⁻¹ * s := by
    rw [show g' x = (q : ℂ)⁻¹ * g x from rfl, norm_mul, hn]
    gcongr
    exact hg x
  have hLip' x y : ‖g' x - g' y‖ ≤ (q⁻¹ * l) * basis.quotientDistance x y := by
    change ‖(q : ℂ)⁻¹ * g x - (q : ℂ)⁻¹ * g y‖ ≤ _
    rw [← mul_sub, norm_mul, hn, mul_assoc]
    gcongr
    exact hLip x y
  obtain ⟨m, _, hm, hrat⟩ := hmodel.2
  refine ⟨G, k, le_rfl, M, d, basis, g', hmodel.1, ?_, ?_,
    ⟨q⁻¹ * l, by positivity, hLip'⟩, ?_, ⟨p, ?_⟩⟩
  · intro i j a
    obtain ⟨r, hr, hb⟩ := hrat i j a
    exact ⟨r, hr, hb.trans hm⟩
  · unfold AdaptedIntegralBasis.lipschitzNorm
    have hinf : sInf {c : ℝ | 0 ≤ c ∧ ∀ x y,
        ‖g' x - g' y‖ ≤ c * basis.quotientDistance x y} ≤ q⁻¹ * l :=
      csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨by positivity, hLip'⟩
    calc
      _ ≤ q⁻¹ * s + q⁻¹ * l := add_le_add (ciSup_le hg') hinf
      _ = q⁻¹ * (s + l) := by ring
      _ ≤ 1 := by rw [inv_mul_le_iff₀ hq]; simpa [q] using hsl
      _ ≤ Q A C := (show (1 : ℝ) ≤ 2 by norm_num).trans (q_ge_two A C hA)
  · intro x
    exact (hg' x).trans (by rw [inv_mul_le_iff₀ hq]; dsimp [q]; linarith)
  · funext n
    rw [he]
    rfl

private lemma mixedDifference_norm (φ : ℤ → ℤ → ℂ) {q : ℝ} (hq : 0 ≤ q)
    (hφ : ∀ h n, ‖φ h n‖ ≤ q) (h z a b y y' n : ℤ) :
    ‖mixedDifference φ h z a b y y' n‖ ≤ q ^ 8 := by
  have hphase (x x' : ℤ) : ‖mixedPhase φ h z x x' n‖ ≤ q ^ 2 := by
    simp only [mixedPhase, norm_mul, conjugate, norm_star, pow_two]
    gcongr <;> apply hφ
  simp only [mixedDifference, norm_mul, conjugate, norm_star]
  calc
    _ ≤ q ^ 2 * (q ^ 2 * q ^ 2) * q ^ 2 := by gcongr <;> apply hphase
    _ = _ := by ring

private lemma removeResidual (t C E : ℕ) (ht : 2 ≤ t) :
    ∃ D : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → 0 < N →
      ∀ (φ : ℤ → ℤ → ℂ) (h z a b : ℤ) (r : ℤ → ℤ → ℤ → ℂ),
        (∀ h n, ‖φ h n‖ ≤ Q A C) →
        (∀ y ∈ shifts N, ∀ y' ∈ shifts N, ControlledTest.{u,v} A E (t - 2) (r y y')) →
        precision A E ≤ finiteAverage (shifts N) (fun y =>
          finiteAverage (shifts N) (fun y' =>
            ‖finiteAverage (interval N) (fun n =>
              mixedDifference φ h z a b y y' n * r y y' n)‖)) →
        LargeMean A D (mixedCubeMean (t - 1) N φ h z a b) := by
  classical
  let m := max C E
  let j := t - 1
  let k := t - 2
  obtain ⟨P, _, hdual⟩ := Dual.parameter.{u,v} k (m + 4)
  let M := max (max E P + 1) E
  refine ⟨M + 2 + j, ?_⟩
  intro A N hA hN φ h z a b r hφ hr hcorr
  let I : ShortInterval := ⟨0, (N : ℝ)⟩
  let S := shifts N ×ˢ shifts N
  let B (y y' : ℤ) := mixedDifference φ h z a b y y'
  let g (p : ℤ × ℤ) := CubeSpec.intervalGowers j I (B p.1 p.2)
  let q := Q A m
  let δ := precision A E
  let ζ := precision A (m + 4)
  let K := Q A M
  have hq : 2 ≤ q := q_ge_two A m hA
  have hK : 0 < K := Real.exp_pos _
  have hj : 0 < j := by dsimp [j]; omega
  have hIc : I.integers = interval N := shortInterval_integers N
  have hI : I.integers.Nonempty := by
    rw [hIc, ← Finset.card_pos, interval_card]
    exact hN
  have hS : S.Nonempty := ⟨(0,0), by simp [S, mem_shifts]⟩
  have hg (p : ℤ × ℤ) : 0 ≤ g p :=
    Real.rpow_nonneg (Box.intervalCube_nonneg I (B p.1 p.2) hj).2 _
  have hζ : 0 < ζ := precision_pos A _
  have hζ₁ : ζ < 1 := by
    dsimp [ζ, precision]
    exact div_lt_self (by norm_num) (lt_of_lt_of_le one_lt_two (q_ge_two A _ hA))
  have herror : Q A E * (ζ * q ^ 8) ≤ δ / 2 := by
    have hEm : Q A E ≤ q := Q_mono hA (le_max_right C E)
    have hhζ : ζ ≤ (1 / q) ^ 16 := by
      simpa [ζ, q, precision] using precision_pow_le A hA m 4
    have hδ : 1 / q ≤ δ := q_mono_precision A hA (le_max_right C E)
    calc
      _ ≤ q * ((1 / q) ^ 16 * q ^ 8) := by gcongr
      _ ≤ (1 / q) / 2 := by
        rw [div_pow, one_pow]
        have hqpos : 0 < q := by linarith
        field_simp
        exact hq.trans (le_self_pow₀ (by linarith) (by decide))
      _ ≤ _ := by gcongr
  have hbound : ∀ p ∈ S,
      ‖𝔼 n ∈ interval N, B p.1 p.2 n * r p.1 p.2 n‖ ≤ δ / 2 + K * g p := by
    intro p hp
    obtain ⟨hy, hy'⟩ := Finset.mem_product.mp hp
    have hpR := hr _ hy _ hy'
    by_cases hk : k = 0
    · have hj₁ : j = 1 := by dsimp [j, k] at *; omega
      obtain ⟨c, hc, hrc⟩ := (ite_eq_left hk).mp hpR
      simp only [hrc, ← Finset.expect_mul, norm_mul]
      have he : g p = ‖𝔼 n ∈ interval N, B p.1 p.2 n‖ := by
        dsimp [g]
        rw [hj₁, cube_one_mean, hIc]
        rfl
      rw [← he]
      have hcK : ‖c‖ ≤ K := hc.trans (Q_mono hA (le_max_right _ _))
      exact (mul_le_mul_of_nonneg_left hcK (hg p)).trans (by
        rw [mul_comm]
        linarith [precision_pos A E])
    · let R : IntegerSequence := fun n => (Q A E : ℂ)⁻¹ * r p.1 p.2 n
      obtain ⟨G, d₀, hd₀, X, d, basis, F, hdim, hht, hLip, hfix⟩ :=
        bounded_model.{u,v} (r p.1 p.2) hA (Nat.pos_of_ne_zero hk) hpR
      have hle : E ≤ m + 4 := (le_max_right C E).trans (Nat.le_add_right m 4)
      have hQle := Q_mono hA hle
      have hR : ControlledSpec.HasTestBounds.{u,v} k (A ^ (m + 4))
          (Real.exp (A ^ (m + 4))) (Real.exp (A ^ (m + 4))) R := by
        refine ⟨G, d₀, hd₀, X, d, basis, F, hdim.trans ?_, ?_, hLip.trans hQle, hfix⟩
        · exact pow_le_pow_right₀ (by linarith) hle
        · intro i j a
          obtain ⟨x,hx,hx'⟩ := hht i j a
          exact ⟨x,hx,hx'.trans hQle⟩
      have hζinv : ζ⁻¹ ≤ Real.exp (A ^ (m + 4)) := by
        simp [ζ, precision, Q, power]
      have hd := (hdual A ζ R hA hζ hζ₁ hζinv hR).2 I (B p.1 p.2) hI
      have hj' : max 2 (k + 1) = j := by dsimp [j, k] at *; omega
      rw [hj', hIc] at hd
      change ‖𝔼 n ∈ interval N, B p.1 p.2 n * R n‖ ≤
        ζ * (𝔼 n ∈ interval N, ‖B p.1 p.2 n‖) + Q A P * g p at hd
      have hscale :
          (𝔼 n ∈ interval N, B p.1 p.2 n * r p.1 p.2 n) =
            (Q A E : ℂ) * (𝔼 n ∈ interval N, B p.1 p.2 n * R n) := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun n _ => ?_
        have hne : (Q A E : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (power A E)).ne'
        dsimp [R]
        field_simp
      have hb : (𝔼 n ∈ interval N, ‖B p.1 p.2 n‖) ≤ q ^ 8 :=
        Finset.expect_le (hIc ▸ hI) fun n _ => mixedDifference_norm φ (by linarith)
          (fun x y => (hφ x y).trans (Q_mono hA (le_max_left C E))) h z a b _ _ n
      have hcoeff : Q A E * Q A P ≤ K := by
        have hEP := Q_mono hA (le_max_left E P)
        have hPE := Q_mono hA (le_max_right E P)
        exact (mul_le_mul hEP hPE (Real.exp_pos _).le (Real.exp_pos _).le).trans
          ((Q_mul_le hA (max E P)).trans (Q_mono hA (le_max_left _ _)))
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < Q A E from Real.exp_pos _)]
      calc
        _ ≤ Q A E * (ζ * q ^ 8 + Q A P * g p) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact hd.trans (by gcongr)
        _ = Q A E * (ζ * q ^ 8) + (Q A E * Q A P) * g p := by ring
        _ ≤ _ := add_le_add herror (mul_le_mul_of_nonneg_right hcoeff (hg p))
  have hc : δ ≤ 𝔼 p ∈ S, ‖𝔼 n ∈ interval N, B p.1 p.2 n * r p.1 p.2 n‖ := by
    rw [Finset.expect_product]
    exact hcorr
  have havg : δ / 2 ≤ K * (𝔼 p ∈ S, g p) := by
    have hh := hc.trans (Finset.expect_le_expect hbound)
    rw [Finset.expect_add_distrib, Finset.expect_const hS, ← Finset.mul_expect] at hh
    linarith
  have hlow : precision A (M + 2) ≤ 𝔼 p ∈ S, g p := by
    have hδ : 1 / K ≤ δ := q_mono_precision A hA (le_max_right _ _)
    have hK₂ : 2 ≤ K := q_ge_two A M hA
    refine (precision_pow_le A hA M 2).trans ?_
    apply le_of_mul_le_mul_right _ hK
    rw [mul_comm (𝔼 p ∈ S, g p) K]
    refine le_trans ?_ havg
    calc
      _ ≤ ((1 / K) / 2) := by
        change (1 / K) ^ 4 * K ≤ (1 / K) / 2
        rw [div_pow, one_pow]
        field_simp
        nlinarith
      _ ≤ _ := by gcongr
  unfold LargeMean
  rw [norm_mixedCubeMean hj]
  exact (precision_pow_le A hA (M + 2) j).trans
    ((pow_le_pow_left₀ (precision_pos A _).le hlow _).trans (mean_pow_le hS g (fun p _ => hg p) _))

/-- Remove the separate weights and fix two duplicate indices while preserving
the complex mean over the free indices. -/
private lemma freezeBox {Y : Type*} (S : Finset Y) (hS : S.Nonempty)
    (D : Y → Y → ℂ) (c c' : Y → ℂ)
    (hc : ∀ y, ‖c y‖ ≤ 1) (hc' : ∀ y, ‖c' y‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (h : a ≤ ‖𝔼 y ∈ S, 𝔼 y' ∈ S, c y * c' y' * D y y'‖) :
    ∃ y₀ ∈ S, ∃ y₀' ∈ S, a ^ 4 ≤ ‖𝔼 y ∈ S, 𝔼 y' ∈ S,
      D y y' * conj (D y₀ y') * conj (D y y₀') * D y₀ y₀'‖ := by
  let R y y₀ y' := D y y' * conj (D y₀ y')
  have h₁ := eraseWeight S S c' (fun y' y => c y * D y y') (fun y' _ => hc' y')
  have he₁ :
      (𝔼 y' ∈ S, c' y' * 𝔼 y ∈ S, c y * D y y') =
        𝔼 y ∈ S, 𝔼 y' ∈ S, c y * c' y' * D y y' := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y' _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun y _ => ?_
    ring
  simp only [finiteAverage, he₁] at h₁
  have he₂ :
      (𝔼 y' ∈ S, 𝔼 y ∈ S, 𝔼 y₀ ∈ S, (c y * D y y') * conj (c y₀ * D y₀ y')) =
        𝔼 p ∈ S ×ˢ S, (c p.1 * conj (c p.2)) * 𝔼 y' ∈ S, R p.1 p.2 y' := by
    rw [Finset.expect_product, Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y₀ _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun y' _ => ?_
    simp only [R, map_mul]
    ring
  rw [he₂] at h₁
  have h₂ := eraseWeight (S ×ˢ S) S (fun p => c p.1 * conj (c p.2))
    (fun p y' => R p.1 p.2 y') (fun p _ => by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))
  simp only [finiteAverage, Finset.expect_product] at h₂
  have h₄ : a ^ 4 ≤ ‖𝔼 y ∈ S, 𝔼 y₀ ∈ S, 𝔼 y' ∈ S, 𝔼 y₀' ∈ S,
      R y y₀ y' * conj (R y y₀ y₀')‖ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    apply le_trans _ h₂
    apply pow_le_pow_left₀ (sq_nonneg _)
    exact (pow_le_pow_left₀ ha h 2).trans (by simpa only [Finset.expect_product] using h₁)
  have he₄ :
      (𝔼 y ∈ S, 𝔼 y₀ ∈ S, 𝔼 y' ∈ S, 𝔼 y₀' ∈ S, R y y₀ y' * conj (R y y₀ y₀')) =
        𝔼 y₀ ∈ S, 𝔼 y₀' ∈ S, 𝔼 y ∈ S, 𝔼 y' ∈ S,
          D y y' * conj (D y₀ y') * conj (D y y₀') * D y₀ y₀' := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y₀ _ => ?_
    conv_lhs => enter [2,y]; rw [Finset.expect_comm]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y₀' _ => Finset.expect_congr rfl fun y _ =>
      Finset.expect_congr rfl fun y' _ => ?_
    simp [R, mul_assoc]
  rw [he₄] at h₄
  obtain ⟨y₀, hy₀, h₀⟩ := selectLarge hS _ h₄
  obtain ⟨y₀', hy₀', h₀'⟩ := selectLarge hS _ h₀
  exact ⟨y₀, hy₀, y₀', hy₀', h₀'⟩

private lemma firstDegreeCorrelation (N : ℕ) (hN : 0 < N)
    (φ : ℤ → ℤ → ℂ) (f : IntegerSequence) (b : ℤ → ℂ)
    (hb : ∀ y, ‖b y‖ ≤ 1) (hf : OneBoundedOnIntegers f) (hs : ∀ n ∉ interval N, f n = 0)
    {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ ‖𝔼 y ∈ interval N, 𝔼 n ∈ interval N,
      f (n + y) * conj (f n) * b y * φ y n‖) :
    ∃ z y₀ y₀' : ℤ, |z| ≤ 3 * (N : ℤ) ∧ y₀ ∈ interval N ∧ y₀' ∈ interval N ∧
      ((a / 3) ^ 2 / 3) ^ 4 ≤ ‖mixedDegreeOneMean N φ z y₀ y₀'‖ := by
  classical
  let Y := interval N
  let S := shifts N
  let Z := wideShifts N
  let F (n y : ℤ) := f (n+y) * b y * φ y n
  have hYS : Y ⊆ S := by
    intro n hn
    simp only [Y, interval, Finset.mem_Icc] at hn
    exact mem_shifts.mpr (by omega)
  have hY : Y.Nonempty := by rw [← Finset.card_pos, interval_card]; exact hN
  have hSpos : 0 < (S.card : ℝ) := by simp [S, shifts_card]; positivity
  have hZpos : 0 < (Z.card : ℝ) := by simp [Z, wideShifts, shifts_card]; positivity
  have hSle : (S.card : ℝ) ≤ 3 * Y.card := by
    simp only [S, Y, shifts_card, interval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hZle : (Z.card : ℝ) ≤ 3 * S.card := by
    simp [Z, wideShifts, S, shifts_card]
    linarith
  let m := 𝔼 y ∈ Y, 𝔼 n ∈ Y, f (n+y) * conj (f n) * b y * φ y n
  let m' := 𝔼 n ∈ S, conj (f n) * 𝔼 y ∈ Y, F n y
  have he₀ : (S.card : ℂ) * m' = (Y.card : ℂ) * m := by
    dsimp [m',m]
    rw [Finset.expect_comm Y Y]
    simp only [Finset.card_mul_expect]
    rw [← Finset.sum_subset hYS (f := fun n => conj (f n) * 𝔼 y ∈ Y, F n y)]
    · apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl (fun y _ => ?_)
      dsimp [F]
      ring
    · intro n _ hn
      simp [hs n hn]
  have hpadded : a / 3 ≤ ‖m'‖ := by
    have hh := congrArg norm he₀
    simp only [norm_mul, Complex.norm_natCast] at hh
    apply le_of_mul_le_mul_left _ hSpos
    calc
      _ ≤ (3 * (Y.card : ℝ)) * (a / 3) := mul_le_mul_of_nonneg_right hSle (by positivity)
      _ = (Y.card : ℝ) * a := by ring
      _ ≤ (Y.card : ℝ) * ‖m‖ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ = _ := hh.symm
  let V (n y y' : ℤ) := F n y * conj (F n y')
  have hsquare : (a / 3) ^ 2 ≤ ‖𝔼 y ∈ Y, 𝔼 y' ∈ Y, 𝔼 n ∈ S, V n y y'‖ := by
    have hh := eraseWeight S Y (fun n => conj (f n)) F
      (fun n _ => by simpa using hf n)
    change ‖m'‖ ^ 2 ≤ ‖𝔼 n ∈ S, 𝔼 y ∈ Y, 𝔼 y' ∈ Y, V n y y'‖ at hh
    rw [Finset.expect_comm S Y] at hh
    conv_rhs at hh => enter [1, 2, y]; rw [Finset.expect_comm S Y]
    exact (pow_le_pow_left₀ (by positivity) hpadded 2).trans hh
  let W (z y y' : ℤ) := V (z-y-y') y y'
  have he₁ :
      (S.card : ℂ) * (𝔼 y ∈ Y, 𝔼 y' ∈ Y, 𝔼 n ∈ S, V n y y') =
      (Z.card : ℂ) * (𝔼 z ∈ Z, 𝔼 y ∈ Y, 𝔼 y' ∈ Y, W z y y') := by
    rw [Finset.expect_comm Z Y]
    conv_rhs => enter [2, 2, y]; rw [Finset.expect_comm Z Y]
    simp only [Finset.mul_expect]
    refine Finset.expect_congr rfl fun y hy => Finset.expect_congr rfl fun y' hy' => ?_
    rw [← Finset.mul_expect, ← Finset.mul_expect, Finset.card_mul_expect, Finset.card_mul_expect]
    refine (translate_sum N (hYS hy) (hYS hy') (fun n => V n y y')).trans ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hn : z-y-y' ∈ S
    · simp [S, hn, W]
    · have hzero : f (z-y-y'+y) = 0 := by
        apply hs
        intro hh
        have hp := Finset.mem_Icc.mp hh
        have hy₁ := Finset.mem_Icc.mp hy
        have hy₂ := Finset.mem_Icc.mp hy'
        exact hn (mem_shifts.mpr (by omega))
      simp [W, V, F, hzero]
  have hfreeze : (a / 3) ^ 2 / 3 ≤ ‖𝔼 z ∈ Z, 𝔼 y ∈ Y, 𝔼 y' ∈ Y, W z y y'‖ := by
    have hh := congrArg norm he₁
    simp only [norm_mul, Complex.norm_natCast] at hh
    apply le_of_mul_le_mul_left _ hZpos
    calc
      _ ≤ (3 * (S.card : ℝ)) * ((a / 3) ^ 2 / 3) :=
        mul_le_mul_of_nonneg_right hZle (by positivity)
      _ = (S.card : ℝ) * (a / 3) ^ 2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg _)).trans_eq hh
  obtain ⟨z, hz, hz'⟩ := selectLarge (I := Z) ⟨0, by simp [Z, wideShifts, mem_shifts]⟩ _ hfreeze
  let c (y : ℤ) := b y * conj (f (z-y))
  let c' (y' : ℤ) := conj (b y') * f (z-y')
  have hW (y y' : ℤ) : W z y y' =
      c y * c' y' * mixedPhase φ 0 z y y' 0 := by
    simp only [W, V, F, c, c', mixedPhase, zero_add, map_mul, conjugate, starRingEnd_apply]
    rw [show z-y-y'+y = z-y' by omega, show z-y-y'+y' = z-y by omega]
    ring
  have hb₁ y : ‖c y‖ ≤ 1 := by
    simp only [c, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb y)).trans (hf _)
  have hb₂ y : ‖c' y‖ ≤ 1 := by
    simp only [c', norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb y)).trans (hf _)
  have hbox := freezeBox Y hY (fun y y' => mixedPhase φ 0 z y y' 0)
    c c' hb₁ hb₂ (by positivity : 0 ≤ (a / 3) ^ 2 / 3)
    (by simpa only [hW] using hz')
  obtain ⟨y₀, hy₀, y₀', hy₀', hmean⟩ := hbox
  refine ⟨z, y₀, y₀', ?_, hy₀, hy₀', ?_⟩
  · have hz := mem_shifts.mp (show z ∈ shifts (3*N) from hz)
    push_cast at hz
    exact abs_le.mpr (by omega)
  · have hcast : (𝔼 y ∈ Y, 𝔼 y' ∈ Y,
          mixedPhase φ 0 z y y' 0 * conj (mixedPhase φ 0 z y₀ y' 0) *
          conj (mixedPhase φ 0 z y y₀' 0) * mixedPhase φ 0 z y₀ y₀' 0) =
        mixedDegreeOneMean N φ z y₀ y₀' := by
      unfold mixedDegreeOneMean finiteAverage
      rw [Finset.expect_product]
      refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun y' _ => ?_
      simp [mixedDifference, conjugate, mul_assoc]
    rwa [← hcast]

private lemma degreeZero_eval (B : Nilsequence.{u,v} 0) (n : ℤ) : B.eval n = B.eval 0 := by
  unfold Nilsequence.eval FilteredNilmanifold.AdaptedPolynomial.eval
    FilteredLieGroup.AdaptedPolynomial.eval
  simp

private lemma degreeOne (C : ℕ) (A : ℝ) (N : ℕ) (hA : 2 ≤ A)
    (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{u,v} 1)
    (hf : OneBoundedOnSegment N f) (hH : H ⊆ initialSegment N)
    (hd : Dense A C H.card N)
    (hc : ∀ h ∈ H, ∃ B : Nilsequence.{u,v} 0, B.IsControlled A C ∧
      LargeMean A C (finiteAverage (initialSegment N) fun n =>
        derivative N f h n * φ.eval h n * B.eval n)) :
    HasLargeMixedMean 1 φ.test A (C + 6) N := by
  classical
  let Y := interval N
  let J := H.map natCastEmbedding
  let g := truncateToSegment N f
  let q := Q A C
  let δ := precision A C
  have hq : 2 ≤ q := q_ge_two A C hA
  have hqpos : 0 < q := by linarith
  have hδ : 0 < δ := precision_pos A C
  have hδ₂ : δ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq
  have hJ : J ⊆ Y := by
    change H.map natCastEmbedding ⊆ interval N
    rw [← map_initialSegment]
    exact Finset.map_subset_map.mpr hH
  let R (y : ℤ) := 𝔼 n ∈ Y, g (n+y) * conj (g n) * φ.eval y n
  have hR (y : ℤ) (hy : y ∈ J) : δ ^ 2 ≤ ‖R y‖ := by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨B, hB, hlarge⟩ := hc h hh
    change precision A C ≤ ‖𝔼 n ∈ initialSegment N,
      derivative N f h n * φ.eval h n * B.eval n‖ at hlarge
    simp only [degreeZero_eval B, ← Finset.expect_mul, norm_mul] at hlarge
    have he : R (natCastEmbedding h) = 𝔼 n ∈ initialSegment N,
        derivative N f h n * φ.eval h n := by
      dsimp only [R]
      rw [Finset.expect_eq_sum_div_card, interval_card]
      exact intCorrelation_eq N f φ.eval _
    rw [← he] at hlarge
    have hnorm : ‖B.eval 0‖ ≤ q := observable_norm hB.2.2 _
    have hm : δ ≤ ‖R (natCastEmbedding h)‖ * q :=
      hlarge.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    apply le_of_mul_le_mul_right _ hqpos
    calc
      δ ^ 2 * q = δ := by dsimp [δ, precision, q]; field_simp
      _ ≤ _ := hm
  choose p hp hphase using fun y : ℤ => unit_phase (R y)
  let b y := if y ∈ J then p y else 0
  have hb y : ‖b y‖ ≤ 1 := by
    by_cases hy : y ∈ J <;> simp [b, hy, hp]
  have hsum :
      (𝔼 y ∈ Y, 𝔼 n ∈ Y, g (n+y) * conj (g n) * b y * φ.eval y n) =
        ((∑ y ∈ J, ‖R y‖ : ℝ) / (N : ℝ) : ℝ) := by
    have he : (𝔼 y ∈ Y, 𝔼 n ∈ Y, g (n+y) * conj (g n) * b y * φ.eval y n) =
        𝔼 y ∈ Y, b y * R y := by
      refine Finset.expect_congr rfl fun y _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun n _ => ?_
      ring
    rw [he, Finset.expect_eq_sum_div_card, interval_card, Complex.ofReal_div, Complex.ofReal_natCast]
    congr 1
    rw [Complex.ofReal_sum, ← Finset.sum_subset hJ (f := fun y => b y * R y)]
    · exact Finset.sum_congr rfl fun y hy => by simp [b, hy, hphase]
    · intro y _ hy
      simp [b, hy]
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hd.1
  have hlarge : δ ^ 3 ≤ ‖𝔼 y ∈ Y, 𝔼 n ∈ Y,
      g (n+y) * conj (g n) * b y * φ.eval y n‖ := by
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (le_div_iff₀ hNreal).mpr
    calc
      _ = δ ^ 2 * ((N : ℝ) / q) := by dsimp [δ, precision, q]; ring
      _ ≤ δ ^ 2 * (H.card : ℝ) := mul_le_mul_of_nonneg_left hd.2.2 (sq_nonneg _)
      _ = ∑ _y ∈ J, δ ^ 2 := by simp [J, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hR
  obtain ⟨z, y₀, y₀', hz, hy₀, hy₀', hmean⟩ :=
    firstDegreeCorrelation N hd.1 φ.eval g b hb (truncate_bounded hf)
      (truncate_support N f) (by positivity) hlarge
  refine Or.inl ⟨rfl, z, y₀, y₀', hz, hy₀, hy₀', ?_⟩
  have hδsq : δ ^ 2 ≤ 1 / 3 := by nlinarith [sq_nonneg (δ - 1/2)]
  have hd₁ : δ ^ 5 ≤ δ ^ 3 / 3 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hδsq) (by positivity)
  have hd₂ : δ ^ 12 ≤ (δ ^ 3 / 3) ^ 2 / 3 := by
    calc
      _ = δ ^ 10 * δ ^ 2 := by ring
      _ ≤ δ ^ 10 / 3 := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hδsq) (by positivity)
      _ = (δ ^ 5) ^ 2 / 3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd₁ _) (by norm_num)
  exact (precision_pow_le A hA C 6).trans
    ((pow_le_pow_of_le_one hδ.le (by linarith) (show 48 ≤ 2 ^ 6 by decide)).trans
      ((show δ ^ 48 = (δ ^ 12) ^ 4 by ring).le.trans
        ((pow_le_pow_left₀ (by positivity) hd₂ 4).trans hmean)))

theorem mixedProduct : MixedSpec.mixedProductStatement.{u,v} := by
  intro t C ht
  by_cases h : t = 1
  · subst t
    refine ⟨C + 6, 0, ?_⟩
    intro A N hA _ f H φ hf hH hd _ hc
    exact degreeOne C A N hA f H φ hf hH hd hc
  · have ht' : 2 ≤ t := by omega
    obtain ⟨E, L, hi⟩ := InvIsolate.isolate.{u,v} t C ht'
    obtain ⟨D, hD⟩ := removeResidual.{u,v} t C E ht'
    refine ⟨D, L, ?_⟩
    intro A N hA hN f H φ hf hH hd hφ hc
    obtain ⟨h, z, a, b, _, hh, hz, ha, hb, r, hr, hm⟩ :=
      hi A N hA hN f H φ hf hH hd hφ hc
    exact Or.inr ⟨ht', h, z, a, b, hh, hz, ha, hb,
      hD A N hA hN.1 φ.eval h z a b r (fun _ _ => observable_norm hφ.1.2 _) hr hm⟩

end

end LocalUniformity.Mixed
