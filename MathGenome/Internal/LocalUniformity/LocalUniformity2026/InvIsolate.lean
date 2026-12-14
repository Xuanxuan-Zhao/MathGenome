import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvIsolate
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRectangle
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvShift
import Batteries.Tactic.OpenPrivate

open scoped BigOperators ComplexConjugate

namespace LocalUniformity.InvIsolate

open InvIsolateSpec InvSizeSpec InvRankDataSpec InvShiftSpec
open InvRectangleSpec (interval)

noncomputable section
open private model_of_heights from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvShift
open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private lemma norm_expect_le {ι : Type*} {I : Finset ι} {F : ι → ℂ} :
    ‖𝔼 i ∈ I, F i‖ ≤ 𝔼 i ∈ I, ‖F i‖ := by
  simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

private lemma conj_expect {ι : Type*} (I : Finset ι) (F : ι → ℂ) :
    conj (𝔼 i ∈ I, F i) = 𝔼 i ∈ I, conj (F i) := by
  simp only [Finset.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum]

private lemma eraseWeight {S T : Type*} (I : Finset S) (J : Finset T)
    (b : S → ℂ) (F : S → T → ℂ) (hb : ∀ i ∈ I, ‖b i‖ ≤ 1) :
    ‖finiteAverage I (fun i => b i * finiteAverage J (F i))‖ ^ 2 ≤
      ‖finiteAverage I (fun i => finiteAverage J (fun j =>
          finiteAverage J (fun k => F i j * conj (F i k))))‖ := by
  change ‖𝔼 i ∈ I, b i * 𝔼 j ∈ J, F i j‖ ^ 2 ≤ _
  let g := fun i => 𝔼 j ∈ J, F i j
  have h₁ : ‖𝔼 i ∈ I, b i * g i‖ ≤ 𝔼 i ∈ I, ‖g i‖ :=
    norm_expect_le.trans (Finset.expect_le_expect fun i hi => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb i hi))
  have h₂ : (𝔼 i ∈ I, ‖g i‖) ^ 2 ≤ 𝔼 i ∈ I, ‖g i‖ ^ 2 := by
    rcases I.eq_empty_or_nonempty with rfl | hn
    · simp
    simpa [Finset.expect_const hn] using
      (Finset.expect_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun i => ‖g i‖))
  have h₃ : ((𝔼 i ∈ I, ‖g i‖ ^ 2 : ℝ) : ℂ) =
      𝔼 i ∈ I, 𝔼 j ∈ J, 𝔼 k ∈ J, F i j * conj (F i k) := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, ← Complex.mul_conj]
    dsimp only [g]
    rw [conj_expect, Finset.expect_mul_expect]
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans (h₂.trans_eq (by
    simp only [finiteAverage]
    rw [← h₃, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _))

private lemma selectLarge {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    (F : ι → ℂ) {a : ℝ} (h : a ≤ ‖finiteAverage I F‖) :
    ∃ i ∈ I, a ≤ ‖F i‖ :=
  Finset.exists_le_of_le_expect hI (h.trans norm_expect_le)

/-- Two applications of Cauchy–Schwarz eliminate weights depending on only one
of the two shift variables and on the base. -/
theorem boxCorrelation {Y T : Type*} (I : Finset Y) (J : Finset T)
    (hI : I.Nonempty) (D : Y → Y → T → ℂ) (b c : Y → T → ℂ)
    (hb : ∀ y n, ‖b y n‖ ≤ 1) (hc : ∀ y n, ‖c y n‖ ≤ 1) {a : ℝ}
    (ha : 0 ≤ a)
    (h : a ≤ ‖finiteAverage J (fun n => finiteAverage I (fun y =>
      finiteAverage I (fun y' => b y n * c y' n * D y y' n)))‖) :
    ∃ y₀ ∈ I, ∃ y₀' ∈ I, a ^ 4 ≤ finiteAverage I (fun y =>
      finiteAverage I (fun y' => ‖finiteAverage J (fun n =>
        D y y' n * conj (D y₀ y' n) * conj (D y y₀' n) * D y₀ y₀' n)‖)) := by
  change a ≤ ‖𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, b y n * c y' n * D y y' n‖ at h
  have h₁ := eraseWeight (J ×ˢ I) I (fun k => c k.2 k.1)
    (fun k y => b y k.1 * D y k.2 k.1) (fun i _ => hc i.2 i.1)
  simp only [finiteAverage, Finset.expect_product] at h₁
  have heq₁ :
      (𝔼 n ∈ J, 𝔼 y' ∈ I, c y' n * 𝔼 y ∈ I, b y n * D y y' n) =
        𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, b y n * c y' n * D y y' n := by
    refine Finset.expect_congr rfl fun n _ => ?_
    rw [Finset.expect_comm I I]
    refine Finset.expect_congr rfl fun y' _ => ?_
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun y _ => by ring
  rw [heq₁] at h₁
  let R := fun (n : T) (y y₀ y' : Y) => D y y' n * conj (D y₀ y' n)
  have heq₂ :
      (𝔼 n ∈ J, 𝔼 y' ∈ I, 𝔼 y ∈ I, 𝔼 y₀ ∈ I,
        (b y n * D y y' n) * conj (b y₀ n * D y₀ y' n)) =
      𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y₀ ∈ I,
        (b y n * conj (b y₀ n)) * 𝔼 y' ∈ I, R n y y₀ y' := by
    refine Finset.expect_congr rfl fun n _ => ?_
    rw [Finset.expect_comm I I]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [Finset.expect_comm I I]
    refine Finset.expect_congr rfl fun y₀ _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun y' _ => ?_
    simp only [map_mul, R]
    ring
  rw [heq₂] at h₁
  have h₂ := eraseWeight (J ×ˢ I ×ˢ I) I
    (fun k => b k.2.1 k.1 * conj (b k.2.2 k.1))
    (fun k y' => R k.1 k.2.1 k.2.2 y')
    (fun k _ => by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb _ _)).trans (hb _ _))
  simp only [finiteAverage, Finset.expect_product] at h₂
  have h₄ : a ^ 4 ≤ ‖𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y₀ ∈ I, 𝔼 y' ∈ I, 𝔼 y₀' ∈ I,
      R n y y₀ y' * conj (R n y y₀ y₀')‖ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ ha h 2).trans h₁) 2).trans h₂
  let K := fun (y₀ y₀' : Y) (n : T) (y y' : Y) =>
    D y y' n * conj (D y₀ y' n) * conj (D y y₀' n) * D y₀ y₀' n
  have heq₄ :
      (𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y₀ ∈ I, 𝔼 y' ∈ I, 𝔼 y₀' ∈ I,
        R n y y₀ y' * conj (R n y y₀ y₀')) =
      𝔼 y₀ ∈ I, 𝔼 y₀' ∈ I, 𝔼 y ∈ I, 𝔼 y' ∈ I, 𝔼 n ∈ J, K y₀ y₀' n y y' := by
    rw [Finset.expect_comm J I]
    conv_lhs => enter [2, y]; rw [Finset.expect_comm J I]
    rw [Finset.expect_comm I I]
    refine Finset.expect_congr rfl fun y₀ _ => ?_
    conv_lhs => enter [2, y]; rw [Finset.expect_comm J I]
    conv_lhs => enter [2, y, 2, y']; rw [Finset.expect_comm J I]
    conv_lhs => enter [2, y]; rw [Finset.expect_comm I I]
    rw [Finset.expect_comm I I]
    refine Finset.expect_congr rfl fun y₀' _ => ?_
    refine Finset.expect_congr rfl fun y _ => ?_
    refine Finset.expect_congr rfl fun y' _ => ?_
    refine Finset.expect_congr rfl fun n _ => ?_
    simp [R, K, mul_assoc]
  rw [heq₄] at h₄
  obtain ⟨y₀, hy₀, hh⟩ := selectLarge hI _ h₄
  obtain ⟨y₀', hy₀', hh'⟩ := selectLarge hI _ hh
  exact ⟨y₀, hy₀, y₀', hy₀', hh'.trans (norm_expect_le.trans
    (Finset.expect_le_expect fun _ _ => norm_expect_le))⟩

private def wideShifts (N : ℕ) : Finset ℤ := shifts (3 * N)

@[simp] private lemma mem_shifts {N : ℕ} {x : ℤ} :
    x ∈ shifts N ↔ -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) := Finset.mem_Icc

private lemma shifts_card (N : ℕ) : (shifts N).card = 2 * N + 1 := by
  simp only [shifts, Int.card_Icc]
  omega

private lemma translate_sum (N : ℕ) {y y' : ℤ} (hy : y ∈ shifts N)
    (hy' : y' ∈ shifts N) (F : ℤ → ℂ) :
    (∑ x ∈ shifts N, F x) =
      ∑ z ∈ wideShifts N, if z - y - y' ∈ shifts N then F (z - y - y') else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij (fun x => x + y + y')
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, wideShifts, mem_shifts, Nat.cast_mul,
      Nat.cast_ofNat] at *
    omega
  · intro a _ b _ h
    change a + y + y' = b + y + y' at h
    omega
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter] at hz
    exact ⟨z - y - y', hz.2, by dsimp; omega⟩
  · intro x _
    congr 1
    omega

private theorem freezeSum (N : ℕ) {T : Type*} (J : Finset T)
    (F : T → ℤ → ℤ → ℤ → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (h : a ≤ ‖𝔼 n ∈ J, 𝔼 y ∈ shifts N, 𝔼 y' ∈ shifts N, 𝔼 x ∈ shifts N, F n y y' x‖) :
    ∃ z ∈ wideShifts N, a / 3 ≤ ‖𝔼 n ∈ J, 𝔼 y ∈ shifts N, 𝔼 y' ∈ shifts N,
      (if z - y - y' ∈ shifts N then F n y y' (z - y - y') else 0)‖ := by
  classical
  let I := shifts N
  let Z := wideShifts N
  let G (n : T) (y y' z : ℤ) := if z - y - y' ∈ I then F n y y' (z - y - y') else 0
  have heq₁ :
      (I.card : ℂ) * (𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, 𝔼 x ∈ I, F n y y' x) =
      (Z.card : ℂ) * (𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, 𝔼 z ∈ Z, G n y y' z) := by
    simp only [Finset.mul_expect]
    refine Finset.expect_congr rfl fun n _ => ?_
    refine Finset.expect_congr rfl fun y hy => ?_
    refine Finset.expect_congr rfl fun y' hy' => ?_
    rw [← Finset.mul_expect, ← Finset.mul_expect, Finset.card_mul_expect, Finset.card_mul_expect]
    exact translate_sum N hy hy' _
  have heq₂ :
      (𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, 𝔼 z ∈ Z, G n y y' z) =
        𝔼 z ∈ Z, 𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, G n y y' z := by
    conv_lhs => enter [2,n,2,y]; rw [Finset.expect_comm I Z]
    conv_lhs => enter [2,n]; rw [Finset.expect_comm I Z]
    rw [Finset.expect_comm J Z]
  rw [heq₂] at heq₁
  have hnorm := congrArg norm heq₁
  simp only [norm_mul, Complex.norm_natCast] at hnorm
  have hcard : (Z.card : ℝ) ≤ 3 * (I.card : ℝ) := by
    simp only [Z, wideShifts, I, shifts_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    linarith
  have hzpos : 0 < (Z.card : ℝ) := by
    simp [Z, wideShifts, shifts_card]
    positivity
  have hlarge : a / 3 ≤ ‖𝔼 z ∈ Z, 𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, G n y y' z‖ := by
    apply le_of_mul_le_mul_left _ hzpos
    calc
      (Z.card : ℝ) * (a / 3) ≤ (3 * (I.card : ℝ)) * (a / 3) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (I.card : ℝ) * a := by ring
      _ ≤ (I.card : ℝ) * ‖𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, 𝔼 x ∈ I, F n y y' x‖ :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := hnorm
  have hZ : Z.Nonempty := ⟨0, by simp [Z, wideShifts]⟩
  exact selectLarge hZ _ hlarge

set_option maxHeartbeats 800000 in
/-- Remove the three one-bounded factors and keep the product expression for
the residual weight. -/
theorem mixedCorrelation (N : ℕ) (φ : ℤ → ℤ → ℂ) (h : ℤ)
    (b₁ b₂ b₃ : ℤ → ℤ → ℂ) (r : ℤ → ℤ → ℤ → ℂ)
    (hb : ∀ k n, ‖b₁ k n‖ ≤ 1 ∧ ‖b₂ k n‖ ≤ 1 ∧ ‖b₃ k n‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a)
    (hpre : a ≤ ‖𝔼 x ∈ shifts N, 𝔼 y ∈ shifts N, 𝔼 n ∈ interval N,
      φ (h + y) (n + x) * r x y n * b₁ x n * b₂ y n * b₃ (x + y) n‖) :
    ∃ z y₀ y₀' : ℤ, |z| ≤ 3 * (N : ℤ) ∧ y₀ ∈ shifts N ∧ y₀' ∈ shifts N ∧
    let R (y y' n : ℤ) :=
      let x := z - y - y'
      if x ∈ shifts N then r x y n * conj (r x y' n) else 0
    (a ^ 2 / 3) ^ 4 ≤ 𝔼 y ∈ shifts N, 𝔼 y' ∈ shifts N,
      ‖𝔼 n ∈ interval N, InvMixedDataSpec.mixedDifference φ h z y₀ y₀' y y' n *
        (R y y' n * conj (R y₀ y' n * R y y₀' n) * R y₀ y₀' n)‖ := by
  classical
  let I := shifts N
  let J := interval N
  let F (x n y : ℤ) := φ (h + y) (n + x) * r x y n * b₂ y n * b₃ (x + y) n
  have hc := eraseWeight (I ×ˢ J) I (fun xn => b₁ xn.1 xn.2)
    (fun xn y => F xn.1 xn.2 y) (fun xn _ => (hb xn.1 xn.2).1)
  simp only [finiteAverage, Finset.expect_product] at hc
  have heq :
      (𝔼 x ∈ I, 𝔼 n ∈ J, b₁ x n * 𝔼 y ∈ I, F x n y) =
       𝔼 x ∈ I, 𝔼 y ∈ I, 𝔼 n ∈ J,
        φ (h + y) (n + x) * r x y n * b₁ x n * b₂ y n * b₃ (x + y) n := by
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Finset.expect_comm I J]
    refine Finset.expect_congr rfl fun n _ => ?_
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun y _ => by dsimp [F]; ring
  rw [heq] at hc
  have hh := (pow_le_pow_left₀ ha hpre 2).trans hc
  have horder :
      (𝔼 x ∈ I, 𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, F x n y * conj (F x n y')) =
       𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, 𝔼 x ∈ I, F x n y * conj (F x n y') := by
    rw [Finset.expect_comm I J]
    conv_lhs => enter [2,n]; rw [Finset.expect_comm I I]
    conv_lhs => enter [2,n,2,y]; rw [Finset.expect_comm I I]
  rw [horder] at hh
  obtain ⟨z, hz, hzlarge⟩ := freezeSum N J (fun n y y' x => F x n y * conj (F x n y')) (sq_nonneg a) hh
  let R (y y' n : ℤ) :=
    let x := z - y - y'
    if x ∈ I then r x y n * conj (r x y' n) else 0
  let D (y y' n : ℤ) := InvMixedDataSpec.mixedPhase φ h z y y' n * R y y' n
  let b (y n : ℤ) := b₂ y n * conj (b₃ (z - y) n)
  let c (y n : ℤ) := conj (b₂ y n) * b₃ (z - y) n
  have hb' y n : ‖b y n‖ ≤ 1 := by
    dsimp only [b]
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _ _).2.1).trans (hb _ _).2.2
  have hc' y n : ‖c y n‖ ≤ 1 := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _ _).2.1).trans (hb _ _).2.2
  have hf (n y y' : ℤ) :
      (if z - y - y' ∈ I then
        F (z - y - y') n y * conj (F (z - y - y') n y') else 0) =
      b y n * c y' n * D y y' n := by
    simp only [R, D, b, c, F, InvMixedDataSpec.mixedPhase, conjugate]
    split_ifs with hx
    · rw [show n + (z - y - y') = n + z - y - y' by ring,
        show z - y - y' + y = z - y' by ring, show z - y - y' + y' = z - y by ring]
      simp only [map_mul, starRingEnd_apply, star_mul]
      ring
    · simp
  have hzlarge' : a ^ 2 / 3 ≤ ‖𝔼 n ∈ J, 𝔼 y ∈ I, 𝔼 y' ∈ I, b y n * c y' n * D y y' n‖ := by
    exact hzlarge.trans_eq (congrArg norm (Finset.expect_congr rfl fun n _ =>
      Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun y' _ => hf n y y'))
  obtain ⟨y₀, hy₀, y₀', hy₀', hbox⟩ := boxCorrelation I J
    ⟨0, by simp [I]⟩ D b c hb' hc' (by positivity : 0 ≤ a ^ 2 / 3) hzlarge'
  refine ⟨z, y₀, y₀', ?_, hy₀, hy₀', ?_⟩
  · simpa [wideShifts, abs_le] using hz
  · have heq' (y y' n : ℤ) :
        D y y' n * conj (D y₀ y' n) * conj (D y y₀' n) * D y₀ y₀' n =
        InvMixedDataSpec.mixedDifference φ h z y₀ y₀' y y' n *
          (R y y' n * conj (R y₀ y' n * R y y₀' n) * R y₀ y₀' n) := by
      simp only [D, InvMixedDataSpec.mixedDifference, conjugate, map_mul, starRingEnd_apply, star_mul]
      ring
    simpa only [finiteAverage, heq'] using hbox


universe u v

private lemma observable_norm {G : NilpotentLieGroup.{u,v}} {d k : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d} {A : ℝ} {C : ℕ}
    {F : M.Quotient → ℂ} (h : InvMultidegreeDataSpec.ControlledObservable B A C F) (x) :
    ‖F x‖ ≤ Q A C := by
  obtain ⟨s, l, _, hl, hsl, hs, _⟩ := h
  exact (hs x).trans (by linarith)

private lemma controlled_norm {A : ℝ} {C k : ℕ} {r : ℤ → ℂ}
    (hr : ControlledTest.{u,v} A C k r) (n : ℤ) : ‖r n‖ ≤ Q A C := by
  unfold ControlledTest at hr
  split at hr
  · obtain ⟨z, hz, he⟩ := hr
    rwa [he]
  · obtain ⟨G, d, M, B, g, F, _, hF, he⟩ := hr
    rw [he]
    exact observable_norm hF _

private lemma controlled_scale {A : ℝ} {C k : ℕ} {r : ℤ → ℂ}
    (hr : ControlledTest.{u,v} A C k r) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ControlledTest.{u,v} A C k (fun n => w * r n) := by
  unfold ControlledTest at *
  by_cases hk : k = 0
  · simp only [if_pos hk] at hr ⊢
    obtain ⟨z, hz, he⟩ := hr
    refine ⟨w * z, ?_, fun n => congrArg (w * ·) (he n)⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hw).trans hz
  · simp only [if_neg hk] at hr ⊢
    obtain ⟨G, d, M, B, g, F, hB, ⟨s, l, hs, hl, hsl, hF, hL⟩, he⟩ := hr
    refine ⟨G, d, M, B, g, fun k => w * F k, hB, ⟨s, l, hs, hl, hsl, ?_, ?_⟩,
      fun n => congrArg (w * ·) (he n)⟩
    · intro x
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hF x)
    · intro x y
      dsimp
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hL x y)

private def natCastEmbedding : ℕ ↪ ℤ :=
  ⟨fun n => (n : ℤ), fun _ _ => Int.ofNat.inj⟩

private lemma map_initialSegment (N : ℕ) : (initialSegment N).map natCastEmbedding = interval N := by
  ext x
  simp only [Finset.mem_map, initialSegment, Finset.mem_Icc, interval]
  change (∃ n : ℕ, (1 ≤ n ∧ n ≤ N) ∧ (n : ℤ) = x) ↔ (1 : ℤ) ≤ x ∧ x ≤ (N : ℤ)
  constructor
  · rintro ⟨n, hn, rfl⟩; omega
  · intro hx
    exact ⟨x.toNat, by omega, Int.toNat_of_nonneg (by omega)⟩

private lemma interval_card (N : ℕ) : (interval N).card = N := by
  rw [← map_initialSegment, Finset.card_map]
  simp [initialSegment]

private lemma truncate_support (N : ℕ) (f : IntegerSequence) (n : ℤ)
    (hn : n ∉ interval N) : truncateToSegment N f n = 0 := by
  simpa [truncateToSegment, interval] using
    (if_neg (show ¬ (1 ≤ n ∧ n ≤ (N : ℤ)) by simpa [interval] using hn) :
      (if 1 ≤ n ∧ n ≤ (N : ℤ) then f n else 0) = 0)

private lemma truncate_bounded {N : ℕ} {f : IntegerSequence}
    (hf : OneBoundedOnSegment N f) : OneBoundedOnIntegers (truncateToSegment N f) := by
  intro n
  unfold truncateToSegment
  split_ifs with hn
  · have he : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← he]
    exact hf _ (by simp only [initialSegment, Finset.mem_Icc]; omega)
  · simp

private lemma intCorrelation_eq (N : ℕ) (f : IntegerSequence) (B : ℤ → IntegerSequence) (h : ℤ) :
    InvRectangleSpec.correlation N (truncateToSegment N f) B h =
      finiteAverage (initialSegment N) (fun n => derivative N f h n * B h n) := by
  simp only [InvRectangleSpec.correlation, finiteAverage, Finset.expect_eq_sum_div_card, derivative]
  rw [← map_initialSegment, Finset.sum_map]
  have hc := interval_card N
  rw [← map_initialSegment, Finset.card_map] at hc
  rw [hc]
  rfl

private lemma nilsequence_controlledModel {A : ℝ} {C k : ℕ} (hA : 2 ≤ A)
    (B : Nilsequence.{u,v} k) (hB : B.IsControlled A C) :
    InvExtensionSpec.ControlledModel B.basis A (C+1) := by
  exact model_of_heights B.basis hA hB.1 hB.2.1

private lemma controlledModel_class {G : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold G k) : G.lowerCentral (k + 1) = ⊥ := by
  obtain ⟨L, _⟩ := Bch.logarithmFiltration G k M.toFilteredLieGroup
  exact lowerCentral_eq_bot L

private lemma unit_phase (z : ℂ) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ w * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨conj z / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [norm_div, Complex.norm_conj, abs_of_nonneg hn.le, hn.ne']
  · rw [div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj, div_eq_iff hn']
    rw [← Complex.sq_norm]
    push_cast
    ring

private def goodRectangles (N : ℕ) (H : Finset ℤ) (B : ℤ → IntegerSequence) (K : ℝ) :
    Finset InvRectangleSpec.ShiftQuadruple :=
  (InvRectangleSpec.additiveQuadruples H).filter
    (fun q => (N : ℝ) / K ≤ ‖InvRectangleSpec.rectangleSum N B q‖)

private def goodPairs (N : ℕ) (H : Finset ℤ) (B : ℤ → IntegerSequence) (K : ℝ) (h : ℤ) :
    Finset (ℤ × ℤ) :=
  (shifts N ×ˢ shifts N).filter fun p =>
    (h + p.1, h + p.2, h + (p.1 + p.2), h) ∈ goodRectangles N H B K

open private mem_additiveQuadruples from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRectangle

private lemma many_goodPairs {N : ℕ} {H : Finset ℤ} {B : ℤ → IntegerSequence} {K : ℝ}
    (hH : H ⊆ interval N) (hn : 0 < N) (hK : 0 < K)
    (hG : (N : ℝ)^3 / K ≤ ((goodRectangles N H B K).card : ℝ)) :
    ∃ h ∈ H, (N : ℝ)^2 / K ≤ ((goodPairs N H B K h).card : ℝ) := by
  classical
  let G := goodRectangles N H B K
  let P := fun h => goodPairs N H B K h
  let m (q : InvRectangleSpec.ShiftQuadruple) : Σ _ : ℤ, ℤ × ℤ :=
    ⟨q.2.2.2, q.1 - q.2.2.2, q.2.1 - q.2.2.2⟩
  have hcount : G.card ≤ (H.sigma P).card := by
    apply Finset.card_le_card_of_injOn m
    · rintro ⟨a,b,c,d⟩ hq
      change (a,b,c,d) ∈ G at hq
      have hh := (Finset.mem_filter.mp hq).1
      obtain ⟨⟨ha, hb, hc, hd⟩, hab⟩ := mem_additiveQuadruples.mp hh
      have han := Finset.mem_Icc.mp (hH ha)
      have hbn := Finset.mem_Icc.mp (hH hb)
      have hdn := Finset.mem_Icc.mp (hH hd)
      change m (a,b,c,d) ∈ H.sigma P
      rw [Finset.mem_sigma]
      refine ⟨hd, ?_⟩
      change (a-d,b-d) ∈ goodPairs N H B K d
      rw [goodPairs, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨mem_shifts.mpr (by omega), mem_shifts.mpr (by omega)⟩, ?_⟩
      simpa only [show d + (a - d) = a by omega, show d + (b - d) = b by omega,
        show d + (a - d + (b - d)) = c by omega] using hq
    · intro q hq p hp he
      have h₁ := (mem_additiveQuadruples.mp (Finset.mem_filter.mp hq).1).2
      have h₂ := (mem_additiveQuadruples.mp (Finset.mem_filter.mp hp).1).2
      have h₃ := congrArg (fun x : Σ _ : ℤ, ℤ × ℤ => x.1) he
      have h₄ := congrArg (fun x : Σ _ : ℤ, ℤ × ℤ => x.2.1) he
      have h₅ := congrArg (fun x : Σ _ : ℤ, ℤ × ℤ => x.2.2) he
      simp only [m] at h₃ h₄ h₅
      change q.1 + q.2.1 = q.2.2.1 + q.2.2.2 at h₁
      change p.1 + p.2.1 = p.2.2.1 + p.2.2.2 at h₂
      exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) h₃))
  have hcount' : (N : ℝ)^3 / K ≤ ∑ h ∈ H, ((P h).card : ℝ) := by
    exact hG.trans (by exact_mod_cast (show G.card ≤ ∑ h ∈ H, (P h).card by
      simpa only [Finset.card_sigma] using hcount))
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hHn : H.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at hcount'
    exact (not_lt_of_ge hcount') (by positivity)
  have hcard : (H.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hH).trans_eq (interval_card N))
  apply Finset.exists_le_of_le_expect hHn
  rw [Finset.expect_eq_sum_div_card, le_div_iff₀ (Nat.cast_pos.mpr hHn.card_pos)]
  calc
    (N : ℝ)^2 / K * (H.card : ℝ) ≤ (N : ℝ)^2 / K * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (N : ℝ)^3 / K := by ring
    _ ≤ _ := hcount'

private lemma rectMean_eq (N : ℕ) (h x y : ℤ) (B : ℤ → IntegerSequence) :
    (InvRectangleSpec.rectangleSum N B (h+x,h+y,h+(x+y),h)) / (N : ℂ) =
      𝔼 n ∈ interval N,
        if n+x ∈ interval N then
          B (h+x) n * B (h+y) (n+x) * conj (B (h+(x+y)) n * B h (n+x))
        else 0 := by
  rw [Finset.expect_eq_sum_div_card, interval_card, ← Finset.sum_filter]
  simp only [InvRectangleSpec.rectangleSum, add_sub_cancel_left, conjugate, starRingEnd_apply]

private lemma traceGood {N : ℕ} {H : Finset ℤ} {B : ℤ → IntegerSequence} {K : ℝ} {h : ℤ}
    (hn : 0 < N) (hK : 0 < K)
    (hd : (N : ℝ)^2 / K ≤ ((goodPairs N H B K h).card : ℝ)) :
    ∃ w : ℤ → ℤ → ℂ, (∀ x y, ‖w x y‖ ≤ 1) ∧
    (∀ x y, (x,y) ∉ goodPairs N H B K h → w x y = 0) ∧
    1 / (9 * K^2) ≤
      ‖𝔼 x ∈ shifts N, 𝔼 y ∈ shifts N, 𝔼 n ∈ interval N,
        w x y * (if n+x ∈ interval N then
          B (h+x) n * B (h+y) (n+x) * conj (B (h+(x+y)) n * B h (n+x))
        else 0)‖ := by
  classical
  let G := goodPairs N H B K h
  let I := shifts N
  let R (x y : ℤ) := InvRectangleSpec.rectangleSum N B (h+x,h+y,h+(x+y),h) / (N : ℂ)
  choose p hp hp' using fun x y : ℤ => unit_phase (R x y)
  let w (x y : ℤ) := if (x,y) ∈ G then p x y else 0
  refine ⟨w, fun x y => by by_cases h : (x,y) ∈ G <;> simp [w, h, hp], ?_, ?_⟩
  · exact fun x y h => if_neg h
  have heq (x y : ℤ) : w x y * R x y = (if (x,y) ∈ G then (‖R x y‖ : ℂ) else 0) := by
    by_cases hh : (x,y) ∈ G <;> simp [w, hh, hp']
  have hgood {x y : ℤ} (hg : (x,y) ∈ G) : 1 / K ≤ ‖R x y‖ := by
    have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).2).2
    have hn' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [R]
    rw [norm_div, Complex.norm_natCast, le_div_iff₀ hn']
    convert he using 1 <;> ring
  have heq' (x y : ℤ) := heq x y
  dsimp only [R] at heq'
  simp_rw [← Finset.mul_expect, ← rectMean_eq, heq']
  rw [← Finset.expect_product']
  have hsub : G ⊆ I ×ˢ I := Finset.filter_subset _ _
  have hG : (I ×ˢ I).filter (· ∈ G) = G := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
  rw [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, hG, norm_div, Complex.norm_natCast]
  simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  have hn' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hn
  have hi : (0 : ℝ) < (I.card : ℝ) := by simp [I, shifts_card]; positivity
  rw [Finset.card_product, Nat.cast_mul, le_div_iff₀ (mul_pos hi hi)]
  have hcard : (I.card : ℝ) ≤ 3 * (N : ℝ) := by
    simp only [I, shifts_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith [show (1 : ℝ) ≤ N by exact_mod_cast hn]
  calc
    _ ≤ (1 / (9 * K^2)) * ((3 * (N : ℝ)) * (3 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_self_le_mul_self hi.le hcard) (by positivity)
    _ = (N : ℝ)^2 / K / K := by field_simp; ring
    _ ≤ (G.card : ℝ) / K := div_le_div_of_nonneg_right hd hK.le
    _ = ∑ _p ∈ G, 1 / K := by simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum fun _ hp => hgood hp

private lemma expect_sub {ι : Type*} (I : Finset ι) (f g : ι → ℂ) :
    (𝔼 i ∈ I, f i) - (𝔼 i ∈ I, g i) = (𝔼 i ∈ I, (f i - g i)) :=
  (Finset.expect_sub_distrib I f g).symm

private lemma expect_sum {ι κ : Type*} (I : Finset ι) (J : Finset κ) (F : ι → κ → ℂ) :
    (𝔼 i ∈ I, ∑ j ∈ J, F i j) = ∑ j ∈ J, 𝔼 i ∈ I, F i j :=
  Finset.expect_sum_comm I J F

private lemma bounded_average {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {F : ι → ℂ} {a : ℝ} (h : ∀ i ∈ I, ‖F i‖ ≤ a) :
    ‖𝔼 i ∈ I, F i‖ ≤ a := norm_expect_le.trans (Finset.expect_le hI h)

private lemma sum_padded {m M : ℕ} (hm : m ≤ M) (F : Fin m → ℂ) :
    (∑ i : Fin M, if hi : (i : ℕ) < m then F ⟨i, hi⟩ else 0) = ∑ i : Fin m, F i := by
  classical
  let f (i : ℕ) := if hi : i < m then F ⟨i, hi⟩ else 0
  change (∑ i : Fin M, f i) = _
  rw [Fin.sum_univ_eq_sum_range]
  have he : (∑ i ∈ Finset.range M, f i) = ∑ i ∈ Finset.range m, f i := by
    symm
    refine Finset.sum_subset (Finset.range_mono hm) fun i _ hi => ?_
    have hi' : ¬ i < m := fun h => hi (Finset.mem_range.mpr h)
    simp [f, hi']
  rw [he, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [f, i.isLt]

private lemma chooseExpansionTerm {X Y T : Type*}
    {I : Finset X} {J : Finset Y} {K : Finset T}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hK : K.Nonempty)
    (F : X → Y → T → ℂ) {m : ℕ} (G : Fin m → X → Y → T → ℂ)
    {δ e : ℝ} (he : e < δ)
    (hF : δ ≤ ‖𝔼 x ∈ I, 𝔼 y ∈ J, 𝔼 n ∈ K, F x y n‖)
    (hG : ∀ x ∈ I, ∀ y ∈ J, ∀ n ∈ K, ‖F x y n - ∑ i, G i x y n‖ ≤ e) :
    ∃ i, (δ - e) / (m : ℝ) ≤ ‖𝔼 x ∈ I, 𝔼 y ∈ J, 𝔼 n ∈ K, G i x y n‖ := by
  let E (f : X → Y → T → ℂ) := 𝔼 x ∈ I, 𝔼 y ∈ J, 𝔼 n ∈ K, f x y n
  have herr : ‖E F - E (fun x y n => ∑ i, G i x y n)‖ ≤ e := by
    simp only [E, expect_sub]
    exact bounded_average hI fun x hx => bounded_average hJ fun y hy =>
      bounded_average hK fun n hn => hG x hx y hy n hn
  have hsum : E (fun x y n => ∑ i, G i x y n) = ∑ i, E (G i) := by
    simp only [E, expect_sum]
  rw [hsum] at herr
  have hlarge : δ - e ≤ ‖∑ i, E (G i)‖ := by
    linarith [norm_sub_norm_le (E F) (∑ i, E (G i))]
  have hm : 0 < m := by
    by_contra! hm
    have hm0 : m = 0 := by omega
    subst m
    simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero] at hlarge
    linarith
  have hnon : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_le_expect
    hnon (show (δ - e) / (m : ℝ) ≤ 𝔼 i, ‖E (G i)‖ from by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      exact div_le_div_of_nonneg_right (hlarge.trans (norm_sum_le _ _)) (Nat.cast_nonneg _))
  exact ⟨i, hi⟩

open private Q_mono Q_mul_le ControlledTest.mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvShift

private lemma q_ge_two (A : ℝ) (C : ℕ) (hA : 2 ≤ A) : 2 ≤ Q A C := by
  have hh : 1 ≤ A ^ C := one_le_pow₀ (by linarith)
  exact (show (2 : ℝ) ≤ 1 + A ^ C by linarith).trans (by simpa only [Q, power, add_comm] using Real.add_one_le_exp (A ^ C))

private lemma q_pow (A : ℝ) (C k : ℕ) (hA : 2 ≤ A) :
    Q A C ^ (2 ^ k) ≤ Q A (C + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Real.exp_pos _).le _) ih 2).trans (by
      simpa only [pow_two, Nat.add_assoc] using Q_mul_le hA (C + k))

private lemma q_mono_precision (A : ℝ) (hA : 2 ≤ A) {C D : ℕ} (h : C ≤ D) :
    precision A D ≤ precision A C :=
  one_div_le_one_div_of_le (Real.exp_pos _) (Q_mono hA h)

set_option maxHeartbeats 1400000 in
theorem preCauchy : preCauchyStatement.{u,v} := by
  intro t C ht
  obtain ⟨R,L,hrect⟩ := InvRectangle.fourShift (C + 1)
  let K := max C R
  let P := K + 4
  obtain ⟨S, hsplit⟩ := InvShift.splitShift.{u,v} (t-1) (t-1) (C+1) P (by omega)
  let W := max K S
  refine ⟨W + 5, L, ?_⟩
  intro A N hA hN f H φ hf hsub hd hφ hcorr
  have hn := hN.1
  let J := interval N
  let I := shifts N
  have hJ : J.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hn⟩⟩
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  let HZ := H.map natCastEmbedding
  have hHsub : HZ ⊆ J := by
    change HZ ⊆ interval N
    rw [← map_initialSegment]
    exact Finset.map_subset_map.mpr hsub
  have hHne : H.Nonempty := by
    apply Finset.card_pos.mp
    have hp : 0 < (N : ℝ) / Q A C := div_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _)
    exact_mod_cast hp.trans_le hd.2.2
  obtain ⟨h₀, hh₀⟩ := hHne
  obtain ⟨B₀, hB₀, _⟩ := hcorr h₀ hh₀
  choose B hB hBmean using hcorr
  let U (h : ℤ) : Nilsequence.{u,v} (t-1) := if hh : h.toNat ∈ H then B h.toNat hh else B₀
  have hU h : (U h).IsControlled A C := by
    dsimp only [U]
    split_ifs with hh
    · exact hB _ hh
    · exact hB₀
  let T (h n : ℤ) := φ.eval h n * (U h).eval n
  have hφnorm h n : ‖φ.eval h n‖ ≤ Q A C := observable_norm hφ.1.2 _
  have hT h n : ‖T h n‖ ≤ Q A C ^ 2 := by
    rw [show T h n = φ.eval h n * (U h).eval n from rfl, norm_mul, pow_two]
    exact mul_le_mul (hφnorm _ _) (observable_norm (hU h).2.2 _)
      (norm_nonneg _) (Real.exp_pos _).le
  have hd' : Dense A (C+1) HZ.card N := by
    rw [show HZ.card = H.card from Finset.card_map _]
    exact ⟨hd.1, hd.2.1, (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _)
      (Q_mono hA (Nat.le_succ C))).trans hd.2.2⟩
  have hc' : ∀ h ∈ HZ, LargeMean A (C+1)
      (InvRectangleSpec.correlation N (truncateToSegment N f) T h) := by
    intro h hh
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hh
    change LargeMean A (C+1) (InvRectangleSpec.correlation N (truncateToSegment N f) T (k : ℤ))
    rw [intCorrelation_eq]
    refine (q_mono_precision A hA (Nat.le_succ C)).trans ?_
    have he (n : ℤ) :
        T (k : ℤ) n = φ.eval (k : ℤ) n * (B k hk).eval n := by simp [T,U,hk]
    simpa only [he, ← mul_assoc, LargeMean] using hBmean k hk
  have hg := hrect A N hA hN (truncateToSegment N f) HZ T
    (truncate_bounded hf) (truncate_support N f) hHsub hd'
    (fun h _ n _ => (hT h n).trans (by simpa [pow_two] using Q_mul_le hA C)) hc'
  obtain ⟨h, hh, hpairs⟩ := many_goodPairs hHsub hn (Real.exp_pos _) hg
  obtain ⟨w, hw, _, hlarge⟩ := traceGood hn (Real.exp_pos _) hpairs
  have hhH : h.toNat ∈ H := by
    obtain ⟨k, hk, he⟩ := Finset.mem_map.mp hh
    rw [← he]
    change ((k : ℤ).toNat) ∈ H
    simpa using hk
  let q := Q A K
  let qS := Q A S
  have hq : 2 ≤ q := q_ge_two A K hA
  have hqpos : 0 < q := by linarith
  have hqS : 2 ≤ qS := q_ge_two A S hA
  have hqSpos : 0 < qS := by linarith
  have hp : q ^ 16 ≤ Q A P := q_pow A K 4 hA
  have hqC : Q A C ≤ q := Q_mono hA (le_max_left ..)
  have hqR : Q A R ≤ q := Q_mono hA (le_max_right ..)
  have hTq h n : ‖T h n‖ ≤ q ^ 2 :=
    (hT h n).trans (pow_le_pow_left₀ (Real.exp_pos _).le hqC _)
  let V (x n : ℤ) := if n+x ∈ J then T (h+x) n * conj (T h (n+x)) else 0
  let Z (k n : ℤ) := conj (T (h+k) n)
  let E (x y n : ℤ) := w x y * φ.eval (h+y) (n+x) * V x n * Z (x+y) n
  have hV x n : ‖V x n‖ ≤ q ^ 4 := by
    by_cases hx : n+x ∈ J
    · simp only [V, if_pos hx, norm_mul, Complex.norm_conj]
      convert mul_le_mul (hTq _ _) (hTq _ _) (norm_nonneg _) (by positivity : 0 ≤ q ^ 2) using 1
      ring
    · simp [V,hx]; positivity
  have hZ k n : ‖Z k n‖ ≤ q ^ 2 := by
    simpa only [Z, Complex.norm_conj] using hTq (h+k) n
  have hE x y n : ‖E x y n‖ ≤ q ^ 7 := by
    simp only [E, norm_mul]
    have hfq := (hφnorm (h+y) (n+x)).trans hqC
    calc
      _ ≤ (1 * q * q ^ 4) * q ^ 2 := by gcongr <;> first | exact hw _ _ | exact hV _ _ | exact hZ _ _
      _ = _ := by ring
  have hlarge' : 1 / (9 * q ^ 2) ≤
      ‖𝔼 x ∈ I, 𝔼 y ∈ I, 𝔼 n ∈ J, E x y n * (U (h+y)).eval (n+x)‖ := by
    have hQR : 0 < Q A R := Real.exp_pos (power A R)
    refine (one_div_le_one_div_of_le (by positivity : 0 < 9 * Q A R ^ 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQR.le hqR 2) (by norm_num))).trans
      (hlarge.trans_eq ?_)
    congr 1
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ =>
      Finset.expect_congr rfl fun n _ => ?_
    simp only [E, V, Z, T, map_mul, starRingEnd_apply, star_mul]
    split_ifs <;> ring
  have hex (y : ℤ) := hsplit A (U (h+y)).group (U (h+y)).dimension
    (U (h+y)).manifold (U (h+y)).basis (U (h+y)).trajectory (U (h+y)).observable hA
    (controlledModel_class (U (h+y)).manifold) (nilsequence_controlledModel hA (U (h+y)) (hU (h+y)))
    (by
      obtain ⟨s,l,hs,hl,hsl,hB,hL⟩ := (hU (h+y)).2.2
      exact ⟨s,l,hs,hl,hsl.trans (Q_mono hA (Nat.le_succ C)),hB,hL⟩)
  choose m b c hm hb hc hex using hex
  let M : ℕ := ⌊qS⌋₊
  have hmM y : m y ≤ M := Nat.le_floor (hm y)
  have hM : (M : ℝ) ≤ qS := Nat.floor_le (by positivity)
  let b' (i : Fin M) (y n : ℤ) := if hi : (i : ℕ) < m y then b y ⟨i,hi⟩ n else 0
  let c' (i : Fin M) (x y n : ℤ) := if hi : (i : ℕ) < m y then c y ⟨i,hi⟩ x n else 0
  have hpad (x y n : ℤ) :
      (∑ i, b' i y n * c' i x y n) = ∑ i, b y i n * c y i x n := by
    calc
      _ = ∑ i : Fin M, if hi : (i : ℕ) < m y then b y ⟨i,hi⟩ n * c y ⟨i,hi⟩ x n else 0 :=
        Finset.sum_congr rfl (fun i _ => by dsimp only [b', c']; split_ifs <;> simp)
      _ = _ := sum_padded (hmM y) (fun i => b y i n * c y i x n)
  let F (x y n : ℤ) := E x y n * (U (h+y)).eval (n+x)
  let G (i : Fin M) (x y n : ℤ) := E x y n * (b' i y n * c' i x y n)
  have herror x y n : ‖F x y n - ∑ i, G i x y n‖ ≤ 1 / (18 * q ^ 2) := by
    simp only [F, G, ← Finset.mul_sum, ← mul_sub, hpad, norm_mul]
    have hx := hex y x n
    change ‖(U (h+y)).eval (n+x) - ∑ i, b y i n * c y i x n‖ ≤ precision A P at hx
    calc
      _ ≤ q ^ 7 * precision A P := mul_le_mul (hE _ _ _) hx (norm_nonneg _) (by positivity)
      _ ≤ q ^ 7 * (1 / q ^ 16) := by gcongr; exact one_div_le_one_div_of_le (by positivity) hp
      _ ≤ 1 / (18 * q ^ 2) := by
        have hh : 18 ≤ q ^ 7 := (by norm_num : (18:ℝ) ≤ 2^7).trans
          (pow_le_pow_left₀ (by norm_num) hq _)
        apply (le_div_iff₀ (by positivity)).mpr
        rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (show 0 < q ^ 16 by positivity)]
        calc
          q ^ 7 * (18 * q ^ 2) ≤ q ^ 7 * (q ^ 7 * q ^ 2) := by gcongr
          _ = _ := by ring
  have hp' : 0 < 18 * q ^ 2 := by positivity
  have hhalf : 1 / (9 * q ^ 2) - 1 / (18 * q ^ 2) = 1 / (18 * q ^ 2) := by
    field_simp
    <;> ring
  obtain ⟨i, hi⟩ := chooseExpansionTerm hI hI hJ F G
    (by linarith [one_div_pos.mpr hp']) hlarge' (fun x _ y _ n _ => herror x y n)
  rw [hhalf] at hi
  have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi' : 0 < ‖𝔼 x ∈ I, 𝔼 y ∈ I, 𝔼 n ∈ J, G i x y n‖ :=
    (div_pos (one_div_pos.mpr hp') hMpos).trans_le hi
  have hsome : ∃ y : ℤ, (i : ℕ) < m y := by
    by_contra! hn
    exact (ne_of_gt hi') (by simp [G, b', Nat.not_lt.mpr (hn _)])
  obtain ⟨yₛ, hyₛ⟩ := hsome
  let r (x y n : ℤ) := w x y * c' i x y n
  have hr x y : ControlledTest.{u,v} A S (t-2) (r x y) := by
    have he : t - 1 - 1 = t - 2 := by omega
    rw [← he]
    by_cases hj : (i : ℕ) < m y
    · simpa only [r, c', dif_pos hj] using controlled_scale (hc y ⟨i,hj⟩ x) (hw x y)
    · simpa [r, c', hj] using controlled_scale (hc yₛ ⟨i,hyₛ⟩ x)
        (show ‖(0 : ℂ)‖ ≤ 1 by simp)
  let b₁ (x n : ℤ) := V x n / ((q ^ 4 : ℝ) : ℂ)
  let b₂ (y n : ℤ) := b' i y n / (qS : ℂ)
  let b₃ (k n : ℤ) := Z k n / ((q ^ 2 : ℝ) : ℂ)
  have hb' y n : ‖b' i y n‖ ≤ qS := by
    dsimp only [b']
    split_ifs with hj
    · exact controlled_norm (hb y ⟨i,hj⟩) n
    · simpa using hqSpos.le
  have hnorm {z : ℂ} {l : ℝ} (hl : 0 < l) (hz : ‖z‖ ≤ l) : ‖z / (l : ℂ)‖ ≤ 1 := by
    simpa [norm_div, Real.norm_eq_abs, abs_of_nonneg hl.le, div_le_iff₀ hl] using hz
  refine ⟨h, hhH, hHsub hh, b₁, b₂, b₃, r,
    fun k n => ⟨hnorm (by positivity) (hV k n), hnorm (by positivity) (hb' k n),
      hnorm (by positivity) (hZ k n)⟩, fun x n hx => by
      have hx' : n+x ∉ J := hx
      simp [b₁,V,hx'],
    fun x y => ControlledTest.mono hA (by dsimp [W]; omega) (hr x y), ?_⟩
  let Uₛ : ℝ := q ^ 4 * qS * q ^ 2
  have hUs : 0 < Uₛ := by positivity
  let Fₛ (x y n : ℤ) := φ.eval (h+y) (n+x) * r x y n * b₁ x n * b₂ y n * b₃ (x+y) n
  have hG (x y n : ℤ) : G i x y n = (Uₛ : ℂ) * Fₛ x y n := by
    simp only [G, E, Fₛ, b₁, b₂, b₃, r, Uₛ, Complex.ofReal_mul, Complex.ofReal_pow]
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by positivity)
    have hs0 : (qS : ℂ) ≠ 0 := by exact_mod_cast (show qS ≠ 0 by positivity)
    field_simp
    <;> ring
  simp_rw [hG, ← Finset.mul_expect, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hUs.le] at hi
  change precision A (W+5) ≤ ‖𝔼 x ∈ I, 𝔼 y ∈ I, 𝔼 n ∈ J, Fₛ x y n‖
  have hbudget : 18 * q ^ 2 * (M : ℝ) * Uₛ ≤ Q A (W+5) := by
    let wq := Q A W
    have hqW : q ≤ wq := Q_mono hA (le_max_left ..)
    have hsW : qS ≤ wq := Q_mono hA (le_max_right ..)
    have hwq : 2 ≤ wq := q_ge_two A W hA
    have h18 : 18 ≤ wq ^ 5 := (by norm_num : (18:ℝ) ≤ 2^5).trans
      (pow_le_pow_left₀ (by norm_num) hwq _)
    calc
      _ ≤ wq ^ 5 * wq ^ 2 * wq * (wq^4*wq*wq^2) := by dsimp only [Uₛ]; gcongr; exact hM.trans hsW
      _ = wq ^ 15 := by ring
      _ ≤ wq ^ 32 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := q_pow A W 5 hA
  calc
    _ ≤ 1 / (18 * q ^ 2 * (M : ℝ) * Uₛ) :=
      one_div_le_one_div_of_le (by positivity) hbudget
    _ = (1 / (18 * q ^ 2) / (M : ℝ)) / Uₛ := by
      rw [div_div, div_div, mul_assoc]
    _ ≤ _ := by rw [div_le_iff₀ hUs]; simpa only [mul_comm] using hi


private lemma controlled_conj {A : ℝ} {C k : ℕ} {r : ℤ → ℂ}
    (hr : ControlledTest.{u,v} A C k r) :
    ControlledTest.{u,v} A C k (fun n => conj (r n)) := by
  unfold ControlledTest at *
  by_cases hk : k = 0
  · simp only [if_pos hk] at hr ⊢
    obtain ⟨z, hz, he⟩ := hr
    exact ⟨conj z, Complex.norm_conj z ▸ hz, fun n => congrArg (starRingEnd ℂ) (he n)⟩
  · simp only [if_neg hk] at hr ⊢
    obtain ⟨G, d, M, B, g, F, hB, ⟨s, l, hs, hl, hsl, hF, hL⟩, he⟩ := hr
    exact ⟨G, d, M, B, g, fun k => conj (F k), hB,
      ⟨s, l, hs, hl, hsl, fun x => by simpa only [Complex.norm_conj] using hF x,
        fun x y => by simpa only [← map_sub, Complex.norm_conj] using hL x y⟩,
      fun n => congrArg (starRingEnd ℂ) (he n)⟩

/-- Use uniform closure under multiplication at the required degree to collect
the eight factors from the finite box calculation. -/
theorem isolateAtDegree_of_mul (t C : ℕ) (ht : 2 ≤ t)
    (hmul : ∀ E : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (f g : ℤ → ℂ), 2 ≤ A →
      ControlledTest.{u,v} A E (t-2) f → ControlledTest.{u,v} A E (t-2) g →
      ControlledTest.{u,v} A D (t-2) (fun n => f n * g n)) :
    ∃ D L : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A L N →
    ∀ (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{u,v} t),
      OneBoundedOnSegment N f → H ⊆ initialSegment N → Dense A C H.card N →
      φ.IsControlled A C →
      (∀ h ∈ H, ∃ B : Nilsequence.{u,v} (t - 1), B.IsControlled A C ∧
        LargeMean A C (finiteAverage (initialSegment N) fun n =>
          derivative N f h n * φ.eval h n * B.eval n)) →
      ∃ h z y₀ y₀' : ℤ,
        h.toNat ∈ H ∧ h ∈ interval N ∧ |z| ≤ 3 * (N : ℤ) ∧
        y₀ ∈ shifts N ∧ y₀' ∈ shifts N ∧
        ∃ r : ℤ → ℤ → ℤ → ℂ,
          (∀ y ∈ shifts N, ∀ y' ∈ shifts N, ControlledTest.{u,v} A D (t - 2) (r y y')) ∧
          precision A D ≤ finiteAverage (shifts N) (fun y =>
            finiteAverage (shifts N) fun y' =>
              ‖finiteAverage (interval N) (fun n =>
                InvMixedDataSpec.mixedDifference φ.eval h z y₀ y₀' y y' n * r y y' n)‖) := by
  obtain ⟨E,L,hpre⟩ := preCauchy.{u,v} t C ht
  obtain ⟨D₁,hmul₁⟩ := hmul E
  obtain ⟨D₂,hmul₂⟩ := hmul D₁
  obtain ⟨D₃,hmul₃⟩ := hmul D₂
  refine ⟨max (E+5) D₃, L, ?_⟩
  intro A N hA hN f H φ hf hsub hd hφ hcorr
  obtain ⟨h, hhH, hhN, b₁,b₂,b₃,r,hb,_,hr,hlarge⟩ :=
    hpre A N hA hN f H φ hf hsub hd hφ hcorr
  obtain ⟨z,y₀,y₀',hz,hy₀,hy₀',hbox⟩ := mixedCorrelation N φ.eval h b₁ b₂ b₃ r hb
    (one_div_pos.mpr (Real.exp_pos _)).le hlarge
  let R (y y' n : ℤ) :=
    let x := z - y - y'
    if x ∈ shifts N then r x y n * conj (r x y' n) else 0
  have hR y y' : ControlledTest.{u,v} A D₁ (t-2) (R y y') := by
    let x := z - y - y'
    have hk := hmul₁ A _ _ hA (hr x y) (controlled_conj (hr x y'))
    change ControlledTest.{u,v} A D₁ (t-2)
      (fun n => if x ∈ shifts N then r x y n * conj (r x y' n) else 0)
    by_cases hx : x ∈ shifts N
    · simpa only [if_pos hx] using hk
    · simpa only [if_neg hx, zero_mul] using
        controlled_scale hk (show ‖(0:ℂ)‖ ≤ 1 by simp)
  let r' (y y' n : ℤ) := R y y' n * conj (R y₀ y' n * R y y₀' n) * R y₀ y₀' n
  have hr' y y' : ControlledTest.{u,v} A D₃ (t-2) (r' y y') := by
    have h₁ := hmul₂ A _ _ hA (hR y y') (hR y₀ y₀')
    have h₂ := controlled_conj (hmul₂ A _ _ hA (hR y₀ y') (hR y y₀'))
    have h₃ := hmul₃ A _ _ hA h₁ h₂
    convert h₃ using 1
    ext n
    simp only [r']
    ring
  refine ⟨h,z,y₀,y₀',hhH,hhN,hz,hy₀,hy₀',r',fun y _ y' _ =>
    ControlledTest.mono hA (le_max_right ..) (hr' y y'), ?_⟩
  apply (q_mono_precision A hA (le_max_left (E+5) D₃)).trans
  refine le_trans ?_ hbox
  let q := Q A E
  have hq : 2 ≤ q := q_ge_two A E hA
  have hqpos : 0 < q := by linarith
  have hqpow : (81 : ℝ) ≤ q ^ 7 := (by norm_num : (81:ℝ) ≤ 2^7).trans
    (pow_le_pow_left₀ (by norm_num) hq _)
  calc
    precision A (E+5) ≤ 1 / q ^ 32 :=
      one_div_le_one_div_of_le (by positivity) (q_pow A E 5 hA)
    _ ≤ 1 / (81*q^8) := by
      apply one_div_le_one_div_of_le (by positivity)
      calc
        _ ≤ q^7*q^8 := by gcongr
        _ = q^15 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ = (precision A E ^ 2 / 3) ^ 4 := by
      change _ = ((1 / q)^2/3)^4
      field_simp
      <;> ring

private theorem controlled_mul_degree_zero (E : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ) (f g : ℤ → ℂ), 2 ≤ A →
      ControlledTest.{u,v} A E 0 f → ControlledTest.{u,v} A E 0 g →
      ControlledTest.{u,v} A D 0 (fun n => f n * g n) := by
  refine ⟨E+1, ?_⟩
  intro A f g hA hf hg
  unfold ControlledTest at *
  simp only [ite_true] at hf hg ⊢
  obtain ⟨x,hx,hf⟩ := hf
  obtain ⟨y,hy,hg⟩ := hg
  refine ⟨x*y, ?_, fun n => by rw [hf,hg]⟩
  rw [norm_mul]
  exact (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le).trans (Q_mul_le hA E)
section Product

open private exp_add_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical

open private realizeBchGroup exp_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
open private exponentialHomeomorph from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvShift

private lemma product_models (G H : NilpotentLieGroup.{u,v}) {s : ℕ}
    (hg : G.lowerCentral (s + 1) = ⊥) (hh : H.lowerCentral (s + 1) = ⊥) :
    ∃ (P : NilpotentLieGroup.{u,v}) (f : P.G ≃* (G.G × H.G))
      (L : P.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × H.Algebra)),
      P.lowerCentral (s + 1) = ⊥ ∧
      ∀ z, f (P.exp z) = (G.exp (L z).1, H.exp (L z).2) := by
  have hg' : LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hg
  have hh' : LieModule.lowerCentralSeries ℝ H.Algebra H.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hh
  let fst := LieHom.fst ℝ G.Algebra H.Algebra
  let snd := LieHom.snd ℝ G.Algebra H.Algebra
  have hf : Function.Surjective fst := fun z => ⟨(z, 0), rfl⟩
  have hs : Function.Surjective snd := fun z => ⟨(0, z), rfl⟩
  have hp : LieModule.lowerCentralSeries ℝ (G.Algebra × H.Algebra)
      (G.Algebra × H.Algebra) s = ⊥ := by
    apply bot_unique
    intro z hz
    have hf' : fst z ∈ (⊥ : LieIdeal ℝ G.Algebra) := by
      rw [← hg', ← LieIdeal.lowerCentralSeries_map_eq s hf]
      exact LieIdeal.mem_map hz
    have hs' : snd z ∈ (⊥ : LieIdeal ℝ H.Algebra) := by
      rw [← hh', ← LieIdeal.lowerCentralSeries_map_eq s hs]
      exact LieIdeal.mem_map hz
    exact (LieSubmodule.mem_bot _).mpr (Prod.ext
      ((LieSubmodule.mem_bot _).mp hf') ((LieSubmodule.mem_bot _).mp hs'))
  let e := (exponentialHomeomorph G).prodCongr (exponentialHomeomorph H)
  have hmul (x y : G.Algebra × H.Algebra) :
      e (BchPolynomialSpec.lawValue s x y) = e x * e y := by
    apply Prod.ext
    · change G.exp (fst (BchPolynomialSpec.lawValue s x y)) = G.exp x.1 * G.exp y.1
      rw [BchPolynomial.naturality s s hp hg' fst, BchPolynomial.exponential G s hg]
      rfl
    · change H.exp (snd (BchPolynomialSpec.lawValue s x y)) = H.exp x.2 * H.exp y.2
      rw [BchPolynomial.naturality s s hp hh' snd, BchPolynomial.exponential H s hh]
      rfl
  have hradial (K : NilpotentLieGroup.{u,v}) (hK : K.lowerCentral (s+1) = ⊥)
      (x : K.Algebra) (a b : ℝ) : K.exp ((a+b) • x) = K.exp (a • x) * K.exp (b • x) := by
    rw [add_smul, exp_add_of_lie_eq_zero K hK]
    simp [smul_lie, lie_smul]
  obtain ⟨P, f, L, _, _, hP, hfinal⟩ := realizeBchGroup
    (LinearEquiv.refl ℝ (G.Model × H.Model)) e s hp hmul
    (fun x => Prod.ext (exp_neg G x.1) (exp_neg H x.2))
    (Prod.ext (ExpDerivative.exponential G).1.1 (ExpDerivative.exponential H).1.1)
    (fun x a b => Prod.ext (hradial G hg x.1 a b) (hradial H hh x.2 a b))
  exact ⟨P, f, L, hP, hfinal⟩

private theorem sortedEnumeration {α : Type*} [Fintype α] {m : ℕ} {β : Type*} [LinearOrder β]
    (hm : Fintype.card α = m) (key : α → β) (hk : Function.Injective key) :
    ∃ e : Fin m ≃ α, StrictMono (key ∘ e) := by
  classical
  let S := Finset.univ.image key
  have hS : S.card = m := by rw [Finset.card_image_of_injective _ hk, Finset.card_univ, hm]
  let f : α ≃ S := Equiv.ofBijective
    (fun a => ⟨key a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => hk (congrArg Subtype.val h), by
      rintro ⟨z,hz⟩
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨a,rfl⟩⟩
  refine ⟨(S.orderIsoOfFin hS).toEquiv.trans f.symm, ?_⟩
  intro i j hij
  have he (i : Fin m) : key (f.symm (S.orderIsoOfFin hS i)) = (S.orderIsoOfFin hS i).val :=
    congrArg Subtype.val (f.apply_symm_apply _)
  change key (f.symm (S.orderIsoOfFin hS i)) < key (f.symm (S.orderIsoOfFin hS j))
  rw [he,he]
  exact (S.orderIsoOfFin hS).strictMono hij

private lemma upperFin_eq_tail {d : ℕ} (p : Fin d → Prop)
    (hp : ∀ i j, i ≤ j → p i → p j) :
    ∃ a ≤ d, ∀ j, p j ↔ a ≤ (j : ℕ) := by
  classical
  by_cases h : ∃ j, p j
  · let s : Finset (Fin d) := Finset.univ.filter p
    have hs : s.Nonempty := by obtain ⟨j,hj⟩ := h; exact ⟨j, by simp [s,hj]⟩
    let a := s.min' hs
    refine ⟨a, a.isLt.le, fun j => ⟨?_, ?_⟩⟩
    · intro hj
      exact s.min'_le j (by simp [s,hj])
    · intro hj
      exact hp a j hj (Finset.mem_filter.mp (s.min'_mem hs)).2
  · exact ⟨d, le_rfl, fun j => iff_of_false (fun hj => h ⟨j,hj⟩)
      (not_le_of_gt j.isLt)⟩

private lemma layer_rank {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d) :
    ∃ r : Fin d → ℕ, Monotone r ∧
      ∀ n i, (B.basis i ∈ M.lieLayer n) ↔ n < r i := by
  classical
  have hf (i : Fin d) : ∃ n, B.basis i ∉ M.lieLayer n := by
    refine ⟨k+1, ?_⟩
    intro hn
    change G.exp (B.basis i) ∈ M.layer (k+1) at hn
    rw [M.trivial _ (Nat.lt_succ_self k), Subgroup.mem_bot] at hn
    have hz : B.basis i = 0 := (Bch.diffeomorphism G).1.injective (hn.trans (ExpDerivative.exponential G).1.1.symm)
    exact B.basis.ne_zero i hz
  let r (i : Fin d) := Nat.find (hf i)
  have hr (n : ℕ) (i : Fin d) : B.basis i ∈ M.lieLayer n ↔ n < r i := by
    constructor
    · intro hn
      by_contra! h
      exact Nat.find_spec (hf i) (M.decreasing h hn)
    · intro h
      exact not_not.mp (Nat.find_min (hf i) h)
  refine ⟨r, ?_, hr⟩
  intro i j hij
  by_contra! h
  have hi := (hr (r j) i).mpr h
  obtain ⟨a,ha,he⟩ := B.adapted_tail (r j)
  rw [he] at hi
  have hi' := (GridsInducedCoordinates.mem_tail_iff _ _ _).mp hi
  have hai : a ≤ (i : ℕ) := by
    by_contra! h'
    simpa using hi' i h'
  have hj : B.basis j ∈ M.lieLayer (r j) := by
    rw [he]
    apply Submodule.subset_span
    exact ⟨j, hai.trans hij, rfl⟩
  exact Nat.lt_irrefl _ ((hr _ _).mp hj)

open GridsInducedCoordinatesSpec

private theorem sorted_product_indices {d e : ℕ} (r : Fin d → ℕ) (s : Fin e → ℕ)
    (hr : Monotone r) (hs : Monotone s) :
    ∃ f : Fin (d+e) ≃ (Fin d ⊕ Fin e),
      Monotone (fun i => (Sum.elim r s) (f i)) ∧
      StrictMono (fun i => f.symm (Sum.inl i)) ∧
      StrictMono (fun i => f.symm (Sum.inr i)) := by
  let key (i : Fin d ⊕ Fin e) : ℕ ×ₗ Fin (d+e) := toLex (Sum.elim r s i, finSumFinEquiv i)
  have hk : Function.Injective key := fun _ _ h =>
    finSumFinEquiv.injective (congrArg (fun j => (ofLex j).2) h)
  obtain ⟨f,hf⟩ := sortedEnumeration (m := d+e) (by simp) key hk
  have hh {i j} (he : key i < key j) : f.symm i < f.symm j := by
    apply (hf.lt_iff_lt).mp
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · have hh' := Prod.Lex.lt_iff.mp (hf hij)
      rcases hh' with hl | ⟨heq,_⟩
      · exact hl.le
      · exact heq.le
  · intro i j hij
    apply hh
    apply Prod.Lex.lt_iff.mpr
    rcases eq_or_lt_of_le (hr hij.le) with he | hlt
    · exact Or.inr ⟨he, by exact hij⟩
    · exact Or.inl hlt
  · intro i j hij
    apply hh
    apply Prod.Lex.lt_iff.mpr
    rcases eq_or_lt_of_le (hs hij.le) with he | hlt
    · refine Or.inr ⟨he, ?_⟩
      change (d+i.val) < (d+j.val)
      omega
    · exact Or.inl hlt

private def product_filtration {G H P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (L : P.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × H.Algebra))
    (A : BchSpec.LieFiltration G k) (B : BchSpec.LieFiltration H k) :
    BchSpec.LieFiltration P k := by
  let W (i : ℕ) : LieSubalgebra ℝ P.Algebra :=
    { (((A.layer i).toSubmodule.prod (B.layer i).toSubmodule).comap L.toLinearEquiv.toLinearMap) with
      lie_mem' := by
        intro x y hx hy
        change ((L x).1 ∈ A.layer i ∧ (L x).2 ∈ B.layer i) at hx
        change ((L y).1 ∈ A.layer i ∧ (L y).2 ∈ B.layer i) at hy
        change ((L ⁅x,y⁆).1 ∈ A.layer i ∧ (L ⁅x,y⁆).2 ∈ B.layer i)
        rw [show L ⁅x,y⁆ = ⁅L x,L y⁆ from L.toLieHom.map_lie x y]
        exact ⟨(A.layer i).lie_mem hx.1 hy.1, (B.layer i).lie_mem hx.2 hy.2⟩ }
  have hW (i : ℕ) (x : P.Algebra) : x ∈ W i ↔ (L x).1 ∈ A.layer i ∧ (L x).2 ∈ B.layer i :=
    Iff.rfl
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · exact top_unique fun x _ => (hW 0 x).mpr (by rw [A.layer_zero,B.layer_zero]; simp)
  · exact top_unique fun x _ => (hW 1 x).mpr (by rw [A.layer_one,B.layer_one]; simp)
  · intro i j hij x hx
    have h := (hW j x).mp hx
    exact (hW i x).mpr ⟨A.decreasing hij h.1, B.decreasing hij h.2⟩
  · intro i hi
    apply bot_unique
    intro x hx
    have h := (hW i x).mp hx
    rw [A.trivial i hi, B.trivial i hi] at h
    rw [LieSubalgebra.mem_bot]
    apply L.injective
    rw [map_zero]
    exact Prod.ext ((LieSubalgebra.mem_bot _).mp h.1) ((LieSubalgebra.mem_bot _).mp h.2)
  · intro i j x y hx hy
    have hx' := (hW i x).mp hx
    have hy' := (hW j y).mp hy
    rw [hW, show L ⁅x,y⁆ = ⁅L x,L y⁆ from L.toLieHom.map_lie x y]
    exact ⟨A.bracket_mem i j hx'.1 hy'.1, B.bracket_mem i j hx'.2 hy'.2⟩

private theorem product_referenceBasis {G H P : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {M : FilteredNilmanifold G k} {N : FilteredNilmanifold H k}
    (B : AdaptedIntegralBasis M d) (C : AdaptedIntegralBasis N e)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × H.Algebra))
    (F : FilteredLieGroup P k)
    (hF : ∀ i z, z ∈ F.lieLayer i ↔ (L z).1 ∈ M.lieLayer i ∧ (L z).2 ∈ N.lieLayer i) :
    ∃ (b : Module.Basis (Fin (d+e)) ℝ P.Algebra) (f : Fin (d+e) ≃ (Fin d ⊕ Fin e)),
      IsAdaptedFlag F b ∧ ∀ z,
        (∀ i, b.repr z (f.symm (Sum.inl i)) = B.basis.repr (L z).1 i) ∧
        (∀ j, b.repr z (f.symm (Sum.inr j)) = C.basis.repr (L z).2 j) := by
  obtain ⟨r, hr₁, hr⟩ := layer_rank B
  obtain ⟨s, hs₁, hs⟩ := layer_rank C
  obtain ⟨f, hf, hleft, hright⟩ := sorted_product_indices r s hr₁ hs₁
  let b := ((B.basis.prod C.basis).reindex f.symm).map L.symm.toLinearEquiv
  have h₁ (z : P.Algebra) (i : Fin d) :
      b.repr z (f.symm (Sum.inl i)) = B.basis.repr (L z).1 i := by simp [b]; rfl
  have h₂ (z : P.Algebra) (j : Fin e) :
      b.repr z (f.symm (Sum.inr j)) = C.basis.repr (L z).2 j := by simp [b]; rfl
  refine ⟨b,f,⟨?_,?_⟩,fun z => ⟨h₁ z,h₂ z⟩⟩
  · intro j x y hy
    rw [GridsInducedCoordinates.mem_tail_iff] at hy ⊢
    have ht {D : Nat} {ι : Fin D → Fin (d+e)} (hi : StrictMono ι)
        {i : Fin D} {p : Fin D} (hh : (p : ℕ) < i) (h : (ι i : ℕ) < j+1) :
        (ι p : ℕ) < j := by
      have h' := hi (show p < i from hh)
      omega
    intro m hm
    obtain ⟨p,rfl⟩ := f.symm.surjective m
    cases p with
    | inl i =>
      rw [h₁, show L ⁅x,y⁆ = ⁅L x,L y⁆ from L.toLieHom.map_lie x y]
      have hy' : (L y).1 ∈ basisTail (fun j => B.basis j) i.val := by
        rw [GridsInducedCoordinates.mem_tail_iff]
        exact fun p hp => (h₁ y p).symm ▸ hy (f.symm (.inl p)) (ht hleft hp hm)
      exact (GridsInducedCoordinates.mem_tail_iff _ _ _).mp
        ((GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag B).1 _ (L x).1 _ hy') i (by omega)
    | inr i =>
      rw [h₂, show L ⁅x,y⁆ = ⁅L x,L y⁆ from L.toLieHom.map_lie x y]
      have hy' : (L y).2 ∈ basisTail (fun j => C.basis j) i.val := by
        rw [GridsInducedCoordinates.mem_tail_iff]
        exact fun p hp => (h₂ y p).symm ▸ hy (f.symm (.inr p)) (ht hright hp hm)
      exact (GridsInducedCoordinates.mem_tail_iff _ _ _).mp
        ((GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag C).1 _ (L x).2 _ hy') i (by omega)
  · intro n
    obtain ⟨j,hj,he⟩ := upperFin_eq_tail (fun l => n < Sum.elim r s (f l))
      (fun i j hij hn => hn.trans_le (hf hij))
    have ht {Q : NilpotentLieGroup.{u,v}} {a : ℕ} {X : FilteredNilmanifold Q k}
        (β : AdaptedIntegralBasis X a) (x : Q.Algebra) :
        x ∈ X.lieLayer n ↔ ∀ i, β.basis i ∉ X.lieLayer n → β.basis.repr x i = 0 := by
      obtain ⟨c,hc,hX⟩ := β.adapted_tail n
      have hi (i : Fin a) : β.basis i ∉ X.lieLayer n ↔ i.val < c := by
        rw [hX]
        constructor
        · intro hu
          by_contra! hn
          exact hu (Submodule.subset_span ⟨i,hn,rfl⟩)
        · intro hi hm
          have := (GridsInducedCoordinates.mem_tail_iff _ _ _).mp hm i hi
          simpa using this
      conv_lhs => rw [hX, SetLike.mem_coe, GridsInducedCoordinates.mem_tail_iff]
      constructor
      · exact fun H i hi' => H i ((hi i).mp hi')
      · exact fun H i hi' => H i ((hi i).mpr hi')
    refine ⟨j,hj,?_⟩
    ext z
    rw [hF, ht B, ht C, SetLike.mem_coe, GridsInducedCoordinates.mem_tail_iff]
    constructor
    · rintro ⟨hB,hC⟩ i hi
      have hi' : ¬ n < Sum.elim r s (f i) := fun h => (not_le_of_gt hi) ((he i).mp h)
      obtain ⟨p,rfl⟩ := f.symm.surjective i
      cases p with
      | inl p => exact (h₁ z p).trans (hB p (fun hp => hi' (by simpa using (hr n p).mp hp)))
      | inr p => exact (h₂ z p).trans (hC p (fun hp => hi' (by simpa using (hs n p).mp hp)))
    · intro hz
      refine ⟨fun i hi => (h₁ z i).symm.trans (hz _ ?_), fun i hi => (h₂ z i).symm.trans (hz _ ?_)⟩
      · exact lt_of_not_ge fun h => hi ((hr n i).mpr (by simpa using (he _).mpr h))
      · exact lt_of_not_ge fun h => hi ((hs n i).mpr (by simpa using (he _).mpr h))


open private repr_fromCoords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem product_logarithmicGrids {G H P : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {M : FilteredNilmanifold G k} {N : FilteredNilmanifold H k}
    (B : AdaptedIntegralBasis M d) (C : AdaptedIntegralBasis N e)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × H.Algebra))
    (f : P.G ≃* (G.G × H.G))
    (hex : ∀ z, f (P.exp z) = (G.exp (L z).1, H.exp (L z).2))
    (b : Module.Basis (Fin (d+e)) ℝ P.Algebra) (p : Fin (d+e) ≃ (Fin d ⊕ Fin e))
    (hb : ∀ z,
      (∀ i, b.repr z (p.symm (Sum.inl i)) = B.basis.repr (L z).1 i) ∧
      (∀ j, b.repr z (p.symm (Sum.inr j)) = C.basis.repr (L z).2 j))
    {o₁ o₂ i₁ i₂ : ℕ}
    (h₁ : GridsSpec.HasLogarithmicGrids B.basis M.lattice o₁ i₁)
    (h₂ : GridsSpec.HasLogarithmicGrids C.basis N.lattice o₂ i₂) :
    GridsSpec.HasLogarithmicGrids b ((M.lattice.prod N.lattice).comap f.toMonoidHom)
      (o₁*o₂) (i₁*i₂) := by
  refine ⟨Nat.mul_pos h₁.1 h₂.1, Nat.mul_pos h₁.2.1 h₂.2.1, ?_, ?_⟩
  · intro z
    let v := ChartSpec.fromCoords b (fun j => ((i₁*i₂ : ℕ) : ℝ) * (z j : ℝ))
    change f (P.exp v) ∈ M.lattice.prod N.lattice
    rw [hex,Subgroup.mem_prod]
    let z₁ (j : Fin d) : ℤ := (i₂ : ℤ) * z (p.symm (.inl j))
    let z₂ (j : Fin e) : ℤ := (i₁ : ℤ) * z (p.symm (.inr j))
    have hv₁ : (L v).1 = ChartSpec.fromCoords B.basis (fun j => (i₁ : ℝ) * (z₁ j : ℝ)) := by
      apply B.basis.equivFun.injective
      ext j
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, ← (hb v).1]
      simp only [v, congrFun (repr_fromCoords _ _) _, z₁, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      ring
    have hv₂ : (L v).2 = ChartSpec.fromCoords C.basis (fun j => (i₂ : ℝ) * (z₂ j : ℝ)) := by
      apply C.basis.equivFun.injective
      ext j
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, ← (hb v).2]
      simp only [v, congrFun (repr_fromCoords _ _) _, z₂, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      ring
    exact ⟨hv₁ ▸ h₁.2.2.1 z₁, hv₂ ▸ h₂.2.2.1 z₂⟩
  · intro g hg
    change f g ∈ M.lattice.prod N.lattice at hg
    obtain ⟨z₁,hz₁⟩ := h₁.2.2.2 _ (Subgroup.mem_prod.mp hg).1
    obtain ⟨z₂,hz₂⟩ := h₂.2.2.2 _ (Subgroup.mem_prod.mp hg).2
    have hv := hex (P.log g)
    rw [(Bch.diffeomorphism P).2.1] at hv
    have hleft : (L (P.log g)).1 = G.log (f g).1 := by rw [hv, (Bch.diffeomorphism G).1]
    have hright : (L (P.log g)).2 = H.log (f g).2 := by rw [hv, (Bch.diffeomorphism H).1]
    refine ⟨fun j => Sum.elim (fun i => z₁ i * (o₂ : ℤ)) (fun i => z₂ i * (o₁ : ℤ)) (p j), ?_⟩
    intro j
    obtain ⟨j,rfl⟩ := p.symm.surjective j
    have ho₁ : (o₁ : ℝ) ≠ 0 := by exact_mod_cast h₁.1.ne'
    have ho₂ : (o₂ : ℝ) ≠ 0 := by exact_mod_cast h₂.1.ne'
    cases j with
    | inl i =>
      simp only [ChartSpec.logCoords, (hb _).1, hleft, p.apply_symm_apply, Sum.elim_inl,
        Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      change ChartSpec.logCoords B.basis (f g).1 i = _
      rw [hz₁]
      field_simp
    | inr i =>
      simp only [ChartSpec.logCoords, (hb _).2, hright, p.apply_symm_apply, Sum.elim_inr,
        Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      change ChartSpec.logCoords C.basis (f g).2 i = _
      rw [hz₂]
      field_simp


set_option maxHeartbeats 600000 in
private lemma product_referenceRational {G H P : NilpotentLieGroup.{u,v}} {k d e D : ℕ}
    {M : FilteredNilmanifold G k} {N : FilteredNilmanifold H k}
    (B : AdaptedIntegralBasis M d) (C : AdaptedIntegralBasis N e)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × H.Algebra))
    (b : Module.Basis (Fin (d+e)) ℝ P.Algebra) (p : Fin (d+e) ≃ (Fin d ⊕ Fin e))
    (hb : ∀ z,
      (∀ i, b.repr z (p.symm (Sum.inl i)) = B.basis.repr (L z).1 i) ∧
      (∀ j, b.repr z (p.symm (Sum.inr j)) = C.basis.repr (L z).2 j))
    (hD : 1 ≤ D) (hB : ChartSpec.RationalBasis B.basis D)
    (hC : ChartSpec.RationalBasis C.basis D) :
    ChartSpec.RationalBasis b D := by
  have hzero : RationalEntryHeightAtMost 0 (D : ℝ) :=
    ⟨0, by simp, by simpa [rationalHeight] using (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD)⟩
  have hleft (i : Fin d) : L (b (p.symm (.inl i))) = (B.basis i, 0) := by
    apply Prod.ext
    · apply B.basis.equivFun.injective
      ext j
      simp only [Module.Basis.equivFun_apply, ← (hb _).1, Module.Basis.repr_self]
      by_cases h : i = j
      · subst j; simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (fun he => h (Sum.inl.inj (p.symm.injective he)).symm)]
    · apply C.basis.equivFun.injective
      ext j
      simp only [Module.Basis.equivFun_apply, ← (hb _).2, Module.Basis.repr_self, map_zero,
        Finsupp.zero_apply]
      exact Finsupp.single_eq_of_ne (fun he => by cases p.symm.injective he)
  have hright (i : Fin e) : L (b (p.symm (.inr i))) = (0, C.basis i) := by
    apply Prod.ext
    · apply B.basis.equivFun.injective
      ext j
      simp only [Module.Basis.equivFun_apply, ← (hb _).1, Module.Basis.repr_self, map_zero,
        Finsupp.zero_apply]
      exact Finsupp.single_eq_of_ne (fun he => by cases p.symm.injective he)
    · apply C.basis.equivFun.injective
      ext j
      simp only [Module.Basis.equivFun_apply, ← (hb _).2, Module.Basis.repr_self]
      by_cases h : i = j
      · subst j; simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (fun he => h (Sum.inr.inj (p.symm.injective he)).symm)]
  intro i j k'
  obtain ⟨i,rfl⟩ := p.symm.surjective i
  obtain ⟨j,rfl⟩ := p.symm.surjective j
  obtain ⟨k',rfl⟩ := p.symm.surjective k'
  have hL (x y : P.Algebra) : L ⁅x,y⁆ = ⁅L x,L y⁆ := L.toLieHom.map_lie x y
  have hbr₁ (x y : G.Algebra × H.Algebra) : (⁅x,y⁆).1 = ⁅x.1,y.1⁆ := rfl
  have hbr₂ (x y : G.Algebra × H.Algebra) : (⁅x,y⁆).2 = ⁅x.2,y.2⁆ := rfl
  cases i <;> cases j <;> cases k' <;>
    simp only [(hb _).1, (hb _).2, hL, hbr₁, hbr₂, hleft, hright,
      Prod.fst, Prod.snd, lie_zero, zero_lie, map_zero, Finsupp.zero_apply]
  all_goals first | exact hB _ _ _ | exact hC _ _ _ | exact hzero

private lemma rationalBasis_mono {G : NilpotentLieGroup.{u,v}} {d D E : ℕ}
    {b : Module.Basis (Fin d) ℝ G.Algebra} (h : ChartSpec.RationalBasis b D) (he : D ≤ E) :
    ChartSpec.RationalBasis b E := by
  intro i j k
  obtain ⟨q,hq,hQ⟩ := h i j k
  exact ⟨q,hq,hQ.trans (Nat.cast_le.mpr he)⟩

open private projectedMetric rationalHeight_abs observable_mul_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvShift
open private ceil_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private lemma q_product_bound {A : ℝ} {i j : ℕ} (hA : 2 ≤ A)
    {x y : ℝ} (hx : x ≤ Q A i) (hy : y ≤ Q A j) (h₀ : 0 ≤ y) :
    x*y ≤ Q A (max i j + 1) := by
  exact (mul_le_mul (hx.trans (Q_mono hA (le_max_left ..)))
    (hy.trans (Q_mono hA (le_max_right ..))) h₀ (Real.exp_pos _).le).trans (Q_mul_le hA _)

set_option maxHeartbeats 1600000 in
private theorem controlled_mul_at_degree (k C₀ : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ) (a b : ℤ → ℂ), 2 ≤ A →
      ControlledTest.{u,v} A C₀ k a → ControlledTest.{u,v} A C₀ k b →
      ControlledTest.{u,v} A D k (fun n => a n * b n) := by
  by_cases hk : k = 0
  · subst k
    exact controlled_mul_degree_zero C₀
  obtain ⟨Cg,hg⟩ := Grids.ambientGrids.{u,v} k k
  obtain ⟨Cb,hb⟩ := Grids.adaptedBasisFromGrids.{u,v} k k
  obtain ⟨Cp,hp⟩ := projectedMetric.{u,v} k k
  obtain ⟨Cg',hg'⟩ := Grids.budget.2.2 Cg C₀ (C₀+1)
  let K₀ := max (C₀+1) (Cg'+1)
  obtain ⟨Cb',hb'⟩ := Grids.budget.2.2 Cb (C₀+1) K₀
  let J₀ := max K₀ Cb'
  obtain ⟨Cp',hp'⟩ := Grids.budget.2.2 Cp (C₀+2) (max (C₀+2) J₀ + 1)
  let W := max (max C₀ Cp') (max J₀ (C₀+1))
  refine ⟨W+3, ?_⟩
  intro A a b hA ha hb₀
  simp only [ControlledTest, if_neg hk] at ha hb₀ ⊢
  obtain ⟨G,d,M,B,p,F,⟨hd,JD,hJD,hJDq,hJB⟩,hF,ha⟩ := ha
  obtain ⟨H,e,N,C,q,T,⟨he,JE,hJE,hJEq,hJC⟩,hT,hb₀⟩ := hb₀
  let D : ℕ := ⌈Q A C₀⌉₊
  have hD := (ceil_q hA C₀).1
  have hDq := (ceil_q hA C₀).2
  have hBD := rationalBasis_mono hJB (Nat.cast_le.mp (hJDq.trans (Nat.le_ceil _)))
  have hCD := rationalBasis_mono hJC (Nat.cast_le.mp (hJEq.trans (Nat.le_ceil _)))
  have hgclass := controlledModel_class M
  have hhclass := controlledModel_class N
  obtain ⟨i₁,o₁,hi₁,ho₁,hgrid₁,_⟩ := hg G d D M B hgclass hD hBD
  obtain ⟨i₂,o₂,hi₂,ho₂,hgrid₂,_⟩ := hg H e D N C hhclass hD hCD
  let K := max D (budget d D Cg * budget e D Cg)
  have hK : 1 ≤ K := hD.trans (le_max_left ..)
  have hgd := hg' A d D hA hD hd hDq
  have hge := hg' A e D hA hD he hDq
  have hKq : (K : ℝ) ≤ Q A K₀ := by
    rw [Nat.cast_max, max_le_iff, Nat.cast_mul]
    exact ⟨hDq.trans (Q_mono hA (le_max_left ..)),
      (q_product_bound hA hgd hge (Nat.cast_nonneg _)).trans
        (Q_mono hA (by dsimp [K₀]; omega))⟩
  have hdim : (d+e : ℝ) ≤ power A (C₀+1) := by
    unfold ControlledCount at hd he
    unfold power at *
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hA (pow_nonneg (show 0 ≤ A by linarith) C₀)]
  have hdim' : (d+e+1 : ℝ) ≤ Q A (C₀+2) := by
    have hdim2 : (d+e+1 : ℝ) ≤ power A (C₀+2) := by
      rw [show C₀+2 = (C₀+1)+1 by omega]
      unfold power at *
      rw [pow_succ]
      have hpow : 1 ≤ A ^ (C₀+1) := one_le_pow₀ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ A ^ (C₀+1) by positivity)]
    exact hdim2.trans (by
      change A ^ (C₀+2) ≤ Real.exp (A ^ (C₀+2))
      linarith [Real.add_one_le_exp (A ^ (C₀+2))])
  have hdimM : (d + (d+e) : ℝ) ≤ power A (C₀+2) := by
    unfold ControlledCount at hd
    unfold power at *
    rw [show C₀+2 = (C₀+1)+1 by omega, pow_succ]
    have hh := (pow_le_pow_right₀ (show 1 ≤ A by linarith) (Nat.le_succ C₀))
    nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ A ^ (C₀+1) by positivity)]
  have hdimN : (e + (d+e) : ℝ) ≤ power A (C₀+2) := by
    unfold ControlledCount at he
    unfold power at *
    rw [show C₀+2 = (C₀+1)+1 by omega, pow_succ]
    have hh := (pow_le_pow_right₀ (show 1 ≤ A by linarith) (Nat.le_succ C₀))
    nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ A ^ (C₀+1) by positivity)]
  obtain ⟨P,f,L,hP,hex⟩ := product_models G H hgclass hhclass
  obtain ⟨LM,hLM⟩ := Bch.logarithmFiltration G k M.toFilteredLieGroup
  obtain ⟨LN,hLN⟩ := Bch.logarithmFiltration H k N.toFilteredLieGroup
  obtain ⟨FF,hFF⟩ := Bch.exponentiateFiltration P k (product_filtration L LM LN)
  have hFF' i z : z ∈ FF.lieLayer i ↔ (L z).1 ∈ M.lieLayer i ∧ (L z).2 ∈ N.lieLayer i := by
    rw [(hFF i).2]
    change ((L z).1 ∈ (LM.layer i : Set G.Algebra) ∧ (L z).2 ∈ (LN.layer i : Set H.Algebra)) ↔ _
    rw [(hLM i).1,(hLN i).1]
  obtain ⟨B₀,p₀,hflag,hproj⟩ := product_referenceBasis B C L FF hFF'
  have hrat := rationalBasis_mono (product_referenceRational B C L B₀ p₀ hproj hD hBD hCD)
    (le_max_left D (budget d D Cg * budget e D Cg))
  obtain ⟨Y,E,hY,hYL,_,hchange,hEr⟩ :=
    hb P (d+e) K FF ((M.lattice.prod N.lattice).comap f.toMonoidHom) B₀ hP hK hrat hflag
      (i₁*i₂) (o₁*o₂)
      ((Nat.mul_le_mul hi₁ hi₂).trans (le_max_right ..))
      ((Nat.mul_le_mul ho₁ ho₂).trans (le_max_right ..))
      (product_logarithmicGrids B C L f hex B₀ p₀ hproj hgrid₁ hgrid₂)
  let J := max K (budget (d+e) K Cb)
  have hJ : 1 ≤ J := hK.trans (le_max_left ..)
  have hJq : (J : ℝ) ≤ Q A J₀ := by
    rw [Nat.cast_max, max_le_iff]
    exact ⟨hKq.trans (Q_mono hA (le_max_left ..)),
      (hb' A (d+e) K hA hK (by exact_mod_cast hdim) hKq).trans (Q_mono hA (le_max_right ..))⟩
  have hmp₁ : (budget (d+(d+e)) ((d+e+1)*J) Cp : ℝ) ≤ Q A Cp' :=
    hp' A (d+(d+e)) ((d+e+1)*J) hA (Nat.mul_pos (Nat.succ_pos (d+e)) (show 0 < J from hJ))
      (by exact_mod_cast hdimM)
      (by push_cast; exact q_product_bound hA hdim' hJq (Nat.cast_nonneg _))
  have hmp₂ : (budget (e+(d+e)) ((d+e+1)*J) Cp : ℝ) ≤ Q A Cp' :=
    hp' A (e+(d+e)) ((d+e+1)*J) hA (Nat.mul_pos (Nat.succ_pos (d+e)) (show 0 < J from hJ))
      (by exact_mod_cast hdimN)
      (by push_cast; exact q_product_bound hA hdim' hJq (Nat.cast_nonneg _))
  let f₁ := (MonoidHom.fst G.G H.G).comp f.toMonoidHom
  let f₂ := (MonoidHom.snd G.G H.G).comp f.toMonoidHom
  let L₁ := (LinearMap.fst ℝ G.Algebra H.Algebra).comp L.toLinearEquiv.toLinearMap
  let L₂ := (LinearMap.snd ℝ G.Algebra H.Algebra).comp L.toLinearEquiv.toLinearMap
  have hf₁ : Y.lattice ≤ M.lattice.comap f₁ := fun z hz =>
    (Subgroup.mem_prod.mp (show f z ∈ M.lattice.prod N.lattice from by rw [hY] at hz; exact hz)).1
  have hf₂ : Y.lattice ≤ N.lattice.comap f₂ := fun z hz =>
    (Subgroup.mem_prod.mp (show f z ∈ M.lattice.prod N.lattice from by rw [hY] at hz; exact hz)).2
  have hcoord₁ i j : |B.basis.repr (L₁ (E.basis i)) j| ≤ (J : ℝ) := by
    change |B.basis.repr (L (E.basis i)).1 j| ≤ _
    rw [← (hproj _).1]
    exact (rationalHeight_abs (hchange.1 i _)).trans (Nat.cast_le.mpr (le_max_right ..))
  have hcoord₂ i j : |C.basis.repr (L₂ (E.basis i)) j| ≤ (J : ℝ) := by
    change |C.basis.repr (L (E.basis i)).2 j| ≤ _
    rw [← (hproj _).2]
    exact (rationalHeight_abs (hchange.1 i _)).trans (Nat.cast_le.mpr (le_max_right ..))
  have hDJ : D ≤ J := (le_max_left ..).trans (le_max_left ..)
  have hdist₁ := hp B E J f₁ L₁ hgclass hP hJ (rationalBasis_mono hBD hDJ)
    (rationalBasis_mono hEr (le_max_right ..)) (fun z => congrArg Prod.fst (hex z)) hcoord₁ hf₁
  have hdist₂ := hp C E J f₂ L₂ hhclass hP hJ (rationalBasis_mono hCD hDJ)
    (rationalBasis_mono hEr (le_max_right ..)) (fun z => congrArg Prod.snd (hex z)) hcoord₂ hf₂
  let F₀ := F ∘ InvExtensionSpec.cosetMap f₁ hf₁
  let T₀ := T ∘ InvExtensionSpec.cosetMap f₂ hf₂
  let w := Q A W
  have hw : 2 ≤ w := q_ge_two A W hA
  have hwpos : 0 < w := by linarith
  have hqw : Q A C₀ ≤ w := Q_mono hA (by dsimp [W]; omega)
  have hpw : Q A Cp' ≤ w := Q_mono hA (by dsimp [W]; omega)
  obtain ⟨s₁,l₁,hs₁,hl₁,hsl₁,hF₀,hF₁⟩ := hF
  obtain ⟨s₂,l₂,hs₂,hl₂,hsl₂,hT₀,hT₁⟩ := hT
  have ho₁' z : ‖F₀ z‖ ≤ w := (hF₀ _).trans ((show s₁ ≤ Q A C₀ by linarith).trans hqw)
  have ho₂' z : ‖conj (T₀ z)‖ ≤ w := by
    rw [Complex.norm_conj]
    exact (hT₀ _).trans ((show s₂ ≤ Q A C₀ by linarith).trans hqw)
  have hL₁ x y : ‖F₀ x - F₀ y‖ ≤ w^2 * E.quotientDistance x y := by
    have hd := quotientDistance_nonneg E x y
    calc
      _ ≤ _ := hF₁ _ _
      _ ≤ l₁ * ((budget (d+(d+e)) ((d+e+1)*J) Cp : ℝ) * E.quotientDistance x y) :=
        mul_le_mul_of_nonneg_left (hdist₁ x y) hl₁
      _ ≤ w * (w * E.quotientDistance x y) := by
        gcongr
        · exact (show l₁ ≤ Q A C₀ by linarith).trans hqw
        · exact hmp₁.trans hpw
      _ = _ := by ring
  have hL₂ x y : ‖conj (T₀ x) - conj (T₀ y)‖ ≤ w^2 * E.quotientDistance x y := by
    rw [← map_sub, Complex.norm_conj]
    have hd := quotientDistance_nonneg E x y
    calc
      _ ≤ _ := hT₁ _ _
      _ ≤ l₂ * ((budget (e+(d+e)) ((d+e+1)*J) Cp : ℝ) * E.quotientDistance x y) :=
        mul_le_mul_of_nonneg_left (hdist₂ x y) hl₂
      _ ≤ w * (w * E.quotientDistance x y) := by
        gcongr
        · exact (show l₂ ≤ Q A C₀ by linarith).trans hqw
        · exact hmp₂.trans hpw
      _ = _ := by ring
  have hobs := observable_mul_bound F₀ (fun z => conj (T₀ z)) E.quotientDistance
    hwpos.le ho₁' ho₂' hL₁ hL₂
  simp only [conjugate, starRingEnd_apply, star_star] at hobs
  let g : Y.AdaptedPolynomial := ⟨fun i => L.symm (p.coefficient i, q.coefficient i), by
    intro i
    change P.exp _ ∈ Y.layer i
    rw [hYL]
    exact (hFF' i _).mpr (by simpa using And.intro (p.mem_layer i) (q.mem_layer i))⟩
  refine ⟨P,d+e,Y,E,g,fun z => F₀ z * T₀ z, ⟨?_,J,hJ,?_,rationalBasis_mono hEr (le_max_right ..)⟩,
    ⟨w*w,2*w*w^2,by positivity,by positivity,?_,hobs.1,hobs.2⟩, ?_⟩
  · exact (by exact_mod_cast hdim : ControlledCount A (C₀+1) (d+e)).trans
      (InvSize.boundsMonotone A _ _ hA (by dsimp [W]; omega)).1
  · exact hJq.trans (Q_mono hA (by dsimp [W]; omega))
  · have hwsq : w*w ≤ w^3 := by
      rw [pow_succ, pow_two]
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ w by linarith) (sq_nonneg w)]
    calc
      _ ≤ 3*w^3 := by linarith [show 2*w*w^2 = 2*w^3 by ring]
      _ ≤ w^5 := by
        have h3 : (3:ℝ) ≤ w^2 := by nlinarith
        calc
          _ ≤ w^2*w^3 := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = _ := by ring
      _ ≤ w^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := q_pow A W 3 hA
  · intro n
    rw [ha, hb₀]
    have heval : f (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ)) =
        (FilteredLieGroup.AdaptedPolynomial.eval p (n : ℝ), FilteredLieGroup.AdaptedPolynomial.eval q (n : ℝ)) := by
      unfold FilteredLieGroup.AdaptedPolynomial.eval
      rw [hex]
      have he :
          L (∑ i : Fin (k+1), (n : ℝ) ^ (i : ℕ) • g.coefficient i) =
            ((∑ i : Fin (k+1), (n : ℝ) ^ (i : ℕ) • p.coefficient i),
             (∑ i : Fin (k+1), (n : ℝ) ^ (i : ℕ) • q.coefficient i)) := by
        simp only [map_sum, map_smul, g, LieEquiv.apply_symm_apply]
        apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [he]
    change F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval p (n : ℝ))) *
        T (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval q (n : ℝ))) =
      F (QuotientGroup.mk (f (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ))).1) *
        T (QuotientGroup.mk (f (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ))).2)
    rw [heval]

end Product


theorem isolate : isolateStatement.{u,v} := by
  intro t C ht
  exact isolateAtDegree_of_mul t C ht (controlled_mul_at_degree (t-2))

end
end LocalUniformity.InvIsolate
