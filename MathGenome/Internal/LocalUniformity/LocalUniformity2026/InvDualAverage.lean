import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvDualAverage
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeK
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open Finset

namespace LocalUniformity.InvDualAverage

noncomputable section


open private expect_prod from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeK
open private norm_expect_mul_star_sq_le
  interval_cast_inj cyclicExtend_apply cyclicExtend_eq_zero eq_of_cast_eq
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private theorem groupGowers_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    (t : ℕ) (ht : 0 < t) (f : G → ℂ) : 0 ≤ CubeSpec.groupGowers t f := by
  exact Real.rpow_nonneg (Box.groupCube_nonneg f ht).2 _

private theorem groupGowers_pow {G : Type*} [AddCommGroup G] [Fintype G]
    (t : ℕ) (ht : 0 < t) (f : G → ℂ) :
    CubeSpec.groupGowers t f ^ (2 ^ t : ℕ) =
      (CubeSpec.groupCubeMean (j := t) (fun _ => f)).re := by
  unfold CubeSpec.groupGowers
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
  exact Real.rpow_inv_natCast_pow (Box.groupCube_nonneg f ht).2 (by positivity)

private theorem groupGowers_le_one {G : Type*} [AddCommGroup G] [Fintype G]
    (t : ℕ) (ht : 0 < t) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : CubeSpec.groupGowers t f ≤ 1 := by
  unfold CubeSpec.groupGowers
  apply Real.rpow_le_one
  · exact (Box.groupCube_nonneg f ht).2
  · apply (Complex.re_le_norm _).trans
    refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le ⟨(0, fun _ => 0), Finset.mem_univ _⟩ ?_)
    rintro ⟨x, h⟩ _
    change ‖CubeK.faceProduct f h x‖ ≤ 1
    unfold CubeK.faceProduct CubeKSpec.faceProduct CubeSpec.cornerProduct
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by
      by_cases hw : Even ω.card <;> simpa [CubeSpec.conjugateAt, hw, conjugate] using
        hf (CubeSpec.position x h ω)
  · positivity

private def independentBases (G : Type*) [AddCommGroup G] (t : ℕ) :
    (G × (G × (Fin t → G))) ≃ ((Fin t → G) × (G × G)) where
  toFun p := (p.2.2, p.2.1 + p.1, p.2.1)
  invFun p := (p.2.1 - p.2.2, p.2.2, p.1)
  left_inv := by rintro ⟨h, x, u⟩; simp
  right_inv := by rintro ⟨u, y, x⟩; simp

private theorem faceProduct_shift_mul {G : Type*} [AddCommGroup G] (t : ℕ)
    (a b : G → ℂ) (h x : G) (u : Fin t → G) :
    CubeK.faceProduct (fun n => a (n + h) * b n) u x =
      CubeK.faceProduct a u (x + h) * CubeK.faceProduct b u x := by
  unfold CubeK.faceProduct CubeKSpec.faceProduct CubeSpec.cornerProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ω _
  have hp : CubeSpec.position x u ω + h = CubeSpec.position (x + h) u ω := by
    unfold CubeSpec.position
    abel
  by_cases hw : Even ω.card <;> simp [CubeSpec.conjugateAt, hw, hp, conjugate, star_mul', mul_comm]

/-- Cauchy–Schwarz for products with a common tuple of cube directions. -/
theorem groupShiftAverage {G : Type*} [AddCommGroup G] [Fintype G]
    (t : ℕ) (ht : 1 ≤ t) (a b : G → ℂ) :
    (𝔼 h, CubeSpec.groupGowers t (fun n => a (n + h) * b n) ^ (2 ^ t : ℕ)) ≤
      CubeSpec.groupGowers (t + 1) a ^ (2 ^ t : ℕ) *
        CubeSpec.groupGowers (t + 1) b ^ (2 ^ t : ℕ) := by
  let M (f : G → ℂ) (u : Fin t → G) := 𝔼 x, CubeK.faceProduct f u x
  have hexpand :
      (𝔼 h, CubeSpec.groupCubeMean (j := t) (fun _ n => a (n + h) * b n)) =
        𝔼 u, M a u * M b u := by
    change (𝔼 h, 𝔼 p : G × (Fin t → G),
      CubeK.faceProduct (fun n => a (n + h) * b n) p.2 p.1) = _
    calc
      _ = 𝔼 p : G × (G × (Fin t → G)),
          CubeK.faceProduct (fun n => a (n + p.1) * b n) p.2.2 p.2.1 :=
        (expect_prod _).symm
      _ = 𝔼 p : (Fin t → G) × (G × G),
          CubeK.faceProduct a p.1 p.2.1 * CubeK.faceProduct b p.1 p.2.2 := by
        apply Fintype.expect_equiv (independentBases G t)
        rintro ⟨h, x, u⟩
        exact faceProduct_shift_mul t a b h x u
      _ = _ := by
        rw [expect_prod]
        simp_rw [expect_prod, ← Finset.expect_mul_expect]
        rfl
  have hre := congrArg Complex.re hexpand
  have hleft :
      (𝔼 h, CubeSpec.groupGowers t (fun n => a (n + h) * b n) ^ (2 ^ t : ℕ)) =
        (𝔼 u, M a u * M b u).re := by
    simp only [groupGowers_pow t ht, Fintype.expect_eq_sum_div_card,
      Complex.div_natCast_re, Complex.re_sum] at hre ⊢
    exact hre
  have hcs := norm_expect_mul_star_sq_le (M a) (fun u => star (M b u))
  simp only [star_star, norm_star] at hcs
  change ‖𝔼 u, M a u * M b u‖ ^ 2 ≤
    (𝔼 u, ‖M a u‖ ^ 2) * (𝔼 u, ‖M b u‖ ^ 2) at hcs
  rw [show (𝔼 u, ‖M a u‖ ^ 2) = _ from CubeK.parallelFaceSquare t ht a,
      show (𝔼 u, ‖M b u‖ ^ 2) = _ from CubeK.parallelFaceSquare t ht b,
      pow_succ (2 : ℕ) t, pow_mul, pow_mul, ← mul_pow] at hcs
  rw [hleft]
  refine (Complex.re_le_norm _).trans (le_of_pow_le_pow_left₀ (n := 2) (by decide) ?_ hcs)
  exact mul_nonneg (pow_nonneg (groupGowers_nonneg _ (by omega) _) _) (pow_nonneg (groupGowers_nonneg _ (by omega) _) _)


private theorem intervalGowers_nonneg (t : ℕ) (ht : 0 < t) (I : ShortInterval)
    (f : IntegerSequence) : 0 ≤ CubeSpec.intervalGowers t I f :=
  Real.rpow_nonneg (Box.intervalCube_nonneg I f ht).2 _

private theorem intervalGowers_pow (t : ℕ) (ht : 0 < t) (I : ShortInterval)
    (f : IntegerSequence) :
    CubeSpec.intervalGowers t I f ^ (2 ^ t : ℕ) =
      (CubeSpec.intervalCubeMean (j := t) I (fun _ => f)).re := by
  unfold CubeSpec.intervalGowers
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
  exact Real.rpow_inv_natCast_pow (Box.intervalCube_nonneg I f ht).2 (by positivity)

private theorem cyclicGowers_pow {m : ℕ} [NeZero m] (t : ℕ) (ht : 0 < t)
    (I : ShortInterval) (hm : 2 * I.integers.card < m) (f : IntegerSequence) :
    CubeSpec.groupGowers t (Box.cyclicExtend m I.integers f) ^ (2 ^ t : ℕ) =
      ((CubeSpec.intervalCubes t I).card : ℝ) / (m : ℝ) ^ (t + 1) *
        CubeSpec.intervalGowers t I f ^ (2 ^ t : ℕ) := by
  rw [groupGowers_pow t ht, intervalGowers_pow t ht,
    Box.intervalCube_transfer I (fun _ => f) hm]
  rw [show ((CubeSpec.intervalCubes t I).card : ℂ) / (m : ℂ) ^ (t + 1) =
    (((CubeSpec.intervalCubes t I).card : ℝ) / (m : ℝ) ^ (t + 1) : ℝ) by push_cast; rfl]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem intervalOne (I : ShortInterval) (hI : I.integers.Nonempty)
    (f : IntegerSequence) :
    CubeSpec.intervalGowers 1 I f = ‖finiteAverage I.integers f‖ := by
  classical
  let m := 2 * I.integers.card + 1
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  have hm : 2 * I.integers.card < m := by dsimp [m]; omega
  have hmean (g : IntegerSequence) :
      finiteAverage (univ : Finset (ZMod m)) (Box.cyclicExtend m I.integers g) =
        (I.integers.card : ℂ) / (m : ℂ) * finiteAverage I.integers g := by
    simp only [finiteAverage, Finset.expect_eq_sum_div_card, Finset.card_univ, ZMod.card]
    unfold Box.cyclicExtend BoxSpec.cyclicExtend
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp [show (I.integers.card : ℂ) ≠ 0 by exact_mod_cast hI.card_ne_zero,
      show (m : ℂ) ≠ 0 by exact_mod_cast NeZero.ne m]

  have he := Box.intervalGowers_cyclicExtend I f (by decide : 0 < 1) hI hm
  rw [CubeK.gowersOne, CubeK.gowersOne, hmean, hmean] at he
  simp only [finiteAverage, Finset.expect_const hI] at he ⊢
  simp only [norm_mul, mul_one] at he
  exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr (div_ne_zero
    (by exact_mod_cast hI.card_ne_zero) (by exact_mod_cast NeZero.ne m))) he).symm

private theorem initialIntegers (N : ℕ) :
    (⟨0, (N : ℝ)⟩ : ShortInterval).integers = Finset.Ioc (0 : ℤ) (N : ℤ) := by
  simp [ShortInterval.integers]

private theorem cyclicExtend_shift_mul (N m : ℕ) (I : ShortInterval)
    (hI : I.integers = Finset.Ioc (0 : ℤ) (N : ℤ))
    (hm : 2 * I.integers.card < m) (hm' : 2 * N < m)
    (a b : IntegerSequence) (ha : ∀ n ∉ I.integers, a n = 0)
    {h : ℤ} (hh : h ∈ I.integers) :
    Box.cyclicExtend m I.integers (fun n => a (n + h) * b n) =
      fun x => Box.cyclicExtend m I.integers a (x + (h : ZMod m)) *
        Box.cyclicExtend m I.integers b x := by
  funext x
  have hinj := interval_cast_inj I hm
  by_cases hx : ∃ n ∈ I.integers, (n : ZMod m) = x
  · obtain ⟨n, hn, rfl⟩ := hx
    rw [cyclicExtend_apply hinj hn, cyclicExtend_apply hinj hn, ← Int.cast_add]
    congr 1
    by_cases hnh : n + h ∈ I.integers
    · exact (cyclicExtend_apply hinj hnh).symm
    · rw [ha _ hnh]
      symm
      apply cyclicExtend_eq_zero
      rintro ⟨y, hy, he⟩
      have hy' := Finset.mem_Ioc.mp (hI ▸ hy)
      have hn' := Finset.mem_Ioc.mp (hI ▸ hn)
      have hh' := Finset.mem_Ioc.mp (hI ▸ hh)
      have he' : y = n + h := eq_of_cast_eq he (by rw [abs_lt]; omega)
      exact hnh (he' ▸ hy)
  · rw [cyclicExtend_eq_zero _ hx, cyclicExtend_eq_zero b hx, mul_zero]

private theorem cyclicExtend_oneBounded {m : ℕ} (I : ShortInterval)
    (hm : 2 * I.integers.card < m) (a : IntegerSequence) (ha : OneBoundedOnIntegers a)
    (x : ZMod m) : ‖Box.cyclicExtend m I.integers a x‖ ≤ 1 := by
  by_cases hx : ∃ n ∈ I.integers, (n : ZMod m) = x
  · obtain ⟨n, hn, rfl⟩ := hx
    rw [cyclicExtend_apply (interval_cast_inj I hm) hn]
    exact ha n
  · simp [cyclicExtend_eq_zero a hx]

private theorem expect_pow_le {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (k : ℕ) :
    (𝔼 x ∈ S, f x) ^ k ≤ 𝔼 x ∈ S, f x ^ k := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  simp only [Finset.mul_sum]
  exact (convexOn_pow k).map_sum_le (w := fun _ => (S.card : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]) hf

private theorem expect_cast_le {m : ℕ} [NeZero m] (I : ShortInterval)
    (hm : 2 * I.integers.card < m) (F : ZMod m → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ((I.integers.card : ℝ) / m) * (𝔼 h ∈ I.integers, F (h : ZMod m)) ≤ 𝔼 x, F x := by
  classical
  let S := I.integers.image (fun h : ℤ => (h : ZMod m))
  have hinj := interval_cast_inj I hm
  rw [← Finset.expect_image hinj]
  rw [show I.integers.image (fun h : ℤ => (h : ZMod m)) = S from rfl]
  have hc : S.card = I.integers.card := Finset.card_image_of_injOn hinj
  by_cases hS : S.Nonempty
  · have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
    have hsum : ∑ x ∈ S, F x ≤ ∑ x, F x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hF x
    rw [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ZMod.card, ← hc]
    convert div_le_div_of_nonneg_right hsum (Nat.cast_nonneg m) using 1
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp
    exact Finset.expect_nonneg fun x _ => hF x

private def normalizationLoss (t : ℕ) : ℝ :=
  (2 : ℝ) ^ (t + 5) * (((t : ℝ) + 1) * 2 ^ (t + 5)) ^ (t + 1)

private theorem one_le_normalizationLoss (t : ℕ) : 1 ≤ normalizationLoss t := by
  unfold normalizationLoss
  have hL : (1 : ℝ) ≤ 2 ^ (t + 5) := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le hL (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (by simp) hL))

private theorem intervalShiftAverage (t N : ℕ) (ht : 1 ≤ t) (hN : 0 < N)
    (a b : IntegerSequence) (hb : OneBoundedOnIntegers b) :
    let I : ShortInterval := ⟨0, N⟩
    (∀ n ∉ I.integers, a n = 0) →
    (𝔼 h ∈ I.integers,
      CubeSpec.intervalGowers t I (fun n => a (n + h) * b n) ^ (2 ^ t : ℕ)) ≤
      normalizationLoss t * CubeSpec.intervalGowers (t + 1) I a ^ (2 ^ t : ℕ) := by
  classical
  dsimp only
  let I : ShortInterval := ⟨0, N⟩
  change (∀ n ∉ I.integers, a n = 0) → _
  intro ha
  change (𝔼 h ∈ I.integers, CubeSpec.intervalGowers t I _ ^ (2 ^ t : ℕ)) ≤
    normalizationLoss t * CubeSpec.intervalGowers (t + 1) I a ^ (2 ^ t : ℕ)
  let L : ℕ := 2 ^ (t + 5)
  let m := L * N
  have hL : 2 < L := by
    dsimp [L]
    calc 2 = 2 ^ (1 : ℕ) := by norm_num
         _ < 2 ^ (t + 5) := pow_lt_pow_right₀ (by decide) (by omega)
  have hm' : 2 * N < m := Nat.mul_lt_mul_of_pos_right hL hN
  let : NeZero m := ⟨by omega⟩
  have hI := initialIntegers N
  have hcard : I.integers.card = N := by rw [hI]; simp
  have hne : I.integers.Nonempty := Finset.card_pos.mp (by rwa [hcard])
  have hm : 2 * I.integers.card < m := by rwa [hcard]
  let aG := Box.cyclicExtend m I.integers a
  let bG := Box.cyclicExtend m I.integers b
  let F (h : ZMod m) := CubeSpec.groupGowers t (fun n => aG (n + h) * bG n) ^ (2 ^ t : ℕ)
  let D : ℝ := (((t : ℝ) + 1) * (L : ℝ)) ^ (t + 1)
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLreal : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hc : 1 ≤ D * (((CubeSpec.intervalCubes t I).card : ℝ) / (m : ℝ) ^ (t + 1)) := by
    have h := (Cube.intervalCube_count t I (Finset.card_pos.mpr hne)).1
    rw [hcard] at h
    have h' : (N : ℝ) ^ (t + 1) ≤
        ((t : ℝ) + 1) ^ (t + 1) * (CubeSpec.intervalCubes t I).card := by exact_mod_cast h
    dsimp [D, m]
    push_cast
    rw [mul_pow, mul_pow]
    calc
      1 = ((N : ℝ) ^ (t + 1)) / (N : ℝ) ^ (t + 1) := (div_self (by positivity)).symm
      _ ≤ _ := by
        calc
          _ ≤ (((t : ℝ) + 1) ^ (t + 1) * (CubeSpec.intervalCubes t I).card) /
              (N : ℝ) ^ (t + 1) := div_le_div_of_nonneg_right h' (by positivity)
          _ = _ := by field_simp
  have hpoint (h : ℤ) (hh : h ∈ I.integers) :
      CubeSpec.intervalGowers t I (fun n => a (n + h) * b n) ^ (2 ^ t : ℕ) ≤
        D * F (h : ZMod m) := by
    dsimp [F, aG, bG]
    rw [← cyclicExtend_shift_mul N m I hI hm hm' a b ha hh, cyclicGowers_pow t ht I hm,
      ← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
      (pow_nonneg (intervalGowers_nonneg t ht I (fun n => a (n + h) * b n)) (2 ^ t))
  have hgroup : (𝔼 h, F h) ≤ CubeSpec.intervalGowers (t + 1) I a ^ (2 ^ t : ℕ) := by
    refine (groupShiftAverage t ht aG bG).trans ?_
    have haG : CubeSpec.groupGowers (t + 1) aG ≤ CubeSpec.intervalGowers (t + 1) I a := by
      rw [Box.intervalGowers_cyclicExtend I a (by omega : 0 < t + 1) hne hm]
      apply mul_le_of_le_one_left (intervalGowers_nonneg _ (by omega) _ _)
      exact groupGowers_le_one _ (by omega) _ (cyclicExtend_oneBounded I hm _ (by intro x; simp))
    exact (mul_le_of_le_one_right (pow_nonneg (groupGowers_nonneg _ (by omega) _) _)
      (pow_le_one₀ (groupGowers_nonneg _ (by omega) _)
        (groupGowers_le_one _ (by omega) _ (cyclicExtend_oneBounded I hm b hb)))).trans
      (pow_le_pow_left₀ (groupGowers_nonneg _ (by omega) _) haG _)
  have hcast := expect_cast_le I hm F (fun _ => pow_nonneg (groupGowers_nonneg _ ht _) _)
  rw [hcard, show (m : ℝ) = (L : ℝ) * N by simp [m]] at hcast
  rw [show (N : ℝ) / ((L : ℝ) * N) = (L : ℝ)⁻¹ by field_simp] at hcast
  have hav : (𝔼 h ∈ I.integers, F (h : ZMod m)) ≤
      (L : ℝ) * CubeSpec.intervalGowers (t + 1) I a ^ (2 ^ t : ℕ) := by
    exact (inv_mul_le_iff₀ hLreal).mp (hcast.trans hgroup)
  calc
    _ ≤ 𝔼 h ∈ I.integers, D * F (h : ZMod m) := Finset.expect_le_expect hpoint
    _ ≤ D * ((L : ℝ) * CubeSpec.intervalGowers (t + 1) I a ^ (2 ^ t : ℕ)) := by
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left hav (by dsimp [D]; positivity)
    _ = _ := by simp [normalizationLoss, D, L, Nat.cast_pow, mul_assoc, mul_left_comm]

private theorem degreeZeroConstant.{u,v} (D M : ℝ) (c : IntegerSequence)
    (hc : ControlledSpec.HasTestBounds.{u,v} 0 D M M c) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ n, c n = z := by
  obtain ⟨G, j, hj, X, d, B, F, _, _, _, _, hF, p, rfl⟩ := hc
  have hj' : j = 0 := by omega
  subst j
  exact ⟨F (QuotientGroup.mk (G.exp (p.coefficient 0))), hF _, fun n => by
    simp [ControlledSpec.orbit, FilteredNilmanifold.AdaptedPolynomial.eval,
      FilteredLieGroup.AdaptedPolynomial.eval]⟩

private theorem absorbConstants (L : ℝ) (hL : 0 < L) (K E : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A → L * InvSizeSpec.Q A K * InvSizeSpec.Q A E ≤ InvSizeSpec.Q A C := by
  obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt (Real.log L + 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max K E + (H + 1), fun A hA => ?_⟩
  unfold InvSizeSpec.Q InvSizeSpec.power
  rw [← Real.exp_log hL, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hbase : 1 ≤ A := by linarith
  have hK := pow_le_pow_right₀ hbase (le_max_left K E)
  have hE := pow_le_pow_right₀ hbase (le_max_right K E)
  have hH' := hH.le.trans (pow_le_pow_left₀ (by norm_num) hA H)
  have hp : 1 ≤ A ^ max K E := one_le_pow₀ hbase
  have hlarge : Real.log L + 2 ≤ A ^ H := hH'
  have hd : 0 ≤ A ^ H := by positivity
  rw [pow_add, pow_succ A H]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) hd,
    mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg (by positivity : 0 ≤ A ^ max K E) hd),
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (show (1 : ℝ) ≤ A ^ H from one_le_pow₀ hbase))]

theorem dualAverage.{u,v} : InvDualAverageSpec.statement.{u,v} := by
  intro t K ht
  obtain ⟨E, _, hdual⟩ := Dual.parameter (max 2 t - 1) (K + 1)
  let L := normalizationLoss t
  have hL : 1 ≤ L := one_le_normalizationLoss t
  obtain ⟨C, hC⟩ := absorbConstants (2 * L) (by positivity) K E
  refine ⟨C, ?_⟩
  intro A N hA hN
  let I : ShortInterval := ⟨0, N⟩
  change ∀ (a b : IntegerSequence) (c : ℤ → IntegerSequence), _
  intro a b c ha hb has _hbs hc hcorr
  change InvSizeSpec.precision A C ≤ CubeSpec.intervalGowers (t + 1) I a
  have hne : I.integers.Nonempty := by
    refine ⟨1, ?_⟩
    rw [initialIntegers]
    simp [show (1 : ℤ) ≤ (N : ℤ) by omega]
  let q := InvSizeSpec.Q A K
  let Q := InvSizeSpec.Q A E
  let ζ : ℝ := 1 / (2 * q)
  let U (h : ℤ) := CubeSpec.intervalGowers t I (fun n => a (n + h) * b n)
  have hq : 0 < q := Real.exp_pos _
  have hQ : 0 < Q := Real.exp_pos _
  have hz : 0 < ζ := by dsimp [ζ]; positivity
  have hq1 : 1 ≤ q := Real.one_le_exp (by unfold InvSizeSpec.power; positivity)
  have hz1 : ζ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hpower : A ^ K ≤ A ^ (K + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hQnext : q ≤ InvSizeSpec.Q A (K + 1) := Real.exp_le_exp.mpr hpower
  have hzinv : ζ⁻¹ ≤ Real.exp (A ^ (K + 1)) := by
    dsimp [ζ, q, InvSizeSpec.Q, InvSizeSpec.power]
    rw [one_div, inv_inv, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, pow_succ]
    apply Real.exp_le_exp.mpr
    have hp : 1 ≤ A ^ K := one_le_pow₀ (by linarith)
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hA)]
  let corr (h : ℤ) := ‖finiteAverage I.integers (fun n => a (n + h) * b n * c h n)‖
  have hpoint (h : ℤ) (hh : h ∈ I.integers) : corr h ≤ ζ + Q * U h := by
    by_cases ht1 : t = 1
    · obtain ⟨z, hz', he⟩ := degreeZeroConstant _ _ _ (by simpa [ht1] using hc h hh)
      have he' : c h = fun _ => z := funext he
      dsimp [corr, U]
      rw [he', finiteAverage, ← Finset.expect_mul, norm_mul, ht1, intervalOne I hne]
      refine (mul_le_of_le_one_right (norm_nonneg _) hz').trans ?_
      apply le_add_of_nonneg_of_le hz.le
      exact le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (by unfold InvSizeSpec.power; positivity))
    · have ht2 : 2 ≤ t := by omega
      obtain ⟨G, j, hj, X, d, B, F, hd, hM, hLip, htest⟩ := hc h hh
      have hc' : ControlledSpec.HasTestBounds.{u,v} (max 2 t - 1)
          (A ^ (K + 1)) (Real.exp (A ^ (K + 1))) (Real.exp (A ^ (K + 1))) (c h) :=
        ⟨G, j, by omega, X, d, B, F, hd.trans hpower,
          fun i j k => by
            obtain ⟨r, hr, hheight⟩ := hM i j k
            exact ⟨r, hr, hheight.trans hQnext⟩, hLip.trans hQnext, htest⟩
      have he := (hdual A ζ (c h) hA hz hz1 hzinv hc').2 I (fun n => a (n + h) * b n) hne
      rw [max_eq_right ht2, show t - 1 + 1 = t by omega, max_eq_right ht2] at he
      have hb' : finiteAverage I.integers (fun n => ‖a (n + h) * b n‖) ≤ 1 := by
        rw [finiteAverage, ← Finset.expect_const hne (1 : ℝ)]
        exact Finset.expect_le_expect fun n _ => by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (ha _)
      exact he.trans (add_le_add_left (mul_le_of_le_one_right hz.le hb') _)
  have hav : 1 / q ≤ ζ + Q * (𝔼 h ∈ I.integers, U h) := by
    have hh := Finset.expect_le_expect hpoint
    rw [Finset.expect_add_distrib, Finset.expect_const hne, ← Finset.mul_expect] at hh
    exact hcorr.trans hh
  have hlower : ζ / Q ≤ 𝔼 h ∈ I.integers, U h := by
    apply (div_le_iff₀ hQ).mpr
    have he : 1 / q = ζ + ζ := by dsimp [ζ]; ring
    rw [he] at hav
    linarith
  let p : ℕ := 2 ^ t
  let V := CubeSpec.intervalGowers (t + 1) I a
  have hV : 0 ≤ V := intervalGowers_nonneg _ (by omega) _ _
  have hJ : (ζ / Q) ^ p ≤ L * V ^ p :=
    ((pow_le_pow_left₀ (by positivity) hlower p).trans
      (expect_pow_le I.integers hne U (fun h _ => intervalGowers_nonneg t ht I _) p)).trans
      (intervalShiftAverage t N ht hN a b hb has)
  have hLV : ζ / Q ≤ L * V := by
    apply le_of_pow_le_pow_left₀ (n := p) (by dsimp [p]; positivity) (by positivity)
    rw [mul_pow]
    exact hJ.trans (mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ hL (show 1 ≤ p by dsimp [p]; exact Nat.one_le_pow _ _ (by decide)))
      (pow_nonneg hV _))
  have hfinal : 1 / (2 * L * q * Q) ≤ V := by
    have hLpos : 0 < L := by linarith
    calc
      _ = (ζ / Q) / L := by dsimp [ζ]; field_simp
      _ ≤ V := (div_le_iff₀ hLpos).mpr (by simpa [mul_comm] using hLV)
  exact (one_div_le_one_div_of_le (by positivity) (hC A hA)).trans hfinal

end
end LocalUniformity.InvDualAverage
