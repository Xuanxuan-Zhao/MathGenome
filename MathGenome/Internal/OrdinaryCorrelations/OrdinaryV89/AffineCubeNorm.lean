import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeNorm
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeTransfer
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeK
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace OrdinaryV89.AffineCubeNorm

open LocalUniformity (CubeVertex ShortInterval finiteAverage conjugate)
open LocalUniformity.CubeSpec AffineCubeNormSpec

noncomputable section

private theorem conjugateAt_add {s : ℕ} (ω : CubeVertex s) (z w : ℂ) :
    conjugateAt ω (z + w) = conjugateAt ω z + conjugateAt ω w := by
  by_cases h : Even ω.card <;> simp [conjugateAt, h, conjugate]

private theorem conjugateAt_mul {s : ℕ} (ω : CubeVertex s) (z w : ℂ) :
    conjugateAt ω (z * w) = conjugateAt ω z * conjugateAt ω w := by
  by_cases h : Even ω.card <;> simp [conjugateAt, h, conjugate]

private theorem norm_conjugateAt {s : ℕ} (ω : CubeVertex s) (z : ℂ) :
    ‖conjugateAt ω z‖ = ‖z‖ := by
  by_cases h : Even ω.card <;> simp [conjugateAt, h, conjugate]

/-- The norm laws use the same finite multilinear expansion for either cube set. -/
private theorem cubeSeminorm {G : Type*} [AddCommMonoid G] (s : ℕ)
    (S : Finset (G × (Fin s → G))) (N : (G → ℂ) → ℝ)
    (hN : ∀ f, 0 ≤ N f)
    (hpow : ∀ f, ‖finiteAverage S (fun c => cornerProduct (fun _ => f) c.1 c.2)‖ =
      N f ^ (2 ^ s : ℕ))
    (hmixed : ∀ f : CubeVertex s → G → ℂ,
      ‖finiteAverage S (fun c => cornerProduct f c.1 c.2)‖ ≤ ∏ ω, N (f ω))
    (hcont : Continuous N) : WordSeminormLaws N := by
  classical
  have hd : (2 ^ s : ℕ) ≠ 0 := by positivity
  have hnorm (a : ℂ) (f : G → ℂ) : N (a • f) = ‖a‖ * N f := by
    have hf := hN f
    have ha := hN (a • f)
    apply le_antisymm <;> apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd).mp
    all_goals
      rw [mul_pow, ← hpow (a • f), ← hpow f]
      have hscale :
          finiteAverage S (fun c => cornerProduct (fun _ => a • f) c.1 c.2) =
            (∏ ω : CubeVertex s, conjugateAt ω a) *
              finiteAverage S (fun c => cornerProduct (fun _ => f) c.1 c.2) := by
        simp only [finiteAverage, Finset.mul_expect, cornerProduct, Pi.smul_apply, smul_eq_mul,
          conjugateAt_mul, Finset.prod_mul_distrib]
      rw [hscale, norm_mul, norm_prod]
      simp [norm_conjugateAt]
  refine ⟨hN, ?_, hnorm, ?_, hcont⟩
  · simpa using hnorm 0 (0 : G → ℂ)
  · intro f g
    let choose (b : CubeVertex s → Bool) (ω : CubeVertex s) : G → ℂ :=
      if b ω then f else g
    have hprod (c : G × (Fin s → G)) :
        cornerProduct (fun _ => f + g) c.1 c.2 = ∑ b, cornerProduct (choose b) c.1 c.2 := by
      unfold cornerProduct
      rw [← Fintype.prod_sum (fun (ω : CubeVertex s) (b : Bool) =>
        conjugateAt ω ((if b then f else g) (position c.1 c.2 ω)))]
      apply Finset.prod_congr rfl
      intro ω _
      simp [conjugateAt_add]
    apply (pow_le_pow_iff_left₀ (hN _) (add_nonneg (hN _) (hN _)) hd).mp
    rw [← hpow]
    simp only [hprod, finiteAverage, Finset.expect_sum_comm]
    calc
      _ ≤ ∑ b, ‖finiteAverage S (fun c => cornerProduct (choose b) c.1 c.2)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ b, ∏ ω, N (choose b ω) := Finset.sum_le_sum fun b _ => hmixed (choose b)
      _ = _ := by
        rw [← Fintype.prod_sum (fun (_ : CubeVertex s) (b : Bool) => N (if b then f else g))]
        simp

private theorem continuous_cubeRoot {G : Type*} [AddCommMonoid G] (s : ℕ)
    (S : Finset (G × (Fin s → G))) :
    Continuous (fun f : G → ℂ =>
      (finiteAverage S (fun c => cornerProduct (fun _ => f) c.1 c.2)).re ^
        ((2 ^ s : ℝ)⁻¹)) := by
  apply (Real.continuous_rpow_const (by positivity)).comp
  apply Complex.continuous_re.comp
  simp only [finiteAverage, Finset.expect_eq_sum_div_card]
  refine (continuous_finsetSum _ fun c _ => ?_).div_const _
  refine continuous_finsetProd _ fun ω _ => ?_
  unfold conjugateAt
  split
  · exact continuous_apply _
  · exact Complex.continuous_conj.comp (continuous_apply _)

private theorem intervalCubeMean_congr {s : ℕ} (I : ShortInterval)
    {f g : CubeVertex s → ℤ → ℂ} (h : ∀ ω n, n ∈ I.integers → f ω n = g ω n) :
    intervalCubeMean I f = intervalCubeMean I g := by
  unfold intervalCubeMean finiteAverage
  apply Finset.expect_congr rfl
  intro c hc
  unfold cornerProduct
  exact Finset.prod_congr rfl fun ω _ => congrArg (conjugateAt ω)
    (h ω _ (LocalUniformity.Cube.mem_intervalCubes.mp hc ω))

theorem groupSeminorm : groupSeminormStatement := by
  intro G _ _ s hs
  apply cubeSeminorm s Finset.univ _ (fun f => Real.rpow_nonneg
    (AffineCubeCs.groupCube_power f hs).2.1 _) _ _ (continuous_cubeRoot s _)
  · intro f
    change ‖groupCubeMean (j := s) (fun _ => f)‖ = groupGowers s f ^ (2 ^ s : ℕ)
    have hg : 0 ≤ groupGowers s f := Real.rpow_nonneg (AffineCubeCs.groupCube_power f hs).2.1 _
    have he := congrArg norm (AffineCubeCs.groupCube_power f hs).2.2
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hg _)]
      using he
  · exact fun f => AffineCubeCs.norm_groupCubeMean_le f hs

theorem intervalSeminorm : intervalSeminormStatement := by
  intro s I hs
  refine ⟨?_, fun f g h => ?_⟩
  · apply cubeSeminorm s (intervalCubes s I) _ (fun f => Real.rpow_nonneg
      (AffineCubeCs.intervalCube_power I f hs).2.1 _) _ _ (continuous_cubeRoot s _)
    · intro f
      change ‖intervalCubeMean (j := s) I (fun _ => f)‖ = intervalGowers s I f ^ (2 ^ s : ℕ)
      have hg : 0 ≤ intervalGowers s I f := Real.rpow_nonneg (AffineCubeCs.intervalCube_power I f hs).2.1 _
      have he := congrArg norm (AffineCubeCs.intervalCube_power I f hs).2.2
      simpa only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hg _)]
        using he
    · exact fun f => AffineCubeCs.norm_intervalCubeMean_le I f hs
  · unfold intervalGowers
    rw [intervalCubeMean_congr I (fun _ => h)]

open LocalUniformity.CubeK (faceProduct)
open private faceProduct_cons faceProduct_zero from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeK
open private interval_cast_inj cyclicExtend_apply from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private theorem faceProduct_zeroSteps {G : Type*} [AddCommGroup G] (r : ℕ)
    (f : G → ℂ) (x : G) :
    ‖faceProduct f (0 : Fin r → G) x‖ = ‖f x‖ ^ (2 ^ r : ℕ) := by
  simp [faceProduct, LocalUniformity.CubeKSpec.faceProduct, cornerProduct, position, norm_prod, norm_conjugateAt]

theorem groupDefinite : groupDefiniteStatement := by
  intro G _ _ s hs f
  constructor
  · intro h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    have hr : 1 ≤ r := by omega
    have hzero := (LocalUniformity.CubeK.parallelFaceSquare r hr f).trans
      (show groupGowers (r + 1) f ^ (2 ^ (r + 1) : ℕ) = 0 by rw [h, zero_pow (by positivity)])
    change (𝔼 d : Fin r → G, ‖𝔼 x, faceProduct f d x‖ ^ 2) = 0 at hzero
    have havg0 := congrFun ((Fintype.expect_eq_zero_iff_of_nonneg
      (f := fun d : Fin r → G => ‖𝔼 x, faceProduct f d x‖ ^ 2) (fun d => sq_nonneg _)).mp
      hzero) 0
    have havg : (𝔼 x, faceProduct f (0 : Fin r → G) x) = 0 := by
      simpa using havg0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have hface (x : G) : faceProduct f (0 : Fin (k + 1) → G) x =
        ((‖f x‖ ^ (2 ^ k : ℕ)) ^ 2 : ℝ) := by
      rw [show (0 : Fin (k + 1) → G) = Fin.cons 0 (0 : Fin k → G) by
        funext i; exact Fin.cases rfl (fun _ => rfl) i]
      rw [faceProduct_cons, add_zero, conjugate, Complex.star_def, Complex.mul_conj',
        faceProduct_zeroSteps]
      simp
    have havgReal : (𝔼 x, (‖f x‖ ^ (2 ^ k : ℕ)) ^ 2) = 0 := by
      have hre := congrArg Complex.re havg
      simp only [hface, Fintype.expect_eq_sum_div_card, ← Complex.ofReal_sum,
        ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re, Complex.zero_re] at hre
      simpa only [Fintype.expect_eq_sum_div_card] using hre
    have hall := (Fintype.expect_eq_zero_iff_of_nonneg
      (f := fun x => (‖f x‖ ^ (2 ^ k : ℕ)) ^ 2) (fun x => sq_nonneg _)).mp havgReal
    funext x
    have hx := congrFun hall x
    simpa [pow_eq_zero_iff (show (2 ^ k : ℕ) ≠ 0 by positivity)] using hx
  · rintro rfl
    exact (groupSeminorm (show 0 < s by omega)).2.1

theorem intervalDefinite : intervalDefiniteStatement := by
  intro s I hI hs f
  have hp : 0 < s := by omega
  constructor
  · intro hz n hn
    let M := 2 * I.integers.card + 1
    have hM : 2 * I.integers.card < M := by dsimp [M]; omega
    have : NeZero M := ⟨by dsimp [M]; omega⟩
    have ht := AffineCubeTransfer.intervalGowersTransfer I f hp hM
    rw [hz, mul_zero] at ht
    have h := (groupDefinite hs _).mp ht
    simpa only [cyclicExtend_apply (interval_cast_inj I hM) hn, Pi.zero_apply] using
      congrFun h (n : ZMod M)
  · intro h
    exact ((intervalSeminorm I hp).2 f 0 h).trans (intervalSeminorm I hp).1.2.1

theorem intervalUnitPhase : intervalUnitPhaseStatement := by
  intro s I f c hs hc
  change intervalGowers s I (c • f) = intervalGowers s I f
  rw [(intervalSeminorm I hs).1.2.2.1, hc, one_mul]

private theorem cornerProduct_mul {G : Type*} [AddCommMonoid G] {s : ℕ}
    (f g : G → ℂ) (x : G) (h : Fin s → G) :
    cornerProduct (fun _ n => f n * g n) x h =
      cornerProduct (fun _ => f) x h * cornerProduct (fun _ => g) x h := by
  simp only [cornerProduct, conjugateAt_mul, Finset.prod_mul_distrib]

private theorem parityFace_const (r : ℕ) (h : Fin (r + 1) → ℤ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, faceProduct (fun n => (-1 : ℂ) ^ n) h x = z := by
  induction r with
  | zero =>
    refine ⟨(-1 : ℂ) ^ h 0, by simp [norm_zpow], fun x => ?_⟩
    rw [← Fin.cons_self_tail h, faceProduct_cons, faceProduct_zero, faceProduct_zero]
    have hreal (n : ℤ) : conjugate ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
      change (starRingEnd ℂ) ((-1 : ℂ) ^ n) = _
      simp
    rw [hreal, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← mul_assoc, ← mul_zpow]
    norm_num
  | succ r ih =>
    obtain ⟨z, hz, hf⟩ := ih (Fin.tail h)
    refine ⟨1, norm_one, fun x => ?_⟩
    conv_lhs => rw [← Fin.cons_self_tail h, faceProduct_cons]
    rw [hf, hf, conjugate, Complex.star_def, Complex.mul_conj', hz]
    norm_num

theorem parityCube : parityCubeStatement := by
  intro s hs f x h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [cornerProduct_mul]
  change faceProduct (fun n => (-1 : ℂ) ^ n) h x * _ = _
  have hface : faceProduct (fun n => (-1 : ℂ) ^ n) h x = 1 := by
    obtain ⟨w, hw, htail⟩ := parityFace_const k (Fin.tail h)
    conv_lhs => rw [← Fin.cons_self_tail h, faceProduct_cons]
    rw [htail, htail, conjugate, Complex.star_def, Complex.mul_conj', hw]
    norm_num
  rw [hface, one_mul]

theorem intervalParity : intervalParityStatement := by
  intro s I f hs
  unfold intervalGowers intervalCubeMean
  simp only [parityCube hs]

theorem intervalCornerBound : intervalCornerBoundStatement := by
  classical
  intro s I f hs hf
  let g (ω : CubeVertex s) (n : ℤ) := conjugateAt ω (f ω n)
  have hg : g ∅ = f ∅ := by funext n; simp [g, conjugateAt]
  have hmean : intervalCubeMean I g =
      finiteAverage (intervalCubes s I) (fun c =>
        ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω)) := by
    have h (ω : CubeVertex s) (z : ℂ) : conjugateAt ω (conjugateAt ω z) = z := by
      by_cases hw : Even ω.card <;> simp [conjugateAt, conjugate, hw]
    simp [intervalCubeMean, cornerProduct, g, h]
  have hprod : ∏ ω ∈ Finset.univ.erase (∅ : CubeVertex s), intervalGowers s I (g ω) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun ω _ => (intervalSeminorm I hs).1.1 _) (fun ω hω => ?_)
    exact (AffineCubeCs.intervalGowers_bounds I (g ω) hs (fun n hn =>
      (norm_conjugateAt ω _).trans_le (hf ω (Finset.mem_erase.mp hω).1 n hn))).2
  rw [← hmean]
  calc
    _ ≤ ∏ ω, intervalGowers s I (g ω) := AffineCubeCs.norm_intervalCubeMean_le I g hs
    _ = (∏ ω ∈ Finset.univ.erase (∅ : CubeVertex s), intervalGowers s I (g ω)) *
        intervalGowers s I (g ∅) := (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
    _ ≤ intervalGowers s I (g ∅) := mul_le_of_le_one_left ((intervalSeminorm I hs).1.1 _) hprod
    _ = _ := by rw [hg]

theorem groupFirstOrder : groupFirstOrderStatement := LocalUniformity.CubeK.gowersOne

private def endpoints : (ℤ × (Fin 1 → ℤ)) ≃ (ℤ × ℤ) where
  toFun c := (c.1, c.1 + c.2 0)
  invFun p := (p.1, fun _ => p.2 - p.1)
  left_inv := by
    intro ⟨x, h⟩
    refine Prod.ext rfl (funext fun i => ?_)
    change x + h 0 - x = h i
    rw [Subsingleton.elim i 0]
    omega
  right_inv := by intro ⟨x, y⟩; exact Prod.ext rfl (by dsimp; abel)

theorem intervalFirstOrder : intervalFirstOrderStatement := by
  classical
  intro I f
  have hvertices (ω : CubeVertex 1) : ω = ∅ ∨ ω = {0} := by
    by_cases h : (0 : Fin 1) ∈ ω
    · right
      ext i
      simpa [Subsingleton.elim i (0 : Fin 1)] using h
    · left
      exact Finset.eq_empty_iff_forall_notMem.mpr fun i => by simpa [Subsingleton.elim i (0 : Fin 1)]
  have hm : intervalCubeMean I (j := 1) (fun _ => f) =
      (↑(‖finiteAverage I.integers f‖ ^ 2) : ℂ) := by
    change (𝔼 c ∈ intervalCubes 1 I, faceProduct f c.2 c.1) = _
    calc
      _ = 𝔼 p ∈ I.integers ×ˢ I.integers, f p.1 * conjugate (f p.2) := by
        apply Finset.expect_equiv endpoints
        · intro c
          rw [LocalUniformity.Cube.mem_intervalCubes, Finset.mem_product]
          change (∀ ω, position c.1 c.2 ω ∈ I.integers) ↔
            c.1 ∈ I.integers ∧ c.1 + c.2 0 ∈ I.integers
          constructor
          · intro h
            exact ⟨by simpa [position] using h ∅, by simpa [position] using h {0}⟩
          · intro h ω
            rcases hvertices ω with rfl | rfl
            · simpa [position] using h.1
            · simpa [position] using h.2
        · intro c _
          have h : c.2 = Fin.cons (c.2 0) (Fin.tail c.2) := (Fin.cons_self_tail _).symm
          conv_lhs => rw [h, faceProduct_cons, faceProduct_zero, faceProduct_zero]
          rfl
      _ = _ := by
        rw [Finset.expect_product]
        change (𝔼 x ∈ I.integers, 𝔼 y ∈ I.integers, f x * conjugate (f y)) = _
        rw [← Finset.expect_mul_expect]
        have hc : (𝔼 n ∈ I.integers, conjugate (f n)) =
            conjugate (𝔼 n ∈ I.integers, f n) := by
          simp only [Finset.expect_eq_sum_div_card, conjugate, star_div₀, star_sum, star_natCast]
        rw [hc, conjugate, Complex.star_def, Complex.mul_conj']
        simp only [finiteAverage, Complex.ofReal_pow]
  unfold intervalGowers
  rw [hm, Complex.ofReal_re, pow_one]
  exact Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)

private theorem exists_zero_average {A : Type*} (S : Finset A) (hS : 1 < S.card) :
    ∃ f : A → ℂ, (∃ x ∈ S, f x ≠ 0) ∧ finiteAverage S f = 0 := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hS
  let f (z : A) := (if z = x then (1 : ℂ) else 0) - (if z = y then 1 else 0)
  refine ⟨f, ⟨x, hx, by simp [f, hxy]⟩, ?_⟩
  simp [finiteAverage, Finset.expect_eq_sum_div_card, f, Finset.sum_sub_distrib, hx, hy]

theorem groupFirstOrderDegenerate : groupFirstOrderDegenerateStatement := by
  intro G _ _ hG
  obtain ⟨f, ⟨x, _, hx⟩, hf⟩ := exists_zero_average (Finset.univ : Finset G) (by simpa using hG)
  exact ⟨f, fun h => hx (congrFun h x), by rw [groupFirstOrder, hf, norm_zero]⟩

theorem intervalFirstOrderDegenerate : intervalFirstOrderDegenerateStatement := by
  intro I hI
  obtain ⟨f, h, hf⟩ := exists_zero_average I.integers hI
  exact ⟨f, h, by rw [intervalFirstOrder, hf, norm_zero]⟩

end

end OrdinaryV89.AffineCubeNorm
