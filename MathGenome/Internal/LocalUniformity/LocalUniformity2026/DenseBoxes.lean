import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.DenseBoxes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators

namespace LocalUniformity.DenseBoxes

noncomputable section

open DenseBoxesSpec

private theorem mem_sample {N : ℕ} {n : ℤ} :
    n ∈ (sample N).integers ↔ 0 < n ∧ n ≤ (N : ℤ) := by
  simp [sample, ShortInterval.integers]

private theorem card_sample (N : ℕ) : (sample N).integers.card = N := by
  simp [sample, ShortInterval.integers, Int.card_Ioc]

private theorem mem_progression {N q r : ℕ} (hq : 0 < q) {m : ℤ} :
    m ∈ (progression N q r).integers ↔
      (r : ℤ) + (q : ℤ) * m ∈ (sample N).integers := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [ShortInterval.integers, Finset.mem_Ioc, Int.floor_lt, Int.le_floor, mem_sample]
  change (-(r : ℝ) / q < (m : ℝ) ∧
    (m : ℝ) ≤ -(r : ℝ) / q + (N : ℝ) / q) ↔ _
  rw [← add_div, div_lt_iff₀ hq', le_div_iff₀ hq']
  have lower : (0 : ℤ) < (r : ℤ) + (q : ℤ) * m ↔
      (0 : ℝ) < (r : ℝ) + (q : ℝ) * (m : ℝ) := by exact_mod_cast Iff.rfl
  have upper : (r : ℤ) + (q : ℤ) * m ≤ (N : ℤ) ↔
      (r : ℝ) + (q : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Iff.rfl
  rw [lower, upper, mul_comm (m : ℝ)]
  constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩

open Classical in
private theorem truncate_apply (N : ℕ) (f : IntegerSequence) (n : ℤ) :
    truncate N f n = if n ∈ (sample N).integers then f n else 0 := rfl

private def residueEquiv (q : ℕ) (hq : 0 < q) : (Fin q × ℤ) ≃ ℤ where
  toFun a := (a.1.val : ℤ) + (q : ℤ) * a.2
  invFun n := (⟨(n % (q : ℤ)).toNat, by
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    have hm := Int.emod_lt_of_pos n hq'
    have hm₀ := Int.emod_nonneg n hq'.ne'
    omega⟩, n / (q : ℤ))
  left_inv := by
    rintro ⟨r, m⟩
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    have hr : (r.val : ℤ) < q := by exact_mod_cast r.isLt
    have hdiv := Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r.val) hr
    have hmod := Int.emod_eq_of_lt (Int.natCast_nonneg r.val) hr
    apply Prod.ext
    · apply Fin.ext
      change (((r.val : ℤ) + (q : ℤ) * m) % (q : ℤ)).toNat = r.val
      rw [Int.add_mul_emod_self_left, hmod, Int.toNat_natCast]
    · change ((r.val : ℤ) + (q : ℤ) * m) / (q : ℤ) = m
      rw [Int.add_mul_ediv_left _ _ hq'.ne', hdiv, zero_add]
  right_inv n := by
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    change (((n % (q : ℤ)).toNat : ℕ) : ℤ) + (q : ℤ) * (n / (q : ℤ)) = n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n hq'.ne'), Int.emod_add_mul_ediv]

private def residueEmbedding {α : Type*} (q : ℕ) (hq : 0 < q) :
    (Σ _ : Fin q, ℤ × α) ↪ (ℤ × α) where
  toFun a := (residueEquiv q hq (a.1, a.2.1), a.2.2)
  inj' := by
    rintro ⟨r, m, u⟩ ⟨r', m', u'⟩ h
    have h₁ := (residueEquiv q hq).injective (congrArg Prod.fst h)
    have h₂ : u = u' := congrArg Prod.snd h
    have hr : r = r' := congrArg Prod.fst h₁
    have hm : m = m' := congrArg Prod.snd h₁
    subst r'; subst m'; subst u'; rfl

private theorem line_position (q : ℕ) (r n : ℤ) {s : ℕ}
    (u : Fin s → ℤ) (ω : CubeVertex s) :
    CubeSpec.position (r + (q : ℤ) * n) (fun i => (q : ℤ) * u i) ω =
      r + (q : ℤ) * CubeSpec.position n u ω := by
  unfold CubeSpec.position
  rw [mul_add, add_assoc, Finset.mul_sum]

private theorem cornerProduct_zero {s : ℕ} (g : IntegerSequence) (n : ℤ)
    (u : Fin s → ℤ) (ω : CubeVertex s) (h : g (CubeSpec.position n u ω) = 0) :
    CubeSpec.cornerProduct (fun _ => g) n u = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ ω)
  simp [CubeSpec.conjugateAt, h, conjugate]

/-- Exact residue decomposition, before introducing any density losses. -/
theorem lineCube_eq_sum_progressions (s N q : ℕ) (hq : 0 < q) (f : IntegerSequence) :
    lineCube s q (truncate N f) =
      ∑ r : Fin q, ∑ a ∈ CubeSpec.intervalCubes s (progression N q r.val),
        CubeSpec.cornerProduct (fun _ m => f ((r.val : ℤ) + (q : ℤ) * m)) a.1 a.2 := by
  classical
  let A := Finset.univ.sigma (fun r : Fin q => CubeSpec.intervalCubes s (progression N q r.val))
  let e := residueEmbedding (α := Fin s → ℤ) q hq
  unfold lineCube
  rw [finsum_eq_sum_of_support_subset _ (s := A.map e)]
  · rw [Finset.sum_map]
    dsimp only [A]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.prod_congr rfl
    intro ω _
    have hω := (Cube.mem_intervalCubes.mp ha) ω
    have hp := mem_progression hq |>.mp hω
    change CubeSpec.conjugateAt ω
        (truncate N f (CubeSpec.position ((r.val : ℤ) + (q : ℤ) * a.1)
          (fun i => (q : ℤ) * a.2 i) ω)) = _
    rw [line_position, truncate_apply, ite_eq_left hp]
  · rintro ⟨n, u⟩ hn
    let a := (residueEquiv q hq).symm n
    have he : (a.1.val : ℤ) + (q : ℤ) * a.2 = n :=
      (residueEquiv q hq).apply_symm_apply n
    refine Finset.mem_map.mpr ⟨⟨a.1, a.2, u⟩, ?_, Prod.ext he rfl⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Cube.mem_intervalCubes.mpr ?_⟩
    intro ω
    apply (mem_progression hq).mpr
    by_contra h
    apply hn
    apply cornerProduct_zero _ _ _ ω
    rw [← he, line_position, truncate_apply, ite_eq_right h]

/-- Partition a finite sample into progression-index intervals. -/
theorem sum_eq_sum_progressions (N q : ℕ) (hq : 0 < q) (F : IntegerSequence) :
    ∑ n ∈ (sample N).integers, F n =
      ∑ r : Fin q, ∑ m ∈ (progression N q r.val).integers,
        F ((r.val : ℤ) + (q : ℤ) * m) := by
  classical
  let A := Finset.univ.sigma (fun r : Fin q => (progression N q r.val).integers)
  let e : (Σ _ : Fin q, ℤ) ↪ ℤ :=
    (Equiv.sigmaEquivProd (Fin q) ℤ).trans (residueEquiv q hq) |>.toEmbedding
  have heq : (sample N).integers = A.map e := by
    ext n
    constructor
    · intro hn
      let c := (residueEquiv q hq).symm n
      have he : (c.1.val : ℤ) + (q : ℤ) * c.2 = n :=
        (residueEquiv q hq).apply_symm_apply n
      refine Finset.mem_map.mpr ⟨⟨c.1,c.2⟩, ?_, he⟩
      apply Finset.mem_sigma.mpr
      exact ⟨Finset.mem_univ _, (mem_progression hq).mpr (he ▸ hn)⟩
    · rintro hn
      obtain ⟨⟨r,m⟩, hm, rfl⟩ := Finset.mem_map.mp hn
      exact (mem_progression hq).mp (Finset.mem_sigma.mp hm).2
  conv_lhs => rw [heq, Finset.sum_map]; dsimp only [A]; rw [Finset.sum_sigma]
  rfl

private theorem card_progression_lower (N q r : ℕ) (hq : 0 < q) :
    (N : ℝ) / q - 1 ≤ ((progression N q r).integers.card : ℝ) := by
  let I := progression N q r
  have hL : 0 ≤ I.length := by
    change 0 ≤ (N : ℝ) / q
    positivity
  have hc : ((I.integers.card : ℕ) : ℤ) = ⌊I.v + I.length⌋ - ⌊I.v⌋ :=
    Int.card_Ioc_of_le _ _ (Int.floor_mono (by linarith))
  have hc' : (I.integers.card : ℝ) =
      (⌊I.v + I.length⌋ : ℝ) - (⌊I.v⌋ : ℝ) := by exact_mod_cast hc
  change I.length - 1 ≤ (I.integers.card : ℝ)
  rw [hc']
  linarith [Int.floor_le I.v, Int.lt_floor_add_one (I.v + I.length)]

private theorem card_sum_progressions (N q : ℕ) (hq : 0 < q) :
    ∑ r : Fin q, ((progression N q r.val).integers.card : ℝ) = N := by
  have h := sum_eq_sum_progressions N q hq (fun _ => 1)
  have hr := congrArg Complex.re h
  simpa [card_sample, Complex.re_sum] using hr.symm

private theorem mean_re_cube (s : ℕ) (I : ShortInterval) (b : IntegerSequence) (hs : 0 < s) :
    (CubeSpec.intervalCubeMean (j := s) I (fun _ => b)).re =
      CubeSpec.intervalGowers s I b ^ (2 ^ s : ℕ) := by
  have hn := (Box.intervalCube_nonneg I b hs).2
  unfold CubeSpec.intervalGowers
  rw [← Real.rpow_mul_natCast hn, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity),
    Real.rpow_one]

private theorem sum_re_cube (s : ℕ) (I : ShortInterval) (b : IntegerSequence) (hs : 0 < s) :
    (∑ a ∈ CubeSpec.intervalCubes s I, CubeSpec.cornerProduct (fun _ => b) a.1 a.2).re =
      ((CubeSpec.intervalCubes s I).card : ℝ) * CubeSpec.intervalGowers s I b ^ (2 ^ s : ℕ) := by
  rw [← mean_re_cube s I b hs]
  simp only [CubeSpec.intervalCubeMean, finiteAverage, ← Complex.reCLM_apply]
  rw [← nsmul_eq_mul, ← map_nsmul, Finset.card_smul_expect]

theorem lineCube_real_nonneg (s N q : ℕ) (hs : 0 < s) (hq : 0 < q)
    (f : IntegerSequence) :
    (lineCube s q (truncate N f)).im = 0 ∧ 0 ≤ (lineCube s q (truncate N f)).re := by
  classical
  let I (r : Fin q) := progression N q r.val
  let b (r : Fin q) (m : ℤ) := f ((r.val : ℤ) + (q : ℤ) * m)
  have hmean (r : Fin q) :
      ∑ a ∈ CubeSpec.intervalCubes s (I r), CubeSpec.cornerProduct (fun _ => b r) a.1 a.2 =
        ((CubeSpec.intervalCubes s (I r)).card : ℂ) *
          CubeSpec.intervalCubeMean (j := s) (I r) (fun _ => b r) := by
    rw [← nsmul_eq_mul]
    exact (Finset.card_smul_expect _ _).symm
  rw [lineCube_eq_sum_progressions s N q hq f]
  change (∑ r : Fin q, ∑ a ∈ CubeSpec.intervalCubes s (I r),
    CubeSpec.cornerProduct (fun _ => b r) a.1 a.2).im = 0 ∧
    0 ≤ (∑ r : Fin q, ∑ a ∈ CubeSpec.intervalCubes s (I r),
      CubeSpec.cornerProduct (fun _ => b r) a.1 a.2).re
  simp_rw [hmean, Complex.im_sum, Complex.re_sum, ← Complex.ofReal_natCast,
    Complex.im_ofReal_mul, Complex.re_ofReal_mul]
  constructor
  · exact Finset.sum_eq_zero fun r _ => by rw [(Box.intervalCube_nonneg (I r) (b r) hs).1, mul_zero]
  · exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (Nat.cast_nonneg _) (Box.intervalCube_nonneg (I r) (b r) hs).2


/-- A finite version of the weighted lower bound. The precision and the coefficient in
the dual estimate are kept explicit so the same bound can be used at a moving threshold. -/
theorem lineCube_lower_of_dual
    (N s : ℕ) (hN : 0 < N) (hs : 0 < s) (P ζ K δ : ℝ)
    (hP : 0 < P) (hH : 4 ≤ (N : ℝ) / P) (hζ : 0 ≤ ζ) (hK : 0 < K) (hδ : ζ ≤ δ)
    (primes : Finset ℕ) (ν : ℕ → ℝ) (hν : QuantSpec.PrimeBandLaw P primes ν)
    (f : IntegerSequence) (B : ℕ → IntegerSequence)
    (hf : ∀ n ∈ (sample N).integers, ‖f n‖ ≤ 1)
    (hdual : ∀ q ∈ primes, ∀ r : Fin q, ∃ A : IntegerSequence,
      DualSpec.IntegerCountEstimate s ζ K A ∧
      ∀ m ∈ (progression N q r.val).integers, B q ((r.val : ℤ) + (q : ℤ) * m) = A m)
    (hcorr : δ ≤ ‖finiteAverage (sample N).integers
      (fun n => f n * weightedAverage primes ν (fun q => B q n))‖) :
    (N : ℝ) * ((N : ℝ) / P) ^ s / (4 ^ s * (s + 1 : ℝ) ^ (s + 1)) *
      ((δ - ζ) / K) ^ (2 ^ s : ℕ) ≤
      weightedAverage primes ν (fun q => (lineCube s q (truncate N f)).re) := by
  classical
  let b (a : Σ q : ℕ, Fin q) : IntegerSequence :=
    fun m => f ((a.2.val : ℤ) + (a.1 : ℤ) * m)
  let I (a : Σ q : ℕ, Fin q) := progression N a.1 a.2.val
  let S := primes.sigma (fun q => (Finset.univ : Finset (Fin q)))
  let W (a : Σ q : ℕ, Fin q) : ℝ := ν a.1 * ((I a).integers.card : ℝ) / N
  let G (a : Σ q : ℕ, Fin q) := CubeSpec.intervalGowers s (I a) (b a)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq (q : ℕ) (hqmem : q ∈ primes) : 0 < q := (hν.2 q hqmem).1.pos
  have hcard (a : Σ q : ℕ, Fin q) (ha : a ∈ S) :
      (N : ℝ) / P / 4 ≤ ((I a).integers.card : ℝ) := by
    have hm := (Finset.mem_sigma.mp ha).1
    have hq' : (0 : ℝ) < a.1 := by exact_mod_cast hq a.1 hm
    have h := card_progression_lower N a.1 a.2.val (hq a.1 hm)
    have hd : (N : ℝ) / (2 * P) ≤ (N : ℝ) / a.1 :=
      div_le_div_of_nonneg_left hN'.le hq' (hν.2 a.1 hm).2.2.1
    have he : (N : ℝ) / (2 * P) = (N : ℝ) / P / 2 := by ring
    rw [he] at hd
    change (N : ℝ) / P / 4 ≤ ((progression N a.1 a.2.val).integers.card : ℝ)
    linarith
  have hcardpos (a : Σ q : ℕ, Fin q) (ha : a ∈ S) : 0 < (I a).integers.card := by
    have : (0 : ℝ) < ((I a).integers.card : ℝ) := by linarith [hcard a ha]
    exact_mod_cast this
  have hW (a) (ha : a ∈ S) : 0 ≤ W a :=
    div_nonneg (mul_nonneg (hν.1.1 a.1 (Finset.mem_sigma.mp ha).1) (by positivity)) hN'.le
  have hWsum : ∑ a ∈ S, W a = 1 := by
    simp only [S, W, Finset.sum_sigma, ← Finset.sum_div, ← Finset.mul_sum]
    simp only [I]
    have hc : (∑ q ∈ primes, ν q * ∑ r : Fin q, ((progression N q r.val).integers.card : ℝ)) =
        ∑ q ∈ primes, ν q * (N : ℝ) := by
      exact Finset.sum_congr rfl fun q hqm => by rw [card_sum_progressions N q (hq q hqm)]
    rw [hc, ← Finset.sum_mul, hν.1.2, one_mul, div_self hN'.ne']
  have hG (a : Σ q : ℕ, Fin q) : 0 ≤ G a :=
    Real.rpow_nonneg (Box.intervalCube_nonneg (I a) (b a) hs).2 _
  let L (a : Σ q : ℕ, Fin q) :=
    finiteAverage (I a).integers
      (fun m => b a m * B a.1 ((a.2.val : ℤ) + (a.1 : ℤ) * m))
  have hL (a) (ha : a ∈ S) : ‖L a‖ ≤ ζ + K * G a := by
    obtain ⟨A, hA, hsample⟩ := hdual _ (Finset.mem_sigma.mp ha).1 a.2
    have hne := Finset.card_pos.mp (hcardpos a ha)
    have heq : L a = finiteAverage (I a).integers (fun m => b a m * A m) := by
      unfold L finiteAverage
      apply Finset.expect_congr rfl
      intro m hm
      rw [hsample m hm]
    rw [heq]
    refine (hA (I a) (b a) hne).trans (add_le_add_left ?_ _)
    calc
      ζ * finiteAverage (I a).integers (fun m => ‖b a m‖) ≤ ζ * 1 := by
        apply mul_le_mul_of_nonneg_left _ hζ
        refine Finset.expect_le hne fun m hm => hf _ ?_
        exact (mem_progression (hq _ (Finset.mem_sigma.mp ha).1)).mp hm
      _ = ζ := mul_one _
  have hCorrelation :
      finiteAverage (sample N).integers
        (fun n => f n * weightedAverage primes ν (fun q => B q n)) =
      ∑ a ∈ S, (W a : ℂ) * L a := by
    simp only [finiteAverage, Finset.expect_eq_sum_div_card, card_sample, weightedAverage,
      Complex.real_smul, Finset.mul_sum, S, W, L, Finset.sum_sigma,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hqm => ?_
    conv_lhs => rw [sum_eq_sum_progressions N q (hq q hqm)]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [I, b]
    have hcard' : ((progression N q r.val).integers.card : ℂ) ≠ 0 := by
      exact_mod_cast (hcardpos ⟨q,r⟩ (Finset.mem_sigma.mpr ⟨hqm, Finset.mem_univ _⟩)).ne'
    -- Move the scalar weights out of the residue sum and cancel its size.
    rw [show (∑ m ∈ (progression N q r.val).integers,
        f ((r.val : ℤ) + (q : ℤ) * m) *
          ((ν q : ℂ) * B q ((r.val : ℤ) + (q : ℤ) * m))) =
        (ν q : ℂ) * ∑ m ∈ (progression N q r.val).integers,
          f ((r.val : ℤ) + (q : ℤ) * m) * B q ((r.val : ℤ) + (q : ℤ) * m) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring]
    field_simp
  have havg : (δ - ζ) / K ≤ ∑ a ∈ S, W a * G a := by
    rw [div_le_iff₀ hK]
    have main := calc
      δ ≤ ‖∑ a ∈ S, (W a : ℂ) * L a‖ := hCorrelation ▸ hcorr
      _ ≤ ∑ a ∈ S, ‖(W a : ℂ) * L a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ S, W a * (ζ + K * G a) := by
        apply Finset.sum_le_sum
        intro a ha
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW a ha)]
        exact mul_le_mul_of_nonneg_left (hL a ha) (hW a ha)
      _ = ζ + K * ∑ a ∈ S, W a * G a := by
        simp_rw [mul_add, mul_left_comm _ K]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hWsum, one_mul]
    linarith
  have hj := (convexOn_pow (𝕜 := ℝ) (2 ^ s : ℕ)).map_sum_le hW hWsum
    (fun a _ => Set.mem_Ici.mpr (hG a))
  have hpower := (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hδ) hK.le) havg (2 ^ s : ℕ)).trans hj
  let C : ℝ := (N : ℝ) * ((N : ℝ) / P) ^ s / (4 ^ s * (s + 1 : ℝ) ^ (s + 1))
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ = C * ((δ - ζ) / K) ^ (2 ^ s : ℕ) := rfl
    _ ≤ C * ∑ a ∈ S, W a * G a ^ (2 ^ s : ℕ) := mul_le_mul_of_nonneg_left hpower hC
    _ ≤ ∑ a ∈ S, ν a.1 * (((CubeSpec.intervalCubes s (I a)).card : ℝ) * G a ^ (2 ^ s : ℕ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      have hcount : ((I a).integers.card : ℝ) ^ (s + 1) ≤
          (s + 1 : ℝ) ^ (s + 1) * ((CubeSpec.intervalCubes s (I a)).card : ℝ) := by
        exact_mod_cast (Cube.intervalCube_count s (I a) (hcardpos a ha)).1
      have hp := pow_le_pow_left₀ (show 0 ≤ (N : ℝ) / P / 4 by positivity) (hcard a ha) s
      have hb : (((N : ℝ) / P / 4) ^ s / (s + 1 : ℝ) ^ (s + 1)) *
          ((I a).integers.card : ℝ) ≤ ((CubeSpec.intervalCubes s (I a)).card : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        calc
          _ ≤ ((I a).integers.card : ℝ) ^ s * ((I a).integers.card : ℝ) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
          _ = ((I a).integers.card : ℝ) ^ (s + 1) := (pow_succ _ _).symm
          _ ≤ _ := hcount.trans_eq (mul_comm _ _)
      simp_rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hG a) _)
      have hνa := hν.1.1 a.1 (Finset.mem_sigma.mp ha).1
      have he : C * W a = ν a.1 * ((((N : ℝ) / P / 4) ^ s /
          (s + 1 : ℝ) ^ (s + 1)) * ((I a).integers.card : ℝ)) := by
        simp only [C, W, div_pow]
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left hb hνa
    _ = _ := by
      simp only [S, Finset.sum_sigma, I, G, b, ← sum_re_cube s _ _ hs, ← Finset.mul_sum,
        ← Complex.re_sum, weightedAverage, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro q hqm
      rw [lineCube_eq_sum_progressions s N q (hq q hqm)]

open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

private theorem sample_length_eventually {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    {N : ι → ℕ} {j : ℕ} (hj : 1 ≤ j)
    (hg : QuantSpec.GrowthRegime l t h P) {c : ℝ} (hc : 0 < c)
    (hN : ∀ᶠ i in l, c * (h i * P i ^ j) ≤ (N i : ℝ)) :
    ∀ᶠ i in l, 0 < N i ∧ 4 ≤ (N i : ℝ) / P i := by
  filter_upwards [hg.2.1, log_h_ge_rpow hg 1,
    hg.1.eventually_ge_atTop (Real.log (4 / c)), hN] with i hsc hlog ht hn
  have hP : 0 < P i := by linarith [hsc.2]
  have hh : 4 / c ≤ h i := by
    rw [Real.rpow_one] at hlog
    exact (Real.log_le_log_iff (by positivity) (by linarith [hsc.1])).mp (ht.trans hlog)
  have hh' : 4 ≤ c * h i := by linarith [(div_le_iff₀ hc).mp hh]
  have hPow : P i ≤ P i ^ j := by
    simpa using (pow_le_pow_right₀ hsc.2.le hj)
  have hhN : 4 * P i ≤ (N i : ℝ) := calc
    _ ≤ (c * h i) * P i := mul_le_mul_of_nonneg_right hh' hP.le
    _ ≤ (c * h i) * P i ^ j :=
      mul_le_mul_of_nonneg_left hPow (mul_nonneg hc.le (by linarith [hsc.1]))
    _ ≤ _ := by rwa [mul_assoc]
  exact ⟨by exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 4) hP).trans_le hhN,
    (le_div_iff₀ hP).mpr hhN⟩

universe w u v

theorem line_cube : DenseBoxesSpec.lineCubeStatement.{w,u,v} := by
  intro ι l t h P X N primes ν d₀ J j f B hh
  obtain ⟨hscale, hj, _, ⟨c, d, hc, _, hN⟩, C, hC, hinput⟩ := hh
  obtain ⟨_, _, hband⟩ := hscale.2
  obtain ⟨E, hE, hdual⟩ := Dual.parameter.{u,v} d₀ 1
  let s := max 2 (d₀ + 1)
  have hs : 0 < s := by dsimp [s]; omega
  let a : ℝ := C + 1
  let D : ℝ := max C (a * E)
  let loss : ℝ := 4 ^ s * (s + 1 : ℝ) ^ (s + 1) * 2 ^ (2 ^ s : ℕ)
  have hLoss : 0 < loss := by unfold loss; positivity
  have hD : 0 ≤ D := hC.le.trans (le_max_left _ _)
  refine ⟨D + 1, by linarith, ?_⟩
  filter_upwards [hinput, hband, hscale.1.2.1,
    sample_length_eventually hj hscale.1 hc (hN.mono fun _ hi => hi.1),
    hscale.1.1.eventually_ge_atTop (max 2 (2 * (2 ^ s : ℕ) + |Real.log loss|))]
    with i hi hbi hsc hNi ht
  have ht₂ : 2 ≤ t i := (le_max_left _ _).trans ht
  have htL : 2 * ((2 ^ s : ℕ) : ℝ) + |Real.log loss| ≤ t i :=
    (le_max_right _ _).trans ht
  have ht₁ : 1 ≤ t i := by linarith
  have ht₀ : 0 < t i := by linarith
  have hP : 0 < P i := by linarith [hsc.2]
  let δ := (Real.exp (t i ^ C))⁻¹
  let A := t i ^ a
  have hcPow : 1 ≤ t i ^ C := Real.one_le_rpow ht₁ hC.le
  have hAeq : A = t i ^ C * t i := Real.rpow_add_one ht₀.ne' _
  have hA : 2 ≤ A := by rw [hAeq]; nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hprec : (δ / 2)⁻¹ ≤ Real.exp (A ^ (1 : ℕ)) := by
    rw [pow_one, inv_div, show 2 / δ = 2 * Real.exp (t i ^ C) by simp [δ, div_eq_mul_inv],
      ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add, Real.exp_le_exp, hAeq]
    nlinarith
  have hδpos : 0 < δ := by unfold δ; positivity
  have hδle : δ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))
  have hKpos : 0 < Real.exp (A ^ E) := Real.exp_pos _
  have htest (q : ℕ) (hqm : q ∈ primes i) (r : Fin q) : ∃ U : IntegerSequence,
      DualSpec.IntegerCountEstimate s (δ / 2) (Real.exp (A ^ E)) U ∧
      ∀ m ∈ (progression (N i) q r.val).integers,
        B i q ((r.val : ℤ) + (q : ℤ) * m) = U m := by
    obtain ⟨U, hU, heq⟩ := (hi.2.1 q hqm).2 r.val r.isLt
    have hmon : t i ^ C ≤ A := Real.rpow_le_rpow_of_exponent_le ht₁ (by dsimp [a]; linarith)
    have htest' : ControlledSpec.HasTestBounds.{u,v} d₀ (A ^ (1 : ℕ))
        (Real.exp (A ^ (1 : ℕ))) (Real.exp (A ^ (1 : ℕ))) U := by
      obtain ⟨Y, k, hk, M, dim, basis, F, hd, hb, hl, hf⟩ := hU
      simp only [pow_one]
      refine ⟨Y, k, hk, M, dim, basis, F, hd.trans hmon, ?_,
        hl.trans (Real.exp_le_exp.mpr hmon), hf⟩
      intro e e' m
      obtain ⟨r, hr, hheight⟩ := hb e e' m
      exact ⟨r, hr, hheight.trans (Real.exp_le_exp.mpr hmon)⟩
    exact ⟨U, (hdual A (δ / 2) U hA (by positivity) (by linarith) hprec htest').2, heq⟩
  have hfinite := lineCube_lower_of_dual (N i) s hNi.1 hs (P i) (δ / 2)
    (Real.exp (A ^ E)) δ hP hNi.2 (by positivity) hKpos (by linarith)
    (primes i) (ν i) hbi.2.2.1 (f i) (B i) hi.1 htest hi.2.2
  have hA_pow : A ^ E = t i ^ (a * (E : ℝ)) := (Real.rpow_mul_natCast ht₀.le a E).symm
  have hCp : t i ^ C ≤ t i ^ D := Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_left _ _)
  have hAp : A ^ E ≤ t i ^ D := by
    rw [hA_pow]
    exact Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_right _ _)
  have hlogloss : Real.log loss ≤ |Real.log loss| * t i ^ D := calc
    _ ≤ |Real.log loss| := le_abs_self _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow ht₁ hD) (abs_nonneg _)
  have hcompare : loss * Real.exp (((2 ^ s : ℕ) : ℝ) * (t i ^ C + A ^ E)) ≤
      Real.exp (t i ^ (D + 1)) := by
    nth_rw 1 [← Real.exp_log hLoss]
    rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_add_one ht₀.ne']
    calc
      _ ≤ (2 * ((2 ^ s : ℕ) : ℝ) + |Real.log loss|) * t i ^ D := by
        have hm := mul_le_mul_of_nonneg_left (add_le_add hCp hAp)
          (show 0 ≤ (((2 ^ s : ℕ) : ℝ)) by positivity)
        linarith
      _ ≤ _ := by rw [mul_comm (t i ^ D)]; exact mul_le_mul_of_nonneg_right htL (by positivity)
  have hform :
      (N i : ℝ) * ((N i : ℝ) / P i) ^ s / (4 ^ s * (s + 1 : ℝ) ^ (s + 1)) *
        ((δ - δ / 2) / Real.exp (A ^ E)) ^ (2 ^ s : ℕ) =
      (N i : ℝ) * ((N i : ℝ) / P i) ^ s /
        (loss * Real.exp (((2 ^ s : ℕ) : ℝ) * (t i ^ C + A ^ E))) := by
    rw [show δ - δ / 2 = δ / 2 by ring, Real.exp_nat_mul, Real.exp_add]
    simp only [δ, loss, div_pow, mul_pow, inv_pow]
    field_simp
  rw [hform] at hfinite
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hcompare).trans hfinite

/-- Cauchy–Schwarz after averaging translates that preserve the bounded factor. -/
theorem translated_correlation_le {X A : Type*} (J : Finset X) (draws : Finset A)
    (hdraws : draws.Nonempty) (τ : A → Equiv.Perm X) (b g : X → ℂ)
    (hb : ∀ x ∈ J, ‖b x‖ ≤ 1)
    (hinv : ∀ a ∈ draws, ∀ x, b (τ a x) = b x)
    (hsupport : ∀ a ∈ draws, ∀ x ∉ J, g (τ a x) = 0) :
    ‖∑ᶠ x, b x * g x‖ ^ 2 ≤ (J.card : ℝ) *
      ∑ x ∈ J, ‖finiteAverage draws (fun a => g (τ a x))‖ ^ 2 := by
  classical
  let F (x : X) := finiteAverage draws (fun a => g (τ a x))
  have hshift (a : A) (ha : a ∈ draws) :
      (∑ x ∈ J, b x * g (τ a x)) = ∑ᶠ x, b x * g x := by
    calc
      _ = ∑ᶠ x, b x * g (τ a x) := by
        symm
        refine finsum_eq_sum_of_support_subset _ ?_
        intro x hx
        by_contra hn
        exact hx (by change b x * g (τ a x) = 0; rw [hsupport a ha x hn, mul_zero])
      _ = _ := by
        refine finsum_eq_of_bijective (τ a) (τ a).bijective ?_
        intro x
        rw [hinv a ha x]
  have havg : (∑ x ∈ J, b x * F x) = ∑ᶠ x, b x * g x := by
    unfold F finiteAverage
    simp_rw [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    exact (Finset.expect_congr rfl hshift).trans (Finset.expect_const hdraws _)
  rw [← havg]
  have htriangle : ‖∑ x ∈ J, b x * F x‖ ≤ ∑ x ∈ J, ‖F x‖ := calc
    _ ≤ ∑ x ∈ J, ‖b x * F x‖ := norm_sum_le _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg (F x))
  calc
    _ ≤ (∑ x ∈ J, ‖F x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htriangle _
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun x => ‖F x‖)

/-- Squaring the translate average is the same as drawing two independent translates. -/
theorem translated_square_eq {A : Type*} (draws : Finset A) (v : A → ℂ) :
    ‖finiteAverage draws v‖ ^ 2 =
      (finiteAverage draws (fun a => finiteAverage draws (fun b => v a * conjugate (v b)))).re := by
  unfold finiteAverage
  rw [← Finset.expect_mul_expect, show (draws.expect fun b => conjugate (v b)) =
    (starRingEnd ℂ) (draws.expect v) from (map_expect (starRingEnd ℂ) _ _).symm]
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private theorem short_shift_range {N q s : ℕ} {P : ℝ} (hP : 0 < P)
    (hband : P ≤ (q : ℝ)) (n : ℤ) (u : Fin s → ℤ)
    (hn : n ∈ (sample N).integers)
    (hs : ∀ i, n + (q : ℤ) * u i ∈ (sample N).integers) :
    u ∈ vectors s ((N : ℝ) / P) := by
  have hn' : (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ N := by
    obtain ⟨hlo, hhi⟩ := mem_sample.mp hn
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  obtain ⟨hlo, hhi⟩ := mem_sample.mp (hs i)
  have hlo' : (0 : ℝ) < (n : ℝ) + (q : ℝ) * (u i : ℝ) := by exact_mod_cast hlo
  have hhi' : (n : ℝ) + (q : ℝ) * (u i : ℝ) ≤ N := by exact_mod_cast hhi
  have hq : (0 : ℝ) < q := hP.trans_le hband
  have h1 : (u i : ℝ) ≤ (N : ℝ) / q := (le_div_iff₀ hq).mpr (by nlinarith)
  have h2 : -(u i : ℝ) ≤ (N : ℝ) / q := (le_div_iff₀ hq).mpr (by nlinarith)
  have h3 := div_le_div_of_nonneg_left (Nat.cast_nonneg N) hP hband
  have hH : 0 ≤ (N : ℝ) / P := by positivity
  constructor <;> linarith

/-- The line cube can be summed over the short-regime vector box without
changing its value. The support argument holds for every length ratio. -/
theorem lineCube_eq_sum_vectors {N q s : ℕ} {P : ℝ}
    (hP : 0 < P) (hband : P ≤ (q : ℝ)) (f : IntegerSequence) :
    lineCube s q (truncate N f) =
      ∑ u ∈ vectors s ((N : ℝ) / P), ∑ n ∈ (sample N).integers,
        CubeSpec.cornerProduct (fun _ => ⇑(truncate N f)) n (fun i => (q : ℤ) * u i) := by
  classical
  let S := (sample N).integers ×ˢ vectors s ((N : ℝ) / P)
  unfold lineCube
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · rw [show S = (sample N).integers ×ˢ vectors s ((N : ℝ) / P) from rfl,
      Finset.sum_product, Finset.sum_comm]
  · rintro ⟨n,u⟩ hn
    have hsample (ω : CubeVertex s) :
        CubeSpec.position n (fun i => (q : ℤ) * u i) ω ∈ (sample N).integers := by
      by_contra h
      apply hn
      apply cornerProduct_zero _ _ _ ω
      rw [truncate_apply, ite_eq_right h]
    have hbase : n ∈ (sample N).integers := by simpa using hsample ∅
    exact Finset.mem_product.mpr ⟨hbase, short_shift_range hP hband n u hbase
      (by intro i; simpa using hsample {i})⟩

open private sampleBox sampleBox_eq_rectangle sampleBox_full rectangle_split faceAverage faceCopy
  parityConj norm_expect_mul_star_sq_le expect_sq_norm_cast from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private theorem sampleBox_re_split {G D : Type*} [AddCommGroup G] [Fintype G] [Fintype D]
    {s : ℕ} (p : Fin s → D → G) (f : G → ℂ) (i : Fin s) :
    (sampleBox p (fun _ => f)).re =
      𝔼 ab : ({k : Fin s // k ≠ i} → D) × ({k : Fin s // k ≠ i} → D),
        𝔼 x : G, ‖𝔼 d : D,
          ∏ ω ∈ (Finset.univ : Finset (CubeVertex s)).filter (fun ω => i ∉ ω),
            parityConj ω (f ((x + p i d) +
              ∑ k : {k : Fin s // k ≠ i}, p k (if k.val ∈ ω then ab.1 k else ab.2 k)))‖ ^ 2 := by
  classical
  rw [sampleBox_eq_rectangle, rectangle_split _ i]
  let F : CubeVertex s → G → (Fin s → D) → ℂ := fun _ x u => f (x + ∑ i, p i (u i))
  have he (top : Bool) (x : G)
      (ab : ({k : Fin s // k ≠ i} → D) × ({k : Fin s // k ≠ i} → D)) :
      faceAverage F i top (x, ab) =
        𝔼 d : D, ∏ ω ∈ (Finset.univ : Finset (CubeVertex s)).filter (fun ω => i ∉ ω),
          parityConj ω (f ((x + p i d) +
            ∑ k : {k : Fin s // k ≠ i}, p k (if k.val ∈ ω then ab.1 k else ab.2 k))) := by
    unfold faceAverage faceCopy F
    apply Finset.expect_congr rfl
    intro d _
    apply Finset.prod_congr rfl
    intro ω _
    congr 2
    let z (k : {k : Fin s // k ≠ i}) : D := if k.val ∈ ω then ab.1 k else ab.2 k
    let u := (Equiv.piSplitAt i (fun _ : Fin s => D)).symm (d, z)
    have hu := (Equiv.piSplitAt i (fun _ : Fin s => D)).apply_symm_apply (d, z)
    have hui : u i = d := congrArg Prod.fst hu
    have huk (k : {k : Fin s // k ≠ i}) : u k = z k := congrFun (congrArg Prod.snd hu) k
    change x + ∑ l, p l (u l) = x + p i d + ∑ k : {k : Fin s // k ≠ i}, p k (z k)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, hui]
    simp_rw [huk, add_assoc]
  change (𝔼 c : G × (({k : Fin s // k ≠ i} → D) × ({k : Fin s // k ≠ i} → D)),
    faceAverage F i false c * star (faceAverage F i true c)).re = _
  have htop (c : G × (({k : Fin s // k ≠ i} → D) × ({k : Fin s // k ≠ i} → D))) :
      faceAverage F i true c = faceAverage F i false c := by
    rcases c with ⟨x, ab⟩
    rw [he, he]
  simp_rw [htop, expect_sq_norm_cast, Complex.ofReal_re]
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  simp_rw [he]

private theorem expect_translate {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G → ℂ) (c : G) : (𝔼 x : G, F (x + c)) = 𝔼 x : G, F x :=
  Fintype.expect_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

set_option maxHeartbeats 600000 in
private theorem sampleBox_uniform_coordinate_le {G D : Type*} [AddCommGroup G] [Fintype G]
    [Fintype D] [Nonempty D] {s : ℕ} (p : Fin s → D → G) (f : G → ℂ)
    (i : Fin s) (ρ : D → G) (hρ : ∀ F : G → ℂ, ∀ x : G,
      (𝔼 d : D, F (x + ρ d)) = 𝔼 y : G, F y) :
    (sampleBox (Function.update p i ρ) (fun _ => f)).re ≤
      (sampleBox p (fun _ => f)).re := by
  classical
  rw [sampleBox_re_split _ _ i, sampleBox_re_split _ _ i]
  apply Finset.expect_le_expect
  intro ab _
  let F (x : G) := ∏ ω ∈ (Finset.univ : Finset (CubeVertex s)).filter (fun ω => i ∉ ω),
    parityConj ω (f (x + ∑ k : {k : Fin s // k ≠ i}, p k (if k.val ∈ ω then ab.1 k else ab.2 k)))
  have hup (k : {k : Fin s // k ≠ i}) : Function.update p i ρ k = p k :=
    Function.update_of_ne k.property _ _
  simp only [Function.update_self, hup]
  change (𝔼 x : G, ‖𝔼 d : D, F (x + ρ d)‖ ^ 2) ≤
    𝔼 x : G, ‖𝔼 d : D, F (x + p i d)‖ ^ 2
  simp_rw [hρ, Fintype.expect_const]
  let v (x : G) : ℂ := 𝔼 d : D, F (x + p i d)
  have hmean : (𝔼 x : G, v x) = 𝔼 x : G, F x := by
    unfold v
    rw [Finset.expect_comm]
    simp_rw [expect_translate, Fintype.expect_const]
  rw [← hmean]
  simpa using norm_expect_mul_star_sq_le v (fun _ => (1 : ℂ))

/-- On a finite group, replacing any finite draw by a uniform group draw can
only decrease the diagonal box expression. -/
private theorem sampleBox_uniform_le {G D : Type*} [AddCommGroup G] [Fintype G]
    [Fintype D] [Nonempty D] {s : ℕ} (p : Fin s → D → G) (f : G → ℂ) (ρ : D → G)
    (hρ : ∀ F : G → ℂ, ∀ x : G, (𝔼 d : D, F (x + ρ d)) = 𝔼 y : G, F y) :
    (sampleBox (fun _ : Fin s => ρ) (fun _ => f)).re ≤ (sampleBox p (fun _ => f)).re := by
  classical
  let W (S : Finset (Fin s)) (k : Fin s) := if k ∈ S then ρ else p k
  have hle (S : Finset (Fin s)) :
      (sampleBox (W S) (fun _ => f)).re ≤ (sampleBox p (fun _ => f)).re := by
    induction S using Finset.induction_on with
    | empty => simp [W]
    | @insert i S hi ih =>
      have he : W (insert i S) = Function.update (W S) i ρ := by
        funext k
        by_cases h : k = i
        · subst k; simp [W]
        · simp [W, h, Function.update_of_ne]
      rw [he]
      exact (sampleBox_uniform_coordinate_le (W S) f i ρ hρ).trans ih
  simpa only [W, Finset.mem_univ, ite_true] using hle Finset.univ

set_option maxHeartbeats 900000 in
private theorem sampleBox_extra_draw {G D E : Type*} [AddCommGroup G] [Fintype G]
    [Fintype D] [Fintype E] [Nonempty E] {s : ℕ} (p : Fin s → D → G) (f : G → ℂ) :
    sampleBox (fun i (ab : D × E) => p i ab.1) (fun _ => f) =
      sampleBox p (fun _ => f) := by
  classical
  let ep := Equiv.arrowProdEquivProdArrow (Fin s) (fun _ => D) (fun _ => E)
  let e : G × (((Fin s → D) × (Fin s → E)) × ((Fin s → D) × (Fin s → E))) ≃
      (G × ((Fin s → D) × (Fin s → D))) × ((Fin s → E) × (Fin s → E)) :=
    { toFun := fun c => ((c.1, c.2.1.1, c.2.2.1), c.2.1.2, c.2.2.2)
      invFun := fun c => (c.1.1, (c.1.2.1, c.2.1), (c.1.2.2, c.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let v (c : G × ((Fin s → D) × (Fin s → D))) :=
    CubeSpec.cornerProduct (fun _ => f) c.1 (fun i => p i (c.2.1 i) - p i (c.2.2 i))
  let e' : G × ((Fin s → D × E) × (Fin s → D × E)) ≃
      (G × ((Fin s → D) × (Fin s → D))) × ((Fin s → E) × (Fin s → E)) :=
    ((Equiv.refl G).prodCongr (ep.prodCongr ep)).trans e
  change (𝔼 c : G × ((Fin s → D × E) × (Fin s → D × E)),
      v (c.1, (fun i => (c.2.1 i).1), (fun i => (c.2.2 i).1))) =
    𝔼 c : G × ((Fin s → D) × (Fin s → D)), v c
  calc
    _ = 𝔼 c : (G × ((Fin s → D) × (Fin s → D))) × ((Fin s → E) × (Fin s → E)), v c.1 := by
      apply Fintype.expect_equiv e'
      intro c
      have h : (e' c).1 = (c.1, (fun i => (c.2.1 i).1), (fun i => (c.2.2 i).1)) := rfl
      rw [h]
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [Fintype.expect_const]

set_option maxHeartbeats 900000 in
private theorem groupCube_le_groupBox {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ}
    (H : Multiset G) (hH : H ≠ 0) (f : G → ℂ) :
    (CubeSpec.groupCubeMean (j := s) (fun _ => f)).re ≤
      (CubeSpec.groupBox (j := s) (fun _ => H) f).re := by
  classical
  let D := Fin H.toList.length
  have : Nonempty D := ⟨⟨0, by
    rw [Multiset.length_toList]
    exact Multiset.card_pos.mpr hH⟩⟩
  let p (_ : Fin s) (a : D × G) := H.toList.get a.1
  have huni (F : G → ℂ) (x : G) : (𝔼 d : D × G, F (x + d.2)) = 𝔼 y : G, F y := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [Fintype.expect_const]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have h := sampleBox_uniform_le p f Prod.snd huni
  have hEq :
      sampleBox (fun _ : Fin s => (Prod.snd : D × G → G)) (fun _ => f) =
        CubeSpec.groupCubeMean (j := s) (fun _ => f) := by
    let e : G × ((Fin s → D × G) × (Fin s → D × G)) ≃
        G × ((Fin s → G × D) × (Fin s → G × D)) :=
      (Equiv.refl G).prodCongr
        ((Equiv.piCongrRight (fun _ => Equiv.prodComm D G)).prodCongr
          (Equiv.piCongrRight (fun _ => Equiv.prodComm D G)))
    calc
      _ = sampleBox (fun (_ : Fin s) (ab : G × D) => ab.1) (fun _ => f) :=
        Fintype.expect_equiv e _ _ (fun _ => rfl)
      _ = sampleBox (fun (_ : Fin s) (a : G) => a) (fun _ => f) :=
        sampleBox_extra_draw (E := D) (fun (_ : Fin s) (a : G) => a) f
      _ = _ := sampleBox_full _
  have hp : sampleBox p (fun _ => f) = sampleBox (fun (_ : Fin s) (a : D) => H.toList.get a) (fun _ => f) :=
    sampleBox_extra_draw (E := G) (fun (_ : Fin s) (a : D) => H.toList.get a) f
  rw [hEq, hp] at h
  exact h

private def progressionTruncate (N q r : ℕ) (hq : 0 < q) (f : IntegerSequence) : ℤ →₀ ℂ :=
  Finsupp.onFinset (progression N q r).integers
    (fun m => truncate N f ((r : ℤ) + (q : ℤ) * m))
    (fun m hm => (mem_progression hq).mpr (by
      classical
      by_contra h
      exact hm (by rw [truncate_apply, ite_eq_right h])))

private theorem integerBox_sum_on {s : ℕ} (H : Fin s → Multiset ℤ) (f : ℤ →₀ ℂ)
    (S : Finset ℤ) (hS : f.support ⊆ S) :
    CubeSpec.integerBox H f =
      ∑ n ∈ S, finiteAverage Finset.univ (fun ab : CubeSpec.DirectionDraw H × CubeSpec.DirectionDraw H =>
        CubeSpec.cornerProduct (fun _ => ⇑f) n (CubeSpec.boxShifts H ab.1 ab.2)) := by
  rw [CubeSpec.integerBox, Cube.integerBox_eq_sum]
  apply Finset.sum_subset hS
  intro n _ hn
  unfold finiteAverage
  apply Finset.expect_eq_zero
  intro ab _
  apply cornerProduct_zero _ _ _ ∅
  simpa [CubeSpec.position] using Finsupp.notMem_support_iff.mp hn

open private multiset_map_draws from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private theorem integerBox_eq_sum_progressions {s N q : ℕ} (hq : 0 < q)
    (H : Fin s → Multiset ℤ) (f : IntegerSequence) :
    CubeSpec.integerBox (fun i => (H i).map (fun x : ℤ => (q : ℤ) * x)) (truncate N f) =
      ∑ r : Fin q, CubeSpec.integerBox H (progressionTruncate N q r.val hq f) := by
  classical
  let K (i : Fin s) := (H i).map (fun x : ℤ => (q : ℤ) * x)
  have hs : (truncate N f).support ⊆ (sample N).integers := Finsupp.support_onFinset_subset
  rw [show (fun i => (H i).map (fun x : ℤ => (q : ℤ) * x)) = K from rfl,
    integerBox_sum_on K _ _ hs, sum_eq_sum_progressions N q hq]
  apply Finset.sum_congr rfl
  intro r _
  have hr : (progressionTruncate N q r.val hq f).support ⊆ (progression N q r.val).integers :=
    Finsupp.support_onFinset_subset
  rw [integerBox_sum_on H _ _ hr]
  apply Finset.sum_congr rfl
  intro n _
  choose er her using fun i => multiset_map_draws (fun x : ℤ => (q : ℤ) * x) (H i)
  let e : CubeSpec.DirectionDraw H ≃ CubeSpec.DirectionDraw K := Equiv.piCongrRight er
  symm
  apply Fintype.expect_equiv (e.prodCongr e)
  intro ab
  have he (i : Fin s) :
      CubeSpec.boxShifts K (e ab.1) (e ab.2) i =
        (q : ℤ) * CubeSpec.boxShifts H ab.1 ab.2 i := by
    change (K i).toList.get (er i (ab.1 i)) - (K i).toList.get (er i (ab.2 i)) = _
    rw [her, her, ← mul_sub]
    rfl
  apply Finset.prod_congr rfl
  intro ω _
  congr 1
  change truncate N f ((r.val : ℤ) + (q : ℤ) *
    CubeSpec.position n (CubeSpec.boxShifts H ab.1 ab.2) ω) =
    truncate N f (CubeSpec.position ((r.val : ℤ) + (q : ℤ) * n)
      (CubeSpec.boxShifts K (e ab.1) (e ab.2)) ω)
  have hh : CubeSpec.boxShifts K (e ab.1) (e ab.2) =
      fun i => (q : ℤ) * CubeSpec.boxShifts H ab.1 ab.2 i := funext he
  rw [hh, line_position]

private theorem cleared_groupCube {m s : ℕ} [NeZero m] (I : ShortInterval) (g : ℤ →₀ ℂ)
    (hg : g.support ⊆ I.integers) (hm : 2 * I.integers.card < m) :
    ((m : ℝ) ^ (s + 1)) *
        (CubeSpec.groupCubeMean (j := s)
          (fun _ => BoxSpec.cyclicExtend m g.support g)).re =
      (∑ c ∈ CubeSpec.intervalCubes s I, CubeSpec.cornerProduct (fun _ => ⇑g) c.1 c.2).re := by
  classical
  have hcyc : BoxSpec.cyclicExtend m g.support g = BoxSpec.cyclicExtend m I.integers g := by
    funext x
    unfold BoxSpec.cyclicExtend
    refine Finset.sum_subset hg fun n _ hn => ?_
    simp only [Finsupp.notMem_support_iff.mp hn, ite_self]
  have hmC : (m : ℂ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne m)
  have ht := Box.intervalCube_transfer (m := m) I (fun _ : CubeVertex s => ⇑g) hm
  have hcomplex :
      ((m : ℂ) ^ (s + 1)) *
        CubeSpec.groupCubeMean (j := s) (fun _ => BoxSpec.cyclicExtend m g.support g) =
      ∑ c ∈ CubeSpec.intervalCubes s I, CubeSpec.cornerProduct (fun _ => ⇑g) c.1 c.2 := by
    rw [hcyc, ht, ← mul_assoc]
    have he : (m : ℂ) ^ (s + 1) *
        ((CubeSpec.intervalCubes s I).card / (m : ℂ) ^ (s + 1)) =
        ((CubeSpec.intervalCubes s I).card : ℂ) := by field_simp
    rw [he]
    exact (nsmul_eq_mul _ _).symm.trans (Finset.card_smul_expect (CubeSpec.intervalCubes s I)
      (fun c => CubeSpec.cornerProduct (fun _ => ⇑g) c.1 c.2))
  rw [← hcomplex, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private theorem intervalCube_le_scaled_integerBox {m s B : ℕ} [NeZero m]
    (I : ShortInterval) (g : ℤ →₀ ℂ) (H : Multiset ℤ) (hH : H ≠ 0)
    (hg : g.support ⊆ I.integers) (hgB : ∀ n ∈ g.support, |n| ≤ (B : ℤ))
    (hHB : ∀ n ∈ H, |n| ≤ (B : ℤ))
    (hm : (2 * s + 2) * B < m) (hm' : 2 * I.integers.card < m) :
    (∑ c ∈ CubeSpec.intervalCubes s I, CubeSpec.cornerProduct (fun _ => ⇑g) c.1 c.2).re ≤
      (m : ℝ) ^ s * (CubeSpec.integerBox (j := s) (fun _ => H) g).re := by
  let HG := H.map (fun x : ℤ => (x : ZMod m))
  have hHG : HG ≠ 0 := by simpa [HG] using hH
  have hle := groupCube_le_groupBox (s := s) HG hHG (BoxSpec.cyclicExtend m g.support g)
  have ht := Box.integerBox_transfer (j := s) (m := m) (fun _ => H) (fun _ => g)
    B (fun _ => hgB) (fun _ => hHB) hm
  change CubeSpec.groupBox (j := s) (fun _ => HG) (BoxSpec.cyclicExtend m g.support g) =
    (m : ℂ)⁻¹ * CubeSpec.integerBox (j := s) (fun _ => H) g at ht
  rw [ht, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at hle
  rw [← cleared_groupCube (m := m) (s := s) I g hg hm']
  have hscaled := mul_le_mul_of_nonneg_left hle (show 0 ≤ (m : ℝ) ^ (s + 1) by positivity)
  convert hscaled using 1
  rw [pow_succ, mul_assoc, ← mul_assoc (m : ℝ), mul_inv_cancel₀ (by exact_mod_cast NeZero.ne m), one_mul]

private theorem longBox_comparison {N q s : ℕ} {P : ℝ}
    (hs : 0 < s) (hP : 0 < P) (hH : 4 ≤ (N : ℝ) / P) (hq : P ≤ (q : ℝ)) (f : IntegerSequence) :
    (lineCube s q (truncate N f)).re ≤
      ((4 * (2 * s + 4) : ℝ) * ((N : ℝ) / P)) ^ s *
        longBox s q ((N : ℝ) / P) (truncate N f) := by
  classical
  let H := (N : ℝ) / P
  let L := ⌊3 * H⌋₊
  let m := (2 * s + 4) * (L + 1)
  have hqpos : 0 < q := by exact_mod_cast hP.trans_le hq
  have hqR : (0 : ℝ) < q := hP.trans_le hq
  have hLH : H ≤ (L : ℝ) := by
    have hl := Nat.lt_floor_add_one (3 * H)
    linarith
  have hL : 0 < L := by
    have : (0 : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hmpos : 0 < m := by unfold m; positivity
  have : NeZero m := ⟨hmpos.ne'⟩
  have hD : direction 1 L ≠ 0 := by
    unfold direction
    rw [ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero]
    exact Finset.nonempty_iff_ne_empty.mp ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
  have hm : (2 * s + 2) * (L + 1) < m :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos L)
  have hDmem (n : ℤ) (hn : n ∈ direction 1 L) : |n| ≤ (L + 1 : ℕ) := by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hn
    have hal := (Finset.mem_Icc.mp (show a ∈ initialSegment L from ha)).2
    simpa using (show (a : ℤ) ≤ ↑(L + 1) by exact_mod_cast Nat.le_succ_of_le hal)
  have hterm (r : Fin q) :
      (∑ c ∈ CubeSpec.intervalCubes s (progression N q r.val),
        CubeSpec.cornerProduct (fun _ k => f ((r.val : ℤ) + (q : ℤ) * k)) c.1 c.2).re ≤
      (m : ℝ) ^ s * (CubeSpec.integerBox (j := s) (fun _ => direction 1 L)
        (progressionTruncate N q r.val hqpos f)).re := by
    let I := progression N q r.val
    let g := progressionTruncate N q r.val hqpos f
    have hg : g.support ⊆ I.integers := Finsupp.support_onFinset_subset
    have hI (n : ℤ) (hn : n ∈ I.integers) : 0 ≤ n ∧ n ≤ (L : ℤ) := by
      obtain ⟨hn₀, hn₁⟩ := mem_sample.mp ((mem_progression hqpos).mp hn)
      have hqz : (0 : ℤ) < q := by exact_mod_cast hqpos
      have hrz : (r.val : ℤ) < (q : ℤ) := by exact_mod_cast r.isLt
      have hn' : 0 ≤ n := by
        by_contra! h
        have hm' := mul_le_mul_of_nonneg_left (show n ≤ -1 by omega) hqz.le
        linarith
      have hnr : (r.val : ℝ) + (q : ℝ) * (n : ℝ) ≤ N := by exact_mod_cast hn₁
      have hnle : (n : ℝ) ≤ (N : ℝ) / q :=
        (le_div_iff₀ hqR).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r.val])
      have hl := hnle.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg N) hP hq).trans hLH)
      exact ⟨hn', by exact_mod_cast hl⟩
    have hcard : I.integers.card ≤ L + 1 := by
      calc
        _ ≤ (Finset.Icc (0 : ℤ) (L : ℤ)).card :=
          Finset.card_le_card fun n hn => Finset.mem_Icc.mpr (hI n hn)
        _ = _ := by simp [Int.card_Icc]
    have hmc : 2 * I.integers.card < m := by
      exact (Nat.mul_le_mul_left _ hcard).trans_lt
        ((Nat.mul_le_mul_right _ (show 2 ≤ 2 * s + 2 by omega)).trans_lt hm)
    have hsum :
        (∑ c ∈ CubeSpec.intervalCubes s I,
          CubeSpec.cornerProduct (fun _ k => f ((r.val : ℤ) + (q : ℤ) * k)) c.1 c.2) =
        ∑ c ∈ CubeSpec.intervalCubes s I, CubeSpec.cornerProduct (fun _ => ⇑g) c.1 c.2 := by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.prod_congr rfl
      intro ω _
      have hω := Cube.mem_intervalCubes.mp hc ω
      have hmem := (mem_progression hqpos).mp hω
      change _ = CubeSpec.conjugateAt ω
        (truncate N f ((r.val : ℤ) + (q : ℤ) * CubeSpec.position c.1 c.2 ω))
      rw [truncate_apply, ite_eq_left hmem]
    rw [hsum]
    exact intervalCube_le_scaled_integerBox I g _ hD hg
      (by intro n hn; have hh := hI n (hg hn); rw [abs_of_nonneg hh.1]; omega)
      hDmem hm hmc
  have hmap : (direction 1 L).map (fun x : ℤ => (q : ℤ) * x) = direction q L := by
    simp [direction, Multiset.map_map]
  have hline := lineCube_eq_sum_progressions s N q hqpos f
  have hbox := integerBox_eq_sum_progressions (s := s) (N := N) hqpos
    (fun _ => direction 1 L) f
  simp only [hmap] at hbox
  have hbox' : longBox s q H (truncate N f) =
      ∑ r : Fin q, (CubeSpec.integerBox (j := s) (fun _ => direction 1 L)
        (progressionTruncate N q r.val hqpos f)).re := by
    unfold longBox
    rw [show ⌊3 * H⌋₊ = L from rfl, hbox, Complex.re_sum]
  have hnonneg : 0 ≤ longBox s q H (truncate N f) := by
    rw [hbox']
    exact Finset.sum_nonneg fun r _ => (Box.integerBox_nonneg _ _ hs (fun _ => hD)).2
  rw [hline, Complex.re_sum]
  calc
    _ ≤ ∑ r : Fin q, (m : ℝ) ^ s * (CubeSpec.integerBox (j := s)
        (fun _ => direction 1 L) (progressionTruncate N q r.val hqpos f)).re :=
      Finset.sum_le_sum fun r _ => hterm r
    _ = (m : ℝ) ^ s * longBox s q H (truncate N f) := by rw [← Finset.mul_sum, ← hbox']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hnonneg
      apply pow_le_pow_left₀ (by positivity)
      have hl : (L : ℝ) + 1 ≤ 4 * H := by
        have hf : (L : ℝ) ≤ 3 * H := Nat.floor_le (by positivity)
        linarith
      simp only [m, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (2 * s + 4 : ℝ) by positivity)]

theorem long_boxes : DenseBoxesSpec.longBoxesStatement.{w,u,v} := by
  intro ι l t h P X N primes ν d₀ J j f B hh
  obtain ⟨C, hC, hline⟩ := line_cube.{w,u,v} l t h P X N primes ν d₀ J j f B hh
  obtain ⟨hscale, hj, _, ⟨c, d, hc, _, hN⟩, _⟩ := hh
  obtain ⟨_, _, hband⟩ := hscale.2
  let s := max 2 (d₀ + 1)
  have hs : 0 < s := by dsimp [s]; omega
  let K : ℝ := 4 * (2 * s + 4)
  let loss : ℝ := 2 * K ^ s
  have hK : 0 < K := by unfold K; positivity
  have hloss : 0 < loss := by unfold loss; positivity
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [hline, hband, hscale.1.2.1,
    sample_length_eventually hj hscale.1 hc (hN.mono fun _ hi => hi.1),
    hscale.1.1.eventually_ge_atTop (max 1 (1 + |Real.log loss|))]
    with i hli hbi hsc hNi ht
  intro _
  let H := (N i : ℝ) / P i
  have hH : 0 < H := by linarith [hNi.2]
  have hP : 0 < P i := by linarith [hsc.2]
  have ht₁ : 1 ≤ t i := (le_max_left _ _).trans ht
  have ht₀ : 0 < t i := by linarith
  let F (q : ℕ) := longBox s q H (truncate (N i) (f i))
  have hν := hbi.2.2.1
  have hpos (q : ℕ) (hq : q ∈ primes i) : 0 ≤ F q := by
    apply (Box.integerBox_nonneg _ _ hs _).2
    intro _
    have hL : 0 < ⌊3 * H⌋₊ := by
      have hl := Nat.lt_floor_add_one (3 * H)
      have hh : 4 ≤ H := hNi.2
      exact_mod_cast (show (0 : ℝ) < (⌊3 * H⌋₊ : ℝ) by linarith)
    unfold direction
    rw [ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero]
    exact Finset.nonempty_iff_ne_empty.mp ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
  have hcomp :
      (N i : ℝ) * H ^ s / Real.exp (t i ^ C) ≤
        (loss * H ^ s) * finiteAverage (primes i) F := calc
    _ ≤ weightedAverage (primes i) (ν i)
          (fun q => (lineCube s q (truncate (N i) (f i))).re) := hli
    _ ≤ ∑ q ∈ primes i, (2 / ((primes i).card : ℝ)) * ((K * H) ^ s * F q) := by
      unfold weightedAverage
      apply Finset.sum_le_sum
      intro q hq
      rw [smul_eq_mul]
      have hqb := hν.2 q hq
      calc
        _ ≤ ν i q * ((K * H) ^ s * F q) :=
          mul_le_mul_of_nonneg_left (longBox_comparison hs hP hNi.2 hqb.2.1 (f i))
            (hν.1.1 q hq)
        _ ≤ _ := mul_le_mul_of_nonneg_right hqb.2.2.2.2
          (mul_nonneg (by positivity) (hpos q hq))
    _ = _ := by
      rw [finiteAverage, Finset.expect_eq_sum_div_card]
      simp_rw [← mul_assoc (2 / _ : ℝ), ← Finset.mul_sum, mul_pow]
      unfold loss
      ring
  have hcancel : (N i : ℝ) / (loss * Real.exp (t i ^ C)) ≤ finiteAverage (primes i) F := by
    apply le_of_mul_le_mul_left _ (show 0 < loss * H ^ s by positivity)
    convert hcomp using 1
    field_simp
  have hmajor : loss * Real.exp (t i ^ C) ≤ Real.exp (t i ^ (C + 1)) := by
    nth_rw 1 [← Real.exp_log hloss]
    rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_add_one ht₀.ne']
    have htc := Real.one_le_rpow ht₁ hC.le
    have htl := (le_max_right _ _).trans ht
    nlinarith [mul_le_mul_of_nonneg_right htl (show 0 ≤ t i ^ C by positivity),
      mul_le_mul_of_nonneg_left htc (abs_nonneg (Real.log loss)), le_abs_self (Real.log loss)]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hmajor).trans hcancel

/-- The short-regime correlation in the two variables `n,q`. The omitted
integer terms vanish because of the empty vertex and the support of the prime weight. -/
def shortCorrelation {s : ℕ} (N : ℕ) (P : ℝ) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (g : ℤ →₀ ℂ) (u : Fin s → ℤ) : ℂ :=
  (∑ q ∈ primes, ((primes.card : ℝ) * ν q : ℂ) *
    ∑ n ∈ (sample N).integers,
      CubeSpec.cornerProduct (fun _ => ⇑g) n (fun j => (q : ℤ) * u j)) /
    ((N : ℂ) * (P : ℂ))

/-- Switching the order of summation preserves the weighted line-cube lower
bound as an average of absolute two-variable correlations. -/
theorem shortCorrelation_mean_lower {s N : ℕ} {P : ℝ} (hP : 0 < P)
    (hNp : 0 < N) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (hband : QuantSpec.PrimeBandLaw P primes ν) (f : IntegerSequence) :
    (primes.card : ℝ) * weightedAverage primes ν
        (fun q => (lineCube s q (truncate N f)).re) ≤
      ((vectors s ((N : ℝ) / P)).card : ℝ) * ((N : ℝ) * P) *
        finiteAverage (vectors s ((N : ℝ) / P))
          (fun u => ‖shortCorrelation N P primes ν (truncate N f) u‖) := by
  classical
  let V := vectors s ((N : ℝ) / P)
  let g := truncate N f
  let F (u : Fin s → ℤ) := shortCorrelation N P primes ν g u
  have hC : (N : ℂ) * (P : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hNp.ne')
    (by exact_mod_cast hP.ne')
  have heq : ((primes.card : ℂ) * ∑ q ∈ primes, (ν q : ℂ) * lineCube s q g) =
      ((N : ℂ) * (P : ℂ)) * ∑ u ∈ V, F u := by
    simp only [F, shortCorrelation, Finset.mul_sum, ← Finset.sum_div]
    rw [mul_div_cancel₀ _ hC]
    calc
      _ = ∑ q ∈ primes, ∑ u ∈ V,
          (primes.card : ℂ) * ((ν q : ℂ) * ∑ n ∈ (sample N).integers,
            CubeSpec.cornerProduct (fun _ => ⇑g) n (fun j => (q : ℤ) * u j)) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [lineCube_eq_sum_vectors hP (hband.2 q hq).2.1]
        simp only [V, g, Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro q _
        simp [mul_assoc, Finset.mul_sum]
  have hr := congrArg Complex.re heq
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_sum, weightedAverage, smul_eq_mul] at hr ⊢
  rw [hr]
  change (N : ℝ) * P * (∑ u ∈ V, (F u).re) ≤
    ((V.card : ℝ) * ((N : ℝ) * P)) * finiteAverage V (fun u => ‖F u‖)
  have he : (V.card : ℝ) * finiteAverage V (fun u => ‖F u‖) = ∑ u ∈ V, ‖F u‖ :=
    Finset.card_mul_expect _ _
  rw [mul_comm (V.card : ℝ) ((N : ℝ) * P), mul_assoc ((N : ℝ) * P), he]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => Complex.re_le_norm (F u))
    (by positivity)

/-- The translate-and-square operation expressed as a correlation with a difference shift. -/
theorem shifted_square_sum {G A : Type*} [AddCommGroup G] (J : Finset G) (draws : Finset A)
    (τ : A → G) (g : G → ℂ) (hsupport : ∀ a ∈ draws, ∀ x ∉ J, g (x + τ a) = 0) :
    ((∑ x ∈ J, ‖finiteAverage draws (fun a => g (x + τ a))‖ ^ 2 : ℝ) : ℂ) =
      finiteAverage draws (fun a => finiteAverage draws (fun b =>
        ∑ᶠ x, g x * conjugate (g (x + (τ b - τ a))))) := by
  classical
  unfold finiteAverage
  rw [Complex.ofReal_sum]
  have hp (x : G) :
      ((‖draws.expect (fun a => g (x + τ a))‖ ^ 2 : ℝ) : ℂ) =
        draws.expect (fun a => draws.expect (fun b => g (x + τ a) * conjugate (g (x + τ b)))) := by
    rw [← Finset.expect_mul_expect, show
      (draws.expect (fun b => conjugate (g (x + τ b)))) =
        (starRingEnd ℂ) (draws.expect (fun a => g (x + τ a))) from
      (map_expect (starRingEnd ℂ) _ _).symm, Complex.mul_conj, Complex.sq_norm]
  simp_rw [hp]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro a ha
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro b hb
  calc
    _ = ∑ᶠ x, g (x + τ a) * conjugate (g (x + τ b)) := by
      symm
      refine finsum_eq_sum_of_support_subset _ ?_
      intro x hx
      by_contra hn
      exact hx (by change g (x + τ a) * _ = 0; rw [hsupport a ha x hn, zero_mul])
    _ = _ := by
      refine finsum_eq_of_bijective (Equiv.addRight (τ a)) (Equiv.addRight (τ a)).bijective ?_
      intro x
      change g (x + τ a) * conjugate (g (x + τ b)) =
        g (x + τ a) * conjugate (g ((x + τ a) + (τ b - τ a)))
      congr 3
      abel

/-- One step of the short-regime elimination with arbitrary earlier independent draws. -/
theorem averaged_translated_correlation_le {G A Y : Type*} [AddCommGroup G] [Fintype Y]
    [Nonempty Y] (J : Finset G) (draws : Finset A) (hdraws : draws.Nonempty)
    (τ : A → G) (b g : Y → G → ℂ)
    (hb : ∀ y x, x ∈ J → ‖b y x‖ ≤ 1)
    (hinv : ∀ y a, a ∈ draws → ∀ x, b y (x + τ a) = b y x)
    (hsupport : ∀ y a, a ∈ draws → ∀ x ∉ J, g y (x + τ a) = 0) :
    ‖𝔼 y : Y, ∑ᶠ x, b y x * g y x‖ ^ 2 ≤ (J.card : ℝ) *
      (𝔼 y : Y, finiteAverage draws (fun a => finiteAverage draws (fun c =>
        ∑ᶠ x, g y x * conjugate (g y (x + (τ c - τ a)))))).re := by
  classical
  let T (y : Y) := ∑ᶠ x, b y x * g y x
  let R (y : Y) := ∑ x ∈ J, ‖finiteAverage draws (fun a => g y (x + τ a))‖ ^ 2
  have hcs : ‖𝔼 y, T y‖ ^ 2 ≤ 𝔼 y, ‖T y‖ ^ 2 := by
    simpa using norm_expect_mul_star_sq_le T (fun _ => (1 : ℂ))
  have hr : (𝔼 y : Y, finiteAverage draws (fun a => finiteAverage draws (fun c =>
          ∑ᶠ x, g y x * conjugate (g y (x + (τ c - τ a)))))).re =
      𝔼 y, R y := by
    simp_rw [← shifted_square_sum J draws τ (g _) (hsupport _)]
    change Complex.re ((Finset.univ : Finset Y).expect
        (fun y => Complex.ofRealHom (R y))) = _
    rw [← map_expect Complex.ofRealHom]
    rfl
  rw [hr, Finset.mul_expect]
  refine hcs.trans (Finset.expect_le_expect fun y _ => ?_)
  exact translated_correlation_le J draws hdraws (fun a => Equiv.addRight (τ a))
    (b y) (g y) (hb y) (hinv y) (hsupport y)

open private parityConj_insert from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private def partialCube {ι G : Type*} [AddCommGroup G] (S : Finset ι)
    (f : G → ℂ) (x : G) (v : ι → G) : ℂ :=
  ∏ ω ∈ S.powerset, parityConj ω (f (x + ∑ i ∈ ω, v i))

private theorem partialCube_congr_shifts {ι G : Type*} [AddCommGroup G]
    (S : Finset ι) (f : G → ℂ) (x : G) {v w : ι → G}
    (h : ∀ i ∈ S, v i = w i) : partialCube S f x v = partialCube S f x w := by
  unfold partialCube
  apply Finset.prod_congr rfl
  intro ω hω
  rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_powerset.mp hω hi))]

private theorem partialCube_mul {ι G : Type*} [AddCommGroup G] (S : Finset ι)
    (f g : G → ℂ) (x : G) (v : ι → G) :
    partialCube S (fun x => f x * g x) x v = partialCube S f x v * partialCube S g x v := by
  classical
  unfold partialCube
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ω _
  by_cases he : Even ω.card <;> simp [parityConj, he]

private theorem partialCube_insert {ι G : Type*} [AddCommGroup G] [DecidableEq ι]
    (S : Finset ι) {i : ι} (hi : i ∉ S) (f : G → ℂ) (x : G) (v : ι → G) :
    partialCube (insert i S) f x v =
      partialCube S f x v * conjugate (partialCube S f (x + v i) v) := by
  classical
  unfold partialCube
  rw [Finset.powerset_insert, Finset.prod_union]
  · congr 1
    rw [Finset.prod_image]
    · change _ = (starRingEnd ℂ) _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro ω hω
      have hiω : i ∉ ω := fun h => hi (Finset.mem_powerset.mp hω h)
      rw [parityConj_insert hiω, Finset.sum_insert hiω, add_assoc]
      rfl
    · intro a ha b hb h
      have ha' : i ∉ a := fun h => hi (Finset.mem_powerset.mp ha h)
      have hb' : i ∉ b := fun h => hi (Finset.mem_powerset.mp hb h)
      simpa [Finset.erase_insert ha', Finset.erase_insert hb'] using
        congrArg (fun ω : Finset ι => ω.erase i) h
  · apply Finset.disjoint_left.mpr
    intro ω hω h
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
    exact hi (Finset.mem_powerset.mp hω (Finset.mem_insert_self _ _))

private theorem partialCube_zero {ι G : Type*} [AddCommGroup G] (S : Finset ι)
    {f : G → ℂ} {x : G} (v : ι → G) (h : f x = 0) : partialCube S f x v = 0 := by
  classical
  apply Finset.prod_eq_zero (Finset.empty_mem_powerset S)
  simp [parityConj, h]

private theorem partialCube_norm_le {ι G : Type*} [AddCommGroup G] (S : Finset ι)
    {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : G) (v : ι → G) :
    ‖partialCube S f x v‖ ≤ 1 := by
  classical
  unfold partialCube
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · exact fun _ _ => norm_nonneg _
  · intro ω _
    by_cases he : Even ω.card <;> simpa [parityConj, he] using hf (x + ∑ i ∈ ω, v i)

private theorem partialCube_translate_invariant {ι G : Type*} [AddCommGroup G] (S : Finset ι)
    {f : G → ℂ} (x t : G) (v : ι → G) (h : ∀ y, f (y + t) = f y) :
    partialCube S f (x + t) v = partialCube S f x v := by
  classical
  apply Finset.prod_congr rfl
  intro ω _
  rw [show x + t + ∑ i ∈ ω, v i = (x + ∑ i ∈ ω, v i) + t by abel, h]

private def cubeEliminationMean {ι D G : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype D] [AddCommGroup G]
    (τ : ι → D → G) (b : ι → G → ℂ) (f : G → ℂ) (S : Finset ι) : ℂ :=
  𝔼 a : ι → D × D, ∑ᶠ x, partialCube S
    (fun y => f y * ∏ i ∈ Finset.univ \ S, b i y) x (fun i => τ i (a i).2 - τ i (a i).1)

set_option maxHeartbeats 800000 in
private theorem cubeEliminationMean_step {ι D G : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Nonempty D]
    [AddCommGroup G] (τ : ι → D → G) (b : ι → G → ℂ) (f : G → ℂ) (J : Finset G)
    (hb : ∀ i x, ‖b i x‖ ≤ 1) (hbInv : ∀ i a x, b i (x + τ i a) = b i x)
    (hf : ∀ i a x, x ∉ J → f (x + τ i a) = 0)
    (S : Finset ι) (i : ι) (hi : i ∉ S) :
    ‖cubeEliminationMean τ b f S‖ ^ 2 ≤
      (J.card : ℝ) * (cubeEliminationMean τ b f (insert i S)).re := by
  classical
  let Y := {j : ι // j ≠ i} → D × D
  let e := Equiv.piSplitAt i (fun _ : ι => D × D)
  let d₀ : D := Classical.choice inferInstance
  let v (d : D × D) (y : Y) (j : ι) :=
    τ j ((e.symm (d, y)) j).2 - τ j ((e.symm (d, y)) j).1
  let w (y : Y) := v (d₀, d₀) y
  have hw (d : D × D) (y : Y) (j : ι) (hj : j ∈ S) : v d y j = w y j := by
    let k : {j : ι // j ≠ i} := ⟨j, fun h => hi (h ▸ hj)⟩
    have he₁ := congrFun (congrArg Prod.snd (e.apply_symm_apply (d, y))) k
    have he₂ := congrFun (congrArg Prod.snd (e.apply_symm_apply ((d₀, d₀), y))) k
    change e.symm (d,y) j = y k at he₁
    change e.symm ((d₀,d₀),y) j = y k at he₂
    simp only [v, w, he₁, he₂]
  have hvi (d : D × D) (y : Y) : v d y i = τ i d.2 - τ i d.1 := by
    have he := congrArg Prod.fst (e.apply_symm_apply (d, y))
    change e.symm (d,y) i = d at he
    simp only [v, he]
  let f' (x : G) := f x * ∏ j ∈ Finset.univ \ insert i S, b j x
  let B (y : Y) (x : G) := partialCube S (b i) x (w y)
  let F (y : Y) (x : G) := partialCube S f' x (w y)
  have hunfold (U : Finset ι) : cubeEliminationMean τ b f U =
      𝔼 y : Y, 𝔼 d : D × D, ∑ᶠ x, partialCube U
        (fun y => f y * ∏ j ∈ Finset.univ \ U, b j y) x (v d y) := by
    unfold cubeEliminationMean
    rw [Finset.expect_comm, ← Finset.expect_product', Finset.univ_product_univ]
    refine Fintype.expect_equiv (M := ℂ) e _ _ fun a => ?_
    have he : e.symm ((e a).1, (e a).2) = a := e.symm_apply_apply a
    simp only [v, he]
  have hsplit : cubeEliminationMean τ b f S = 𝔼 y : Y, ∑ᶠ x, B y x * F y x := by
    rw [hunfold S]
    apply Finset.expect_congr rfl
    intro y _
    rw [← Fintype.expect_const (ι := D × D) (∑ᶠ x, B y x * F y x)]
    apply Finset.expect_congr rfl
    intro d _
    congr 1
    funext x
    rw [partialCube_congr_shifts S _ _ (hw d y)]
    have herase : (Finset.univ \ S).erase i = Finset.univ \ insert i S := by
      ext k
      simp
    have he (z : G) : f z * (∏ j ∈ Finset.univ \ S, b j z) = b i z * f' z := by
      rw [← Finset.prod_erase_mul _ _ (by simpa using hi : i ∈ Finset.univ \ S), herase]
      unfold f'
      ring
    simp_rw [he, partialCube_mul]
    rfl
  have hnext : cubeEliminationMean τ b f (insert i S) =
      𝔼 y : Y, finiteAverage (Finset.univ : Finset D) (fun a => finiteAverage Finset.univ (fun c =>
        ∑ᶠ x, F y x * conjugate (F y (x + (τ i c - τ i a))))) := by
    rw [hunfold (insert i S)]
    apply Finset.expect_congr rfl
    intro y _
    unfold finiteAverage
    rw [← Finset.expect_product', Finset.univ_product_univ]
    apply Finset.expect_congr rfl
    intro d _
    congr 1
    funext x
    rw [show (fun z => f z * ∏ j ∈ Finset.univ \ insert i S, b j z) = f' from rfl,
      partialCube_insert S hi, hvi, partialCube_congr_shifts S f' x (hw d y),
      partialCube_congr_shifts S f' (x + (τ i d.2 - τ i d.1)) (hw d y)]
  rw [hsplit, hnext]
  apply averaged_translated_correlation_le J Finset.univ Finset.univ_nonempty (τ i) B F
  · exact fun y x _ => partialCube_norm_le S (hb i) x (w y)
  · exact fun y a _ x => partialCube_translate_invariant S x (τ i a) (w y) (hbInv i a)
  · intro y a _ x hx
    apply partialCube_zero
    unfold f'
    rw [hf i a x hx, zero_mul]

private theorem cubeEliminationMean_power {ι D G : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype D] [Nonempty D]
    [AddCommGroup G] (τ : ι → D → G) (b : ι → G → ℂ) (f : G → ℂ) (J : Finset G)
    (R : ℝ) (hR : 0 < R) (hJ : (J.card : ℝ) ≤ R) (hb : ∀ i x, ‖b i x‖ ≤ 1)
    (hbInv : ∀ i a x, b i (x + τ i a) = b i x)
    (hf : ∀ i a x, x ∉ J → f (x + τ i a) = 0)
    (S : Finset ι) :
    (‖cubeEliminationMean τ b f ∅‖ / R) ^ (2 ^ S.card : ℕ) ≤
      ‖cubeEliminationMean τ b f S‖ / R := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ, pow_mul]
    refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    have hle := cubeEliminationMean_step τ b f J hb hbInv hf S i hi
    refine hle.trans ?_
    rw [show ‖cubeEliminationMean τ b f (insert i S)‖ / R * R ^ 2 =
      R * ‖cubeEliminationMean τ b f (insert i S)‖ by field_simp]
    exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))

private theorem partialCube_prod_fst_snd {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (S : Finset ι) (f : G → ℂ) (g : H → ℂ) (x : G × H) (v : ι → G × H) :
    partialCube S (fun y => f y.1 * g y.2) x v =
      partialCube S f x.1 (fun i => (v i).1) * partialCube S g x.2 (fun i => (v i).2) := by
  rw [partialCube_mul]
  congr 1
  · apply Finset.prod_congr rfl
    intro ω _
    simp only [Prod.fst_add]
    rw [show (∑ i ∈ ω, v i).1 = ∑ i ∈ ω, (v i).1 from map_sum (AddMonoidHom.fst G H) _ _]
  · apply Finset.prod_congr rfl
    intro ω _
    simp only [Prod.snd_add]
    rw [show (∑ i ∈ ω, v i).2 = ∑ i ∈ ω, (v i).2 from map_sum (AddMonoidHom.snd G H) _ _]

private theorem finite_sum_partialCube_indicator {ι H : Type*} [AddCommGroup H] [DecidableEq H]
    (S : Finset ι) (Q : Finset H) (v : ι → H) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ Q.card ∧
      (∑ y ∈ Q, partialCube S (fun z => if z ∈ Q then (1 : ℂ) else 0) y v) = (r : ℂ) := by
  classical
  let good := Q.filter (fun y => ∀ ω ∈ S.powerset, y + ∑ i ∈ ω, v i ∈ Q)
  refine ⟨good.card, by positivity, by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _), ?_⟩
  have he (y : H) : partialCube S (fun z => if z ∈ Q then (1 : ℂ) else 0) y v =
      if ∀ ω ∈ S.powerset, y + ∑ i ∈ ω, v i ∈ Q then 1 else 0 := by
    by_cases h : ∀ ω ∈ S.powerset, y + ∑ i ∈ ω, v i ∈ Q
    · rw [ite_eq_left h]
      unfold partialCube
      exact Finset.prod_eq_one fun ω hω => by simp [parityConj, h ω hω]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨ω, hω, hn⟩ := h
      exact Finset.prod_eq_zero hω (by simp [parityConj, hn])
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp [good]

private theorem sum_partialCube_box {s : ℕ} (H : Fin s → Multiset ℤ) (g : ℤ →₀ ℂ)
    (S : Finset ℤ) (hsupp : g.support ⊆ S) :
    CubeSpec.integerBox H g =
      𝔼 a : CubeSpec.DirectionDraw H × CubeSpec.DirectionDraw H,
        ∑ x ∈ S, partialCube Finset.univ (⇑g) x (CubeSpec.boxShifts H a.1 a.2) := by
  rw [integerBox_sum_on H g S hsupp]
  unfold finiteAverage
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  rw [partialCube, Finset.powerset_univ]
  rfl

private theorem expect_piSplitAt {ι D : Type*} [Fintype ι] [Fintype D]
    [DecidableEq ι] (i : ι) (F : (ι → D) → ℂ) :
    (𝔼 a : ι → D, F a) = 𝔼 y : {k : ι // k ≠ i} → D, 𝔼 a : D,
      F ((Equiv.piSplitAt i (fun _ : ι => D)).symm (a, y)) := by
  rw [Finset.expect_comm, ← Finset.expect_product', Finset.univ_product_univ]
  apply Fintype.expect_equiv (Equiv.piSplitAt i (fun _ : ι => D))
  intro a
  rw [show (((Equiv.piSplitAt i (fun _ : ι => D)) a).1,
      ((Equiv.piSplitAt i (fun _ : ι => D)) a).2) =
    (Equiv.piSplitAt i (fun _ : ι => D)) a from rfl, Equiv.symm_apply_apply]

private theorem cube_face_mean_nonneg {ι D : Type*} [Fintype ι] [Fintype D] [DecidableEq ι]
    (i : ι) (v : D × D → ι → ℤ) (w : ι → ℤ) (τ : D → ℤ)
    (hvi : ∀ a, v a i = τ a.2 - τ a.1)
    (hv : ∀ a j, j ≠ i → v a j = w j) (g : ℤ →₀ ℂ) :
    ∃ R : ℝ, 0 ≤ R ∧
      (𝔼 a : D × D, ∑ x ∈ g.support, partialCube Finset.univ (⇑g) x (v a)) = (R : ℂ) := by
  classical
  let S := (Finset.univ : Finset ι).erase i
  let F (x : ℤ) := partialCube S (⇑g) x w
  let J := (Finset.univ : Finset D).biUnion (fun a =>
    g.support.map ((Equiv.addRight (τ a)).symm.toEmbedding))
  have hSupp (a : D) (_ : a ∈ (Finset.univ : Finset D)) (x : ℤ) (hx : x ∉ J) :
      F (x + τ a) = 0 := by
    apply partialCube_zero
    apply Finsupp.notMem_support_iff.mp
    intro hh
    apply hx
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_map.mpr ⟨x + τ a, hh, ?_⟩⟩
    exact (Equiv.addRight (τ a)).symm_apply_apply x
  refine ⟨∑ x ∈ J, ‖finiteAverage Finset.univ (fun a => F (x + τ a))‖ ^ 2,
    Finset.sum_nonneg fun x _ => sq_nonneg _, ?_⟩
  rw [shifted_square_sum J Finset.univ τ F hSupp]
  unfold finiteAverage
  rw [← Finset.expect_product', Finset.univ_product_univ]
  apply Finset.expect_congr rfl
  intro a _
  rw [finsum_eq_sum_of_support_subset _ (s := g.support)]
  · apply Finset.sum_congr rfl
    intro x _
    conv_lhs => rw [show (Finset.univ : Finset ι) = insert i S by simp [S]]
    rw [partialCube_insert S (by simp [S]), hvi,
      partialCube_congr_shifts S (⇑g) x (fun j hj => hv a j (Finset.mem_erase.mp hj).1),
      partialCube_congr_shifts S (⇑g) (x + (τ a.2 - τ a.1))
        (fun j hj => hv a j (Finset.mem_erase.mp hj).1)]
  · intro x hx
    by_contra hn
    exact hx (by change F x * _ = 0; rw [show F x = 0 from
      partialCube_zero S w (Finsupp.notMem_support_iff.mp hn), zero_mul])

/-- After removal of the prime weight, the remaining second-coordinate
indicator contributes at most its support size. The average over the final
direction is nonnegative for each choice of all other draws. -/
private theorem separated_cube_mean_le {ι D : Type*} [Fintype ι] [Fintype D]
    [DecidableEq ι] (τ : ι → D → ℤ × ℤ) (i : ι)
    (hi : ∀ a, (τ i a).2 = 0) (Q : Finset ℤ) (g : ℤ →₀ ℂ) :
    ‖𝔼 a : ι → D × D, ∑ᶠ x : ℤ × ℤ, partialCube Finset.univ
        (fun z => g z.1 * if z.2 ∈ Q then (1 : ℂ) else 0) x
        (fun k => τ k (a k).2 - τ k (a k).1)‖ ≤
      (Q.card : ℝ) * (𝔼 a : ι → D × D, ∑ x ∈ g.support,
        partialCube Finset.univ (⇑g) x (fun k => (τ k (a k).2).1 - (τ k (a k).1).1)).re := by
  classical
  let e := Equiv.piSplitAt i (fun _ : ι => D × D)
  let Y := {k : ι // k ≠ i} → D × D
  let v (a : D × D) (y : Y) (k : ι) :=
    τ k ((e.symm (a,y)) k).2 - τ k ((e.symm (a,y)) k).1
  by_cases hD : Nonempty D
  · let d₀ : D := Classical.choice hD
    have he₁ (a : D × D) (y : Y) : e.symm (a,y) i = a :=
      congrArg Prod.fst (e.apply_symm_apply (a,y))
    have he₂ (a : D × D) (y : Y) (k : {k : ι // k ≠ i}) : e.symm (a,y) k = y k :=
      congrFun (congrArg Prod.snd (e.apply_symm_apply (a,y))) k
    have hv (a : D × D) (y : Y) (k : ι) (hk : k ≠ i) : v a y k = v (d₀,d₀) y k := by
      dsimp [v]
      rw [he₂ a y ⟨k,hk⟩, he₂ (d₀,d₀) y ⟨k,hk⟩]
    have hsnd (a : D × D) (y : Y) (k : ι) : (v a y k).2 = (v (d₀,d₀) y k).2 := by
      by_cases hk : k = i
      · subst k; simp [v, he₁, hi]
      · rw [hv a y k hk]
    let b (y : Y) := ∑ z ∈ Q, partialCube Finset.univ
      (fun z => if z ∈ Q then (1 : ℂ) else 0) z (fun k => (v (d₀,d₀) y k).2)
    let R (y : Y) := 𝔼 a : D × D, ∑ x ∈ g.support,
      partialCube Finset.univ (⇑g) x (fun k => (v a y k).1)
    have hb y := finite_sum_partialCube_indicator (Finset.univ : Finset ι) Q (fun k => (v (d₀,d₀) y k).2)
    have hR (y : Y) : ∃ r : ℝ, 0 ≤ r ∧ R y = (r : ℂ) := by
      refine cube_face_mean_nonneg i (fun a k => (v a y k).1)
        (fun k => (v (d₀,d₀) y k).1) (fun d => (τ i d).1) ?_ ?_ g
      · intro a
        simp [v, he₁]
      · intro a k hk
        rw [hv a y k hk]
    choose B hB₀ hB₁ hB using hb
    choose r hr₀ hr using hR
    rw [expect_piSplitAt i, expect_piSplitAt i]
    have hlhs :
        (𝔼 y : Y, 𝔼 a : D × D, ∑ᶠ x : ℤ × ℤ, partialCube Finset.univ
          (fun z => g z.1 * if z.2 ∈ Q then (1 : ℂ) else 0) x (v a y)) =
        𝔼 y : Y, R y * b y := by
      apply Finset.expect_congr rfl
      intro y _
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro a _
      rw [finsum_eq_sum_of_support_subset _ (s := g.support ×ˢ Q)]
      · rw [Finset.sum_product, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [partialCube_prod_fst_snd _ (⇑g) (fun z => if z ∈ Q then 1 else 0)]
        simp_rw [hsnd a y]
      · rintro ⟨x,z⟩ hx
        by_contra hn
        apply hx
        apply partialCube_zero
        change g x * (if z ∈ Q then (1 : ℂ) else 0) = 0
        by_cases hz : z ∈ Q
        · have hnx : x ∉ g.support := fun h => hn (Finset.mem_product.mpr ⟨h,hz⟩)
          rw [Finsupp.notMem_support_iff.mp hnx, zero_mul]
        · rw [ite_eq_right hz, mul_zero]
    change ‖_‖ ≤ (Q.card : ℝ) * (𝔼 y : Y, R y).re
    rw [hlhs]
    have hB' (y : Y) : b y = (B y : ℂ) := hB y
    simp_rw [hr, hB', ← Complex.ofReal_mul]
    change ‖(Finset.univ : Finset Y).expect (fun y => Complex.ofRealHom (r y * B y))‖ ≤
      _ * Complex.re ((Finset.univ : Finset Y).expect (fun y => Complex.ofRealHom (r y)))
    simp_rw [← map_expect Complex.ofRealHom]
    change ‖((𝔼 y : Y, r y * B y : ℝ) : ℂ)‖ ≤ _ * ((𝔼 y : Y, r y : ℝ) : ℂ).re
    rw [Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Finset.expect_nonneg fun y _ => mul_nonneg (hr₀ y) (hB₀ y)),
      Finset.mul_expect]
    exact Finset.expect_le_expect fun y _ => by
      rw [mul_comm (r y) (B y)]
      exact mul_le_mul_of_nonneg_right (hB₁ y) (hr₀ y)
  · have : IsEmpty D := not_nonempty_iff.mp hD
    have hι : Nonempty ι := ⟨i⟩
    have : IsEmpty (ι → D × D) := ⟨fun a => isEmptyElim (a i).1⟩
    simp

private theorem short_direction_nonempty (c : ℤ) {L : ℕ} (hL : 0 < L) :
    direction c L ≠ 0 := by
  unfold direction
  rw [ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero]
  exact Finset.nonempty_iff_ne_empty.mp ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩

private theorem direction_draw_mem {L : ℕ}
    (a : Fin ((initialSegment L).val.toList.length)) :
    1 ≤ (initialSegment L).val.toList.get a ∧ (initialSegment L).val.toList.get a ≤ L := by
  apply Finset.mem_Icc.mp
  change (initialSegment L).val.toList.get a ∈ (initialSegment L).val
  rw [← Multiset.mem_toList]
  exact List.get_mem _ _

private theorem prime_range_size (P : ℝ) (hP : 1 ≤ P) :
    ((Finset.Icc ⌈P⌉ ⌊2 * P⌋).card : ℝ) ≤ 3 * P := by
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊2 * P⌋ + 1 - ⌈P⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    push_cast
    linarith [Int.floor_le (2 * P), Int.le_ceil P]
  · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
    linarith

private theorem wider_prime_range_size (P : ℝ) (hP : 1 ≤ P) :
    ((Finset.Icc (0 : ℤ) ⌊2 * P⌋).card : ℝ) ≤ 3 * P := by
  rw [Int.card_Icc, sub_zero, ← Int.cast_natCast,
    Int.toNat_of_nonneg (by have h := Int.floor_nonneg.mpr (show 0 ≤ 2 * P by linarith); omega)]
  push_cast
  linarith [Int.floor_le (2 * P)]

private theorem vector_coefficient_bound {s : ℕ} {H : ℝ} (hH : 0 ≤ H)
    {u : Fin s → ℤ} (hu : u ∈ vectors s H) (ω : CubeVertex s) :
    |(coefficient u ω : ℝ)| ≤ 2 * s * H := by
  have h (i : Fin s) : |(u i : ℝ)| ≤ 2 * H := by
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
    exact abs_le.mpr ⟨by simpa using Int.ceil_le.mp hi.1, Int.le_floor.mp hi.2⟩
  simp only [coefficient, Int.cast_sum]
  calc
    _ ≤ ∑ i ∈ ω, |(u i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ ω, 2 * H := Finset.sum_le_sum fun i _ => h i
    _ ≤ _ := by
      have hc₀ : ω.card ≤ s := by simpa using Finset.card_le_univ ω
      have hc : (ω.card : ℝ) ≤ s := by exact_mod_cast hc₀
      simpa [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_right hc
        (show 0 ≤ 2 * H by positivity)

private def shortOrder (s : ℕ) := Fintype.card (Option {ω : CubeVertex s // ω ≠ ∅})

set_option maxHeartbeats 1400000 in
/-- The finite two-variable estimate uses invariance of each affine factor
along its own elimination direction, including when coefficients coincide. -/
private theorem norm_shortCorrelation_pow_le {s N : ℕ} (hs : 0 < s) (hN : 0 < N)
    {P : ℝ} (hP : 1 ≤ P) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (hband : QuantSpec.PrimeBandLaw P primes ν)
    (f : IntegerSequence) (hf : ∀ n ∈ (sample N).integers, ‖f n‖ ≤ 1)
    (u : Fin s → ℤ) (hu : u ∈ vectors s ((N : ℝ) / P)) :
    (‖shortCorrelation N P primes ν (truncate N f) u‖ / (2 * (3 * (4 * s + 2) : ℝ))) ^
        (2 ^ shortOrder s : ℕ) ≤
      3 * shortBox s hs P u (truncate N f) / N := by
  classical
  let g := truncate N f
  let C : ℝ := 3 * (4 * s + 2)
  let L := ⌊P⌋₊
  have hL : 0 < L := Nat.le_floor (n := 1) (by simpa using hP)
  let A := (initialSegment L).val
  let D := Fin A.toList.length
  have hA : A ≠ 0 := by
    rw [ne_eq, Finset.val_eq_zero]
    exact Finset.nonempty_iff_ne_empty.mp ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hL⟩⟩
  have hd : Nonempty D := ⟨⟨0, by rw [Multiset.length_toList]; exact Multiset.card_pos.mpr hA⟩⟩
  let draw (a : D) : ℤ := (A.toList.get a : ℕ)
  have hdraw (a : D) : 0 ≤ (draw a : ℝ) ∧ (draw a : ℝ) ≤ P := by
    have ha := (direction_draw_mem a).2
    exact ⟨by dsimp [draw]; positivity, (show (draw a : ℝ) ≤ (L : ℝ) by unfold draw; exact_mod_cast ha).trans
      (Nat.floor_le (by linarith))⟩
  let K := shortOrder s
  let e : Option {ω : CubeVertex s // ω ≠ ∅} ≃ Fin K := Fintype.equivFin _
  let c (i : Fin K) : ℤ := (e.symm i).elim (u ⟨0, hs⟩) (fun ω => coefficient u ω.val)
  let τ (i : Fin K) (a : D) : ℤ × ℤ := match e.symm i with
    | none => (c i * draw a, 0)
    | some _ => (-c i * draw a, draw a)
  let Q := Finset.Icc ⌈P⌉ ⌊2 * P⌋
  let W (z : ℤ) : ℂ := ∑ q ∈ primes, if z = (q : ℤ) then ((primes.card : ℝ) * ν q / 2 : ℝ) else 0
  have hQ (q : ℕ) (hq : q ∈ primes) : (q : ℤ) ∈ Q := by
    have h := hband.2 q hq
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by simpa using h.2.1),
      Int.le_floor.mpr (by simpa using h.2.2.1)⟩
  have hw (z : ℤ) : ‖W z‖ ≤ 1 := by
    by_cases hz : ∃ q ∈ primes, z = (q : ℤ)
    · obtain ⟨q, hq, rfl⟩ := hz
      unfold W
      rw [Finset.sum_eq_single_of_mem q hq (fun j _ hj => by simp [Ne.symm hj]), ite_eq_left rfl]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        exact div_nonneg (mul_nonneg (by positivity) (hband.1.1 q hq)) (by norm_num))]
      have hc : (0 : ℝ) < primes.card := by exact_mod_cast (Finset.card_pos.mpr ⟨q,hq⟩)
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      calc
        _ ≤ (primes.card : ℝ) * (2 / (primes.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hband.2 q hq).2.2.2.2 hc.le
        _ = _ := by field_simp
    · have he : W z = 0 := by
        unfold W
        apply Finset.sum_eq_zero
        intro q hq
        exact ite_eq_right (fun hh => hz ⟨q,hq,hh⟩)
      simp [he]
  let b (i : Fin K) (z : ℤ × ℤ) : ℂ := match e.symm i with
    | none => W z.2
    | some ω => CubeSpec.conjugateAt ω.val (g (z.1 + c i * z.2))
  let F (z : ℤ × ℤ) : ℂ := g z.1 * if z.2 ∈ Q then (1 : ℂ) else 0
  let Jx := Finset.Icc (-(2 * (s : ℤ)) * (N : ℤ)) ((2 * (s : ℤ) + 1) * (N : ℤ))
  let Jq := Finset.Icc (0 : ℤ) ⌊2 * P⌋
  let J := Jx ×ˢ Jq
  have hgs : g.support ⊆ (sample N).integers := Finsupp.support_onFinset_subset
  have hgn (n : ℤ) : ‖g n‖ ≤ 1 := by
    rw [show g n = _ from truncate_apply N f n]
    by_cases hn : n ∈ (sample N).integers <;> simp [hn, hf]
  have hb (i : Fin K) (z : ℤ × ℤ) : ‖b i z‖ ≤ 1 := by
    unfold b
    split
    next => exact hw _
    next ω _ =>
      by_cases he : Even ω.val.card <;> simpa [CubeSpec.conjugateAt, he, conjugate] using hgn (z.1 + c i * z.2)
  have hbinv (i : Fin K) (a : D) (z : ℤ × ℤ) : b i (z + τ i a) = b i z := by
    cases he : e.symm i with
    | none => simp [b, τ, he]
    | some ω =>
      simp only [b, τ, he, Prod.fst_add, Prod.snd_add]
      congr 2
      ring
  have hcoeff (i : Fin K) : |(c i : ℝ)| ≤ 2 * s * ((N : ℝ) / P) := by
    unfold c
    cases e.symm i with
    | none =>
      simpa [coefficient] using vector_coefficient_bound (by positivity : 0 ≤ (N : ℝ) / P)
        hu ({⟨0, hs⟩} : CubeVertex s)
    | some ω => exact vector_coefficient_bound (by positivity) hu ω.val
  have hτ (i : Fin K) (a : D) :
      |((τ i a).1 : ℝ)| ≤ 2 * s * N ∧ 0 ≤ ((τ i a).2 : ℝ) ∧ ((τ i a).2 : ℝ) ≤ P := by
    have hh (t : ℝ) (ht : |t| ≤ 2 * s * ((N : ℝ) / P)) :
        |t * (draw a : ℝ)| ≤ 2 * s * N := calc
      _ ≤ (2 * s * ((N : ℝ) / P)) * P := by
        rw [abs_mul, abs_of_nonneg (hdraw a).1]
        exact mul_le_mul ht (hdraw a).2 (hdraw a).1 (by positivity)
      _ = _ := by field_simp
    cases he : e.symm i with
    | none =>
      simp only [τ, he, Int.cast_mul, Int.cast_zero, le_refl, true_and]
      exact ⟨hh _ (hcoeff i), by linarith⟩
    | some ω =>
      simp only [τ, he, Int.cast_mul, Int.cast_neg]
      exact ⟨hh _ (by simpa using hcoeff i), hdraw a⟩
  have hsupp (i : Fin K) (a : D) (z : ℤ × ℤ) (hz : z ∉ J) : F (z + τ i a) = 0 := by
    by_contra hfz
    have hpq : (z + τ i a).2 ∈ Q := by
      by_contra hn
      exact hfz (by change g (z + τ i a).1 * (if (z + τ i a).2 ∈ Q then (1 : ℂ) else 0) = 0; rw [ite_eq_right hn, mul_zero])
    have hn : (z + τ i a).1 ∈ (sample N).integers := by
      by_contra hn'
      have hh := Finsupp.notMem_support_iff.mp (fun h => hn' (hgs h))
      exact hfz (by change g (z + τ i a).1 * _ = 0; rw [hh, zero_mul])
    obtain ⟨h₁,h₂⟩ := mem_sample.mp hn
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp hpq
    have hq₁' : P ≤ (z.2 : ℝ) + ((τ i a).2 : ℝ) := by exact_mod_cast Int.ceil_le.mp hq₁
    have hq₂' : (z.2 : ℝ) + ((τ i a).2 : ℝ) ≤ 2 * P := by exact_mod_cast Int.le_floor.mp hq₂
    have hz₁ : (0 : ℝ) < (z.1 : ℝ) + ((τ i a).1 : ℝ) := by exact_mod_cast h₁
    have hz₂ : (z.1 : ℝ) + ((τ i a).1 : ℝ) ≤ N := by exact_mod_cast h₂
    have hr := abs_le.mp (hτ i a).1
    apply hz
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr ?_⟩⟩
    · exact_mod_cast (show -(2 * (s : ℝ)) * (N : ℝ) ≤ z.1 by linarith [hr.2])
    · exact_mod_cast (show (z.1 : ℝ) ≤ (2 * (s : ℝ) + 1) * (N : ℝ) by linarith [hr.1])
    · exact_mod_cast (show (0 : ℝ) ≤ z.2 by linarith [(hτ i a).2.2])
    · linarith [(hτ i a).2.1]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNR₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hC : 1 ≤ C := by unfold C; nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hJx : (Jx.card : ℝ) ≤ (4 * s + 2 : ℝ) * N := by
    unfold Jx
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by
      have hl : (0 : ℤ) ≤ 2 * s * N := by positivity
      have hr : (0 : ℤ) ≤ (2 * s + 1) * N := by positivity
      linarith)]
    push_cast
    linarith
  let R := C * (N : ℝ) * P
  have hR : 0 < R := mul_pos (mul_pos (by linarith) hNR) (by linarith)
  have hJ : (J.card : ℝ) ≤ R := by
    rw [show J = Jx ×ˢ Jq from rfl, Finset.card_product, Nat.cast_mul]
    calc
      _ ≤ ((4 * s + 2 : ℝ) * N) * (3 * P) :=
        mul_le_mul hJx (wider_prime_range_size P hP) (by positivity) (by positivity)
      _ = _ := by unfold R C; ring
  have hpow := cubeEliminationMean_power τ b F J R hR hJ hb hbinv hsupp Finset.univ
  have hτnone (a : D) : (τ (e none) a).2 = 0 := by simp [τ]
  have hlast := separated_cube_mean_le τ (e none) hτnone Q g
  -- Identify the two endpoints of the generic elimination.
  have hstart :
      cubeEliminationMean τ b F ∅ =
        ((N : ℂ) * (P : ℂ) / 2) * shortCorrelation N P primes ν g u := by
    have heven : Even (0 : ℕ) := by simp
    unfold cubeEliminationMean
    simp only [Finset.sdiff_empty, partialCube, Finset.powerset_empty, Finset.prod_singleton,
      Finset.sum_empty, add_zero, parityConj, Finset.card_empty, heven, ite_true,
      Fintype.expect_const]
    rw [finsum_eq_sum_of_support_subset _ (s := (sample N).integers ×ˢ Q)]
    · unfold shortCorrelation
      rw [Finset.sum_product]
      have hNp : (N : ℂ) * (P : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hN.ne')
        (by exact_mod_cast (show P ≠ 0 by linarith))
      have hZ (z : ℤ × ℤ) (hz : z.2 ∈ Q) :
          F z * (∏ j, b j z) = W z.2 *
            CubeSpec.cornerProduct (fun _ => ⇑g) z.1 (fun j => z.2 * u j) := by
        rw [← e.prod_comp, Fintype.prod_option]
        simp only [b, Equiv.symm_apply_apply]
        rw [show F z = g z.1 by simp [F, hz], CubeSpec.cornerProduct,
          Fintype.prod_eq_mul_prod_subtype_ne _ (∅ : CubeVertex s)]
        have he : CubeSpec.conjugateAt (∅ : CubeVertex s)
            (g (CubeSpec.position z.1 (fun j => z.2 * u j) ∅)) = g z.1 := by
          simp [CubeSpec.conjugateAt, CubeSpec.position]
        rw [he]
        have hprod : (∏ ω : {ω : CubeVertex s // ω ≠ ∅},
            CubeSpec.conjugateAt ω.val (g (z.1 + c (e (some ω)) * z.2))) =
            ∏ ω : {ω : CubeVertex s // ω ≠ ∅}, CubeSpec.conjugateAt ω.val
              (g (CubeSpec.position z.1 (fun j => z.2 * u j) ω.val)) := by
          apply Finset.prod_congr rfl
          intro ω _
          rw [show c (e (some ω)) = coefficient u ω.val by simp [c]]
          simp only [CubeSpec.position, coefficient]
          congr 2
          rw [mul_comm, Finset.mul_sum]
        rw [hprod]
        ring
      calc
        _ = ∑ n ∈ (sample N).integers, ∑ z ∈ Q, W z *
              CubeSpec.cornerProduct (fun _ => ⇑g) n (fun j => z * u j) := by
          exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun z hz => hZ (n,z) hz
        _ = ∑ n ∈ (sample N).integers, ∑ q ∈ primes, ((primes.card : ℝ) * ν q / 2 : ℝ) *
              CubeSpec.cornerProduct (fun _ => ⇑g) n (fun j => (q : ℤ) * u j) := by
          apply Finset.sum_congr rfl
          intro n _
          unfold W
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.sum_eq_single_of_mem (q : ℤ) (hQ q hq)]
          · simp
          · intro z _ hz
            rw [ite_eq_right hz, zero_mul]
        _ = _ := by
          rw [Finset.sum_comm]
          have he (z : ℂ) : ((N : ℂ) * (P : ℂ) / 2) * (z / ((N : ℂ) * (P : ℂ))) = z / 2 := by
            field_simp
            rw [mul_comm ((N : ℂ) * (P : ℂ)) z, mul_div_cancel_right₀ _ hNp]
          rw [he, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro q _
          rw [← Finset.mul_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring

    · rintro ⟨n,z⟩ hn
      by_contra hz
      apply hn
      change F (n,z) * _ = 0
      by_cases hq : z ∈ Q
      · have hns : n ∉ g.support := fun h => hz (Finset.mem_product.mpr ⟨hgs h,hq⟩)
        simp [F, Finsupp.notMem_support_iff.mp hns]
      · simp [F, hq]
  have hend :
      (𝔼 a : Fin K → D × D, ∑ x ∈ g.support,
        partialCube Finset.univ (⇑g) x (fun k => (τ k (a k).2).1 - (τ k (a k).1).1)) =
      CubeSpec.integerBox (fun i => shortDirections s hs P u (e.symm i)) g := by
    rw [sum_partialCube_box _ _ _ (by intro n hn; exact hn)]
    let H (i : Fin K) := shortDirections s hs P u (e.symm i)
    have hH (i : Fin K) : H i = A.map (fun a : ℕ => c i * (a : ℤ)) := rfl
    have he (i : Fin K) := multiset_map_draws (fun a : ℕ => c i * (a : ℤ)) A
    choose de hde using he
    let sig (i : Fin K) : D ≃ Fin ((H i).toList.length) :=
      (de i).trans (finCongr (congrArg (fun H : Multiset ℤ => H.toList.length) (hH i).symm))
    let swap (i : Fin K) : D × D ≃ D × D :=
      if e.symm i = none then Equiv.prodComm _ _ else Equiv.refl _
    let ed : (Fin K → D × D) ≃ CubeSpec.DirectionDraw H × CubeSpec.DirectionDraw H :=
      (Equiv.piCongrRight (fun i => (swap i).trans ((sig i).prodCongr (sig i)))).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)
    refine Fintype.expect_equiv ed _ _ ?_
    intro a
    apply Finset.sum_congr rfl
    intro x _
    apply partialCube_congr_shifts
    intro i _
    have hsig (d : D) : (H i).toList.get (sig i d) = c i * draw d := by
      unfold sig
      rw [Equiv.trans_apply]
      unfold draw
      convert hde i d using 1
      cases hH i
      rfl
    change _ = (H i).toList.get (sig i ((swap i) (a i)).1) -
      (H i).toList.get (sig i ((swap i) (a i)).2)
    cases he : e.symm i with
    | none =>
      have hswap : swap i (a i) = ((a i).2, (a i).1) := by simp [swap, he, Prod.swap]
      rw [hswap]
      simp only [hsig, τ, he]
    | some ω =>
      have hswap : swap i (a i) = a i := by simp [swap, he]
      rw [hswap]
      simp only [hsig, τ, he]
      ring
  have hEndBound : ‖cubeEliminationMean τ b F Finset.univ‖ ≤
      (Q.card : ℝ) * shortBox s hs P u g := by
    change _ ≤ (Q.card : ℝ) * (CubeSpec.integerBox (fun i => shortDirections s hs P u (e.symm i)) g).re
    rw [← hend]
    simpa [cubeEliminationMean, F] using hlast
  have hbox₀ : 0 ≤ shortBox s hs P u g := by
    change 0 ≤ (CubeSpec.integerBox (fun i => shortDirections s hs P u (e.symm i)) g).re
    apply (Box.integerBox_nonneg _ _ (by
      change 0 < Fintype.card (Option {ω : CubeVertex s // ω ≠ ∅})
      exact Fintype.card_pos) _).2
    intro i
    exact short_direction_nonempty _ hL
  have hinit :
      ‖cubeEliminationMean τ b F ∅‖ / R =
        ‖shortCorrelation N P primes ν g u‖ / (2 * C) := by
    rw [hstart, norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ P)]
    have ht : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [ht]
    unfold R
    field_simp
  rw [hinit, Finset.card_univ, Fintype.card_fin] at hpow
  refine hpow.trans ((div_le_div_of_nonneg_right hEndBound hR.le).trans ?_)
  apply (div_le_div_iff₀ hR hNR).mpr
  have hbQ := prime_range_size P hP
  have hCQ : (Q.card : ℝ) ≤ 3 * C * P := calc
    _ ≤ 3 * P := hbQ
    _ ≤ _ := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hCQ
    (mul_nonneg hbox₀ hNR.le)
  unfold R
  nlinarith

private theorem vectors_card_le (s : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    ((vectors s H).card : ℝ) ≤ (5 * H) ^ s := by
  unfold vectors
  rw [Fintype.card_piFinset_const, Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊2 * H⌋ + 1 - ⌈-2 * H⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    push_cast
    linarith [Int.floor_le (2 * H), Int.le_ceil (-2 * H)]
  · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
    linarith

private theorem vectors_nonempty (s : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    (vectors s H).Nonempty := by
  refine ⟨fun _ => 0, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · exact Int.ceil_nonpos.mpr (by linarith)
  · exact Int.floor_nonneg.mpr (by linarith)

private theorem expect_pow_le_expect_pow {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (x : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) (p : ℕ) :
    (finiteAverage S x) ^ p ≤ finiteAverage S (fun i => x i ^ p) := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hs : ∑ _i ∈ S, (S.card : ℝ)⁻¹ = 1 := by simp [hc]
  have hj := (convexOn_pow (𝕜 := ℝ) p).map_sum_le
    (w := fun _ : ι => (S.card : ℝ)⁻¹) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hs
    (fun i hi => Set.mem_Ici.mpr (hx i hi))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  simpa only [inv_mul_eq_div, finiteAverage, Finset.expect_eq_sum_div_card] using hj

private theorem shortBoxes_lower_of_lineCube {s N : ℕ} (hs : 0 < s) (hN : 0 < N)
    {P : ℝ} (hP : 1 ≤ P) (hH : 1 ≤ (N : ℝ) / P)
    (primes : Finset ℕ) (ν : ℕ → ℝ) (hband : QuantSpec.PrimeBandLaw P primes ν)
    (f : IntegerSequence) (hf : ∀ n ∈ (sample N).integers, ‖f n‖ ≤ 1)
    (δ ρ : ℝ) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hM : P * ρ ≤ (primes.card : ℝ))
    (hline : (N : ℝ) * ((N : ℝ) / P) ^ s * δ ≤
      weightedAverage primes ν (fun q => (lineCube s q (truncate N f)).re)) :
    (N : ℝ) / 3 * ((ρ * δ) / (5 ^ s * (2 * (3 * (4 * s + 2))))) ^ (2 ^ shortOrder s : ℕ) ≤
      finiteAverage (vectors s ((N : ℝ) / P)) (fun u => shortBox s hs P u (truncate N f)) := by
  let H := (N : ℝ) / P
  let V := vectors s H
  let g := truncate N f
  let A (u : Fin s → ℤ) := ‖shortCorrelation N P primes ν g u‖
  let B (u : Fin s → ℤ) := shortBox s hs P u g
  let K : ℝ := 2 * (3 * (4 * s + 2))
  have hK : 0 < K := by unfold K; positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hP' : 0 < P := by linarith
  have hH' : 0 < H := by unfold H; positivity
  have havg₀ : 0 ≤ finiteAverage V A := Finset.expect_nonneg fun _ _ => norm_nonneg _
  have hlower : (ρ * δ) / (5 ^ s * K) ≤ finiteAverage V (fun u => A u / K) := by
    have ht : (P * ρ) * ((N : ℝ) * H ^ s * δ) ≤ (5 * H) ^ s * ((N : ℝ) * P) * finiteAverage V A := calc
      _ ≤ (primes.card : ℝ) *
            weightedAverage primes ν (fun q => (lineCube s q g).re) :=
        mul_le_mul hM hline (by positivity) (Nat.cast_nonneg _)
      _ ≤ (V.card : ℝ) * ((N : ℝ) * P) * finiteAverage V A :=
        shortCorrelation_mean_lower hP' hN primes ν hband f
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (vectors_card_le s hH) (by positivity)) havg₀
    have hc : 0 < (N : ℝ) * P * H ^ s := by positivity
    have hm : ρ * δ ≤ 5 ^ s * finiteAverage V A := by
      apply le_of_mul_le_mul_left _ hc
      rw [mul_pow] at ht
      convert ht using 1 <;> ring
    rw [finiteAverage, ← Finset.expect_div]
    apply (div_le_div_iff₀ (by positivity : 0 < (5 : ℝ) ^ s * K) hK).mpr
    calc
      _ ≤ (5 ^ s * (V.expect A)) * K := mul_le_mul_of_nonneg_right hm hK.le
      _ = _ := by ring
  have hp := pow_le_pow_left₀ (show 0 ≤ (ρ * δ) / (5 ^ s * K) by positivity)
    hlower (2 ^ shortOrder s : ℕ)
  have hj := expect_pow_le_expect_pow V (vectors_nonempty s hH'.le) (fun u => A u / K)
    (fun _ _ => by positivity) (2 ^ shortOrder s : ℕ)
  have hupper := (hp.trans hj).trans (Finset.expect_le_expect (fun u hu =>
    norm_shortCorrelation_pow_le hs hN hP primes ν hband f hf u hu))
  change _ ≤ finiteAverage V B
  change ((ρ * δ) / (5 ^ s * K)) ^ (2 ^ shortOrder s : ℕ) ≤
    V.expect (fun u => 3 * B u / N) at hupper
  rw [← Finset.expect_div, ← Finset.mul_expect] at hupper
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3 / N by positivity)
  change (3 / (N : ℝ)) * ((N : ℝ) / 3 * ((ρ * δ) / (5 ^ s * K)) ^ (2 ^ shortOrder s : ℕ)) ≤
    (3 / (N : ℝ)) * (V.expect B)
  rw [div_mul_eq_mul_div]
  calc
    _ = ((ρ * δ) / (5 ^ s * K)) ^ (2 ^ shortOrder s : ℕ) := by field_simp
    _ ≤ (3 * (V.expect B)) / (N : ℝ) := hupper
    _ = _ := by ring

theorem short_boxes : DenseBoxesSpec.shortBoxesStatement.{w,u,v} := by
  intro ι l t h P X N primes ν d₀ J j f B hh
  obtain ⟨C, hC, hline⟩ := line_cube.{w,u,v} l t h P X N primes ν d₀ J j f B hh
  obtain ⟨hscale, hj, _, ⟨c, d, hc, _, hN⟩, Ctest, _, htest⟩ := hh
  obtain ⟨C₀, hC₀, hband⟩ := hscale.2
  let s := max 2 (d₀ + 1)
  have hs : 0 < s := by dsimp [s]; omega
  let p := 2 ^ shortOrder s
  let K : ℝ := 2 * (3 * (4 * s + 2))
  let loss : ℝ := 3 * (5 ^ s * K) ^ p
  have hloss : 0 < loss := by unfold loss K; positivity
  let D := max C C₀
  have hD : 0 ≤ D := hC.le.trans (le_max_left _ _)
  refine ⟨D + 1, by linarith, ?_⟩
  filter_upwards [hline, htest, hband, hscale.1.2.1,
    sample_length_eventually hj hscale.1 hc (hN.mono fun _ hi => hi.1),
    hscale.1.1.eventually_ge_atTop (max 1 (2 * (p : ℝ) + |Real.log loss|))]
    with i hl hf hb hsc hNi ht
  intro _
  have ht₁ : 1 ≤ t i := (le_max_left _ _).trans ht
  have ht₀ : 0 < t i := by linarith
  have hCp : t i ^ C ≤ t i ^ D := Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_left _ _)
  have hC₀p : t i ^ C₀ ≤ t i ^ D := Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_right _ _)
  have hfin := shortBoxes_lower_of_lineCube hs hNi.1 hsc.2.le (by linarith [hNi.2])
    (primes i) (ν i) hb.2.2.1 (f i) hf.1 (Real.exp (-(t i ^ C))) (Real.exp (-(t i ^ C₀)))
    (Real.exp_pos _).le (Real.exp_pos _).le hb.2.2.2 (by simpa [Real.exp_neg, div_eq_mul_inv] using hl)
  have he :
      (N i : ℝ) / 3 * ((Real.exp (-(t i ^ C₀)) * Real.exp (-(t i ^ C))) /
        (5 ^ s * K)) ^ p =
      (N i : ℝ) / (loss * Real.exp ((p : ℝ) * (t i ^ C + t i ^ C₀))) := by
    rw [← Real.exp_add, show -(t i ^ C₀) + -(t i ^ C) = -(t i ^ C + t i ^ C₀) by ring,
      Real.exp_neg, Real.exp_nat_mul, div_pow, inv_pow]
    unfold loss
    field_simp
  have hcLoss : Real.log loss ≤ |Real.log loss| * t i ^ D := calc
    _ ≤ |Real.log loss| := le_abs_self _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow ht₁ hD) (abs_nonneg _)
  have hmajor : loss * Real.exp ((p : ℝ) * (t i ^ C + t i ^ C₀)) ≤ Real.exp (t i ^ (D + 1)) := by
    nth_rw 1 [← Real.exp_log hloss]
    rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_add_one ht₀.ne']
    calc
      _ ≤ (2 * (p : ℝ) + |Real.log loss|) * t i ^ D := by
        have hh := mul_le_mul_of_nonneg_left (add_le_add hCp hC₀p) (Nat.cast_nonneg (α := ℝ) p)
        linarith
      _ ≤ _ := by
        rw [mul_comm (t i ^ D)]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ht) (by positivity)
  change (N i : ℝ) / 3 * ((Real.exp (-(t i ^ C₀)) * Real.exp (-(t i ^ C))) /
    (5 ^ s * K)) ^ p ≤ _ at hfin
  rw [he] at hfin
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hmajor).trans hfin

end
end LocalUniformity.DenseBoxes
