import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvBaseCase
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteFourier
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel
import Mathlib.Algebra.Order.BigOperators.Expect
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.InvBaseCase

noncomputable section

private def autocorrelation {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) (h : G) : ℂ :=
  𝔼 x : G, f (x + h) * conjugate (f x)

private theorem cubeProduct_two {G : Type*} [AddCommGroup G]
    (f : G → ℂ) (x : G) (h : Fin 2 → G) :
    CubeSpec.cornerProduct (fun _ => f) x h =
      conjugate (f (x + h 0) * conjugate (f x)) * (f (x + h 1 + h 0) * conjugate (f (x + h 1))) := by
  classical
  have e : (Finset.univ : Finset (CubeVertex 2)) = {∅, {0}, {1}, {0, 1}} := by decide
  unfold CubeSpec.cornerProduct
  rw [e]
  have h₀ : (∅ : CubeVertex 2) ∉ ({ {0}, {1}, {0, 1}} : Finset (CubeVertex 2)) := by decide
  have h₁ : ({0} : CubeVertex 2) ∉ ({ {1}, {0, 1}} : Finset (CubeVertex 2)) := by decide
  have h₂ : ({1} : CubeVertex 2) ∉ ({ {0, 1}} : Finset (CubeVertex 2)) := by decide
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [Finset.prod_insert h₀, Finset.prod_insert h₁, Finset.prod_insert h₂, Finset.prod_singleton]
  simp [CubeSpec.conjugateAt, CubeSpec.position, conjugate, hne, add_assoc, add_comm (h 1) (h 0)]
  ring

/-- The second shift makes the two bases independent in the autocorrelation square. -/
private theorem cubeMean_autocorrelation {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) :
    CubeSpec.groupCubeMean (j := 2) (fun _ => f) =
      (↑(𝔼 h : G, ‖autocorrelation f h‖ ^ 2) : ℂ) := by
  classical
  let d (h x : G) := f (x + h) * conjugate (f x)
  let e : (G × (Fin 2 → G)) ≃ (G × (G × G)) :=
    (Equiv.prodComm G (Fin 2 → G)).trans
      (((piFinTwoEquiv fun _ : Fin 2 => G).prodCongr (Equiv.refl G)).trans
        ((Equiv.prodAssoc G G G).trans ((Equiv.refl G).prodCongr (Equiv.prodComm G G))))
  calc
    _ = 𝔼 p : G × (G × G), conjugate (d p.1 p.2.1) * d p.1 (p.2.1 + p.2.2) := by
      unfold CubeSpec.groupCubeMean finiteAverage
      apply Fintype.expect_equiv e
      intro p
      exact cubeProduct_two f p.1 p.2
    _ = 𝔼 p : G × (G × G), conjugate (d p.1 p.2.1) * d p.1 p.2.2 := by
      let reindex : (G × (G × G)) ≃ (G × (G × G)) :=
        { toFun := fun ⟨h, x, k⟩ => (h, x, x + k)
          invFun := fun ⟨h, x, y⟩ => (h, x, y - x)
          left_inv := by rintro ⟨h, x, k⟩; simp
          right_inv := by rintro ⟨h, x, y⟩; simp [add_comm x] }
      exact Fintype.expect_equiv reindex _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      rw [show (↑(𝔼 h : G, ‖autocorrelation f h‖ ^ 2) : ℂ) =
        Complex.ofRealHom (𝔼 h : G, ‖autocorrelation f h‖ ^ 2) from rfl,
        map_expect]
      apply Finset.expect_congr rfl
      intro h _
      change (𝔼 p : G × G, (starRingEnd ℂ) (d h p.1) * d h p.2) = _
      rw [← Finset.univ_product_univ,
        Finset.expect_product' _ _ (fun x y => (starRingEnd ℂ) (d h x) * d h y),
        ← Finset.expect_mul_expect, ← map_expect (starRingEnd ℂ)]
      change (starRingEnd ℂ) (autocorrelation f h) * autocorrelation f h =
        Complex.ofReal (‖autocorrelation f h‖ ^ 2)
      rw [Complex.ofReal_pow]
      exact Complex.conj_mul' (autocorrelation f h)

/-- Averaging over the difference of two independent bases squares the Fourier modulus. -/
private theorem coefficient_autocorrelation {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) (χ : AddChar G ℂ) :
    FiniteFourierSpec.coefficient (autocorrelation f) χ =
      (↑(‖FiniteFourierSpec.coefficient f χ‖ ^ 2) : ℂ) := by
  classical
  let g (x : G) := f x * conjugate (χ x)
  have hprod (x h : G) :
      f (x + h) * conjugate (f x) * conjugate (χ h) =
        g (x + h) * conjugate (g x) := by
    have hu : χ x * conjugate (χ x) = 1 := by
      change χ x * (starRingEnd ℂ) (χ x) = 1
      rw [Complex.mul_conj', FiniteFourier.unitary χ x]
      norm_num
    dsimp only [g]
    simp only [conjugate, AddChar.map_add_eq_mul, star_mul', star_star] at hu ⊢
    calc
      _ = (f (x + h) * star (f x) * star (χ h)) * (χ x * star (χ x)) := by rw [hu, mul_one]
      _ = _ := by ring
  calc
    _ = 𝔼 h : G, 𝔼 x : G, f (x + h) * conjugate (f x) * conjugate (χ h) := by
      simp only [FiniteFourierSpec.coefficient,
        finiteAverage, autocorrelation, Finset.expect_mul]
    _ = 𝔼 x : G, 𝔼 h : G, g (x + h) * conjugate (g x) := by
      simp_rw [hprod]
      exact Finset.expect_comm _ _ _
    _ = 𝔼 x : G, 𝔼 y : G, g y * conjugate (g x) := by
      apply Finset.expect_congr rfl
      intro x _
      exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    _ = _ := by
      change (𝔼 x : G, 𝔼 y : G, g y * (starRingEnd ℂ) (g x)) = _
      rw [Finset.expect_comm]
      rw [← Fintype.expect_mul_expect]
      rw [← map_expect (starRingEnd ℂ), Complex.ofReal_pow]
      exact Complex.mul_conj' (FiniteFourierSpec.coefficient f χ)

private theorem cubeMean_fourier {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) :
    (CubeSpec.groupCubeMean (j := 2) (fun _ => f)).re =
      ∑ χ : AddChar G ℂ, ‖FiniteFourierSpec.coefficient f χ‖ ^ 4 := by
  classical
  rw [cubeMean_autocorrelation, Complex.ofReal_re]
  change finiteAverage Finset.univ (fun h => ‖autocorrelation f h‖ ^ 2) = _
  rw [← FiniteFourier.parseval (autocorrelation f)]
  apply Finset.sum_congr rfl
  intro χ _
  rw [coefficient_autocorrelation, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  ring

private def segmentInterval (N : ℕ) : ShortInterval := ⟨0, (N : ℝ)⟩

private theorem segment_integers (N : ℕ) :
    (segmentInterval N).integers = (initialSegment N).map ⟨Int.ofNat, Int.ofNat_injective⟩ := by
  ext z
  simp only [segmentInterval, ShortInterval.integers, zero_add, Int.floor_natCast,
    Int.floor_zero, Finset.mem_Ioc, Finset.mem_map, initialSegment, Finset.mem_Icc,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨z.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg h₁.le⟩ <;> omega
  · rintro ⟨n, ⟨h₁, h₂⟩, rfl⟩
    change 0 < (n : ℤ) ∧ (n : ℤ) ≤ (N : ℤ)
    omega

private theorem segment_card (N : ℕ) : (segmentInterval N).integers.card = N := by
  rw [segment_integers, Finset.card_map, initialSegment, Nat.card_Icc]
  omega

open private interval_cast_inj from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private theorem extended_oneBounded {N : ℕ} {f : IntegerSequence} (hN : 0 < N)
    (hf : InvRankDataSpec.OneBoundedOnSegment N f) (y : ZMod (16 * N)) :
    ‖BoxSpec.cyclicExtend (16 * N) (segmentInterval N).integers f y‖ ≤ 1 := by
  classical
  let I := segmentInterval N
  by_cases hy : ∃ n ∈ I.integers, (n : ZMod (16 * N)) = y
  · obtain ⟨n, hn, rfl⟩ := hy
    have hinj := interval_cast_inj I (m := 16 * N) (by rw [segment_card]; omega)
    have he : BoxSpec.cyclicExtend (16 * N) I.integers f (n : ZMod (16 * N)) = f n := by
      unfold BoxSpec.cyclicExtend
      rw [Finset.sum_eq_single n]
      · simp
      · intro a ha hne
        exact ite_eq_right (fun h => hne (hinj ha hn h))
      · exact fun h => (h hn).elim
    rw [he]
    rw [segment_integers] at hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hn
    exact hf a ha
  · have he : BoxSpec.cyclicExtend (16 * N) I.integers f y = 0 := by
      apply Finset.sum_eq_zero
      exact fun n hn => ite_eq_right (fun h => hy ⟨n, hn, h⟩)
    rw [he, norm_zero]
    norm_num

/-- The cube-count factor is at least `1 / (27 * 16 ^ 3)` on the extended group. -/
private theorem extended_cube_lower {N : ℕ} (hN : 0 < N) [NeZero (16 * N)]
    (f : IntegerSequence) {δ : ℝ} (hδ : 0 < δ)
    (hu : δ ≤ CubeSpec.intervalGowers 2 (segmentInterval N) f) :
    δ ^ 4 / 110592 ≤
      (CubeSpec.groupCubeMean (j := 2)
        (fun _ => BoxSpec.cyclicExtend (16 * N) (segmentInterval N).integers f)).re := by
  let I := segmentInterval N
  let K := (CubeSpec.intervalCubes 2 I).card
  have hK := (Cube.intervalCube_count 2 I (by rw [segment_card]; exact hN)).1
  have hK' : (N : ℝ) ^ 3 ≤ 27 * (K : ℝ) := by
    rw [segment_card] at hK
    exact_mod_cast hK
  let T := (CubeSpec.intervalCubeMean (j := 2) I (fun _ => f)).re
  have hT : 0 ≤ T := (Box.intervalCube_nonneg I f (j := 2) (by decide)).2
  have hu' : δ ≤ T ^ ((4 : ℝ)⁻¹) := by
    simpa only [CubeSpec.intervalGowers, CubeSpec.intervalGowersType, show (2 : ℝ) ^ 2 = 4 by norm_num]
      using hu
  have hpow := pow_le_pow_left₀ hδ.le hu' 4
  have hp : δ ^ 4 ≤ T := by
    exact hpow.trans_eq (by
      simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hT (n := 4) (by decide))
  have hcoef : (1 : ℝ) / 110592 ≤ (K : ℝ) / (16 * (N : ℝ)) ^ 3 := by
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hK']
  rw [Box.intervalCube_transfer I (fun _ => f) (j := 2) (m := 16 * N)
    (by rw [segment_card]; omega)]
  have he : (K : ℂ) / ((16 * N : ℕ) : ℂ) ^ (2 + 1) =
      Complex.ofReal ((K : ℝ) / (16 * (N : ℝ)) ^ 3) := by
    push_cast
    norm_num
  change δ ^ 4 / 110592 ≤ (((K : ℂ) / ((16 * N : ℕ) : ℂ) ^ (2 + 1)) *
    CubeSpec.intervalCubeMean (j := 2) I (fun _ => f)).re
  rw [he, Complex.re_ofReal_mul]
  calc
    _ = (1 / 110592) * δ ^ 4 := by ring
    _ ≤ ((K : ℝ) / (16 * (N : ℝ)) ^ 3) * T :=
      mul_le_mul hcoef hp (by positivity) (by positivity)

private theorem large_coefficient {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {δ : ℝ}
    (h : δ ^ 4 / 110592 ≤ (CubeSpec.groupCubeMean (j := 2) (fun _ => f)).re) :
    ∃ χ : AddChar G ℂ, δ ^ 2 / 4096 ≤ ‖FiniteFourierSpec.coefficient f χ‖ := by
  classical
  let a (χ : AddChar G ℂ) := ‖FiniteFourierSpec.coefficient f χ‖
  have ha (χ) : 0 ≤ a χ := norm_nonneg _
  have h₂ : ∑ χ, a χ ^ 2 ≤ 1 := by
    unfold a
    rw [FiniteFourier.parseval]
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
  rw [cubeMean_fourier] at h
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have h₄ : (∑ ψ, a ψ ^ 4) ≤ a χ ^ 2 := calc
    _ ≤ ∑ ψ, a ψ ^ 2 * a χ ^ 2 := by
      apply Finset.sum_le_sum
      intro ψ _
      rw [show a ψ ^ 4 = a ψ ^ 2 * a ψ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha ψ) (hmax ψ (Finset.mem_univ _)) 2)
        (sq_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right h₂ (sq_nonneg (a χ))
  refine ⟨χ, ?_⟩
  change δ ^ 2 / 4096 ≤ a χ
  by_contra! hs
  have hl := pow_lt_pow_left₀ hs (ha χ) (n := 2) (by decide)
  nlinarith only [h.trans h₄, hl]

/-- The Fourier coefficient averages over the whole group of size `16 * N`. -/
private theorem interval_mean_eq_coefficient {N : ℕ} (f : IntegerSequence) [NeZero (16 * N)]
    (χ : AddChar (ZMod (16 * N)) ℂ) :
    FiniteFourierSpec.coefficient (BoxSpec.cyclicExtend (16 * N) (segmentInterval N).integers f) χ =
      (16 : ℂ)⁻¹ * finiteAverage (initialSegment N) (fun n => f n * conjugate (χ (n : ZMod (16 * N)))) := by
  classical
  change (𝔼 y : ZMod (16 * N), (∑ n ∈ (segmentInterval N).integers,
    if (n : ZMod (16 * N)) = y then f n else 0) * conjugate (χ y)) =
      (16 : ℂ)⁻¹ * (𝔼 n ∈ initialSegment N, f n * conjugate (χ (n : ZMod (16 * N))))
  simp_rw [Finset.sum_mul, Finset.expect_sum_comm Finset.univ (segmentInterval N).integers,
    ite_mul, zero_mul]
  simp only [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.card_univ, ZMod.card, segment_integers, Finset.sum_map,
    Function.Embedding.coeFn_mk, Int.ofNat_eq_natCast, Int.cast_natCast, initialSegment, Nat.card_Icc,
    Nat.add_sub_cancel]
  simp only [div_eq_inv_mul]
  push_cast
  simp only [mul_inv, mul_assoc, Finset.mul_sum]

open InvSizeSpec InvRankDataSpec

private theorem inverse_threshold {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    {C : ℕ} (hC : 4 ≤ C) :
    Real.exp (-power (inverseParameter δ) C) ≤ δ ^ 2 / 4096 := by
  let A := inverseParameter δ
  have hA : 2 ≤ A := by
    unfold A inverseParameter
    have hlog := Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith : 1 * δ ≤ 1))
    linarith
  have hp : A ^ 4 ≤ A ^ C := pow_le_pow_right₀ (by linarith) hC
  have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA 3
  have h₄ : 8 * A ≤ A ^ 4 := by
    have h := mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ A)
    nlinarith only [h]
  have hbound : 12 + 2 * Real.log (1 / δ) ≤ power A C := by
    change _ ≤ A ^ C
    have hAeq : A = 2 + Real.log (1 / δ) := rfl
    linarith
  calc
    _ ≤ Real.exp (-(12 + 2 * Real.log (1 / δ))) := Real.exp_le_exp.mpr (neg_le_neg hbound)
    _ = (Real.exp (12 : ℝ))⁻¹ * δ ^ 2 := by
      rw [Real.exp_neg, Real.exp_add, mul_comm (2 : ℝ), Real.exp_mul,
        Real.exp_log (by positivity : 0 < 1 / δ), Real.rpow_two]
      field_simp
    _ ≤ _ := by
      have he : (4096 : ℝ) ≤ Real.exp 12 := by
        have hb : (2 : ℝ) ≤ Real.exp 1 := by have h := Real.add_one_le_exp (1 : ℝ); norm_num at h; exact h
        calc
          (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
          _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) hb 12
          _ = Real.exp 12 := Real.exp_one_pow 12
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) he) (sq_nonneg _)

theorem inverseU2 : InvBaseCaseSpec.inverseU2Statement := by
  classical
  obtain ⟨S, hS⟩ := CircleModel.circle 1 (by decide)
  obtain ⟨F, hF, _, phase⟩ := CircleModel.cyclicCharacter S
  obtain ⟨D, hD⟩ := exists_nat_gt (S.basis.lipschitzNorm F)
  let C := max 4 D
  have hC : 4 ≤ C := le_max_left _ _
  refine ⟨C, ?_⟩
  intro δ hδ hδupper A N hN f hf hu
  have hA : 2 ≤ A := by
    dsimp [A, inverseParameter]
    have hlog := Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith : 1 * δ ≤ 1))
    linarith
  have hpower : (C : ℝ) ≤ power A C := calc
    _ ≤ (2 : ℝ) ^ C := by exact_mod_cast (Nat.lt_two_pow_self (n := C)).le
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hA C
  have hQ : power A C ≤ Q A C := by
    have h := Real.add_one_le_exp (power A C)
    unfold Q
    linarith
  have hn : 0 < N := hN.1
  let : NeZero (16 * N) := ⟨by omega⟩
  let f₀ := BoxSpec.cyclicExtend (16 * N) (segmentInterval N).integers f
  obtain ⟨χ, hχ⟩ := large_coefficient f₀ (extended_oneBounded hn hf)
    (extended_cube_lower hn f hδ hu)
  obtain ⟨r, rfl⟩ := (FiniteFourierSpec.cyclicCharacters (16 * N)).surjective χ
  let a : ℤ := r.val
  have ha : (a : ZMod (16 * N)) = r := by simp [a]
  obtain ⟨g, hg⟩ := phase (16 * N) (by omega) a
  let B : Nilsequence.{0, 0} 1 := ⟨CircleModelSpec.realLine, S.manifold, 1, S.basis, g, F⟩
  have hB (n : ℕ) :
      B.eval n = FiniteFourierSpec.cyclicCharacters (16 * N) r (n : ZMod (16 * N)) := by
    calc
      _ = additivePhase ((a : ℝ) * ((n : ℤ) : ℝ) / ((16 * N : ℕ) : ℝ)) := (hg n).2
      _ = _ := by
        simpa only [ha, Int.cast_natCast] using (FiniteFourier.cyclicPhase (16 * N) a (n : ℤ)).symm
  have h1 : (1 : ℝ) ≤ power A C := by
    have : (4 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  have hLip : S.basis.lipschitzNorm F ≤ Q A C :=
    hD.le.trans ((by exact_mod_cast (le_max_right 4 D) : (D : ℝ) ≤ C).trans (hpower.trans hQ))
  have hheight : S.basis.structureConstantsHeightAtMost (Q A C) := by
    intro i j k
    obtain ⟨q, hq, hq'⟩ := hS i j k
    exact ⟨q, hq, hq'.trans (h1.trans hQ)⟩
  have hdim : ControlledCount A C B.dimension := by
    change ((1 : ℕ) : ℝ) ≤ power A C
    simpa using h1
  refine ⟨B, hdim, hheight, hF.2.1, hLip, hF.2.2, ?_⟩
  change Real.exp (-power A C) ≤ ‖finiteAverage (initialSegment N) (fun n : ℕ =>
    f n * conjugate (B.eval n))‖
  simp_rw [hB]
  have he := interval_mean_eq_coefficient (N := N) f
    (FiniteFourierSpec.cyclicCharacters (16 * N) r)
  change δ ^ 2 / 4096 ≤ ‖FiniteFourierSpec.coefficient
    (BoxSpec.cyclicExtend (16 * N) (segmentInterval N).integers f)
      (FiniteFourierSpec.cyclicCharacters (16 * N) r)‖ at hχ
  rw [he, norm_mul, norm_inv, Complex.norm_ofNat] at hχ
  exact (inverse_threshold hδ hδupper hC).trans
    (hχ.trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)))

end

end LocalUniformity.InvBaseCase
