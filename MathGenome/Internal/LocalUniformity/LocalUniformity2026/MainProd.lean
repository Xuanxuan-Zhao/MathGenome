import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MainProd
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FactorSeparation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Arith
import Mathlib.Algebra.Order.BigOperators.Expect

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cubes
open Filter
open scoped BigOperators

namespace LocalUniformity.MainProd

private theorem centre_sum_eq {j L : ℕ} {X : ℝ} (hX : 0 ≤ X)
    (g : ArithmeticSequence) (c : CubeDataSpec.CubeTuple j) (hc : c ∈ CubeDataSpec.cubes j L) :
    (∑ n ∈ (ShortInterval.mk X X).integers,
      CubeSpec.cornerProduct (fun _ b => zeroExtend g (n + b)) c.1 c.2) =
      ∑ n ∈ TruncCubeSpec.centers X,
        ∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
          (g (n + (CubeSpec.position c.1 c.2 ω).toNat)) := by
  have hNat (n : ℕ) :
      n ∈ TruncCubeSpec.centers X ↔ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
    simp [TruncCubeSpec.centers, Nat.floor_lt hX, Nat.le_floor_iff (by positivity : 0 ≤ 2 * X)]
  have hInt (n : ℤ) :
      n ∈ (ShortInterval.mk X X).integers ↔ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
    simp [ShortInterval.integers, Int.floor_lt, Int.le_floor, two_mul]
  symm
  refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    exact (hInt _).mpr (by simpa using (hNat n).mp hn)
  · intro n _ m _ hnm
    exact Int.ofNat_injective hnm
  · intro n hn
    have hn' := (hInt n).mp hn
    have hn₀ : 0 ≤ n := by exact_mod_cast hX.trans hn'.1.le
    have he := Int.toNat_of_nonneg hn₀
    have he' : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast he
    exact ⟨n.toNat, (hNat _).mpr (by simpa only [he'] using hn'), he⟩
  · intro n _
    unfold CubeSpec.cornerProduct
    refine Finset.prod_congr rfl fun ω _ => ?_
    have hpos := (CubeData.mem_cubes.mp hc ω).1
    have hsum : 0 < (n : ℤ) + CubeSpec.position c.1 c.2 ω := by omega
    change CubeSpec.conjugateAt ω (g (n + (CubeSpec.position c.1 c.2 ω).toNat)) =
      CubeSpec.conjugateAt ω (zeroExtend g ((n : ℤ) + CubeSpec.position c.1 c.2 ω))
    simp only [zeroExtend, ite_eq_left hsum,
      Int.toNat_add (Int.natCast_nonneg n) (by omega : 0 ≤ CubeSpec.position c.1 c.2 ω),
      Int.toNat_natCast]

private theorem nonzero_of_bias.{u,v} {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ) {η X H : ℝ}
    (hη : 0 < η) (hX : 0 < X) (hH : 0 < H) {f : ArithmeticSequence}
    (hbias : η * X * H ≤ AtomSpec.localUniformity F f X H) :
    ¬ ModelSpec.ZeroOnPositive f := by
  intro hf
  have hz : ∀ n : ℤ, zeroExtend f n = 0 := by
    intro n
    by_cases hn : 0 < n
    · exact (ite_eq_left hn).trans (hf n.toNat (by omega))
    · exact ite_eq_right hn
  have hb : η * X * H ≤ 0 := by
    simpa [AtomSpec.localUniformity, AtomSpec.localCorrelation, hz] using hbias
  exact (not_le_of_gt (by positivity : 0 < η * X * H)) hb

set_option maxHeartbeats 400000 in
theorem positiveProduct_conditional.{u,v}
    (positiveCentres : CubesSpec.positiveIntegerCentresStatement.{u,v}) :
    MainProdSpec.positiveProductStatement.{u,v} := by
  classical
  intro N k dim M B F hF η hη
  obtain ⟨δ, X₁, H₀, hδ, hcentres⟩ := positiveCentres B F hF η hη
  refine ⟨δ / 2, H₀, by positivity, ?_⟩
  intro A C
  have hj : 2 ≤ k + 1 := Nat.succ_le_succ hF.1
  obtain ⟨X₂, hsep⟩ := eventually_atTop.mp
    (FactorSeparation.separation (k + 1) hj A C (δ / 2) (by positivity))
  refine ⟨max 1 (max X₁ X₂), ?_⟩
  intro X H f a hX hH hadm hf hmul hchoice hbias hq hτ
  have hX₁ : X₁ ≤ X := (le_max_of_le_right (le_max_left X₁ X₂)).trans hX
  have hX₂ : X₂ ≤ X := (le_max_of_le_right (le_max_right X₁ X₂)).trans hX
  have hXpos : 0 < X := zero_lt_one.trans_le ((le_max_left _ _).trans hX)
  obtain ⟨L, hL, hLH, hb⟩ := hcentres X H f a hX₁ hH hadm hf hmul hchoice hbias
  refine ⟨L, hL, hLH, (by linarith), ?_⟩
  intro z hz
  have hnz := nonzero_of_bias F hη hXpos hadm.1 hbias
  have hone : f 1 = 1 := Arith.multiplicative_at_one f hmul (by
    simpa only [ModelSpec.ZeroOnPositive, not_forall, not_imp, exists_prop] using hnz)
  have hLbound : (L : ℝ) ≤ X + 1 := by
    linarith [(abs_le.mp hLH).2, hadm.2]
  let _ : NeZero (a.xi.level : ℕ) := ⟨a.xi.level.ne_zero⟩
  have hlevel : a.xi.character.conductor = (a.xi.level : ℕ) := a.xi.primitive
  have hq' : (a.xi.level : ℝ) ≤ modelLog X ^ C := by
    simpa only [hlevel] using hq
  have hτ' : |a.tau| ≤ 3 * X ^ A := by
    nlinarith [Real.rpow_nonneg hXpos.le A]
  let g := modelSequence (modelCutoff X) f a.xi.character a.tau
  let s := CubeDataSpec.cubes (k + 1) L
  let S (c : CubeDataSpec.CubeTuple (k + 1)) : ℂ :=
    (X : ℂ)⁻¹ * ∑ n ∈ TruncCubeSpec.centers X,
      ∏ ω : CubeVertex (k + 1), CubeSpec.conjugateAt ω
        (g (n + (CubeSpec.position c.1 c.2 ω).toNat))
  let P (c : CubeDataSpec.CubeTuple (k + 1)) : ℂ :=
    CubePhaseSpec.realFactor X a.tau c *
      ∏ p : PadicSpec.cutoffPrimes (modelCutoff X),
        @PadicSpec.localCubeIntegral _ p.val.val ⟨p.val.property⟩
          (@PadicSpec.localFactor _ a.xi.character f a.tau p.val.val
            ⟨p.val.property⟩ (z p.val.val)) c
  have hmean : CubesSpec.integerCentreMean (k + 1) (ModelSpec.model f X a) X L =
      s.expect (fun c => (S c).re) := by
    rw [CubesSpec.integerCentreMean, ModelSpec.model, ite_eq_right hnz]
    change Complex.re (s.expect _) = _
    calc
      _ = (s.expect S).re := congrArg Complex.re (Finset.expect_congr rfl fun c hc => by
        dsimp [S, g]
        rw [centre_sum_eq hXpos.le _ c hc, div_eq_inv_mul])
      _ = _ := map_expect (Complex.reLm.restrictScalars ℚ≥0) S s
  have hbound : s.expect (fun c => (S c).re) ≤ s.expect (fun c => ‖P c‖ + δ / 2) := by
    apply Finset.expect_le_expect
    intro c hc
    have herr : ‖S c - P c‖ ≤ δ / 2 :=
      hsep X hX₂ a.xi.character a.xi.primitive hq' f hf hmul hone a.tau hτ' z hz L c hLbound hc
    calc
      (S c).re ≤ ‖S c‖ := Complex.re_le_norm _
      _ = ‖(S c - P c) + P c‖ := by rw [sub_add_cancel]
      _ ≤ ‖S c - P c‖ + ‖P c‖ := norm_add_le _ _
      _ ≤ ‖P c‖ + δ / 2 := by linarith
  have hn : s.Nonempty := by
    rw [hmean] at hb
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.expect_empty] at hb
    linarith
  rw [Finset.expect_add_distrib, Finset.expect_const hn] at hbound
  have hp : MainProdSpec.factorProductMean (j := k + 1) f X a z L =
      s.expect (fun c => ‖P c‖) := by
    apply Finset.expect_congr rfl
    intro c _
    simp only [P, norm_mul, norm_prod]
  rw [hmean] at hb
  rw [hp]
  linarith

end LocalUniformity.MainProd

universe v8_closure_6f314334b5813020_u0 v8_closure_6f314334b5813020_u1
theorem _root_.«LocalUniformity».«MainProd».«positiveProduct» : _root_.«LocalUniformity».«MainProdSpec».«positiveProductStatement».{v8_closure_6f314334b5813020_u0, v8_closure_6f314334b5813020_u1} :=
  @_root_.«LocalUniformity».«MainProd».«positiveProduct_conditional».{v8_closure_6f314334b5813020_u0, v8_closure_6f314334b5813020_u1} (@_root_.«LocalUniformity».«Cubes».«positiveIntegerCentres».{v8_closure_6f314334b5813020_u0, v8_closure_6f314334b5813020_u1})
