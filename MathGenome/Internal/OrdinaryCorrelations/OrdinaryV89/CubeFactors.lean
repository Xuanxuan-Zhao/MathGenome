import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeFactors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubePhase

open scoped BigOperators

namespace OrdinaryV89.CubeFactors

noncomputable section

open CubeFactorsSpec
open LocalUniformity

abbrev positiveCubes : positiveCubesType := CubeFactorsSpec.positiveCubes
abbrev primeComponents : primeComponentsType := @CubeFactorsSpec.primeComponents
abbrev localCharacter : localCharacterType := @CubeFactorsSpec.localCharacter
abbrev localCoefficient : localCoefficientType := @CubeFactorsSpec.localCoefficient
abbrev localFactor : localFactorType := @CubeFactorsSpec.localFactor
abbrev localCubeIntegral : localCubeIntegralType := @CubeFactorsSpec.localCubeIntegral
abbrev realFactor : realFactorType := @CubeFactorsSpec.realFactor
abbrev factorProductMean : factorProductMeanType := @CubeFactorsSpec.factorProductMean

theorem mem_positiveCubes : memPositiveCubesStatement :=
  CubeData.mem_cubes

theorem prime_components : primeComponentsStatement :=
  Padic.prime_components

theorem local_character : localCharacterStatement :=
  Padic.local_character

theorem local_coefficient_zero : localCoefficientZeroStatement := by
  intro q ξ f hf
  exact Padic.local_coefficient_zero ξ f hf.2 ⟨1, Nat.one_pos, hf.1.symm ▸ one_ne_zero⟩

theorem local_factor_at_zero : localFactorAtZeroStatement := by
  intro q ξ f τ p _ z
  simp [CubeFactorsSpec.localFactor, PadicSpec.localFactor]

theorem local_factor_bound : localFactorBoundStatement :=
  Padic.local_factor_bound

theorem local_factor_measurable : localFactorMeasurableStatement :=
  Padic.local_factor_measurable

theorem model_decomposition : modelDecompositionStatement := by
  intro f X a hb hf hq z hz n hn
  have hf1 : f 1 ≠ 0 := hf.1.symm ▸ one_ne_zero
  have hnonzero : ¬ ModelSpec.ZeroOnPositive f := fun hfzero => hf1 (hfzero 1 Nat.one_pos)
  have hlevel : ((a.xi.level : ℕ) : ℝ) ≤ modelCutoff X := by
    rwa [← a.xi.primitive]
  have hprimes (p : ℕ) (hp : p ∈ (a.xi.level : ℕ).primeFactors) : (p : ℝ) ≤ modelCutoff X :=
    (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)).trans hlevel
  simpa only [ModelSpec.model, ite_eq_right hnonzero] using
    Padic.local_decomposition (modelCutoff X) a.xi.character a.xi.primitive hprimes
      f hb hf.2 ⟨1, Nat.one_pos, hf1⟩ a.tau z hz n hn

theorem local_cube_bound : localCubeBoundStatement := by
  intro j q hq ξ f hf τ p hp z hz c
  exact Padic.local_cube p (localFactor ξ f τ p z)
    (local_factor_measurable ξ f τ p z) (local_factor_bound ξ f hf τ p z hz) c

theorem real_factor_bound : realFactorBoundStatement :=
  CubePhase.norm_realFactor_le_one

theorem factor_product_mean_bounds : factorProductMeanBoundsStatement := by
  classical
  intro j f X a N hf hX z hz
  let s := positiveCubes j N
  let S := PadicSpec.cutoffPrimes (modelCutoff X)
  let g (p : S) (c : CubeDataSpec.CubeTuple j) : ℝ :=
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    ‖localCubeIntegral p.val.val (localFactor a.xi.character f a.tau p.val.val (z p.val.val)) c‖
  let F (c : CubeDataSpec.CubeTuple j) : ℝ :=
    ‖realFactor X a.tau c‖ * ∏ p : S, g p c
  have hn (p : S) (c : LocalUniformity.CubeDataSpec.CubeTuple j) : 0 ≤ g p c := norm_nonneg _
  have hle (p : S) (c : LocalUniformity.CubeDataSpec.CubeTuple j) : g p c ≤ 1 := by
    let : Fact p.val.val.Prime := ⟨p.val.property⟩
    have hp : p.val.val ∈ primesUpTo (modelCutoff X) := by
      obtain ⟨r, _, hr⟩ := Finset.mem_map.mp p.property
      exact (congrArg Subtype.val hr) ▸ r.property
    exact (local_cube_bound a.xi.character f hf a.tau p.val.val (z p.val.val) (hz _ hp) c).2
  change 0 ≤ Finset.expect s F ∧ Finset.expect s F ≤ 1
  constructor
  · calc
      0 = Finset.expect s (fun _ => (0 : ℝ)) := (s.expect_const_zero).symm
      _ ≤ Finset.expect s F := Finset.expect_le_expect fun c _ =>
        mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun p _ => hn p c)
  · obtain hs | hs := s.eq_empty_or_nonempty
    · rw [hs, Finset.expect_empty]
      exact zero_le_one
    · calc
        Finset.expect s F ≤ Finset.expect s (fun _ => (1 : ℝ)) := by
          apply Finset.expect_le_expect
          intro c hc
          have hprod : 0 ≤ ∏ p : S, g p c := Finset.prod_nonneg fun p _ => hn p c
          exact (mul_le_of_le_one_left hprod (real_factor_bound hX hc a.tau)).trans
            (Finset.prod_le_one₀ (fun p _ => hn p c) (fun p _ => hle p c))
        _ = 1 := Finset.expect_const hs 1

end
end OrdinaryV89.CubeFactors
