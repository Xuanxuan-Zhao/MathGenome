import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.BCHCubic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.BCHMatrixSum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalMatrixProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.RealAdo
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ConvergentBCH
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Filter Function Set
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator Topology

noncomputable section

namespace GeoEleven.C02.ConvergentBCH

open BCHPolynomials (B map_B)
open BCHMajorant (majorant majorant_nonneg summable_majorant)
open Specs.GeoEleven.C02.ConvergentBCH (convergentBCHType)

attribute [local instance 100] LieRing.ofAssociativeRing

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

private theorem eventually_exp_injOn_zero (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] :
    ∃ U ∈ 𝓝 (0 : A), InjOn (NormedSpace.exp : A → A) U := by
  let e := ContinuousLinearEquiv.refl ℝ A
  have h : HasStrictFDerivAt NormedSpace.exp (e : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero
  let d := h.toOpenPartialHomeomorph NormedSpace.exp
  exact ⟨d.source, d.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, d.injOn⟩

private theorem norm_comparison {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) (hf : Injective f) :
    ∃ K L : ℝ, 0 < K ∧ 0 ≤ L ∧
      (∀ x, ‖f x‖ ≤ K * ‖x‖) ∧ (∀ x, ‖x‖ ≤ L * ‖f x‖) := by
  let g := f.leftInverse.toContinuousLinearMap
  let l := f.toContinuousLinearMap
  refine ⟨‖l‖ + 1, ‖g‖, by positivity, norm_nonneg _, ?_, ?_⟩
  · intro x
    exact (l.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
  · intro x
    have hx : g (f x) = x := f.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf) x
    simpa only [hx] using g.le_opNorm (f x)

section LocalProduct

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "expG" => (Specs.GeoEleven.Exponential.expValue (E := E) (G := G))
local instance : LieRing (GroupLieAlgebra I G) :=
  Specs.GeoEleven.TangentLie.tangentLieRingValue
local instance : LieAlgebra ℝ (GroupLieAlgebra I G) :=
  Specs.GeoEleven.TangentLie.tangentLieAlgebraValue

private theorem eventually_log_and_sum {n : ℕ} [Nonempty (Fin n)]
    (ρ : GroupLieAlgebra I G →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (d : PartialDiffeomorph I I E G ∞)
    (hzero : 0 ∈ d.source) (hone : (1 : G) ∈ d.target) (hd : EqOn expG d d.source) :
    ∀ᶠ p : E × E in 𝓝 (0, 0),
      p.1 ∈ d.source ∧ p.2 ∈ d.source ∧ expG p.1 * expG p.2 ∈ d.target ∧
      ρ (d.symm (expG p.1 * expG p.2)) = BCHMatrixSum.sum (ρ p.1) (ρ p.2) := by
  let A := Matrix (Fin n) (Fin n) ℝ
  letI : CompleteSpace A := FiniteDimensional.complete ℝ A
  let f₀ : E →ₗ[ℝ] A := ρ.toLinearMap
  let f : E →L[ℝ] A := f₀.toContinuousLinearMap
  let ab : E × E → A × A := fun p => (f p.1, f p.2)
  let prodG : E × E → G := fun p => expG p.1 * expG p.2
  let z : E × E → E := fun p => d.symm (prodG p)
  letI : ContinuousMul G := continuousMul_of_contMDiffMul I ∞
  have hf := f.continuous
  have hab : Continuous ab := (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  have hab0 : ab (0, 0) = (0, 0) := by simp [ab]
  have htend : Tendsto ab (𝓝 (0, 0)) (𝓝 (0, 0)) := hab0 ▸ hab.continuousAt
  have he : Continuous (expG : E → G) := (Exponential.contMDiff_exp (E := E) (G := G)).continuous
  have hprod : Continuous prodG := (he.comp continuous_fst).mul (he.comp continuous_snd)
  have hexp0 : expG 0 = 1 := Exponential.exp_zero (E := E) (G := G)
  have hprod0 : prodG (0, 0) = 1 :=
    (congrArg₂ (· * ·) hexp0 hexp0).trans (one_mul 1)
  have hd0 : d 0 = 1 := (hd hzero).symm.trans hexp0
  have hz0 : z (0, 0) = 0 := by
    change d.symm (prodG (0, 0)) = 0
    exact (congrArg d.symm (hprod0.trans hd0.symm)).trans (d.left_inv hzero)
  have hz : ContinuousAt z (0, 0) :=
    (d.toOpenPartialHomeomorph.continuousAt_symm (hprod0.symm ▸ hone)).comp hprod.continuousAt
  obtain ⟨U, hU, hinj⟩ := eventually_exp_injOn_zero A
  have hzu : ∀ᶠ p in 𝓝 (0, 0), f (z p) ∈ U := by
    have ht : Tendsto (fun p => f (z p)) (𝓝 (0, 0)) (𝓝 (f (z (0, 0)))) :=
      hf.continuousAt.tendsto.comp hz.tendsto
    rw [(congrArg f hz0).trans f.map_zero] at ht
    exact ht hU
  have hsu : ∀ᶠ p in 𝓝 (0, 0), BCHMatrixSum.sum (f p.1) (f p.2) ∈ U :=
    (BCHMatrixSum.tendsto_sum_zero.comp htend) hU
  have hsmall : ∀ᶠ p in 𝓝 (0, 0), ‖f p.1‖ + ‖f p.2‖ < Real.log 2 := by
    refine htend (show {x : A × A | ‖x.1‖ + ‖x.2‖ < Real.log 2} ∈ 𝓝 (0, 0) from ?_)
    exact (isOpen_lt (continuous_fst.norm.add continuous_snd.norm) continuous_const).mem_nhds
      (by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hx : ∀ᶠ p : E × E in 𝓝 (0, 0), p.1 ∈ d.source :=
    continuous_fst.continuousAt (d.open_source.mem_nhds hzero)
  have hy : ∀ᶠ p : E × E in 𝓝 (0, 0), p.2 ∈ d.source :=
    continuous_snd.continuousAt (d.open_source.mem_nhds hzero)
  have hmul : ∀ᶠ p : E × E in 𝓝 (0, 0), prodG p ∈ d.target ∧
      NormedSpace.exp (f (z p)) = NormedSpace.exp (f p.1) * NormedSpace.exp (f p.2) :=
    LocalMatrixProduct.exp_log_mul (E := E) (G := G) n ρ d hzero hd
  filter_upwards [hx, hy, hmul, hzu, hsu, hsmall] with p hpx hpy hp hpz hps hpm
  exact ⟨hpx, hpy, hp.1, hinj hpz hps
    (hp.2.trans (BCHMatrixSum.exp_sum (f p.1) (f p.2) hpm).symm)⟩

end LocalProduct

/-- The same universal BCH series gives the logarithmic product in every real
finite-dimensional Lie group. -/
theorem convergentBCH : convergentBCHType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hfin : FiniteDimensional ℝ E := inferInstance
  let toContinuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (l : E →ₗ[ℝ] F) : E →L[ℝ] F := l.toContinuousLinearMap
  let modelAdd : AddCommGroup E := inferInstance
  have cancelTruncation (a b c e t : E) : 0 + a + b + (c + e) + t - (a + b + c + e) = t := by
    rw [zero_add, ← add_assoc (a + b), add_sub_cancel_left]
  letI : LieRing E := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ E := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : AddCommGroup E := modelAdd
  dsimp only
  let expG : E → G := Specs.GeoEleven.Exponential.expValue (G := G)
  let term (n : ℕ) (p : E × E) : E := B n p.1 p.2
  obtain ⟨d, hd₀, hd₁, hd, _⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  obtain ⟨n, hn, ρ, hρ⟩ := @D02.RealAdo.realAdo E _ _ hfin
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A := Matrix (Fin n) (Fin n) ℝ
  let f₀ : E →ₗ[ℝ] A := ρ.toLinearMap
  let f : E →L[ℝ] A := toContinuous f₀
  obtain ⟨K, L, hK, hL, hupper, hlower⟩ := @norm_comparison E A _ _ hfin _ _ _ f₀ hρ
  have hsize (p : E × E) : ‖ρ p.1‖ + ‖ρ p.2‖ ≤ K * (‖p.1‖ + ‖p.2‖) := by
    rw [mul_add]
    exact add_le_add (hupper p.1) (hupper p.2)
  have hcoeff (p : E × E) (j : ℕ) : ‖term j p‖ ≤ L * ‖B j (ρ p.1) (ρ p.2)‖ := by
    have h := hlower (term j p)
    change ‖term j p‖ ≤ L * ‖ρ (B j p.1 p.2)‖ at h
    rwa [map_B] at h
  let R := Real.log 2 / 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : 0 < R := half_pos hlog
  have hR' : R < Real.log 2 := half_lt_self hlog
  let q := normSeminorm ℝ A
  have hq₁ : q 1 = 1 := (norm_one : ‖(1 : A)‖ = 1)
  have hqmul (a b : A) : q (a * b) ≤ q a * q b := norm_mul_le a b
  obtain ⟨C, hC, htail⟩ := BCHMajorant.tail_norm_B_le R hR hR'
  obtain ⟨ε, hε, heq⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_log_and_sum ρ d hd₀ hd₁ hd)
  let r := min ε (R / K)
  have hr : 0 < r := lt_min hε (div_pos hR hK)
  let U : Set (E × E) := {p | ‖p.1‖ + ‖p.2‖ < r}
  have hrad (p : E × E) (hp : p ∈ U) : ‖ρ p.1‖ + ‖ρ p.2‖ ≤ R :=
    (hsize p).trans (by
      have hs : ‖p.1‖ + ‖p.2‖ ≤ R / K :=
        (show ‖p.1‖ + ‖p.2‖ < r from hp).le.trans (min_le_right _ _)
      simpa only [mul_comm K] using (le_div_iff₀ hK).mp hs)
  let major (j : ℕ) := L * (majorant j * R ^ j)
  have hmajor : Summable major := (summable_majorant R hR hR').mul_left L
  have hbound (j : ℕ) (p : E × E) (hp : p ∈ U) : ‖term j p‖ ≤ major j := by
    apply (hcoeff p j).trans
    apply mul_le_mul_of_nonneg_left _ hL
    exact (BCHMajorant.norm_B_le q hq₁ hqmul (ρ p.1) (ρ p.2) j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hrad p hp) _) (majorant_nonneg _))
  refine ⟨d, hd₀, hd₁, hd, r, L * C * K ^ 4, hr, by positivity, ?_, ?_, ?_⟩
  · exact tendstoUniformlyOn_tsum_nat hmajor hbound
  · apply tendstoUniformlyOn_tsum_nat hmajor
    intro j p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound j p hp
  · intro p hp
    change ‖p.1‖ + ‖p.2‖ < r at hp
    have hpball : p ∈ Metric.ball (0, 0) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖p - (0 : E × E)‖ < ε
      rw [sub_zero, Prod.norm_def]
      exact (max_le (le_add_of_nonneg_right (norm_nonneg p.2))
        (le_add_of_nonneg_left (norm_nonneg p.1))).trans_lt (hp.trans_le (min_le_left _ _))
    obtain ⟨hx, hy, htarget, hmatrix⟩ := heq p hpball
    have ha : Summable (fun j => ‖term j p‖) :=
      hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbound j p hp)
    have hs : Summable (fun j => term j p) := ha.of_norm
    have hsum : d.symm (expG p.1 * expG p.2) = ∑' j, term j p := by
      apply hρ
      have hmap := f.map_tsum hs
      change ρ (∑' j, term j p) = ∑' j, ρ (term j p) at hmap
      rw [hmap]
      change _ = ∑' j, ρ (B j p.1 p.2)
      simp only [map_B]
      exact hmatrix
    refine ⟨hx, hy, htarget, ha, hsum, ?_⟩
    have hsplit := hs.sum_add_tsum_nat_add 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hsplit
    simp only [term, BCHPolynomials.B_zero, BCHCubic.B_one,
      BCHCubic.B_two, BCHCubic.B_three] at hsplit
    change ‖d.symm (expG p.1 * expG p.2) -
      (p.1 + p.2 + (1 / 2 : ℝ) • ⁅p.1, p.2⁆ +
        (1 / 12 : ℝ) • ⁅p.1, ⁅p.1, p.2⁆⁆ + (1 / 12 : ℝ) • ⁅p.2, ⁅p.2, p.1⁆⁆)‖ ≤ _
    rw [hsum]
    dsimp only [term]
    rw [← hsplit]
    refine le_trans (b := ‖∑' j : ℕ, B (j + 4) p.1 p.2‖) (le_of_eq ?_) ?_
    · exact congrArg (fun x : E => ‖x‖)
        (cancelTruncation (p.1 + p.2) ((1 / 2 : ℝ) • ⁅p.1, p.2⁆)
          ((1 / 12 : ℝ) • ⁅p.1, ⁅p.1, p.2⁆⁆) ((1 / 12 : ℝ) • ⁅p.2, ⁅p.2, p.1⁆⁆)
          (∑' j : ℕ, B (j + 4) p.1 p.2))
    have has := (summable_nat_add_iff 4).2 ha
    have hmat := (summable_nat_add_iff 4).2
      (BCHMajorant.summable_norm_B q hq₁ hqmul R hR hR' (ρ p.1) (ρ p.2) (hrad p hp))
    calc
      ‖∑' j : ℕ, B (j + 4) p.1 p.2‖ ≤ ∑' j : ℕ, ‖B (j + 4) p.1 p.2‖ :=
        norm_tsum_le_tsum_norm has
      _ ≤ ∑' j : ℕ, L * q (B (j + 4) (ρ p.1) (ρ p.2)) :=
        has.tsum_le_tsum (fun j => hcoeff p (j + 4)) (hmat.mul_left L)
      _ ≤ L * (C * (‖ρ p.1‖ + ‖ρ p.2‖) ^ 4) := by
        rw [hmat.tsum_mul_left L]
        exact mul_le_mul_of_nonneg_left (htail q hq₁ hqmul _ _ (hrad p hp)) hL
      _ ≤ L * C * K ^ 4 * (‖p.1‖ + ‖p.2‖) ^ 4 := by
        rw [← mul_assoc, mul_assoc (L * C), ← mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hsize p) 4)
          (mul_nonneg hL hC)

end GeoEleven.C02.ConvergentBCH
