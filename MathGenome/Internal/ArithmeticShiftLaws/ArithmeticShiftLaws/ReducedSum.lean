import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SmallPrimePart
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EvaluationBasis
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ReducedSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Filter MeasureTheory Finset
open scoped BigOperators Topology Matrix

namespace ArithmeticShiftLaws

open ReducedSumSpec
open LocalUniformity (primesUpTo mem_primesUpTo)
open ShiftLimits.ProcessSpec (marginal empiricalLaw shiftedRow)

noncomputable section

abbrev sitewiseSum := @ReducedSumSpec.sitewiseSum

open private ae_prefix_mem prefix_real_eq_count prefix_real_lt_iff from
  MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SmallPrimePart

private theorem tight_of_eventually_bounded_tails {N : ℕ → ℕ} (hN : IsCutoffSequence N)
    (X : ℕ → ℕ → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ j in atTop,
      (uniformPrefix (N j) (hN.1 j) : Measure ℕ) {n | R < ‖X j n‖} <
        ENNReal.ofReal ε) :
    IsTight N hN X := by
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hR
  let S : ℝ := ∑ j ∈ range J, ∑ n ∈ Icc 1 (N j), ‖X j n‖
  refine ⟨max R S, fun j => ?_⟩
  by_cases hj : J ≤ j
  · exact (measure_mono (fun n hn => (le_max_left R S).trans_lt hn)).trans_lt (hJ j hj)
  · have hzero : (uniformPrefix (N j) (hN.1 j) : Measure ℕ)
        {n | max R S < ‖X j n‖} = 0 := by
      have hae : ∀ᵐ n ∂(uniformPrefix (N j) (hN.1 j) : Measure ℕ),
          ‖X j n‖ ≤ max R S := by
        filter_upwards [ae_prefix_mem (N j) (hN.1 j)] with n hn
        have hn' : n ∈ Icc 1 (N j) := mem_Icc.mpr hn
        have hj' : j ∈ range J := mem_range.mpr (by omega)
        have hb : ‖X j n‖ ≤ S :=
          (single_le_sum (f := fun n => ‖X j n‖) (fun _ _ => norm_nonneg _) hn').trans
            (single_le_sum (f := fun k => ∑ l ∈ Icc 1 (N k), ‖X k l‖)
              (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hj')
        exact hb.trans (le_max_right R S)
      simpa only [not_le] using ae_iff.mp hae
    rw [hzero]
    exact ENNReal.ofReal_pos.mpr hε

theorem reducedSumTight : reducedSumTightStatement := by
  classical
  intro r m hm hli N hN c ht i
  let F : ℕ → ℕ → ℂ := fun j n => ∑ k, c j k * m k n
  obtain ⟨d, hd⟩ := exists_invertible_evaluation (fun k (n : ℕ+) => m k n) hli
  let a (k : Fin r) : ℕ := d k
  let A : Matrix (Fin r) (Fin r) ℂ := Matrix.of (fun k l => m l (a k))
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  let D := (univ.sup a) + 1
  let Q := univ.biUnion (fun k => (a k).primeFactors)
  let ds := univ.image a
  have hQ : IsPrimeSet Q := by
    intro p hp
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hk
  have hds : ∀ b ∈ ds, 0 < b ∧ b ≤ D := by
    intro b hb
    obtain ⟨k, _, rfl⟩ := mem_image.mp hb
    exact ⟨(d k).2, (le_sup (f := a) (mem_univ k)).trans (Nat.le_succ _)⟩
  have hav (v : ℕ) (hv : Avoids v Q) (k : Fin r) : (a k).Coprime v := by
    by_contra hc
    obtain ⟨p, hp, ha, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact hv p (mem_biUnion.mpr ⟨k, mem_univ _, Nat.mem_primeFactors.mpr
      ⟨hp, ha, (d k).2.ne'⟩⟩) hpv
  apply tight_of_eventually_bounded_tails hN
  intro ε hε
  obtain ⟨y, B, K, _, hy⟩ :=
    smallPrimePartTransfer N hN F ht 1 le_rfl D Q ds (Nat.succ_pos _) hQ hds ε hε
  simp only [one_mul, Nat.floor_natCast] at hy
  let R : ℝ := (∑ u ∈ range (B + 1), ‖m i u‖) *
    (∑ k, ‖A⁻¹ i k‖ * max K 0)
  refine ⟨R, ?_⟩
  filter_upwards [hy] with j hj
  refine (measure_mono_ae ?_).trans_lt hj
  filter_upwards [ae_prefix_mem (N j) (hN.1 j)] with n hn
  intro hnR hgood
  obtain ⟨hwin, ⟨hv, _⟩, havoid, hobs⟩ := hgood
  let u := primePart (primesUpTo y) n
  let v := primeFreePart (primesUpTo y) n
  have hpy : IsPrimeSet (primesUpTo y) :=
    fun p hp => ((mem_primesUpTo y p).mp hp).1
  obtain ⟨hu, _, _, _, huv, hprod⟩ :=
    primeParts_spec (primesUpTo y) n hpy (show 0 < n from hn.1)
  let x (l : Fin r) := c j l * m l v
  let b (k : Fin r) := F j (a k * v)
  have hb : A *ᵥ x = b := by
    funext k
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, x, b, F]
    apply sum_congr rfl
    intro l _
    rw [(hm l).2 (a k) v (d k).2 hv (hav v havoid k)]
    ring
  have hx : A⁻¹ *ᵥ b = x := by
    rw [← hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  have hxb : ‖x i‖ ≤ ∑ k, ‖A⁻¹ i k‖ * max K 0 := by
    rw [← hx]
    change ‖∑ k, A⁻¹ i k * b k‖ ≤ _
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((hobs (a k) (mem_image_of_mem a (mem_univ k))).trans (le_max_left _ _)) (norm_nonneg _)
  have humem : u ∈ range (B + 1) := mem_range.mpr (Nat.lt_succ_of_le hwin.2)
  have hub : ‖m i u‖ ≤ ∑ w ∈ range (B + 1), ‖m i w‖ :=
    single_le_sum (fun _ _ => norm_nonneg _) humem
  have heq : c j i * m i n = m i u * x i := by
    have hprod' : u * v = n := hprod
    calc
      c j i * m i n = c j i * m i (u * v) := by rw [hprod']
      _ = m i u * x i := by
        rw [(hm i).2 u v hu hv huv]
        dsimp [x]
        ring
  exact (not_lt_of_ge (show ‖c j i * m i n‖ ≤ R by
    rw [heq, norm_mul]
    exact mul_le_mul hub hxb (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _))) hnR

open private map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract

private theorem continuous_sitewiseSum (r : ℕ) :
    Continuous (sitewiseSum (r := r)) := by
  apply continuous_pi
  intro h
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply h)

private theorem map_jointEmpiricalLaw_sum {r : ℕ} (e : Fin r → ℂ)
    (rows : Fin r → ℕ → ℂ) (N : ℕ+) :
    (jointEmpiricalLaw e rows N).map sitewiseSum =
      ordinaryEmpiricalLaw (∑ i, e i) (fun n => ∑ i, rows i n) N := by
  unfold jointEmpiricalLaw ShiftLawSpec.jointEmpiricalLaw ordinaryEmpiricalLaw
    ShiftLawSpec.ordinaryEmpiricalLaw empiricalLaw
  rw [map_map _ (measurable_of_countable _) (continuous_sitewiseSum r).measurable]
  congr 1
  funext n h
  simp only [Function.comp_apply, sitewiseSum, ReducedSumSpec.sitewiseSum, shiftedRow,
    CoreSpec.signedExtension]
  split <;> simp_all

theorem reducedSumShiftLimits : reducedSumShiftLimitsStatement := by
  intro r m hm hli N c _ d e μ
  let X (i : Fin r) (n : ℕ) := c i * m i n
  let F (n : ℕ) := ∑ i, X i n
  let d' : ℂ := ∑ i, e i
  change ShiftLawSpec.IsOrdinaryShiftLimit d (fun _ => F) N μ ↔
    ∃ ν, IsJointShiftLimit e (fun _ => X) N ν ∧ μ = ν.map sitewiseSum
  rw [Extract.defaultIndependent d d' (fun _ => F) N μ]
  have hsum :
      Continuous (fun ν : ProcessLaw (Fin r → ℂ) => ν.map sitewiseSum) :=
    ProbabilityMeasure.continuous_map (continuous_sitewiseSum r)
  constructor
  · rintro ⟨φ, hφ, hN, hlim⟩
    change Tendsto (fun j => ordinaryEmpiricalLaw d' F (N (φ j))) atTop (𝓝 μ) at hlim
    let M : ℕ → ℕ+ := N ∘ φ
    have hM : Tendsto (fun j => (M j : ℕ)) atTop atTop := hN
    have hzero : ExtractSpec.TightLaws (fun j => marginal 0 (ordinaryEmpiricalLaw d' F (M j))) := by
      have hcont : Continuous (fun ν : ProcessLaw ℂ => marginal 0 ν) :=
        ProbabilityMeasure.continuous_map (continuous_apply 0)
      exact Extract.weakLimitTight _ _ (hcont.continuousAt.tendsto.comp hlim)
    have ht := (Extract.tightNormTails M d' (fun _ => F) hM).mpr hzero
    have hi (i : Fin r) :
        ExtractSpec.TightLaws (fun j => marginal 0 (ordinaryEmpiricalLaw (e i) (X i) (M j))) :=
      (Extract.tightNormTails M (e i) (fun _ => X i) hM).mp
        (reducedSumTight m hm hli _ ⟨fun j => (M j).2, hM⟩ (fun _ => c) ht i)
    obtain ⟨_, ν, ψ, hψ, hNψ, hlimψ⟩ :=
      @Extract.jointExtraction (Fin r) inferInstance (fun _ => ℂ)
        (fun _ => inferInstance) (fun _ => inferInstance)
        (fun _ => inferInstance) (fun _ => inferInstance) M e (fun _ => X) hM hi
    change Tendsto (fun j => jointEmpiricalLaw e X (M (ψ j))) atTop (𝓝 ν) at hlimψ
    refine ⟨ν, ⟨φ ∘ ψ, hφ.comp hψ, hNψ, hlimψ⟩, ?_⟩
    apply tendsto_nhds_unique (hlim.comp hψ.tendsto_atTop)
    simpa only [Function.comp_def, map_jointEmpiricalLaw_sum, M, d', F] using
      hsum.continuousAt.tendsto.comp hlimψ
  · rintro ⟨ν, ⟨φ, hφ, hN, hlim⟩, rfl⟩
    change Tendsto (fun j => jointEmpiricalLaw e X (N (φ j))) atTop (𝓝 ν) at hlim
    refine ⟨φ, hφ, hN, ?_⟩
    simpa only [Function.comp_def, map_jointEmpiricalLaw_sum] using
      hsum.continuousAt.tendsto.comp hlim

theorem reducedSumCounterexample : reducedSumCounterexampleStatement := by
  classical
  refine ⟨⟨Nat.cast_one, fun a b _ _ _ => Nat.cast_mul a b⟩, ?_, ?_⟩
  · intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (h.injective rfl)
  intro N hN
  have hnot : ¬ IsTight N hN (fun _ n => (n : ℂ)) := by
    intro ht
    obtain ⟨K, hK⟩ := ht (1 / 2) (by norm_num)
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt K
    let L := L₀ + 1
    have hL : K < (L : ℝ) := hL₀.trans_le (by dsimp [L]; exact_mod_cast Nat.le_succ L₀)
    obtain ⟨j, hj⟩ := (hN.2.eventually (eventually_ge_atTop (2 * L))).exists
    have htail := (prefix_real_lt_iff (N j) (hN.1 j) _ (by norm_num)).mpr (hK j)
    rw [prefix_real_eq_count] at htail
    have hsub : Icc L (N j) ⊆ (Icc 1 (N j)).filter (fun n : ℕ => K < ‖(n : ℂ)‖) := by
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hn₂⟩, ?_⟩
      simpa only [Complex.norm_natCast] using hL.trans_le (by exact_mod_cast hn₁ : (L : ℝ) ≤ n)
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hhalf : N j ≤ 2 * ((Icc 1 (N j)).filter (fun n : ℕ => K < ‖(n : ℂ)‖)).card := by omega
    have hhalf' : (N j : ℝ) ≤ 2 * (((Icc 1 (N j)).filter (fun n : ℕ => K < ‖(n : ℂ)‖)).card : ℝ) := by
      exact_mod_cast hhalf
    have hpos : (0 : ℝ) < N j := by exact_mod_cast hN.1 j
    have hlt := (div_lt_iff₀ hpos).mp htail
    linarith
  refine ⟨?_, hnot, ?_⟩
  · intro ε hε
    refine ⟨0, fun j => ?_⟩
    simpa using ENNReal.ofReal_pos.mpr hε
  · intro ht
    apply hnot
    intro ε hε
    obtain ⟨K, hK⟩ := ht ε hε
    exact ⟨K, fun j => by simpa only [norm_neg] using hK j⟩

end

end ArithmeticShiftLaws
