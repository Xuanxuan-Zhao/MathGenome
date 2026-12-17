import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AEndpoint
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AArrayData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.APhaseEstimates
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.AEndpoint

open AEndpointSpec
open ComplexShiftLimits
open ShiftLimits (Phase)

noncomputable section

theorem weightedCorrelation_eq : weightedCorrelation_eqStatement := by
  intro k d N ψ h v
  rfl

private theorem sum_prefix_indicator_le (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (M : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    (∑ n ∈ s, if n ≤ M then b else 0) ≤ (M : ℝ) * b := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hb
  exact_mod_cast (show (s.filter (· ≤ M)).card ≤ M from by
    have hcard : (Finset.Icc 1 M).card = M := by simp
    calc
      _ ≤ (Finset.Icc 1 M).card := ?_
      _ = M := hcard
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn, hnM⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨hs n hn, hnM⟩)

/-- A summand changes only if a shifted entry lies at or below zero. -/
theorem endpointBound : endpointBoundStatement := by
  classical
  intro k d N ψ h f
  let M : ℕ := ∑ i, (-h i).toNat
  let P (n : ℕ) : ℂ := AArrayDataSpec.weightAt ψ n *
    ∏ i, ((f i).circleExtend ((n : ℤ) + h i) : ℂ)
  let Z (n : ℕ) : ℂ := AArrayDataSpec.weightAt ψ n *
    ∏ i, (f i).zeroExtend ((n : ℤ) + h i)
  change ‖(∑ n ∈ Finset.Icc 1 N, P n) / (N : ℂ) -
      (∑ n ∈ Finset.Icc 1 N, Z n) / (N : ℂ)‖ ≤ (M : ℝ) / (N : ℝ)
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hP (n : ℕ) : ‖P n‖ ≤ 1 := by
    dsimp [P]
    rw [norm_mul, norm_prod]
    simpa using AArrayData.norm_weightAt_le_one ψ (n : ℤ)
  have hterm (n : ℕ) : ‖P n - Z n‖ ≤ if n ≤ M then 1 else 0 := by
    by_cases hgood : ∀ i, 0 < (n : ℤ) + h i
    · have heq : P n = Z n := by
        unfold P Z
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        simp [Phase.circleExtend, Phase.zeroExtend, OrdinaryV89.zeroExtend,
          LocalUniformity.zeroExtend, Phase.toArithmeticSequence, hgood i]
      rw [heq, sub_self, norm_zero]
      split <;> norm_num
    · push Not at hgood
      obtain ⟨i, hi⟩ := hgood
      have hiM : (-h i).toNat ≤ M :=
        Finset.single_le_sum (f := fun j => (-h j).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hnM : n ≤ M := by omega
      have hZ : Z n = 0 := by
        unfold Z
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
          simp [Phase.zeroExtend, OrdinaryV89.zeroExtend, LocalUniformity.zeroExtend,
            not_lt.mpr hi]), mul_zero]
      simpa [hnM, hZ] using hP n
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖P n - Z n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, if n ≤ M then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun n _ => hterm n
    _ ≤ (M : ℝ) := by
      simpa using sum_prefix_indicator_le (Finset.Icc 1 N)
        (fun n hn => (Finset.mem_Icc.mp hn).1) M 1 zero_le_one

theorem poweredEndpointBound : poweredEndpointBoundStatement := by
  intro k d N ψ h e f
  exact endpointBound N ψ h (fun i => f i ^ e i)

theorem rowConditions_iff : rowConditions_iffStatement := by
  intro N g
  change ((∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
    Phase.PrimeConvergence g ∧ Phase.BoundedPrimeDistance N g) ↔ _
  have hdist (j : ℕ) :
      Phase.delta (N j) (g j) 1 =
        primeDistance (N j) (fun n => g j n) (fun _ => 1) := by
    unfold Phase.delta primeDistance CharacterPhaseSpec.primeDistance
    simp [Phase.one_eval]
  unfold CoreSpec.IsCutoffSequence Phase.BoundedPrimeDistance Phase.PrimeConvergence
  rw [← and_assoc]
  simp only [hdist]

private theorem eventually_endpoint_le {k : ℕ} (h : Fin k → ℤ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      ((∑ i, (-h i).toNat : ℕ) : ℝ) / (N : ℝ) ≤ ε := by
  have ht : Tendsto (fun N : ℕ => ((∑ i, (-h i).toNat : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  exact eventually_atTop.mp ((ht.eventually (gt_mem_nhds hε)).mono fun _ hN => le_of_lt hN)

private theorem norm_half_le {z w : ℂ} {δ : ℝ}
    (hz : δ ≤ ‖z‖) (hzw : ‖z - w‖ ≤ δ / 2) : δ / 2 ≤ ‖w‖ := by
  have ht := norm_add_le (z - w) w
  rw [sub_add_cancel] at ht
  linarith

private theorem twistPhase_eq (χ : ResidueSpec.ModelCharacter) (t : ℝ) :
    ComplexShiftLimits.Companion.AnalyticDataSpec.twistPhase χ t =
      characterStar χ.character * twist t := rfl

/-- Passing to the primitive character only changes terms at primes dividing the
original modulus. Each replacement term is bounded by four. -/
private theorem primitiveTwist_distance_le {q : ℕ+} (χ : DirichletCharacter ℂ (q : ℕ))
    (t : ℝ) (N : ℕ) (f : CompletePhase)
    [NeZero χ.conductor] :
    Phase.delta N f (characterStar χ.primitiveCharacter * twist t) ≤
      Phase.delta N f (characterStar χ * twist t) + 4 * (q : ℕ) := by
  let S := (Finset.Icc 1 N).filter Nat.Prime
  let D (w : Phase) (p : ℕ) := ‖(f p : ℂ) - (w p : ℂ)‖ ^ 2 / (p : ℝ)
  let w₁ := characterStar χ.primitiveCharacter * twist t
  let w₂ := characterStar χ * twist t
  change (∑ p ∈ S, D w₁ p) ≤ (∑ p ∈ S, D w₂ p) + 4 * ((q : ℕ) : ℝ)
  have hp_pos {p : ℕ} (hp : p ∈ S) : 0 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  calc
    _ ≤ ∑ p ∈ S, (D w₂ p + if p ≤ (q : ℕ) then (4 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      by_cases hle : p ≤ (q : ℕ)
      · have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp_pos hp
        have hnorm : ‖(f p : ℂ) - (w₁ p : ℂ)‖ ≤ 2 := by
          simpa [one_add_one_eq_two] using norm_sub_le (f p : ℂ) (w₁ p : ℂ)
        have hD : D w₁ p ≤ 4 := by
          dsimp [D]
          apply (div_le_iff₀ (by positivity : (0 : ℝ) < p)).mpr
          nlinarith [norm_nonneg ((f p : ℂ) - (w₁ p : ℂ))]
        simp only [hle, ite_true]
        exact hD.trans (le_add_of_nonneg_left (by positivity))
      · have hnd : ¬ p ∣ (q : ℕ) := fun hd => hle (Nat.le_of_dvd q.property hd)
        have hnd' : ¬ p ∣ χ.conductor := fun hd => hnd (hd.trans χ.conductor_dvd_level)
        have heq : characterStar χ.primitiveCharacter p = characterStar χ p := by
          apply Subtype.ext
          rw [characterStar_apply_prime _ _ hp', characterStar_apply_prime _ _ hp',
            ite_eq_right (fun hd => (hnd' hd).elim), ite_eq_right (fun hd => (hnd hd).elim)]
          have hcop : IsCoprime (p : ℤ) ((q : ℕ) : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr (hp'.coprime_iff_not_dvd.mpr hnd)
          simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hcop
        have hw : w₁ p = w₂ p := by simp [w₁, w₂, Phase.mul_eval, heq]
        simp [D, hw, hle]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply add_le_add_right
      simpa only [mul_comm] using
        sum_prefix_indicator_le S (fun _ => hp_pos) (q : ℕ) 4 (by norm_num)

theorem inverseEstimate_iff : inverseEstimate_iffStatement := by
  constructor
  · intro H k h d δ hk hh hδ
    obtain ⟨C, N₀, hC, hI⟩ := H k h d (δ / 2) hk hh (by positivity)
    obtain ⟨B, hB⟩ := eventually_endpoint_le h (show 0 < δ / 2 by positivity)
    let start : ℕ+ := ⟨max 1 (max N₀ B), by omega⟩
    refine ⟨5 * C, start, by positivity, ?_⟩
    intro N ψ f hN hc i
    have h0 : 0 < N := lt_of_lt_of_le start.property hN
    have hN₀ : N₀ ≤ N := by change max 1 (max N₀ B) ≤ N at hN; omega
    have hNB : B ≤ N := by change max 1 (max N₀ B) ≤ N at hN; omega
    have he := endpointBound N ψ h f
    rw [norm_sub_rev] at he
    have hhalf := norm_half_le hc (he.trans (hB N hNB))
    obtain ⟨q, χ, t, hq, ht, hd⟩ := hI ⟨N, h0⟩ (AArrayDataSpec.weightAt ψ) f hN₀
      (AArrayData.weightAt_periodic ψ) (AArrayData.norm_weightAt_le_one ψ) hhalf i
    let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let χ₀ : ResidueSpec.ModelCharacter :=
      ⟨⟨χ.conductor, Nat.pos_of_ne_zero χ.conductor_ne_zero⟩,
        χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩
    refine ⟨χ₀, t, ?_, ?_, ?_⟩
    · change (χ.primitiveCharacter.conductor : ℝ) ≤ 5 * C
      have hp : χ.primitiveCharacter.conductor = χ.conductor := χ.primitiveCharacter_isPrimitive
      rw [hp]
      have hq' : (χ.conductor : ℝ) ≤ (q : ℕ) := by
        exact_mod_cast Nat.le_of_dvd q.property χ.conductor_dvd_level
      linarith
    · exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [twistPhase_eq]
      change Phase.delta N (f i) (characterStar χ.primitiveCharacter * twist t) ≤ 5 * C
      have hb := primitiveTwist_distance_le χ t N (f i)
      change Phase.delta N (f i) (characterStar χ * twist t) ≤ C at hd
      exact hb.trans (by linarith)
  · intro H k h d δ hk hh hδ
    obtain ⟨C, N₀, hC, hI⟩ := H k h d (δ / 2) hk hh (by positivity)
    obtain ⟨B, hB⟩ := eventually_endpoint_le h (show 0 < δ / 2 by positivity)
    refine ⟨C, max (N₀ : ℕ) B, hC, ?_⟩
    intro N w f hN hw hbound hc i
    obtain ⟨ψ, hψ, _⟩ := AArrayData.existsUnique_periodicWeight w hw hbound
    rw [← hψ] at hc
    have hhalf := norm_half_le hc
      ((endpointBound N ψ h f).trans (hB N ((le_max_right _ _).trans hN)))
    obtain ⟨χ, t, hq, ht, hd⟩ :=
      hI N ψ f ((le_max_left _ _).trans hN) hhalf i
    have hp : χ.character.conductor = (χ.level : ℕ) := χ.primitive
    rw [hp] at hq
    rw [twistPhase_eq] at hd
    exact ⟨χ.level, χ.character, t, hq, ht, hd⟩

theorem residualFactorization_iff : residualFactorization_iffStatement := by
  let ψ : AArrayDataSpec.PeriodicWeight 1 :=
    fun _ => ⟨1, by simp [OrdinaryV89.K]⟩
  have hψ : AArrayDataSpec.weightAt ψ = fun _ => 1 := rfl
  have hψ' (n : ℤ) : Companion.ArrayDataSpec.weightAt ψ n = 1 := rfl
  have bridge (k : ℕ) (N : ℕ → ℕ) (g : ℕ → Fin k → CompletePhase) (h : Fin k → ℤ)
      (hN : Tendsto N atTop atTop) :
      let P j := weightedPhaseCorrelation (N j) (fun _ => 1) h (g j)
      let Z j := Phase.mixedShiftAverage (N j) (g j) h
      Tendsto (fun j => P j - Z j) atTop (𝓝 0) := by
    dsimp only
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let M : ℝ := ((∑ i, (-h i).toNat : ℕ) : ℝ)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat M).comp hN)
    have he := endpointBound (N j) ψ h (g j)
    rw [hψ] at he
    simp only [Companion.ArrayDataSpec.weightedCorrelation, hψ', one_mul] at he
    exact he
  constructor
  · intro H k N g h hpos hN hh hconv hdist
    have hP := H k h N g hh ⟨hpos, hN⟩ hconv hdist
    convert hP.sub (bridge k N g h hN) using 1
    · funext j
      dsimp only [CoreSpec.prefixAverage, Phase.mixedShiftAverage, Phase.mean]
      abel
    · rw [sub_zero]
  · intro H k h N g hh hN hconv hdist
    have hZ := H N g h hN.1 hN.2 hh hconv hdist
    convert (bridge k N g h hN.2).add hZ using 1
    · funext j
      dsimp only [CoreSpec.prefixAverage, Phase.mixedShiftAverage, Phase.mean]
      abel
    · rw [add_zero]

end
end ArithmeticShiftLaws.AEndpoint
