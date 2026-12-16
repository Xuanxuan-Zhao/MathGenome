import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerSubgroup
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

open Filter ShiftLimits.Phase
open scoped BigOperators

namespace ShiftLimits

noncomputable section

abbrev UniformPowerApproximation := PowerSubgroupSpec.UniformPowerApproximation

private def trivialCharacter : LocalUniformity.ModelCharacter :=
  ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩

private theorem trivialCharacter_conductor : trivialCharacter.character.conductor = 1 :=
  trivialCharacter.primitive

private theorem trivialCharacter_star : characterStar trivialCharacter = 1 :=
  characterStar_of_conductor_one _ trivialCharacter_conductor

private theorem twist_zero : twist 0 = 1 := by
  apply ext_on_primes
  intro p _
  change Circle.exp (0 * Real.log (p : ℝ)) = 1
  simp

private theorem twist_sub (s t : ℝ) : twist (s - t) = twist s * (twist t).conj := by
  apply ext_on_primes
  intro p _
  change Circle.exp ((s - t) * Real.log (p : ℝ)) =
    Circle.exp (s * Real.log (p : ℝ)) * (Circle.exp (t * Real.log (p : ℝ)))⁻¹
  rw [sub_mul, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg]

private theorem prime_distance_term_le_four (p : ℕ) (x y : Circle) :
    ‖(x : ℂ) - (y : ℂ)‖ ^ 2 / (p : ℝ) ≤ 4 := by
  have hnorm : ‖(x : ℂ) - (y : ℂ)‖ ≤ 2 := by
    simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (x : ℂ) (y : ℂ)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  by_cases hp : p = 0
  · simp [hp]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hp')).2
  calc
    _ ≤ (2 : ℝ) ^ 2 := hsq
    _ ≤ _ := by linarith

/-- Agreement at the observed primes above `B` bounds the squared distance by `4B`. -/
private theorem delta_le_of_agree_above (N B : ℕ) (v w : Phase)
    (h : ∀ p : ℕ, p.Prime → p ≤ N → B < p → v p = w p) :
    delta N v w ≤ 4 * (B : ℝ) := by
  classical
  let s := (Finset.Icc 1 N).filter Nat.Prime
  let d := fun p : ℕ => ‖(v p : ℂ) - (w p : ℂ)‖ ^ 2 / (p : ℝ)
  change ∑ p ∈ s, d p ≤ _
  calc
    ∑ p ∈ s, d p = ∑ p ∈ s.filter (· ≤ B), d p := by
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs with hle
      · rfl
      · simp [d, h p (Finset.mem_filter.mp hp).2
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 (lt_of_not_ge hle)]
    _ ≤ ∑ _p ∈ s.filter (· ≤ B), (4 : ℝ) :=
      Finset.sum_le_sum fun p _ => prime_distance_term_le_four p (v p) (w p)
    _ ≤ ∑ _p ∈ Finset.Icc 1 B, (4 : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hs, hB⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, hB⟩
      · intro p _ _
        norm_num
    _ = _ := by simp [Nat.card_Icc, mul_comm]

private theorem changeLevel_apply_nat {d q : ℕ} (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q) :
    DirichletCharacter.changeLevel hd χ (p : ZMod q) = χ (p : ZMod d) := by
  let hu := ZMod.isUnit_prime_of_not_dvd hp hq
  rw [← hu.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    hu.unit_spec, ZMod.cast_natCast hd]

/-- Descend the quotient on the product level to its primitive character.
At primes outside the product level, completion preserves the quotient. -/
private theorem character_quotient (χ ψ : LocalUniformity.ModelCharacter) :
    ∃ θ : LocalUniformity.ModelCharacter,
      θ.character.conductor ≤ (χ.level : ℕ) * (ψ.level : ℕ) ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ (χ.level : ℕ) * (ψ.level : ℕ) →
        characterStar θ p = (characterStar χ * (characterStar ψ).conj) p := by
  let d := (χ.level : ℕ)
  let e := (ψ.level : ℕ)
  let q := d * e
  have hq : 0 < q := Nat.mul_pos χ.level.pos ψ.level.pos
  let : NeZero q := ⟨hq.ne'⟩
  have hd : d ∣ q := dvd_mul_right d e
  have he : e ∣ q := dvd_mul_left e d
  let η : DirichletCharacter ℂ q :=
    DirichletCharacter.changeLevel hd χ.character *
      (DirichletCharacter.changeLevel he ψ.character)⁻¹
  let θ : LocalUniformity.ModelCharacter :=
    ⟨⟨η.conductor, Nat.pos_of_ne_zero η.conductor_ne_zero⟩,
      η.primitiveCharacter, η.primitiveCharacter_isPrimitive⟩
  have hθ : θ.character.conductor = η.conductor := θ.primitive
  refine ⟨θ, hθ ▸ Nat.le_of_dvd hq η.conductor_dvd_level, ?_⟩
  intro p hp hpd
  have hχp : ¬ p ∣ χ.character.conductor := fun h => hpd ((χ.primitive ▸ h).trans hd)
  have hψp : ¬ p ∣ ψ.character.conductor := fun h => hpd ((ψ.primitive ▸ h).trans he)
  have hθp : ¬ p ∣ θ.character.conductor :=
    fun h => hpd ((hθ ▸ h).trans η.conductor_dvd_level)
  apply Subtype.ext
  rw [mul_eval, Circle.coe_mul, coe_conj_eval]
  change (characterStar θ).toArithmeticSequence p =
    (characterStar χ).toArithmeticSequence p * star ((characterStar ψ).toArithmeticSequence p)
  rw [(characterStar_apply_prime θ p hp).1 hθp, (characterStar_apply_prime χ p hp).1 hχp,
    (characterStar_apply_prime ψ p hp).1 hψp]
  change η.primitiveCharacter (p : ZMod η.conductor) = _
  rw [← changeLevel_apply_nat η.conductor_dvd_level η.primitiveCharacter hp hpd,
    η.changeLevel_primitiveCharacter]
  dsimp only [η]
  rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv', changeLevel_apply_nat hd _ hp hpd,
    changeLevel_apply_nat he _ hp hpd]
  rw [← (characterStar_apply_prime ψ p hp).1 hψp]
  change _ = _ * star ((characterStar ψ p : Circle) : ℂ)
  exact congrArg (χ.character (p : ZMod d) * ·) (Circle.coe_inv_eq_conj (characterStar ψ p))

private theorem uniform_zero (f : Phase) (N : ℕ → ℕ+) :
    UniformPowerApproximation f N 0 := by
  refine ⟨1, zero_lt_one, fun j => ⟨trivialCharacter, 0, ?_, ?_⟩⟩
  · simp [trivialCharacter_conductor]
  · simp [PowerDataSpec.TwistBounds, trivialCharacter_star, twist_zero, delta]

private theorem delta_le_cutoff (N : ℕ) (v w : Phase) : delta N v w ≤ 4 * (N : ℝ) :=
  delta_le_of_agree_above N N v w fun _ _ hp h => (not_lt_of_ge hp h).elim

theorem uniformPowerApproximation_of_eventually :
    PowerSubgroupSpec.eventualStatement := by
  intro f N a h
  obtain ⟨C, J, hC, h⟩ := h
  let B : ℕ := ∑ j ∈ Finset.range J, (N j : ℕ)
  let D : ℝ := C + 4 * (B : ℝ) + 1
  have hCD : C ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) B]
  refine ⟨D, lt_of_lt_of_le hC hCD, fun j => ?_⟩
  by_cases hj : J ≤ j
  · obtain ⟨χ, t, hχ, ht, hh⟩ := h j hj
    have hn : (1 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast (N j).pos
    exact ⟨χ, t, hχ.trans hCD,
      ht.trans (Real.rpow_le_rpow_of_exponent_le hn hCD), hh.trans hCD⟩
  · have hN : (N j : ℕ) ≤ B :=
      Finset.single_le_sum (f := fun i => (N i : ℕ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (lt_of_not_ge hj))
    have hN' : (N j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hN
    refine ⟨trivialCharacter, 0, ?_, ?_, ?_⟩
    · rw [trivialCharacter_conductor, Nat.cast_one]
      dsimp [D]
      linarith [Nat.cast_nonneg (α := ℝ) B]
    · simpa only [abs_zero] using Real.rpow_nonneg (Nat.cast_nonneg (N j : ℕ)) D
    · exact (delta_le_cutoff _ _ _).trans (by dsimp [D]; linarith)

private theorem sqrt_le_bound_add_one {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C) :
    √x ≤ C + 1 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg C]⟩

private theorem uniform_sub {f : Phase} {N : ℕ → ℕ+} {a b : ℤ}
    (ha : UniformPowerApproximation f N a) (hb : UniformPowerApproximation f N b) :
    UniformPowerApproximation f N (a - b) := by
  obtain ⟨C, hC, ha⟩ := ha
  obtain ⟨D, hD, hb⟩ := hb
  -- K bounds the sum of the three square-root distance contributions.
  let K := C + D + 4 * (C * D) + 3
  let E := K ^ 2 + C + D + C * D + 5
  have hprod : 0 ≤ C * D := mul_nonneg hC.le hD.le
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E, hE, fun j => ?_⟩
  -- At cutoff one, use the trivial character and zero frequency.
  by_cases hj : (N j : ℕ) ≤ 1
  · have hj' : (N j : ℝ) ≤ 1 := by exact_mod_cast hj
    refine ⟨trivialCharacter, 0, ?_, ?_, ?_⟩
    · rw [trivialCharacter_conductor, Nat.cast_one]
      dsimp [E]
      linarith [sq_nonneg K]
    · simpa only [abs_zero] using Real.rpow_nonneg (Nat.cast_nonneg (N j : ℕ)) E
    · exact (delta_le_cutoff _ _ _).trans (by dsimp [E]; linarith [sq_nonneg K])
  have hn : (2 : ℝ) ≤ (N j : ℝ) := by
    exact_mod_cast (show 2 ≤ (N j : ℕ) by omega)
  have hn' : (1 : ℝ) ≤ (N j : ℝ) := by linarith
  obtain ⟨χ, s, hχ, hs, hdistχ⟩ := ha j
  obtain ⟨ψ, t, hψ, ht, hdistψ⟩ := hb j
  obtain ⟨θ, hθ, hθp⟩ := character_quotient χ ψ
  let q : ℕ := (χ.level : ℕ) * (ψ.level : ℕ)
  have hq : 0 < q := Nat.mul_pos χ.level.pos ψ.level.pos
  have hq' : (q : ℝ) ≤ C * D := by
    dsimp [q]
    rw [Nat.cast_mul, ← χ.primitive, ← ψ.primitive]
    exact mul_le_mul hχ hψ (Nat.cast_nonneg _) hC.le
  refine ⟨θ, s - t, ?_, ?_, ?_⟩
  · exact (show (θ.character.conductor : ℝ) ≤ (q : ℝ) by exact_mod_cast hθ).trans
      (hq'.trans (by dsimp [E]; linarith [sq_nonneg K]))
  · let M := max C D
    have hm : M + 1 ≤ E := by
      dsimp [M, E]
      rw [← max_add_add_right, max_le_iff]
      constructor <;> linarith [sq_nonneg K]
    calc
      |s - t| ≤ |s| + |t| := abs_sub _ _
      _ ≤ (N j : ℝ) ^ M + (N j : ℝ) ^ M :=
        add_le_add (hs.trans (Real.rpow_le_rpow_of_exponent_le hn' (le_max_left _ _)))
          (ht.trans (Real.rpow_le_rpow_of_exponent_le hn' (le_max_right _ _)))
      _ ≤ (N j : ℝ) ^ (M + 1) := by
        rw [Real.rpow_add (lt_of_lt_of_le zero_lt_one hn'), Real.rpow_one, ← two_mul, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg (zero_le_one.trans hn') _)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hm
  · let u := characterStar χ * twist s
    let v := characterStar ψ * twist t
    let w := characterStar θ * twist (s - t)
    have hdist : delta (N j : ℕ) (u * v.conj) w ≤ 4 * (q : ℝ) := by
      apply delta_le_of_agree_above
      intro p hp _ hpq
      have hnd : ¬ p ∣ q := fun h => (not_le_of_gt hpq) (Nat.le_of_dvd hq h)
      change (u * v.conj) p = w p
      have heq : u * v.conj =
          (characterStar χ * (characterStar ψ).conj) * twist (s - t) := by
        dsimp [u, v, Phase.conj]
        rw [mul_inv, twist_sub]
        unfold Phase.conj
        ac_rfl
      rw [heq, mul_eval, show w p = characterStar θ p * twist (s - t) p from mul_eval ..,
        hθp p hp hnd]
    have hmul := sqrt_delta_mul (N j : ℕ) (f ^ a) (f ^ b).conj u v.conj
    rw [delta_conj, show f ^ a * (f ^ b).conj = f ^ (a - b) by
      rw [zpow_sub]; rfl] at hmul
    have htriangle := sqrt_delta_triangle (N j : ℕ) (f ^ (a - b)) (u * v.conj) w
    have hχ' := sqrt_le_bound_add_one hC.le hdistχ
    have hψ' := sqrt_le_bound_add_one hD.le hdistψ
    have hw := sqrt_le_bound_add_one (show 0 ≤ 4 * (C * D) by positivity)
      (hdist.trans (mul_le_mul_of_nonneg_left hq' (by norm_num)))
    have hfinal : √(delta (N j : ℕ) (f ^ (a - b)) w) ≤ K := by
      dsimp [K]
      linarith
    exact (Real.sqrt_le_iff.mp hfinal).2.trans (by dsimp [E]; linarith)

theorem uniformPowerApproximation_subgroup : PowerSubgroupSpec.subgroupStatement := by
  intro f N
  refine ⟨AddSubgroup.ofSub {a | UniformPowerApproximation f N a}
    ⟨0, uniform_zero f N⟩ (fun _ ha _ hb => uniform_sub ha hb), fun _ => Iff.rfl⟩

private theorem uniform_comp {f : Phase} {N : ℕ → ℕ+} {a : ℤ}
    (h : UniformPowerApproximation f N a) (σ : ℕ → ℕ) :
    UniformPowerApproximation f (N ∘ σ) a := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun j => h (σ j)⟩

private theorem approximation_uniform {f : Phase} {N : ℕ → ℕ+} {r : ℕ+}
    (h : PowerApproximation f N r) :
    UniformPowerApproximation f (N ∘ h.subsequence) (r : ℕ) := by
  let C := max h.bound (h.character.character.conductor : ℝ)
  have hC : h.bound ≤ C := le_max_left _ _
  refine ⟨C, h.bound_pos.trans_le hC, fun j => ⟨h.character, h.frequency j,
    le_max_right _ _, ?_⟩⟩
  have hn : (1 : ℝ) ≤ (N (h.subsequence j) : ℝ) := by exact_mod_cast (N _).pos
  obtain ⟨hf, hd⟩ := h.bounds j
  simpa only [PowerDataSpec.TwistBounds, Function.comp_apply, zpow_natCast] using
    And.intro (hf.trans (Real.rpow_le_rpow_of_exponent_le hn hC)) (hd.trans hC)

private theorem finite_characters (B : ℕ) :
    Finite {χ : LocalUniformity.ModelCharacter // (χ.level : ℕ) ≤ B} := by
  let pack : {χ : LocalUniformity.ModelCharacter // (χ.level : ℕ) ≤ B} →
      Σ i : {n : Fin (B + 1) // n.val ≠ 0}, DirichletCharacter ℂ i.val.val := fun χ =>
    ⟨⟨⟨χ.val.level, Nat.lt_succ_of_le χ.property⟩, χ.val.level.pos.ne'⟩, χ.val.character⟩
  let (i : {n : Fin (B + 1) // n.val ≠ 0}) : NeZero i.val.val := ⟨i.property⟩
  apply Finite.of_injective pack
  rintro ⟨⟨d, χ, hχ⟩, hd⟩ ⟨⟨e, ψ, hψ⟩, he⟩ h
  have hde : d = e := by
    apply Subtype.ext
    exact congrArg (fun a => a.1.val.val) h
  subst e
  have hchar : χ = ψ := by
    have hn := Sigma.mk.inj_iff.mp h
    dsimp [pack] at hn
    exact eq_of_heq hn.2
  subst ψ
  rfl

theorem admissiblePower_iff_uniform : PowerSubgroupSpec.admissibleStatement := by
  intro f N r
  constructor
  · rintro ⟨h⟩
    exact ⟨h.subsequence, h.strictMono_subsequence, approximation_uniform h⟩
  · rintro ⟨σ, hσ, C, hC, h⟩
    let B := ⌊C⌋₊
    have := finite_characters B
    have hχ : ∀ j, ∃ χ : {χ : LocalUniformity.ModelCharacter // (χ.level : ℕ) ≤ B},
        ∃ t : ℝ, TwistBounds (f ^ (r : ℕ)) (N (σ j)) χ.val t C := by
      intro j
      obtain ⟨χ, t, hχ, ht⟩ := h j
      exact ⟨⟨χ, Nat.le_floor (χ.primitive ▸ hχ)⟩, t,
        by simpa only [Function.comp_apply, zpow_natCast] using ht⟩
    obtain ⟨χ, hχ⟩ := frequently_exists (l := (atTop : Filter ℕ)) |>.mp (Frequently.of_forall hχ)
    obtain ⟨τ, hτ, ht⟩ := extraction_of_frequently_atTop hχ
    choose freq hfreq using ht
    exact ⟨⟨σ ∘ τ, hσ.comp hτ, χ.val, C, hC, freq, hfreq⟩⟩

private theorem gcd_mem {H : AddSubgroup ℤ} {a b : ℤ} (ha : a ∈ H) (hb : b ∈ H) :
    (Int.gcd a b : ℤ) ∈ H := by
  rw [Int.gcd_eq_gcd_ab, mul_comm a, mul_comm b]
  exact H.add_mem (H.zsmul_mem ha _) (H.zsmul_mem hb _)

theorem selectedPower_dvd_of_uniform : PowerSubgroupSpec.leastPowerStatement := by
  intro f N data a σ hσ ha h
  cases data with
  | noPower hnone =>
    change UniformPowerApproximation f (N ∘ σ) a at h
    obtain ⟨H, hH⟩ := uniformPowerApproximation_subgroup f (N ∘ σ)
    let r : ℕ+ := ⟨Int.gcd 0 a, Int.gcd_pos_of_ne_zero_right 0 ha⟩
    have hr : UniformPowerApproximation f (N ∘ σ) (r : ℕ) :=
      (hH _).1 (gcd_mem H.zero_mem ((hH _).2 h))
    exact (hnone r ((admissiblePower_iff_uniform f N r).2 ⟨σ, hσ, hr⟩)).elim
  | positive d =>
    let τ := d.approximation.subsequence ∘ σ
    have hτ : StrictMono τ := d.approximation.strictMono_subsequence.comp hσ
    change UniformPowerApproximation f (N ∘ τ) a at h
    have hp := uniform_comp (approximation_uniform d.approximation) σ
    obtain ⟨H, hH⟩ := uniformPowerApproximation_subgroup f (N ∘ τ)
    let r : ℕ+ := ⟨Int.gcd (d.power : ℕ) a, Int.gcd_pos_of_ne_zero_right _ ha⟩
    have hr : UniformPowerApproximation f (N ∘ τ) (r : ℕ) :=
      (hH _).1 (gcd_mem ((hH _).2 hp) ((hH _).2 h))
    have hmin := d.minimal r ((admissiblePower_iff_uniform f N r).2 ⟨τ, hτ, hr⟩)
    have hgcd : Int.gcd (d.power : ℕ) a = (d.power : ℕ) := by
      apply le_antisymm _ (show (d.power : ℕ) ≤ (r : ℕ) from hmin)
      exact Nat.le_of_dvd d.power.pos
        (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (d.power : ℕ) a))
    refine ⟨d.power.pos, ?_⟩
    change ((d.power : ℕ) : ℤ) ∣ a
    rw [← hgcd]
    exact Int.gcd_dvd_right _ _

theorem uniformPowerApproximation_of_dvd : PowerSubgroupSpec.multipleStatement := by
  intro f N data a ha
  obtain ⟨H, hH⟩ :=
    uniformPowerApproximation_subgroup f (N ∘ data.approximation.subsequence)
  have hpow := (hH _).2 (approximation_uniform data.approximation)
  obtain ⟨k, rfl⟩ := ha
  apply (hH _).1
  rw [mul_comm]
  exact H.zsmul_mem hpow k

end

end ShiftLimits
