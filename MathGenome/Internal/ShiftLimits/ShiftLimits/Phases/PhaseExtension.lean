import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.PhaseExtension
import Mathlib.Data.Nat.Factorization.Induction

open Filter
open scoped Topology

namespace ShiftLimits.Phase

theorem ofPrimeValues_apply_prime (v : ℕ → Circle) (p : ℕ) (hp : p.Prime) :
    ofPrimeValues v p = v p := by
  change p.factorization.prod (fun q k ↦ v q ^ k) = v p
  rw [hp.factorization,
    Finsupp.prod_single_index (h := fun q k : ℕ ↦ v q ^ k) (pow_zero (v p)), pow_one]

/-- Prime values determine a phase by complete multiplicativity. -/
theorem ext_on_primes {f g : Phase} (h : ∀ p : ℕ, p.Prime → f p = g p) : f = g := by
  apply Phase.ext
  refine Nat.recOnMul (motive := fun n ↦ f n = g n) (by simp) (by simp) h ?_
  intro m n hm hn
  rcases m.eq_zero_or_pos with rfl | hmpos
  · simp
  rcases n.eq_zero_or_pos with rfl | hnpos
  · simp
  rw [f.map_mul hmpos hnpos, g.map_mul hmpos hnpos, hm, hn]

theorem existsUnique_primeExtension (v : ℕ → Circle) :
    ∃! f : Phase, ∀ p : ℕ, p.Prime → f p = v p := by
  refine ⟨ofPrimeValues v, ofPrimeValues_apply_prime v, ?_⟩
  intro f hf
  exact ext_on_primes fun p hp ↦ (hf p hp).trans (ofPrimeValues_apply_prime v p hp).symm

theorem twist_toArithmeticSequence (t : ℝ) (n : ℕ) (_hn : 0 < n) :
    (twist t).toArithmeticSequence n = LocalUniformity.archimedeanTwist t n := by
  change (Circle.exp (t * Real.log (n : ℝ)) : ℂ) = _
  rw [Circle.coe_exp, LocalUniformity.archimedeanTwist, Complex.ofReal_mul]
  congr 1
  ac_rfl

theorem characterStar_apply_prime (χ : LocalUniformity.ModelCharacter) (p : ℕ)
    (hp : p.Prime) :
    (¬ p ∣ χ.character.conductor →
      (characterStar χ).toArithmeticSequence p = χ.character (p : ZMod (χ.level : ℕ))) ∧
    (p ∣ χ.character.conductor → characterStar χ p = 1) := by
  have hc : χ.character.conductor = (χ.level : ℕ) := χ.primitive
  rw [hc]
  have h := ofPrimeValues_apply_prime (characterPrimeValue χ) p hp
  change characterStar χ p = characterPrimeValue χ p at h
  constructor
  · intro hnd
    rw [toArithmeticSequence_apply, h]
    have hgood : p.Prime ∧ ¬ p ∣ (χ.level : ℕ) := ⟨hp, hnd⟩
    unfold characterPrimeValue
    exact congrArg (fun z : Circle ↦ (z : ℂ)) (dite_eq_left hgood)
  · intro hd
    rw [h]
    have hbad : ¬ (p.Prime ∧ ¬ p ∣ (χ.level : ℕ)) := fun H ↦ H.2 hd
    unfold characterPrimeValue
    exact dite_eq_right hbad

theorem characterStar_apply_coprime (χ : LocalUniformity.ModelCharacter) (n : ℕ) :
    0 < n → n.Coprime χ.character.conductor →
      (characterStar χ).toArithmeticSequence n = χ.character (n : ZMod (χ.level : ℕ)) := by
  refine Nat.recOnMul (motive := fun k ↦ 0 < k → k.Coprime χ.character.conductor →
    (characterStar χ).toArithmeticSequence k = χ.character (k : ZMod (χ.level : ℕ)))
    (by simp) (by simp) ?_ ?_ n
  · intro p hp _ hcop
    exact (characterStar_apply_prime χ p hp).1 (hp.coprime_iff_not_dvd.mp hcop)
  · intro m k hm hk hpos hcop
    have hmpos := Nat.pos_of_mul_pos_right hpos
    have hkpos := Nat.pos_of_mul_pos_left hpos
    obtain ⟨hmc, hkc⟩ := Nat.coprime_mul_iff_left.mp hcop
    rw [toArithmeticSequence_apply, (characterStar χ).map_mul hmpos hkpos, Circle.coe_mul,
      Nat.cast_mul]
    exact (congrArg₂ (· * ·) (hm hmpos hmc) (hk hkpos hkc)).trans
      (_root_.map_mul χ.character _ _).symm

theorem characterStar_of_conductor_one (χ : LocalUniformity.ModelCharacter)
    (h : χ.character.conductor = 1) : characterStar χ = 1 := by
  have hlevel : (χ.level : ℕ) = 1 := χ.primitive.symm.trans h
  have : Subsingleton (ZMod (χ.level : ℕ)) := by
    rw [hlevel]
    infer_instance
  apply ext_on_primes
  intro p hp
  have hc := characterStar_apply_coprime χ p hp.pos (by rw [h]; exact Nat.coprime_one_right p)
  rw [one_eval, ← Circle.coe_eq_one]
  change (characterStar χ).toArithmeticSequence p = 1
  rw [hc, Subsingleton.elim (p : ZMod (χ.level : ℕ)) 1, map_one]

theorem arithmeticSequence_properties (f : Phase) :
    OrdinaryV89.CompletelyMultiplicative f.toArithmeticSequence ∧
    OrdinaryV89.OneBounded f.toArithmeticSequence ∧
    ∀ n : ℕ, 0 < n → ‖f.toArithmeticSequence n‖ = 1 := by
  refine ⟨⟨by simp, ?_⟩, ?_, by simp⟩
  · intro m n hm hn
    simp [f.map_mul hm hn]
  · intro n _
    simp

theorem signedPower_properties (f : Phase) (a : ℤ) :
    OrdinaryV89.CompletelyMultiplicative (fun n ↦ f.toArithmeticSequence n ^ a) ∧
    OrdinaryV89.OneBounded (fun n ↦ f.toArithmeticSequence n ^ a) ∧
    ∀ n : ℕ, 0 < n →
      (f ^ a).toArithmeticSequence n = f.toArithmeticSequence n ^ a ∧
      ‖f.toArithmeticSequence n ^ a‖ = 1 := by
  have heq : (f ^ a).toArithmeticSequence = fun n ↦ f.toArithmeticSequence n ^ a := by
    funext n
    simp
  obtain ⟨hmul, hbound, hnorm⟩ := arithmeticSequence_properties (f ^ a)
  rw [heq] at hmul hbound hnorm
  exact ⟨hmul, hbound, fun n hn ↦ ⟨congrFun heq n, hnorm n hn⟩⟩

theorem tendsto_one_of_primeConvergence (g : ℕ → Phase) (hg : PrimeConvergence g)
    (n : ℕ) : 0 < n → Tendsto (fun j ↦ g j n) atTop (𝓝 (1 : Circle)) := by
  refine Nat.recOnMul
    (motive := fun k ↦ 0 < k → Tendsto (fun j ↦ g j k) atTop (𝓝 (1 : Circle)))
    (by simp) (by simp) (fun p hp _ ↦ hg p hp) ?_ n
  intro a b ha hb hab
  have hapos := Nat.pos_of_mul_pos_right hab
  have hbpos := Nat.pos_of_mul_pos_left hab
  simpa only [(g _).map_mul hapos hbpos, one_mul] using (ha hapos).mul (hb hbpos)

end ShiftLimits.Phase
