import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApLastLayer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConductor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFourier

open LocalUniformity
open DirichletCharacter

namespace OrdinaryV89.ApLastLayer

open ApLastLayerSpec

private theorem pow_eq_mul_pow_sub (p : ℕ) {a e : ℕ} (ha : a ≤ e) :
    p ^ a * p ^ (e - a) = p ^ e := by
  rw [← pow_add, Nat.add_sub_of_le ha]

private theorem layer_mul_eq_zero {p e a : ℕ} (hs : e ≤ 2 * a)
    {x y : ZMod (p ^ e)} (hx : ((p ^ a : ℕ) : ZMod (p ^ e)) ∣ x)
    (hy : ((p ^ a : ℕ) : ZMod (p ^ e)) ∣ y) : x * y = 0 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hzero : ((p ^ (2 * a) : ℕ) : ZMod (p ^ e)) = 0 := by
    obtain ⟨k, hk⟩ := Nat.pow_dvd_pow p hs
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  calc
    _ = ((p ^ (2 * a) : ℕ) : ZMod (p ^ e)) * (u * v) := by
      rw [two_mul, pow_add, Nat.cast_mul]
      ring
    _ = 0 := by rw [hzero, zero_mul]

theorem primitiveIffLastLayer : primitiveIffLastLayerStatement := by
  intro p e hp he χ
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let hd : p ^ (e - 1) ∣ p ^ e := Nat.pow_dvd_pow p (by omega)
  -- A unit reduces to one exactly when its difference from one is in the last layer.
  have hkernel (u : (ZMod (p ^ e))ˣ) :
      ZMod.unitsMap hd u = 1 ↔ ∃ z : ℤ,
        (u : ZMod (p ^ e)) = 1 + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * z := by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective ((u : ZMod (p ^ e)) - 1)
    have hu : (u : ZMod (p ^ e)) = 1 + (z : ZMod (p ^ e)) := by
      rw [hz]
      ring
    constructor
    · intro h
      have hcast := congrArg (fun v : (ZMod (p ^ (e - 1)))ˣ => (v : ZMod (p ^ (e - 1)))) h
      change ZMod.castHom hd (ZMod (p ^ (e - 1))) (u : ZMod (p ^ e)) = 1 at hcast
      rw [hu, map_add, map_one, map_intCast] at hcast
      have hz0 : (z : ZMod (p ^ (e - 1))) = 0 := by simpa using hcast
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0
      refine ⟨k, ?_⟩
      rw [hu, hk, Int.cast_mul, Int.cast_natCast]
    · rintro ⟨k, hk⟩
      apply Units.ext
      change ZMod.castHom hd (ZMod (p ^ (e - 1))) (u : ZMod (p ^ e)) = 1
      rw [hk, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
  constructor
  · intro hprim
    by_contra! h
    have hf : χ.FactorsThrough (p ^ (e - 1)) :=
      (ApConductor.factorsThroughIffKernel hd χ).mpr fun u hu => by
        obtain ⟨z, hz⟩ := (hkernel u).mp hu
        rw [hz, h]
    have hdiv := χ.conductor_dvd_of_mem_conductorSet hf
    change χ.conductor = p ^ e at hprim
    rw [hprim] at hdiv
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdiv
    omega
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb, hcond⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
    by_contra hprim
    have hbe : b ≤ e - 1 := by
      by_contra! hn
      have : b = e := by omega
      exact hprim (show χ.conductor = p ^ e by simpa [this] using hcond)
    have hf : χ.FactorsThrough (p ^ (e - 1)) := χ.factorsThrough_conductor.mono χ
      (hcond.symm ▸ Nat.pow_dvd_pow p hbe) hd
    let x : ZMod (p ^ e) := ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * z
    have hxdiv : ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) ∣ x := ⟨_, rfl⟩
    have hx := layer_mul_eq_zero (by omega : e ≤ 2 * (e - 1)) hxdiv hxdiv
    let u : (ZMod (p ^ e))ˣ := ⟨1 + x, 1 - x, by linear_combination -hx,
      by linear_combination -hx⟩
    exact hz ((ApConductor.factorsThroughIffKernel hd χ).mp hf u
      ((hkernel u).mpr ⟨z, rfl⟩))

theorem principalUnitAddition : principalUnitAdditionStatement := by
  intro p e a _ hs x y hx hy
  have hxx := layer_mul_eq_zero hs hx hx
  have hxy := layer_mul_eq_zero hs hx hy
  exact ⟨⟨⟨1 + x, 1 - x, by linear_combination -hxx, by linear_combination -hxx⟩, rfl⟩,
    by linear_combination hxy⟩

private theorem additivePhase_int (k : ℤ) : additivePhase (k : ℝ) = 1 := by
  unfold additivePhase
  rw [← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  push_cast
  ring

theorem primitivePrincipalUnitPhase : primitivePrincipalUnitPhaseStatement := by
  intro p e a hp ha hs χ hprim
  let : NeZero (p ^ (e - a)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  -- Multiplication by p^a descends to the parametrizing quotient.
  let f : ℤ →+ ZMod (p ^ e) :=
    (AddMonoidHom.mulLeft ((p ^ a : ℕ) : ZMod (p ^ e))).comp (Int.castAddHom _)
  have hf (k : ℤ) : f k = ((p ^ a : ℕ) : ZMod (p ^ e)) * (k : ZMod (p ^ e)) := rfl
  have hfzero : f (p ^ (e - a) : ℕ) = 0 := by
    rw [hf, Int.cast_natCast, ← Nat.cast_mul, pow_eq_mul_pow_sub p ha.le, ZMod.natCast_self]
  let L : ZMod (p ^ (e - a)) →+ ZMod (p ^ e) := ZMod.lift _ ⟨f, hfzero⟩
  have hL (k : ℤ) :
      L (k : ZMod (p ^ (e - a))) = ((p ^ a : ℕ) : ZMod (p ^ e)) * (k : ZMod (p ^ e)) :=
    (ZMod.lift_coe _ _ k).trans (hf k)
  have hLdiv (v : ZMod (p ^ (e - a))) : ((p ^ a : ℕ) : ZMod (p ^ e)) ∣ L v := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective v
    exact ⟨_, hL k⟩
  let ψ : AddChar (ZMod (p ^ (e - a))) ℂ :=
    ⟨fun v => χ (1 + L v), by rw [map_zero, add_zero, map_one], fun v w => by
      rw [map_add L, ← (principalUnitAddition ha hs _ _ (hLdiv v) (hLdiv w)).2, map_mul]⟩
  obtain ⟨r, hr⟩ := (ApFourierSpec.cyclicCharacters (p ^ (e - a))).surjective ψ
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective r
  have hphase (x : ℤ) (hx : ((p ^ a : ℕ) : ℤ) ∣ x) :
      χ (1 + (x : ZMod (p ^ e))) = additivePhase ((c : ℝ) * (x : ℝ) / (p ^ e : ℝ)) := by
    obtain ⟨k, rfl⟩ := hx
    have hψ := ApFourier.cyclicPhase (p ^ (e - a)) c k
    rw [hr] at hψ
    change χ (1 + L (k : ZMod (p ^ (e - a)))) = _ at hψ
    rw [hL] at hψ
    rw [Int.cast_mul, Int.cast_natCast, hψ]
    congr 1
    push_cast
    have hpow : (p : ℝ) ^ a * (p : ℝ) ^ (e - a) = (p : ℝ) ^ e := by
      rw [← pow_add, Nat.add_sub_of_le ha.le]
    rw [← hpow]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  refine ⟨c, ?_, hphase⟩
  rintro ⟨b, hb⟩
  obtain ⟨z, hz⟩ := (primitiveIffLastLayer hp (by omega) χ).mp hprim
  let x : ℤ := ((p ^ (e - 1) : ℕ) : ℤ) * z
  have hx : ((p ^ a : ℕ) : ℤ) ∣ x := by
    have hdiv : ((p ^ a : ℕ) : ℤ) ∣ ((p ^ (e - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p (show a ≤ e - 1 by omega)
    exact hdiv.mul_right z
  have h := hphase x hx
  rw [show (x : ZMod (p ^ e)) = ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * z by
    simp only [x, Int.cast_mul, Int.cast_natCast]] at h
  apply hz
  rw [h, show (c : ℝ) * (x : ℝ) / (p ^ e : ℝ) = ((b * z : ℤ) : ℝ) by
    rw [hb]
    dsimp only [x]
    push_cast
    have he' : e = (e - 1) + 1 := by omega
    conv_lhs => rw [show (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * p by
      rw [← pow_succ, ← he']]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp]
  exact additivePhase_int _

end OrdinaryV89.ApLastLayer
