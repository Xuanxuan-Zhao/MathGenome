import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Switching
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.FiniteFields
import Mathlib.RingTheory.IntegralDomain
import Batteries.Tactic.OpenPrivate

namespace KTheoryFoundations.MilnorAlgebra

universe u

variable (F : Type u) [Field F]

open private unitGenerator pair_eq_mul pair_mul_left from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Switching

local notation "⟦" a ", " b "⟧₂" => symbol F (n := 2) (Fin.cons a (fun _ => b))

private theorem pair_pow_left (a b : Fˣ) (i : ℕ) :
    ⟦a ^ i, b⟧₂ = i • ⟦a, b⟧₂ := by
  simp only [pair_eq_mul, unitGenerator, ofMul_pow, map_nsmul, LinearMap.smul_apply]

private theorem pair_pow_right (a b : Fˣ) (i : ℕ) :
    ⟦a, b ^ i⟧₂ = i • ⟦a, b⟧₂ := by
  simp only [pair_eq_mul, unitGenerator, ofMul_pow, map_nsmul]

private theorem two_nsmul_pair_self (a : Fˣ) : 2 • ⟦a, a⟧₂ = 0 := by
  rw [two_nsmul]
  exact eq_neg_iff_add_eq_zero.mp (symbol_switch F a a)

private theorem odd_exponent_of_not_square (g : Fˣ) (i : ℕ) (hi : ¬ IsSquare (g ^ i)) :
    ∃ k : ℕ, i = 2 * k + 1 := by
  obtain ⟨k, h | h⟩ := Nat.even_or_odd' i
  · exact (hi ⟨g ^ k, by rw [h, two_mul, pow_add]⟩).elim
  · exact ⟨k, h⟩

private theorem exists_nonsquare_steinberg [Finite F] (g : Fˣ) (hg : ¬ IsSquare g) :
    ∃ a : SteinbergIndex F, ¬ IsSquare (leftUnit a) ∧ ¬ IsSquare (rightUnit a) := by
  classical
  by_contra h
  let Squares := {u : Fˣ // IsSquare u}
  have hn (s : Squares) : ¬ IsSquare (g * s.val) := by
    intro hs
    exact hg (by simpa only [mul_div_cancel_right] using hs.div s.property)
  let index (s : Squares) : SteinbergIndex F :=
    ⟨↑(g * s.val), (g * s.val).ne_zero, fun heq =>
      hn s (by rw [show g * s.val = 1 from Units.ext heq]; exact IsSquare.one)⟩
  have hrs (s : Squares) : IsSquare (rightUnit (index s)) := by
    by_contra hright
    have hleft : leftUnit (index s) = g * s.val := Units.ext rfl
    exact h ⟨index s, hleft.symm ▸ hn s, hright⟩
  -- Multiplication by g sends each square to a nonsquare. If subtracting
  -- those nonsquares from 1 returns only squares, this gives a self-map.
  let f (s : Squares) : Squares := ⟨rightUnit (index s), hrs s⟩
  have hf : Function.Injective f := by
    intro s t hst
    have hval : 1 - (↑(g * s.val) : F) = 1 - (↑(g * t.val) : F) :=
      congrArg (fun u : Squares => (u.val : F)) hst
    exact Subtype.ext (mul_left_cancel (Units.ext (sub_right_inj.mp hval)))
  -- The self-map of the finite set would have to hit 1.
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective hf ⟨1, IsSquare.one⟩
  have hval : 1 - (↑(g * s.val) : F) = 1 :=
    congrArg (fun u : Squares => (u.val : F)) hs
  exact (g * s.val).ne_zero (sub_eq_self.mp hval)

private theorem pair_generator_eq_zero [Finite F] (g : Fˣ)
    (hg : ∀ a : Fˣ, a ∈ Submonoid.powers g) : ⟦g, g⟧₂ = 0 := by
  have htwo := two_nsmul_pair_self F g
  by_cases hsquare : IsSquare g
  · obtain ⟨u, hu⟩ := hsquare
    obtain ⟨k, hk⟩ := hg u
    calc
      ⟦g, g⟧₂ = ⟦u * u, g⟧₂ := congrArg (fun a => ⟦a, g⟧₂) hu
      _ = 2 • ⟦u, g⟧₂ := by rw [pair_mul_left, two_nsmul]
      _ = 0 := by rw [← hk, pair_pow_left, smul_comm, htwo, nsmul_zero]
  · obtain ⟨a, ha, hb⟩ := exists_nonsquare_steinberg F g hsquare
    obtain ⟨i, hi⟩ := hg (leftUnit a)
    obtain ⟨j, hj⟩ := hg (rightUnit a)
    obtain ⟨k, hk⟩ := odd_exponent_of_not_square F g i (by simpa only [hi] using ha)
    obtain ⟨l, hl⟩ := odd_exponent_of_not_square F g j (by simpa only [hj] using hb)
    have hodd (m : ℕ) : (2 * m + 1) • ⟦g, g⟧₂ = ⟦g, g⟧₂ := by
      rw [add_nsmul, mul_nsmul, htwo, nsmul_zero, zero_add, one_nsmul]
    have hstein : ⟦leftUnit a, rightUnit a⟧₂ = 0 := by
      rw [pair_eq_mul]
      exact mul_generator_steinberg F a
    rw [← hi, ← hj, pair_pow_left, pair_pow_right, hk, hl, hodd, hodd] at hstein
    exact hstein

private theorem symbol_two_eq_zero [Finite F] (a : Fin 2 → Fˣ) : symbol F a = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨i, hi⟩ := hg (a 0)
  obtain ⟨j, hj⟩ := hg (a 1)
  have ha : Fin.cons (a 0) (fun _ => a 1) = a :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [← ha, ← hi, ← hj, pair_pow_left, pair_pow_right, pair_generator_eq_zero F g hg]
  simp

/-- Every class of degree at least two in the Milnor K-theory of a finite field is zero. -/
theorem milnorK_eq_zero_of_finite [Finite F] (n : ℕ) (hn : 2 ≤ n) (x : MilnorK F n) :
    x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hspan : Submodule.span ℤ (Set.range (symbol F (n := 2 + m))) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply (Submodule.mem_bot ℤ).mpr
    rw [← Fin.append_castAdd_natAdd (f := a), symbol_append,
      symbol_two_eq_zero, map_zero, LinearMap.zero_apply]
  rw [symbols_span] at hspan
  exact (Submodule.mem_bot ℤ).mp (hspan Submodule.mem_top)

end KTheoryFoundations.MilnorAlgebra
