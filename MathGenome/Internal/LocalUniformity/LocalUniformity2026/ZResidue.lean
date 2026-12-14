import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZResidue
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.Residue

noncomputable section

open private exists_generator norm_positive norm_eq principal_nonzero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

theorem prime_residue : ResidueSpec.primeResidueStatement := by
  intro P hP
  let : P.val.IsPrime := hP
  have hm := IsPrime.to_maximal_ideal P.property
  let : P.val.IsMaximal := hm
  obtain ⟨x, hx⟩ := exists_generator P
  have hx0 : x ≠ 0 := (principal_nonzero x).mp (hx.symm ▸ P.property)
  have hc := Eis.norm_index x hx0
  rw [hx, norm_eq] at hc
  have hpos : 0 < Nat.card (Integer ⧸ P.val) := by
    have h : (0 : ℝ) < (x.norm : ℝ) := by exact_mod_cast norm_positive hx0
    rw [← hc] at h
    exact_mod_cast h
  let : Finite (Integer ⧸ P.val) := (Nat.card_pos_iff.mp hpos).2
  exact ⟨hm, inferInstance, inferInstance⟩

private lemma quadratic_iff_cube {K : Type*} [CommRing K] [IsDomain K]
    (h3 : (3 : K) ≠ 0) (a : K) :
    a ^ 2 + a + 1 = 0 ↔ a ^ 3 = 1 ∧ a ≠ 1 := by
  have hfactor : (a - 1) * (a ^ 2 + a + 1) = a ^ 3 - 1 := by ring
  constructor
  · intro h
    constructor
    · apply sub_eq_zero.mp
      rw [← hfactor, h, mul_zero]
    · rintro rfl
      apply h3
      linear_combination h
  · rintro ⟨h, hn⟩
    exact (mul_eq_zero.mp (hfactor.trans (sub_eq_zero.mpr h))).resolve_left
      (sub_ne_zero.mpr hn)

private lemma order_of_cube {M : Type*} [Monoid M] {a : M}
    (ha : a ^ 3 = 1) (hn : a ≠ 1) : orderOf a = 3 := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one ha) with h | h
  · exact (hn (orderOf_eq_one_iff.mp h)).elim
  · exact h

private lemma three_ne_zero_of_mod {p r : ℕ} [Fact p.Prime] (hr : r = 1 ∨ r = 2) (hp : p % 3 = r) :
    (3 : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast hz)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
  · exact (Fact.out (p := p.Prime)).ne_one h
  · subst p
    norm_num at hp
    omega

private lemma has_roots (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ a b : ZMod p, a ≠ b ∧ a ^ 2 + a + 1 = 0 ∧ b ^ 2 + b + 1 = 0 ∧
      (∀ c : ZMod p, c ^ 2 + c + 1 = 0 ↔ c = a ∨ c = b) := by
  have hd : 3 ∣ Nat.card (ZMod p)ˣ := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
    exact ⟨(p - 1) / 3, by omega⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 3 hd
  let a : ZMod p := u
  have horder : orderOf a = 3 := orderOf_units.trans hu
  have hprim := IsPrimitiveRoot.iff_orderOf.mpr horder
  have h3 := three_ne_zero_of_mod (Or.inl rfl) hp
  have hdiff : a ≠ a ^ 2 := by
    intro heq
    exact (by decide : (1 : ℕ) ≠ 2) (hprim.pow_inj (by decide) (by decide)
      ((pow_one a).trans heq))
  have ha := (quadratic_iff_cube h3 a).mpr ⟨hprim.pow_eq_one,
    hprim.pow_ne_one_of_pos_of_lt (by decide) (by decide) ∘ ((pow_one a).trans ·)⟩
  have hb := (quadratic_iff_cube h3 (a ^ 2)).mpr
    ⟨by rw [pow_right_comm, hprim.pow_eq_one, one_pow],
      hprim.pow_ne_one_of_pos_of_lt (by decide) (by decide)⟩
  refine ⟨a, a ^ 2, hdiff, ha, hb, fun c => ⟨?_, ?_⟩⟩
  · intro hc
    obtain ⟨hcube, hne⟩ := (quadratic_iff_cube h3 c).mp hc
    obtain ⟨i, hi, rfl⟩ := hprim.eq_pow_of_pow_eq_one hcube
    interval_cases i
    · exact (hne (pow_zero a)).elim
    · exact Or.inl (pow_one a)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

private lemma no_roots (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    ∀ a : ZMod p, a ^ 2 + a + 1 ≠ 0 := by
  intro a ha
  obtain ⟨hc, hn⟩ := (quadratic_iff_cube (three_ne_zero_of_mod (Or.inr rfl) hp) a).mp ha
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at hc
  have hd := ZMod.orderOf_dvd_card_sub_one ha0
  rw [order_of_cube hc hn] at hd
  obtain ⟨k, hk⟩ := hd
  omega

private lemma natCast_ne_zero {p : ℕ} (hp : p.Prime) : (p : Integer) ≠ 0 := by
  intro h
  have he : (p : ℤ) = 0 := congrArg QuadraticAlgebra.re h
  exact hp.ne_zero (by exact_mod_cast he)

private lemma mem_principal_nat (p : ℕ) (x : Integer) :
    x ∈ principal (p : Integer) ↔ (p : ℤ) ∣ x.re ∧ (p : ℤ) ∣ x.im := by
  rw [principal, Ideal.mem_span_singleton, dvd_def]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.re, by simp⟩, ⟨y.im, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · simpa using ha
    · simpa using hb

private def reduce (p : ℕ) : Integer →+* QuadraticAlgebra (ZMod p) (-1) (-1) where
  toFun x := ⟨(x.re : ZMod p), (x.im : ZMod p)⟩
  map_one' := QuadraticAlgebra.ext (Int.cast_one) (Int.cast_zero)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

private lemma reduce_surjective (p : ℕ) : Function.Surjective (reduce p) := by
  rintro ⟨a, b⟩
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective a
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective b
  exact ⟨⟨x, y⟩, QuadraticAlgebra.ext hx hy⟩

private lemma reduce_ker (p : ℕ) : RingHom.ker (reduce p) = principal (p : Integer) := by
  ext x
  rw [RingHom.mem_ker, mem_principal_nat, QuadraticAlgebra.ext_iff]
  change (((x.re : ZMod p) = 0) ∧ ((x.im : ZMod p) = 0)) ↔ _
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem inert : ResidueSpec.inertStatement := by
  intro p hp hmod
  let : Fact p.Prime := ⟨hp⟩
  have hn := no_roots p hmod
  let : Fact (∀ a : ZMod p, a ^ 2 ≠ -1 + (-1) * a) := ⟨by
    intro a ha
    apply hn a
    linear_combination ha⟩
  let P : NonzeroIdeal := ⟨RingHom.ker (reduce p), by
    rw [reduce_ker]
    exact (principal_nonzero _).mpr (natCast_ne_zero hp)⟩
  let e := (reduce p).quotientKerEquivOfSurjective (reduce_surjective p)
  have hm : P.val.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (reduce_surjective p)
  refine ⟨hn, P, reduce_ker p, hm, ?_, ?_, e, ?_⟩
  · unfold idealNorm
    rw [Nat.card_congr e.toEquiv, Nat.card_congr (QuadraticAlgebra.equivProd _ _), Nat.card_prod,
      Nat.card_eq_fintype_card, ZMod.card, pow_two]
  · intro R hR hpR
    apply (hm.eq_of_le hR.ne_top _).symm
    rw [show P.val = principal (p : Integer) from reduce_ker p, principal,
      Ideal.span_singleton_le_iff_mem]
    exact hpR
  · rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
    ext <;> simp [reduce, integralOmega]


private def evaluate {p : ℕ} (a : ZMod p) (ha : a ^ 2 + a + 1 = 0) :
    Integer →+* ZMod p :=
  (QuadraticAlgebra.lift ⟨a, by
    simp only [neg_smul, one_smul]
    linear_combination ha⟩).toRingHom

private lemma evaluate_apply {p : ℕ} (a : ZMod p) (ha : a ^ 2 + a + 1 = 0)
    (x : Integer) : evaluate a ha x = (x.re : ZMod p) + (x.im : ZMod p) * a := by
  change x.re • (1 : ZMod p) + x.im • a = _
  simp [zsmul_eq_mul]

private lemma evaluate_surjective {p : ℕ} (a : ZMod p) (ha : a ^ 2 + a + 1 = 0) :
    Function.Surjective (evaluate a ha) := by
  intro y
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨z, map_intCast _ _⟩

theorem split : ResidueSpec.splitStatement := by
  intro p hp hmod
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab, ha, hb, hall⟩ := has_roots p hmod
  let f := evaluate a ha
  let g := evaluate b hb
  have hfp : (p : Integer) ∈ RingHom.ker f := by simp [f, RingHom.mem_ker]
  have hgp : (p : Integer) ∈ RingHom.ker g := by simp [g, RingHom.mem_ker]
  let P : NonzeroIdeal := ⟨RingHom.ker f, fun h =>
    natCast_ne_zero hp (Ideal.mem_bot.mp (h ▸ hfp))⟩
  let Q : NonzeroIdeal := ⟨RingHom.ker g, fun h =>
    natCast_ne_zero hp (Ideal.mem_bot.mp (h ▸ hgp))⟩
  have hn : P.val ≠ Q.val := by
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective a
    intro he
    have hm : integralOmega - (x : Integer) ∈ P.val := by
      change f (integralOmega - (x : Integer)) = 0
      rw [map_sub, map_intCast, hx]
      simp [f, evaluate_apply, integralOmega]
    rw [he] at hm
    change g (integralOmega - (x : Integer)) = 0 at hm
    rw [map_sub, map_intCast, hx, sub_eq_zero] at hm
    exact hab (by simpa [g, evaluate_apply, integralOmega] using hm.symm)
  let : P.val.IsMaximal := RingHom.ker_isMaximal_of_surjective f (evaluate_surjective a ha)
  let : Q.val.IsMaximal := RingHom.ker_isMaximal_of_surjective g (evaluate_surjective b hb)
  let eP := f.quotientKerEquivOfSurjective (evaluate_surjective a ha)
  let eQ := g.quotientKerEquivOfSurjective (evaluate_surjective b hb)
  have hcard : Nat.card (ZMod p) = p := Nat.card_eq_fintype_card.trans (ZMod.card p)
  have hprod : principal (p : Integer) = P.val * Q.val := by
    rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_of_isMaximal hn)]
    ext x
    rw [mem_principal_nat, Ideal.mem_inf]
    change _ ↔ f x = 0 ∧ g x = 0
    rw [show f x = _ from evaluate_apply a ha x, show g x = _ from evaluate_apply b hb x,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨hre, him⟩
      simp [hre, him]
    · rintro ⟨hf, hg⟩
      have hz : (x.im : ZMod p) * (a - b) = 0 := by linear_combination hf - hg
      have him := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hab)
      exact ⟨by simpa [him] using hf, him⟩
  refine ⟨a, b, hab, ha, hb, hall, P, Q, fun h => hn (congrArg Subtype.val h),
    inferInstance, inferInstance, hprod, ?_, ?_, ?_, eP, eQ, ?_, ?_⟩
  · exact (Nat.card_congr eP.toEquiv).trans hcard
  · exact (Nat.card_congr eQ.toEquiv).trans hcard
  · intro R hR hpR
    have hle : P.val * Q.val ≤ R := by
      rw [← hprod, principal, Ideal.span_singleton_le_iff_mem]
      exact hpR
    rcases hR.mul_le.mp hle with hP | hQ
    · exact Or.inl ((inferInstance : P.val.IsMaximal).eq_of_le hR.ne_top hP).symm
    · exact Or.inr ((inferInstance : Q.val.IsMaximal).eq_of_le hR.ne_top hQ).symm
  · rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
    simp [f, evaluate_apply, integralOmega]
  · rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
    simp [g, evaluate_apply, integralOmega]

private lemma omega_quadratic : integralOmega ^ 2 + integralOmega + 1 = 0 := by decide

private lemma primitive_cube {R : Type*} [CommRing R] [IsDomain R] (f : Integer →+* R)
    (h3 : (3 : R) ≠ 0) : IsPrimitiveRoot (f integralOmega) 3 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have h : (f integralOmega) ^ 2 + f integralOmega + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg f omega_quadratic
  obtain ⟨hc, hn⟩ := (quadratic_iff_cube h3 _).mp h
  exact order_of_cube hc hn

private lemma primitive_sixth {R : Type*} [CommRing R] [IsDomain R] (f : Integer →+* R)
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) : IsPrimitiveRoot (f (-integralOmega)) 6 := by
  have ho := (IsPrimitiveRoot.iff_orderOf.mp (primitive_cube f h3))
  have hn : (-1 : R) ≠ 1 := by
    intro h
    apply h2
    linear_combination -h
  have hneg : orderOf (-1 : R) = 2 := by
    have hd : orderOf (-1 : R) ∣ 2 := orderOf_dvd_of_pow_eq_one (by simp)
    exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd).resolve_left
      (fun h => hn (orderOf_eq_one_iff.mp h))
  rw [IsPrimitiveRoot.iff_orderOf, map_neg, ← neg_one_mul,
    (Commute.all (-1 : R) (f integralOmega)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hneg, ho]; decide), hneg, ho]

private lemma bijOn_roots {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) {n : ℕ} [NeZero n] {z : R}
    (hz : IsPrimitiveRoot z n) (hf : IsPrimitiveRoot (f z) n) :
    Set.BijOn f {x : R | x ^ n = 1} {x : S | x ^ n = 1} := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · change f x ^ n = 1
    rw [← map_pow, show x ^ n = 1 from hx, map_one]
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one (show x ^ n = 1 from hx)
    obtain ⟨j, hj, rfl⟩ := hz.eq_pow_of_pow_eq_one (show y ^ n = 1 from hy)
    rw [map_pow, map_pow] at hxy
    rw [hf.pow_inj hi hj hxy]
  · intro y hy
    obtain ⟨i, _, rfl⟩ := hf.eq_pow_of_pow_eq_one (show y ^ n = 1 from hy)
    exact ⟨z ^ i, by change (z ^ i) ^ n = 1
                     rw [pow_right_comm, hz.pow_eq_one, one_pow], map_pow f z i⟩

theorem cube_roots : ResidueSpec.cubeRootsStatement := by
  intro P hP h3
  let : P.val.IsPrime := hP
  let f := Ideal.Quotient.mk P.val
  have hf : (3 : Integer ⧸ P.val) ≠ 0 := by
    simpa only [map_ofNat] using (show f 3 ≠ 0 from fun h => h3 (Ideal.Quotient.eq_zero_iff_mem.mp h))
  exact bijOn_roots f (by simpa using primitive_cube (RingHom.id Integer) (by decide))
    (primitive_cube f hf)

theorem sixth_roots : ResidueSpec.sixthRootsStatement := by
  intro P hP h6
  let : P.val.IsPrime := hP
  let f := Ideal.Quotient.mk P.val
  have hf : (6 : Integer ⧸ P.val) ≠ 0 := by
    simpa only [map_ofNat] using (show f 6 ≠ 0 from fun h => h6 (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have h23 : (2 : Integer ⧸ P.val) * 3 ≠ 0 := by
    norm_num
    exact hf
  exact bijOn_roots f
    (by simpa using primitive_sixth (RingHom.id Integer) (by decide) (by decide))
    (primitive_sixth f (fun h => h23 (by rw [h, zero_mul]))
      (fun h => h23 (by rw [h, mul_zero])))

end
end LocalUniformity.Eisenstein.Residue
