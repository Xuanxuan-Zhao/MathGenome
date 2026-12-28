import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Padic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values

noncomputable section
namespace JointFoundations.FND03.PAdic
open Valued

abbrev integersDef : integersType := @integers
abbrev angularDef : angularType := @angular
abbrev reductionDef : reductionType := @reduction

theorem completion : Laws.completion := by
  intro p hp
  exact ⟨inferInstance, Padic.denseRange_ratCast p, fun q =>
    ⟨Padic.eq_padicNorm q, Padic.valuation_ratCast q⟩⟩

variable {p : ℕ} [hp : Fact p.Prime]

private theorem order_iff (x y : ℚ_[p]ˣ) :
    Valued.finiteValue (integers p) x ≤ Valued.finiteValue (integers p) y ↔
      (x : ℚ_[p]).valuation ≤ (y : ℚ_[p]).valuation := by
  rw [finiteValue_le_iff, divides_iff_div_mem x.ne_zero]
  change ‖(y : ℚ_[p]) / x‖ ≤ 1 ↔ _
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv,
    Padic.valuation_mul y.ne_zero (inv_ne_zero x.ne_zero), Padic.valuation_inv,
    ← sub_eq_add_neg, sub_nonneg]

private theorem prime_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero

theorem values : Laws.values := by
  intro p hp
  have powVal (n : ℤ) : ((p : ℚ_[p]) ^ n).valuation = n := by
    rw [Padic.valuation_zpow, Padic.valuation_p, mul_one]
  refine ⟨Padic.valuation_p, powVal, ?_⟩
  let A := integers p
  let f := Valued.finiteValue A
  let r := Function.surjInv (finiteValue_surjective A)
  have hr : ∀ a, f (r a) = a := Function.surjInv_eq _
  let g := fun a => (r a : ℚ_[p]).valuation
  have ord (a b) : g a ≤ g b ↔ a ≤ b := by
    change (r a : ℚ_[p]).valuation ≤ (r b : ℚ_[p]).valuation ↔ _
    rw [← order_iff]
    exact iff_of_eq (congrArg₂ (· ≤ ·) (hr a) (hr b))
  have gf (x : ℚ_[p]ˣ) : g (f x) = (x : ℚ_[p]).valuation :=
    le_antisymm ((order_iff _ _).mp (hr (f x)).le) ((order_iff _ _).mp (hr (f x)).ge)
  have bij : Function.Bijective g := by
    refine ⟨fun a b h => le_antisymm ((ord a b).mp h.le) ((ord b a).mp h.ge), ?_⟩
    intro n
    let x := Units.mk0 ((p : ℚ_[p]) ^ n) (zpow_ne_zero _ prime_ne)
    exact ⟨f x, (gf x).trans (powVal n)⟩
  let e : Valued.Gamma A ≃+o ℤ :=
    { Equiv.ofBijective g bij with
      map_add' := by
        intro a b
        change g (a + b) = g a + g b
        obtain ⟨x, rfl⟩ := finiteValue_surjective A a
        obtain ⟨y, rfl⟩ := finiteValue_surjective A b
        rw [← finiteValue_mul, gf, gf, gf, Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero]
      map_le_map_iff' := ord _ _ }
  refine ⟨e, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [Valued.value, dite_eq_right hx, WithTop.map_coe, Padic.addValuation.apply hx]
  exact congrArg WithTop.some (gf (Units.mk0 x hx))

theorem residues : Laws.residues := by
  intro p hp
  have red (x : integers p) :
      reduction p (IsLocalRing.residue _ x) = PadicInt.toZMod (p := p) x := by
    rw [PadicInt.toZMod_eq_residueField_comp_residue]
    rfl
  refine ⟨red, fun x => ⟨mem_maximalIdeal_iff_value_pos _ x, ?_⟩, ?_⟩
  · let y : ℤ_[p] := x
    change PadicInt.toZMod y = 0 ↔ y ∈ IsLocalRing.maximalIdeal ℤ_[p]
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
  intro q h
  have hd : (q.den : ZMod p) ≠ 0 := by
    simpa only [map_natCast] using ((PadicInt.isUnit_den (p := p) q h).map
      PadicInt.toZMod).ne_zero
  refine ⟨hd, (eq_div_iff hd).mpr ?_⟩
  let x : integers p := ⟨q,h⟩
  change reduction p (Valued.residue (integers p) x) * _ = _
  rw [residue_integral, red]
  have he : (⟨q,h⟩ : ℤ_[p]) * q.den = q.num := by
    apply Subtype.ext
    change (q : ℚ_[p]) * q.den = q.num
    exact_mod_cast Rat.mul_den_eq_num q
  let y : ℤ_[p] := ⟨q,h⟩
  let f : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  change f y * (q.den : ZMod p) = (q.num : ZMod p)
  rw [← map_natCast f, ← map_mul, show y * q.den = q.num from he, map_intCast]

private theorem zero_iff (x : ℚ_[p]) (hx : x ≠ 0) :
    Valued.value (integers p) x = 0 ↔ x.valuation = 0 := by
  obtain ⟨e, he⟩ := (values p).2.2
  have h := he x
  rw [Padic.addValuation.apply hx, Valued.value, dite_eq_right hx, WithTop.map_coe,
    WithTop.coe_eq_coe] at h
  rw [Valued.value, dite_eq_right hx, ← h, map_eq_zero_iff e e.injective,
    ← WithTop.coe_zero, WithTop.coe_eq_coe]

theorem angularLaw : Laws.angularLaw := by
  intro p hp
  let A := integers p
  let u := fun x : ℚ_[p] => x / (p : ℚ_[p]) ^ x.valuation
  have hu (x : ℚ_[p]) (hx : x ≠ 0) : Valued.value A (u x) = 0 := by
    have hn := zpow_ne_zero x.valuation (prime_ne (p := p))
    apply (zero_iff _ (div_ne_zero hx hn)).mpr
    rw [div_eq_mul_inv, Padic.valuation_mul hx (inv_ne_zero hn),
      Padic.valuation_inv, (values p).2.1, add_neg_cancel]
  refine ⟨⟨?_, ?_, ?_⟩, hu⟩
  · intro x y hx hy
    have hm : u (x*y) = u x * u y := by
      unfold u
      rw [Padic.valuation_mul hx hy, zpow_add₀ prime_ne, div_mul_div_comm]
    change Valued.residue A (u (x*y)) = _
    rw [hm]
    exact ((residue_arithmetic A).2.2
      ⟨u x, (mem_iff_value_nonneg A _).mpr (hu x hx).ge⟩
      ⟨u y, (mem_iff_value_nonneg A _).mpr (hu y hy).ge⟩).2.1
  · intro x
    have h := (isUnit_iff_value_zero A (x : A)).mp x.isUnit
    have hn : (x : ℚ_[p]) ≠ 0 := by
      intro he
      rw [he, value_zero] at h
      exact WithTop.top_ne_coe (a := (0 : Valued.Gamma A)) h
    rw [angular, (zero_iff _ hn).mp h, zpow_zero, div_one]
    exact residue_integral A x
  · rw [angular, zero_div]
    exact (residue_arithmetic A).1

end JointFoundations.FND03.PAdic
