import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Laurent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values

noncomputable section
namespace JointFoundations.FND03.Valued.Laurent
universe u
variable {k : Type u} [Field k]
open HahnSeries

private abbrev vK (k : Type u) [Field k] :=
  (_root_.Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ)))

private theorem val_order {x : LaurentSeries k} (hx : x ≠ 0) :
    vK k x = WithZero.exp (-x.order) := by
  have h : vK k x ≠ 0 := (map_ne_zero _).mpr hx
  have hl : (vK k x).log = -x.order := by
    apply le_antisymm
    · rw [WithZero.log_le_iff_le_exp h]
      exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).2
        fun _ hn => coeff_eq_zero_of_lt_order hn
    · by_contra! e
      apply hx
      apply coeff_order_eq_zero.mp
      exact (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero k h).1 le_rfl _
        (by omega)
  exact (WithZero.exp_log h).symm.trans (congrArg WithZero.exp hl)

private theorem cmp (x y : (LaurentSeries k)ˣ) :
    finiteValue (ringOfIntegers k) x ≤ finiteValue (ringOfIntegers k) y ↔
      (x : LaurentSeries k).order ≤ (y : LaurentSeries k).order := by
  rw [finiteValue_le_iff, Divides, ← (vK k).isEquiv_valuation_valuationSubring y x,
    val_order y.ne_zero, val_order x.ne_zero, WithZero.exp_le_exp, neg_le_neg_iff]

theorem orders (k : Type u) [Field k] : ∃ e : Gamma (ringOfIntegers k) ≃+o ℤ,
    (∀ x : (LaurentSeries k)ˣ, e (finiteValue (ringOfIntegers k) x) =
      (x : LaurentSeries k).order) ∧ t k ≠ 0 ∧ (t k).order = 1 := by
  let A := ringOfIntegers k
  let f := fun g : Gamma A =>
    ((finiteValue_surjective A g).choose : LaurentSeries k).order
  have hf (x : (LaurentSeries k)ˣ) : f (finiteValue A x) = (x : LaurentSeries k).order := by
    have h := (finiteValue_surjective A (finiteValue A x)).choose_spec
    exact le_antisymm ((cmp _ _).mp h.le) ((cmp _ _).mp h.ge)
  have le (a b : Gamma A) : f a ≤ f b ↔ a ≤ b := by
    obtain ⟨x,rfl⟩ := finiteValue_surjective A a
    obtain ⟨y,rfl⟩ := finiteValue_surjective A b
    rw [hf, hf, cmp]
  have bij : Function.Bijective f := by
    constructor
    · exact fun a b h => le_antisymm ((le a b).mp h.le) ((le b a).mp h.ge)
    · intro n
      refine ⟨finiteValue A (Units.mk0 (single n 1) (single_ne_zero one_ne_zero)), ?_⟩
      rw [hf]
      exact order_single one_ne_zero
  refine ⟨{ toEquiv := Equiv.ofBijective f bij
            map_add' := ?_
            map_le_map_iff' := le _ _ }, hf, single_ne_zero one_ne_zero, order_single one_ne_zero⟩
  intro a b
  change f (a+b) = f a + f b
  obtain ⟨x,rfl⟩ := finiteValue_surjective A a
  obtain ⟨y,rfl⟩ := finiteValue_surjective A b
  rw [← finiteValue_mul, hf, hf, hf]
  exact order_mul x.ne_zero y.ne_zero

theorem complete (k : Type u) [Field k] : CompleteSpace (LaurentSeries k) :=
  LaurentSeries.instLaurentSeriesComplete


private theorem integral_iff (x : LaurentSeries k) :
    x ∈ ringOfIntegers k ↔ ∀ n : ℤ, n < 0 → x.coeff n = 0 := by
  rw [ringOfIntegers, Valuation.mem_valuationSubring_iff]
  simpa only [neg_zero, WithZero.exp_zero] using
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0) (f := x))

private def constMap (k : Type u) [Field k] : k →+* ringOfIntegers k :=
  (C : k →+* LaurentSeries k).codRestrict (ringOfIntegers k) fun a =>
    (integral_iff _).mpr fun n hn => by
      rw [C_apply]
      exact coeff_single_of_ne (by omega)

private theorem const_residue (x : ringOfIntegers k) :
    IsLocalRing.residue _ (constMap k ((x : LaurentSeries k).coeff 0)) =
      IsLocalRing.residue _ x := by
  let y := constMap k ((x : LaurentSeries k).coeff 0)
  let z := (y : LaurentSeries k) - x
  have hl : vK k z ≤ WithZero.exp (-(1 : ℤ)) := by
    apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mpr
    intro n hn
    rw [show z = (y : LaurentSeries k) - x from rfl, coeff_sub]
    by_cases h : n = 0
    · subst n
      change (C ((x : LaurentSeries k).coeff 0) : LaurentSeries k).coeff 0 - _ = 0
      rw [C_apply, coeff_single_same, sub_self]
    · rw [(integral_iff _).mp y.property n (by omega),
          (integral_iff _).mp x.property n (by omega), sub_self]
  have hlt : vK k z < vK k 1 := by
    apply lt_of_le_of_lt hl
    rw [map_one, ← WithZero.exp_zero (M := ℤ), WithZero.exp_lt_exp]
    decide
  rw [← residue_integral, ← residue_integral, residue_eq_iff]
  rw [← value_one (ringOfIntegers k), lt_iff_not_ge, value_le_iff]
  exact fun h => hlt.not_ge (((vK k).isEquiv_valuation_valuationSubring 1 z).mpr h)

theorem constants (k : Type u) [Field k] : ∃ e : Residue (ringOfIntegers k) ≃+* k,
    ∀ x : ringOfIntegers k, e (IsLocalRing.residue _ x) = (x : LaurentSeries k).coeff 0 := by
  let f := (IsLocalRing.residue (ringOfIntegers k)).comp (constMap k)
  have hs : Function.Surjective f := by
    intro r
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective r
    exact ⟨_, const_residue x⟩
  let e := RingEquiv.ofBijective f ⟨f.injective, hs⟩
  exact ⟨e.symm, fun x => e.symm_apply_eq.mpr (const_residue x).symm⟩

private theorem normalized_mem {x : LaurentSeries k} (hx : x ≠ 0) :
    x / t k ^ x.order ∈ ringOfIntegers k := by
  rw [ringOfIntegers, Valuation.mem_valuationSubring_iff]
  change vK k (x / single (1 : ℤ) 1 ^ x.order) ≤ 1
  rw [← RatFunc.single_zpow, map_div₀, val_order hx, val_order (single_ne_zero one_ne_zero),
    order_single one_ne_zero, div_self (by simp)]

theorem component (k : Type u) [Field k] : IsAngularComponent (ringOfIntegers k) angular := by
  let A := ringOfIntegers k
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    unfold angular
    rw [order_mul hx hy, zpow_add₀ (show t k ≠ 0 from single_ne_zero one_ne_zero),
      ← div_mul_div_comm]
    exact ((residue_arithmetic A).2.2 ⟨_, normalized_mem hx⟩ ⟨_, normalized_mem hy⟩).2.1
  · intro x
    have hv := (isUnit_iff_value_zero A (x : A)).mp x.isUnit
    have hn : (x : LaurentSeries k) ≠ 0 := by
      intro h
      change value A (x : LaurentSeries k) = 0 at hv
      rw [h, value_zero] at hv
      exact WithTop.top_ne_coe hv
    let u := Units.mk0 (x : LaurentSeries k) hn
    have hu : finiteValue A u = 0 := by
      apply WithTop.coe_eq_coe.mp
      rw [← value_unit]
      exact hv
    obtain ⟨e,he,_⟩ := orders k
    have ho : (x : LaurentSeries k).order = 0 := (he u).symm.trans ((congrArg e hu).trans (map_zero e))
    rw [angular, ho, zpow_zero, div_one]
    exact residue_integral A x
  · rw [angular, zero_div]
    exact (residue_arithmetic A).1

end JointFoundations.FND03.Valued.Laurent
