import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coordinates
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Tame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselData

noncomputable section
namespace JointFoundations.FND03
universe u v

abbrev CoordinateBase : Valued.Types.CoordinateBaseType.{u,v} := @Valued.CoordinateBase
abbrev ValueTranscendental : Valued.Types.ValueTranscendentalType.{u,v} := @Valued.ValueTranscendental
abbrev ResidueTranscendental : Valued.Types.ResidueTranscendentalType.{u,v} := @Valued.ResidueTranscendental
abbrev ValueCoordinate : Valued.Types.ValueCoordinateType.{u,v} := @Valued.ValueCoordinate
abbrev ResidueCoordinate : Valued.Types.ResidueCoordinateType.{u,v} := @Valued.ResidueCoordinate
abbrev coordinateLambda : Valued.Types.coordinateLambdaType.{u} := @Valued.coordinateLambda
abbrev kummerConstant : Valued.Types.kummerConstantType.{u} := @Valued.kummerConstant
abbrev coordinateTau : Valued.Types.coordinateTauType.{u} := @Valued.coordinateTau

variable {K : Type u} [Field K] (V : ValuationSubring K)

private theorem coordinate_value_pow (x : K) (hx : x ≠ 0) (n : ℕ) :
    Valued.value V (x ^ n) = n • Valued.value V x := by
  classical
  simp only [Valued.value, dite_eq_right (pow_ne_zero n hx), dite_eq_right hx, ← WithTop.coe_nsmul]
  apply congrArg (fun g : Valued.Gamma V => (g : WithTop (Valued.Gamma V)))
  exact Units.ext (map_pow V.valuation x n)

private theorem coordinate_value_neg (x : K) (hx : x ≠ 0) :
    Valued.value V (-x) = Valued.value V x := by
  classical
  simp only [Valued.value, dite_eq_right (neg_ne_zero.mpr hx), dite_eq_right hx]
  apply congrArg (fun g : Valued.Gamma V => (g : WithTop (Valued.Gamma V)))
  exact Units.ext (V.valuation.map_neg x)

theorem kummerConstant_pow [IsAlgClosed K] (p : ℕ) (hp : p.Prime) :
    kummerConstant K p hp ^ (p - 1) = -(p : K) :=
  (IsAlgClosed.exists_pow_nat_eq (-(p : K)) (Nat.sub_pos_of_lt hp.one_lt)).choose_spec

theorem coordinateTau_eq [IsAlgClosed K] [CharZero K] (p : ℕ) (hp : p.Prime) :
    (p - 1) • coordinateTau V p hp = p • coordinateLambda V p := by
  have h : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hc : kummerConstant K p hp ≠ 0 := by
    intro e
    have he := kummerConstant_pow (K := K) p hp
    rw [e, zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at he
    exact (neg_ne_zero.mpr h) he.symm
  change (p - 1) • Valued.value V (kummerConstant K p hp ^ p) = p • Valued.value V (p : K)
  rw [coordinate_value_pow V _ hc, smul_comm, ← coordinate_value_pow V _ hc,
    kummerConstant_pow, coordinate_value_neg V _ h]

end JointFoundations.FND03
