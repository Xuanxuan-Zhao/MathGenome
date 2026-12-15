import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryCycle
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BalancedCycle
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PointPiece
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.MToU
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrbitWords
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BalancedCycle
open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.OrdinaryCycle

universe v

open private ulift_iterate ulift_zeroEntropy from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PointPiece

/-- Lifting the orbit preserves the pointwise test at each original starting point. -/
private theorem pointwise_at_base_universe {b : ArithmeticSequence} (h : O.{v} b) :
    O.{0} b := by
  intro Y _ _ _ T hT hzero f y
  have hdown : Isometry (ULift.down : ULift.{v} Y → Y) :=
    Isometry.of_dist_eq fun _ _ => rfl
  have hup : Isometry (ULift.up : Y → ULift.{v} Y) :=
    Isometry.of_dist_eq fun _ _ => rfl
  let fLift : C(ULift.{v} Y, ℂ) := ⟨f ∘ ULift.down, f.continuous.comp hdown.continuous⟩
  have hLift : Continuous (ULift.map T : ULift.{v} Y → ULift.{v} Y) :=
    hup.continuous.comp (hT.comp hdown.continuous)
  have hOrbit := h (ULift.{v} Y) (ULift.map T) hLift (ulift_zeroEntropy hzero) fLift (ULift.up y)
  refine hOrbit.congr fun N => ?_
  simp only [orbitAverage, fLift, ContinuousMap.coe_mk, Function.comp_apply, ulift_iterate]

private theorem wordCancellation_of_products {b : ArithmeticSequence}
    (hb : OneBounded b) (hm : Multiplicative b) (hN : N b) : WordCancellation b := by
  let F : MixedAffineFamily b 1 :=
    { arity_pos := Nat.one_pos
      forms := fun _ => ⟨1, 0, Nat.one_pos⟩
      factors := fun _ => b
      first_factor := rfl
      oneBounded := fun _ => hb
      multiplicative := fun _ => hm
      distinct_ratios := fun _ _ _ => Subsingleton.elim _ _ }
  have hprod (n : ℕ) (hn : 0 < n) :
      affineProduct F.forms F.factors (n : ℤ) = b n := by
    simp only [affineProduct, Fin.prod_univ_one, F, AffineForm.eval,
      Nat.cast_one, one_mul, add_zero]
    simpa using zeroExtend_positive b (n : ℤ) (Int.natCast_pos.mpr hn)
  intro W hne hbound hcover
  have hprefix (m P : ℕ) :
      wordPrefixAverage (fun n => affineProduct F.forms F.factors (n : ℤ)) (W m) P =
        wordPrefixAverage b (W m) P := by
    unfold wordPrefixAverage
    apply congrArg (fun x : ℝ => x / (P : ℝ))
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hshift (t : BlockIndex m) :
        affineProduct F.forms F.factors ((n + t.val : ℕ) : ℤ) = b (n + t.val) :=
      hprod _ (hnpos.trans_le (Nat.le_add_right _ _))
    refine congrArg (fun f : (W m) → ℝ => ⨆ w, f w) ?_
    funext w
    simp only [wordCorrelation, hshift]
  have hfunctions :
      (fun m P => wordPrefixAverage (fun n => affineProduct F.forms F.factors (n : ℤ))
        (W m) P) = (fun m P => wordPrefixAverage b (W m) P) := funext fun m => funext (hprefix m)
  have htest := hN 1 F W hne hbound hcover
  change Tendsto (fun m : ℕ => limsup
    ((fun j P => wordPrefixAverage (fun n => affineProduct F.forms F.factors (n : ℤ))
        (W j) P) m) atTop) atTop (𝓝 0) at htest
  rw [hfunctions] at htest
  exact htest

/-- Assemble the ordinary equivalences given the balanced-cycle theorem. -/
theorem ordinaryCycle_conditional
    (balanced : BalancedCycleSpec.balancedCycleStatement) :
    OrdinaryCycleSpec.ordinaryCycleStatement.{v} := by
  intro b hb hm
  obtain ⟨hEBalanced, hBalancedB, hBU, hUC, _⟩ := balanced b hb hm
  have hEU : E b ↔ U b := hEBalanced.trans (hBalancedB.trans hBU)
  have hEC : E b ↔ C b := hEU.trans hUC
  have hOM : O.{v} b ↔ M.{v} b := PointPiece.pointwise_iff_piecewise b hb
  have hEM : E b ↔ M.{v} b := by
    constructor
    · exact fun hE => j_to_m b hb hm (e_to_j b hE)
    · intro hM
      have hO₀ : O.{0} b := pointwise_at_base_universe (hOM.mpr hM)
      have hM₀ : M.{0} b := (PointPiece.pointwise_iff_piecewise.{0} b hb).mp hO₀
      exact hEU.mpr (piecewiseOrthogonality_implies_ordinaryLocalUniformity b hb hM₀)
  have hEN : E b ↔ N b := ⟨e_to_words b, n_to_e b⟩
  have hEW : E b ↔ WordCancellation b :=
    ⟨fun hE => wordCancellation_of_products hb hm (hEN.mp hE),
      fun hW => hEM.mpr (piecewise_of_wordCancellation b hb hW)⟩
  exact ⟨hEM.trans hOM.symm, hEM, hEU, hEC, e_iff_j b, hEN, hEW⟩

end OrdinaryV89.OrdinaryCycle

universe v8_closure_48f6b0cba17c7207_u0
theorem _root_.«OrdinaryV89».«OrdinaryCycle».«ordinaryCycle» : _root_.«OrdinaryV89».«OrdinaryCycleSpec».«ordinaryCycleStatement».{v8_closure_48f6b0cba17c7207_u0} :=
  @_root_.«OrdinaryV89».«OrdinaryCycle».«ordinaryCycle_conditional».{v8_closure_48f6b0cba17c7207_u0} (@_root_.«OrdinaryV89».«BalancedCycle».«balancedCycle»)
