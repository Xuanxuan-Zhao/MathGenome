import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOSplitting_OperationDegrees
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Squares
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_A06
noncomputable section

set_option linter.style.haveILetI false

open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.EM.Specs (Family ShiftModel spectrum shiftedClassEquiv operationUnit)
open JointGeometry.StableBasis.Specs (HClass Index)
open JointGeometry.OperationCoproduct.Specs (Grade Total)
open Specs.JointGeometry.GEO13 (hilbertProduct steenrodParts)

namespace JointGeometry.MOSplitting.OperationDegrees

private theorem finrank_eq_of_card_eq {M N : Type*}
    [AddCommGroup M] [Module F₂ M] [AddCommGroup N] [Module F₂ N]
    [FiniteDimensional F₂ M] [FiniteDimensional F₂ N]
    (h : Nat.card M = Nat.card N) :
    Module.finrank F₂ M = Module.finrank F₂ N := by
  rw [Module.natCard_eq_pow_finrank (K := F₂) (V := M),
    Module.natCard_eq_pow_finrank (K := F₂) (V := N), Nat.card_zmod] at h
  exact Nat.pow_right_injective (a := 2) le_rfl h

theorem operationDegrees_conditional
    (degreeSeries : JointGeometry.GEO13.Specs.Expected.stableOperationDegreeSeries) :
    Specs.Expected.operationDegrees := by
  classical
  unfold Specs.Expected.operationDegrees
  intro D S G V
  letI := G
  letI := V
  refine fun g => ?_
  letI := g
  refine fun B => ?_
  letI := B
  letI : Module F₂ (Total S D) := Algebra.toModule
  refine fun hscalar => ?_
  obtain ⟨T, A, R, U, coherent, aw, laws⟩ := JointGeometry.Squares.squares.{0}
  obtain ⟨S', _, G', V', _, basis, _, _, _, _, _, negative, _, zeroBasis, finite, series⟩ :=
    degreeSeries D T A R U coherent aw laws
  let compare (q : ℤ) : HClass S D q ≃ HClass S' D q :=
    (shiftedClassEquiv S D (spectrum D) q).symm.trans
      (shiftedClassEquiv S' D (spectrum D) q)
  let incl := Specs.inclusion S D hscalar
  let Agrade : ℕ → Submodule F₂ (Total S D) := fun d => (incl d).range
  let toRange (d : ℕ) : Grade S D d ≃ₗ[F₂] Agrade d :=
    LinearEquiv.ofInjective (incl d) (DirectSum.of_injective d)
  have gradeFinite (d : ℕ) : FiniteDimensional F₂ (Grade S D d) := by
    have sourceFinite : Finite (HClass S' D d) := by
      letI := G' (spectrum D) d
      letI := V' (spectrum D) d
      letI : FiniteDimensional F₂ (HClass S' D d) := finite d
      exact Module.finite_of_finite F₂
    letI : Finite (Grade S D d) := Finite.of_injective (compare d) (compare d).injective
    infer_instance
  have rangeFinite (d : ℕ) : FiniteDimensional F₂ (Agrade d) := by
    letI := gradeFinite d
    exact (toRange d).finiteDimensional
  have gradeSeries :
      PowerSeries.mk (fun d => (Module.finrank F₂ (Grade S D d) : ℤ)) =
        hilbertProduct steenrodParts := by
    rw [← series]
    congr 1
    funext d
    letI := G' (spectrum D) d
    letI := V' (spectrum D) d
    letI : FiniteDimensional F₂ (HClass S' D d) := finite d
    letI := gradeFinite d
    exact congrArg (fun n : ℕ => (n : ℤ)) (finrank_eq_of_card_eq (Nat.card_congr (compare d)))
  have rangeSeries :
      PowerSeries.mk (fun d => (Module.finrank F₂ (Agrade d) : ℤ)) =
        hilbertProduct steenrodParts := by
    rw [← gradeSeries]
    congr 1
    funext d
    exact congrArg (fun n : ℕ => (n : ℤ)) (toRange d).finrank_eq.symm
  refine ⟨?_, fun d => ⟨gradeFinite d, rangeFinite d⟩, gradeSeries, rangeSeries, ?_⟩
  · intro q hq
    letI : Subsingleton (HClass S' D q) := negative q hq
    exact (compare q).subsingleton
  · intro unit
    have sourceCard : Nat.card (HClass S' D 0) = Nat.card F₂ := by
      letI := G' (spectrum D) 0
      letI := V' (spectrum D) 0
      obtain ⟨i, _, uniqueIndex, _⟩ := zeroBasis
      letI : Unique (Index 0) := ⟨⟨i⟩, uniqueIndex⟩
      change Nat.card (Grade S' D 0) = Nat.card F₂
      rw [Nat.card_congr (basis 0).equivFun.toEquiv, Nat.card_fun,
        Nat.card_unique (α := Index 0), pow_one]
    have rangeCard : Nat.card (Agrade 0) = Nat.card F₂ :=
      (Nat.card_congr (toRange 0).symm.toEquiv).trans
        ((Nat.card_congr (compare 0)).trans sourceCard)
    let scalar (t : F₂) : Agrade 0 :=
      ⟨algebraMap F₂ (Total S D) t, ⟨t • operationUnit S D, by
        change DirectSum.of (Grade S D) 0 (t • operationUnit S D) = _
        rw [hscalar, unit]
        exact (Algebra.algebraMap_eq_smul_one (A := Total S D) t).symm⟩⟩
    have scalarInj : Function.Injective scalar := fun t u equal =>
      Bialgebra.algebraMap_injective (Total S D) (congrArg Subtype.val equal)
    letI := rangeFinite 0
    letI : Finite (Agrade 0) := Module.finite_of_finite F₂
    letI : Fintype (Agrade 0) := Fintype.ofFinite _
    have scalarSurj : Function.Surjective scalar :=
      ((Fintype.bijective_iff_injective_and_card scalar).2
        ⟨scalarInj, by simpa only [Nat.card_eq_fintype_card] using rangeCard.symm⟩).2
    intro a
    constructor
    · intro ha
      obtain ⟨t, ht⟩ := scalarSurj ⟨a, ha⟩
      exact ⟨t, congrArg Subtype.val ht⟩
    · rintro ⟨t, rfl⟩
      exact (scalar t).property

end JointGeometry.MOSplitting.OperationDegrees

theorem _root_.«JointGeometry».«MOSplitting».«OperationDegrees».«operationDegrees» : _root_.«JointGeometry».«MOSplitting».«OperationDegrees».«Specs».«Expected».«operationDegrees» :=
  @_root_.«JointGeometry».«MOSplitting».«OperationDegrees».«operationDegrees_conditional» (@_root_.«JointGeometry».«GEO13».«stableOperationDegreeSeries»)
