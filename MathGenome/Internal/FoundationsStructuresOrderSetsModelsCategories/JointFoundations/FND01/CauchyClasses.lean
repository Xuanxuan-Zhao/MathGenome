import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CauchyClasses
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace JointFoundations.FND01.CauchyClasses

theorem cauchy_iff (f : ℕ → ℚ) : FieldCauchy f ↔ IsCauSeq abs f := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => hN n N hn le_rfl⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h.cauchy₂ hε
    exact ⟨N, fun n m hn hm => hN n hn m hm⟩

theorem quotient_map (a : CauSeq ℚ abs) :
    Real.equivCauchy (Real.mk a) = CauSeq.Completion.mk a := rfl

theorem mk_surjective : Function.Surjective Real.mk := by
  intro x
  induction x using Real.ind_mk with
  | _ a => exact ⟨a, rfl⟩

theorem mk_eq_iff (a b : CauSeq ℚ abs) :
    Real.mk a = Real.mk b ↔ FieldConverges (fun n => a n - b n) 0 := by
  rw [Real.mk_eq]
  change CauSeq.LimZero (a - b) ↔ _
  simp only [FieldConverges, sub_zero]
  rfl

theorem mk_add (a b : CauSeq ℚ abs) :
    Real.mk (a + b) = Real.mk a + Real.mk b := Real.mk_add

theorem mk_mul (a b : CauSeq ℚ abs) :
    Real.mk (a * b) = Real.mk a * Real.mk b := Real.mk_mul

theorem mk_neg (a : CauSeq ℚ abs) : Real.mk (-a) = -Real.mk a := Real.mk_neg

theorem mk_pos_iff (a : CauSeq ℚ abs) :
    0 < Real.mk a ↔ ∃ δ : ℚ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, δ ≤ a n :=
  Real.mk_pos

theorem archimedean_field : IsStrictOrderedRing ℝ ∧ NaturalsUnbounded ℝ :=
  ⟨inferInstance, fun x => exists_nat_gt x⟩

theorem constant_embedding :
    (∀ q : ℚ, Real.mk (CauSeq.const abs q) = Rat.castHom ℝ q) ∧
    StrictMono (Rat.castHom ℝ) ∧ Function.Injective (Rat.castHom ℝ) := by
  have h : StrictMono (Rat.castHom ℝ) := Rat.cast_strictMono
  exact ⟨fun _ => Real.mk_const, h, h.injective⟩

end JointFoundations.FND01.CauchyClasses
