import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Presentation
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.UniversalSymbol

namespace KTheoryFoundations.MilnorAlgebra

open Specs.KTheoryFoundations.Milnor.Presentation

universe u v

noncomputable section

variable (F : Type u) [Field F]

abbrev pairSymbol := Specs.KTheoryFoundations.Milnor.UniversalSymbol.pairSymbol F

abbrev IsSteinbergSymbol {A : Type v} [AddCommGroup A] (s : Fˣ × Fˣ → A) :=
  Specs.KTheoryFoundations.Milnor.UniversalSymbol.IsSteinbergSymbol F s

private theorem symbol_eq_pairSymbol (a : Fin 2 → Fˣ) :
    symbol F a = pairSymbol F (finTwoArrowEquiv Fˣ a) := by
  change symbol F a = symbol F ((finTwoArrowEquiv Fˣ).symm (finTwoArrowEquiv Fˣ a))
  rw [Equiv.symm_apply_apply]

private theorem pair_update_zero (a : Fin 2 → Fˣ) (x : Fˣ) :
    finTwoArrowEquiv Fˣ (Function.update a 0 x) = (x, a 1) := by
  change (Function.update a 0 x 0, Function.update a 0 x 1) = _
  simp

private theorem pair_update_one (a : Fin 2 → Fˣ) (x : Fˣ) :
    finTwoArrowEquiv Fˣ (Function.update a 1 x) = (a 0, x) := by
  change (Function.update a 1 x 0, Function.update a 1 x 1) = _
  simp

private theorem pair_steinbergTuple (a : SteinbergIndex F) (l t : Fin 0 → Fˣ) :
    finTwoArrowEquiv Fˣ (steinbergTuple F rfl a l t) = (leftUnit a, rightUnit a) :=
  rfl

theorem pairSymbol_isSteinberg : IsSteinbergSymbol F (pairSymbol F) := by
  constructor
  · intro a b c
    simpa only [symbol_eq_pairSymbol F, pair_update_zero] using
      symbol_multiplicative F 2 (fun _ => c) 0 a b
  · intro a b c
    simpa only [symbol_eq_pairSymbol F, pair_update_one] using
      symbol_multiplicative F 2 (fun _ => a) 1 b c
  · intro a
    simpa only [symbol_eq_pairSymbol F, pair_steinbergTuple] using
      symbol_vanishes_on_steinberg F 2 (r := 0) (s := 0) rfl a Fin.elim0 Fin.elim0

variable (A : Type v) [AddCommGroup A]

private def restrictToPairSymbols (g : MilnorK F 2 →+ A) :
    {s : Fˣ × Fˣ → A // IsSteinbergSymbol F s} :=
  ⟨fun p => g (pairSymbol F p), {
    map_mul_left a b c := by rw [(pairSymbol_isSteinberg F).map_mul_left, map_add]
    map_mul_right a b c := by rw [(pairSymbol_isSteinberg F).map_mul_right, map_add]
    map_steinberg a := by rw [(pairSymbol_isSteinberg F).map_steinberg, map_zero] }⟩

/-- Precomposition with the degree-two Milnor symbol gives the representing equivalence. -/
def steinbergSymbolEquiv :
    (MilnorK F 2 →+ A) ≃ {s : Fˣ × Fˣ → A // IsSteinbergSymbol F s} := by
  refine Equiv.ofBijective (restrictToPairSymbols F A) ⟨?_, ?_⟩
  · intro g h eq
    apply addHom_ext_symbols F
    intro a
    rw [symbol_eq_pairSymbol F]
    exact congrFun (congrArg Subtype.val eq) (finTwoArrowEquiv Fˣ a)
  · intro ⟨s, hs⟩
    let f : (Fin 2 → Fˣ) → A := fun a => s (finTwoArrowEquiv Fˣ a)
    have hm : MultiplicativeInSlots F f := by
      intro a i x y
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa only [f, pair_update_zero] using hs.map_mul_left x y (a 1)
      · simpa only [f, pair_update_one] using hs.map_mul_right (a 0) x y
    have hz : VanishesOnSteinberg F f := by
      intro r t h a l u
      have hr : r = 0 := by omega
      have ht : t = 0 := by omega
      subst r t
      simpa only [f, pair_steinbergTuple] using hs.map_steinberg a
    obtain ⟨g, hg, _⟩ := existsUnique_symbol_lift F 2 A f hm hz
    refine ⟨g, Subtype.ext (funext fun p => ?_)⟩
    change g (pairSymbol F p) = s p
    simpa only [pairSymbol, Specs.KTheoryFoundations.Milnor.UniversalSymbol.pairSymbol,
      f, Equiv.apply_symm_apply] using hg ((finTwoArrowEquiv Fˣ).symm p)

@[simp]
theorem steinbergSymbolEquiv_apply (g : MilnorK F 2 →+ A) (p : Fˣ × Fˣ) :
    (steinbergSymbolEquiv F A g).val p = g (pairSymbol F p) :=
  rfl

theorem universal_steinberg_symbol :
    ∃ e : (MilnorK F 2 →+ A) ≃ {s : Fˣ × Fˣ → A // IsSteinbergSymbol F s},
      ∀ (g : MilnorK F 2 →+ A) (p : Fˣ × Fˣ), (e g).val p = g (pairSymbol F p) :=
  ⟨steinbergSymbolEquiv F A, steinbergSymbolEquiv_apply F A⟩

abbrev realSignSymbol := Specs.KTheoryFoundations.Milnor.UniversalSymbol.realSignSymbol

private def negativeBit (a : ℝˣ) : ZMod 2 := if (a : ℝ) < 0 then 1 else 0

private theorem negativeBit_mul (a b : ℝˣ) :
    negativeBit (a * b) = negativeBit a + negativeBit b := by
  have ha : ¬ (a : ℝ) < 0 → 0 < (a : ℝ) :=
    fun h => lt_of_le_of_ne (le_of_not_gt h) (Units.ne_zero a).symm
  have hb : ¬ (b : ℝ) < 0 → 0 < (b : ℝ) :=
    fun h => lt_of_le_of_ne (le_of_not_gt h) (Units.ne_zero b).symm
  by_cases h₁ : (a : ℝ) < 0 <;> by_cases h₂ : (b : ℝ) < 0 <;>
    simp [negativeBit, mul_neg_iff, h₁, h₂, ha, hb, not_lt_of_gt,
      show (1 : ZMod 2) + 1 = 0 by decide]

theorem real_sign_symbol_isSteinberg : IsSteinbergSymbol ℝ realSignSymbol := by
  constructor
  · intro a b c
    change negativeBit (a * b) * negativeBit c =
      negativeBit a * negativeBit c + negativeBit b * negativeBit c
    rw [negativeBit_mul, add_mul]
  · intro a b c
    change negativeBit a * negativeBit (b * c) =
      negativeBit a * negativeBit b + negativeBit a * negativeBit c
    rw [negativeBit_mul, mul_add]
  · intro a
    change (if a.val < 0 then 1 else 0) * (if 1 - a.val < 0 then 1 else 0) = (0 : ZMod 2)
    by_cases h : a.val < 0
    · have h' : ¬ 1 - a.val < 0 :=
        not_lt_of_ge (sub_nonneg.mpr (h.le.trans zero_le_one))
      simp [h']
    · simp [h]

theorem real_sign_lift :
    ∃ g : MilnorK ℝ 2 →+ ZMod 2,
      (∀ p : ℝˣ × ℝˣ, g (pairSymbol ℝ p) = realSignSymbol p) ∧
      g (pairSymbol ℝ (-1, -1)) = 1 := by
  let s : {s : ℝˣ × ℝˣ → ZMod 2 // IsSteinbergSymbol ℝ s} :=
    ⟨realSignSymbol, real_sign_symbol_isSteinberg⟩
  let e := steinbergSymbolEquiv ℝ (ZMod 2)
  have hg (p : ℝˣ × ℝˣ) : e.symm s (pairSymbol ℝ p) = realSignSymbol p := by
    rw [← steinbergSymbolEquiv_apply]
    change (e (e.symm s)).val p = s.val p
    rw [Equiv.apply_symm_apply]
  refine ⟨e.symm s, hg, ?_⟩
  rw [hg]
  change negativeBit (-1) * negativeBit (-1) = 1
  simp [negativeBit]

theorem real_negative_pair_order : addOrderOf (pairSymbol ℝ (-1, -1)) = 2 := by
  apply addOrderOf_eq_prime
  · have h₁ := (pairSymbol_isSteinberg ℝ).map_mul_left 1 1 (-1)
    rw [one_mul] at h₁
    have h₀ : pairSymbol ℝ (1, -1) = 0 := by
      have h : pairSymbol ℝ (1, -1) + 0 =
          pairSymbol ℝ (1, -1) + pairSymbol ℝ (1, -1) := by simpa only [add_zero] using h₁
      exact (add_left_cancel h).symm
    have hneg : (-1 : ℝˣ) * -1 = 1 := by
      apply Units.ext
      simp
    have h₂ := (pairSymbol_isSteinberg ℝ).map_mul_left (-1) (-1) (-1)
    rw [hneg, h₀] at h₂
    simpa only [two_nsmul] using h₂.symm
  · obtain ⟨g, _, hg⟩ := real_sign_lift
    intro h
    rw [h, map_zero] at hg
    exact zero_ne_one hg

end

end KTheoryFoundations.MilnorAlgebra
