import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C05_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.ArchDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C05_03

namespace JointFoundations.FND01.C05_04

open C05_03 IntegerPairs

universe u
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem infima (h : HasSuprema F) (S : Set F) (hne : S.Nonempty) (hb : BddBelow S) :
    ∃ a, IsGLB S a := by
  obtain ⟨b, hb⟩ := hb
  have hu : BddAbove ((fun x : F => -x) '' S) := by
    refine ⟨-b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hb hx)
  obtain ⟨s, hs⟩ := h _ (hne.image _) hu
  refine ⟨-s, ?_, ?_⟩
  · intro x hx
    exact neg_le.mp (hs.1 (Set.mem_image_of_mem (fun t : F => -t) hx))
  · intro a ha
    apply le_neg.mp
    apply hs.2
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (ha hx)

theorem naturalsUnbounded (h : HasSuprema F) : NaturalsUnbounded F := by
  intro x
  by_contra hn
  have hb : BddAbove (Set.range (fun n : ℕ => (n : F))) := by
    refine ⟨x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_of_not_gt fun hlt => hn ⟨n, hlt⟩
  obtain ⟨s, hs⟩ := h _ (Set.range_nonempty _) hb
  apply (sub_lt_self s zero_lt_one).not_ge
  apply hs.2
  rintro _ ⟨n, rfl⟩
  rw [le_sub_iff_add_le, ← Nat.cast_succ]
  exact hs.1 (Set.mem_range_self _)

theorem reciprocals (h : HasSuprema F) (ε : F) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < 1 / (n : F) ∧ 1 / (n : F) < ε :=
  ArchDensity.eventualReciprocals (naturalsUnbounded h) ε hε

theorem densityOfUnbounded (h : NaturalsUnbounded F) {x y : F} (hxy : x < y) :
    ∃ q : ℚ, x < (q : F) ∧ (q : F) < y :=
  ArchDensity.rationalDensity h hxy

theorem density (h : HasSuprema F) {x y : F} (hxy : x < y) :
    ∃ q : ℚ, x < (q : F) ∧ (q : F) < y :=
  densityOfUnbounded (naturalsUnbounded h) hxy

theorem fractionEmbedding :
    ∃ e : Q ≃ ℚ,
      letI : Field Q := e.field
      letI : LinearOrder Q := LinearOrder.lift' e e.injective
      let i : Z →+* Q := (Int.castRingHom Q).comp ringEquivInt.toRingHom
      (∀ a b, e (frac a b) = (a : ℚ) / b.val) ∧
      ∃ f : Q →+* F, StrictMono f ∧
        (∀ q, f q = (e q : F)) ∧ (∀ n, f (i (j n)) = (n : F)) ∧
        (NaturalsUnbounded F → ∀ {x y : F}, x < y → ∃ q : Q, x < f q ∧ f q < y) := by
  obtain ⟨e, _, ev, _, _, _, _, _, _, _, _, _, _, hi, _, maps⟩ := rational_model.{u}
  let : Field Q := e.field
  let : LinearOrder Q := LinearOrder.lift' e e.injective
  obtain ⟨f, hf, hfrac, _⟩ := maps F
  have cast_eq (q : Q) : f q = (e q : F) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Quotient.exists_rep q
    change f (frac a b) = (e (frac a b) : F)
    rw [hfrac, ev, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  refine ⟨e, ev, f, hf, cast_eq, ?_, ?_⟩
  · intro n
    rw [hi, hfrac, equiv_j]
    simp
  · intro h x y hxy
    obtain ⟨q, hq⟩ := densityOfUnbounded h hxy
    refine ⟨e.symm q, ?_⟩
    rwa [cast_eq, e.apply_symm_apply]

theorem realHasSuprema : HasSuprema ℝ :=
  fun S hne hb => ⟨sSup S, isLUB_csSup hne hb⟩

end JointFoundations.FND01.C05_04
