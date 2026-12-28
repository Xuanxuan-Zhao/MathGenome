import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CutData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.ArchDensity

universe u

namespace JointFoundations.FND01.CutImage

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem lowerCut_isRatCut (h : NaturalsUnbounded F) (x : F) :
    IsRatCut (lowerCut x) := by
  obtain ⟨a, _, ha⟩ := ArchDensity.rationalDensity h (sub_lt_self x zero_lt_one)
  obtain ⟨b, hb, _⟩ := ArchDensity.rationalDensity h (lt_add_one x)
  refine ⟨⟨a, ha⟩, ⟨b, hb.not_gt⟩, ?_, ?_⟩
  · intro p q hpq hq
    exact lt_of_le_of_lt (Rat.cast_le.mpr hpq) (show (q : F) < x from hq)
  · intro p hp
    obtain ⟨q, hpq, hq⟩ := ArchDensity.rationalDensity h (show (p : F) < x from hp)
    exact ⟨q, hq, Rat.cast_lt.mp hpq⟩

theorem lowerCut_subset_iff (h : NaturalsUnbounded F) (x y : F) :
    lowerCut x ⊆ lowerCut y ↔ x ≤ y := by
  constructor
  · intro hs
    by_contra! hy
    obtain ⟨q, hq, hx⟩ := ArchDensity.rationalDensity h hy
    exact hq.not_gt (hs (show q ∈ lowerCut x from hx))
  · intro hxy q hq
    exact lt_of_lt_of_le (show (q : F) < x from hq) hxy

private theorem unbounded (hs : HasSuprema F) : NaturalsUnbounded F := by
  intro x
  by_contra! hx
  let S := Set.range (fun n : ℕ => (n : F))
  have hb : BddAbove S := by
    refine ⟨x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hx n
  obtain ⟨s, hu, hl⟩ := hs S ⟨_, 0, rfl⟩ hb
  apply (sub_lt_self s zero_lt_one).not_ge
  apply hl
  rintro _ ⟨n, rfl⟩
  apply le_sub_iff_add_le.mpr
  rw [← Nat.cast_succ]
  exact hu ⟨n + 1, rfl⟩

theorem lowerCut_inverse (hs : HasSuprema F) (A : D) :
    ∃ x : F, lowerCut x = A.val ∧ IsLUB ((fun q : ℚ => (q : F)) '' A.val) x ∧
      ∀ y : F, lowerCut y = A.val → y = x := by
  obtain ⟨hne, ⟨r, hr⟩, down, larger⟩ := A.property
  let S := (fun q : ℚ => (q : F)) '' A.val
  have bound (q : ℚ) (hq : q ∉ A.val) : (q : F) ∈ upperBounds S := by
    rintro _ ⟨a, ha, rfl⟩
    exact Rat.cast_le.mpr (le_of_not_ge fun h => hq (down h ha))
  obtain ⟨x, hx⟩ := hs S (hne.image _) ⟨_, bound r hr⟩
  have he : lowerCut x = A.val := by
    apply Set.ext
    intro q
    change (q : F) < x ↔ q ∈ A.val
    constructor
    · intro hq
      by_contra hn
      exact hq.not_ge (hx.2 (bound q hn))
    · intro hq
      obtain ⟨b, hb, hqb⟩ := larger q hq
      exact lt_of_lt_of_le (Rat.cast_lt.mpr hqb) (hx.1 ⟨b, hb, rfl⟩)
  refine ⟨x, he, hx, ?_⟩
  intro y hy
  have eq := hy.trans he.symm
  have h := unbounded hs
  exact le_antisymm ((lowerCut_subset_iff h y x).mp eq.subset)
    ((lowerCut_subset_iff h x y).mp eq.symm.subset)

variable (F)

theorem lowerCut_rat (r : ℚ) : lowerCut (r : F) = ratCut r := by
  exact Set.ext fun _ => Rat.cast_lt

theorem lowerCut_zero : lowerCut (0 : F) = cutZero := by
  simpa only [Rat.cast_zero, cutZero] using lowerCut_rat F 0

theorem lowerCut_one : lowerCut (1 : F) = cutOne := by
  simpa only [Rat.cast_one, cutOne] using lowerCut_rat F 1

end JointFoundations.FND01.CutImage
