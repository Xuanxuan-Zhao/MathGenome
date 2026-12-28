import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.HolderSup
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C05_04

open JointFoundations.FND01.C05_04

namespace JointFoundations.FND07.HolderSup

universe v
variable {G : Type v} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {u : G}

theorem comparison (h : G →+ ℝ) (hh : StrictMono h) (hu : h u = 1)
    (x : G) (m : ℤ) (n : ℕ) (hn : 0 < n) :
    m • u ≤ n • x ↔ (m : ℝ) / n ≤ h x := by
  rw [← hh.le_iff_le, map_zsmul, map_nsmul, hu, zsmul_eq_mul, nsmul_eq_mul,
    mul_one, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm (h x)]

theorem independent (h : G →+ ℝ) (hh : StrictMono h) (hu : h u = 1)
    (x : G) (m a : ℤ) (n b : ℕ) (hn : 0 < n) (hb : 0 < b)
    (he : (m : ℝ) / n = (a : ℝ) / b) :
    m • u ≤ n • x ↔ a • u ≤ b • x := by
  rw [comparison h hh hu x m n hn, comparison h hh hu x a b hb, he]

theorem supremum (h : G →+ ℝ) (hh : StrictMono h) (hu : h u = 1)
    (x : G) : (cut u x).Nonempty ∧ BddAbove (cut u x) ∧
      IsLUB (cut u x) (h x) ∧ h x = sSup (cut u x) := by
  have upper : h x ∈ upperBounds (cut u x) := by
    rintro _ ⟨m, n, hn, hm, rfl⟩
    exact (comparison h hh hu x m n hn).mp hm
  have approx (y : ℝ) (hy : y < h x) : ∃ r ∈ cut u x, y < r := by
    obtain ⟨q, hq, hlt⟩ := density realHasSuprema hy
    refine ⟨q, ⟨q.num, q.den, q.den_pos, ?_, Rat.cast_def q⟩, hq⟩
    apply (comparison h hh hu x q.num q.den q.den_pos).mpr
    rw [← Rat.cast_def]
    exact hlt.le
  obtain ⟨r, hr, _⟩ := approx (h x - 1) (sub_lt_self _ zero_lt_one)
  have lub : IsLUB (cut u x) (h x) := by
    refine ⟨upper, ?_⟩
    intro y hy
    apply le_of_not_gt
    intro hyx
    obtain ⟨z, hz, hyz⟩ := approx y hyx
    exact hyz.not_ge (hy hz)
  exact ⟨⟨r, hr⟩, ⟨h x, upper⟩, lub, lub.unique (isLUB_csSup ⟨r, hr⟩ ⟨h x, upper⟩)⟩

theorem unique (h k : G →+ ℝ) (hh : StrictMono h) (hu : h u = 1)
    (hk : StrictMono k) (ku : k u = 1) : h = k := by
  apply AddMonoidHom.ext
  intro x
  exact (supremum h hh hu x).2.2.2.trans (supremum k hk ku x).2.2.2.symm

end JointFoundations.FND07.HolderSup
