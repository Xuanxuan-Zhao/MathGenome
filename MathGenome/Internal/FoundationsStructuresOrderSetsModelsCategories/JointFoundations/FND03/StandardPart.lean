import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.StandardPart

noncomputable section
open Filter
universe u
namespace JointFoundations.FND03.StandardPart

variable {I : Type u} (U : Ultrafilter I)

theorem diag_lt {r s : ℝ} : diag U r < diag U s ↔ r < s :=
  Germ.const_lt_iff

theorem diag_le {r s : ℝ} : diag U r ≤ diag U s ↔ r ≤ s :=
  Germ.const_le_iff

theorem diag_abs (r : ℝ) : diag U |r| = |diag U r| :=
  Germ.const_abs r

theorem diag_pos {r : ℝ} (hr : 0 < r) : 0 < diag U r :=
  (diag_lt U).mpr hr

theorem bounded_diag (r : ℝ) : Bounded U (diag U r) :=
  ⟨|r| + 1, add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one, by
    rw [← diag_abs, diag_le]
    exact le_add_of_nonneg_right zero_le_one⟩

def finiteRing : Subring (Hyper U) where
  carrier := {x | Bounded U x}
  zero_mem' := bounded_diag U 0
  one_mem' := bounded_diag U 1
  neg_mem' := by
    rintro x ⟨r, hr, hx⟩
    exact ⟨r, hr, by rw [abs_neg]; exact hx⟩
  add_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
    refine ⟨r+s, add_pos hr hs, ?_⟩
    rw [map_add]
    exact (abs_add_le x y).trans (add_le_add hx hy)
  mul_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
    refine ⟨r*s, mul_pos hr hs, ?_⟩
    rw [map_mul, abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (diag_pos U hr).le

theorem tiny_add {x y : Hyper U} (hx : Tiny U x) (hy : Tiny U y) : Tiny U (x+y) := by
  intro ε hε
  have h := half_pos hε
  apply (abs_add_le x y).trans_lt
  exact (add_lt_add (hx _ h) (hy _ h)).trans_eq (by rw [← map_add, add_halves])

theorem tiny_mul {x y : Hyper U} (hx : Bounded U x) (hy : Tiny U y) : Tiny U (x*y) := by
  obtain ⟨r, hr, hx⟩ := hx
  intro ε hε
  rw [abs_mul]
  calc
    _ ≤ diag U r * |y| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ < diag U r * diag U (ε/r) :=
      mul_lt_mul_of_pos_left (hy _ (div_pos hε hr)) (diag_pos U hr)
    _ = _ := by rw [← map_mul, mul_div_cancel₀ _ hr.ne']

def infinitesimals : Ideal (finiteRing U) where
  carrier := {x | Tiny U x.val}
  zero_mem' := by
    change Tiny U 0
    intro ε h
    rw [abs_zero]
    exact diag_pos U h
  add_mem' := fun {_ _} hx hy => tiny_add U hx hy
  smul_mem' := fun x _ hy => tiny_mul U x.property hy

theorem tiny_st {x : Hyper U} (hx : Bounded U x) : Tiny U (x - diag U (st U x)) := by
  obtain ⟨r, _, hr⟩ := hx
  let S : Set ℝ := {t | diag U t ≤ x}
  have hn : S.Nonempty := ⟨-r, by
    change diag U (-r) ≤ x
    rw [map_neg]
    exact (abs_le.mp hr).1⟩
  have hb : BddAbove S :=
    ⟨r, fun _ ht => (diag_le U).mp (le_trans ht (abs_le.mp hr).2)⟩
  intro ε hε
  change |x - diag U (sSup S)| < diag U ε
  rw [abs_lt, neg_lt_sub_iff_lt_add, ← sub_lt_iff_lt_add]
  constructor
  · obtain ⟨t, ht, ht'⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) hε)
    rw [sub_lt_comm, ← map_sub]
    exact ((diag_lt U).mpr ht').trans_le ht
  · rw [sub_lt_iff_lt_add', ← map_add]
    exact lt_of_not_ge fun h =>
      (not_le_of_gt (lt_add_of_pos_right (sSup S) hε)) (le_csSup hb h)

theorem tiny_iff_st {x : Hyper U} (hx : Bounded U x) (r : ℝ) :
    Tiny U (x - diag U r) ↔ st U x = r := by
  refine ⟨fun h => ?_, fun e => e ▸ tiny_st U hx⟩
  have hn : Tiny U (-(x - diag U (st U x))) := by
    intro ε he
    rw [abs_neg]
    exact tiny_st U hx ε he
  have hd := tiny_add U hn h
  rw [neg_sub, sub_add_sub_cancel, ← map_sub] at hd
  by_contra ne
  have bad := hd _ (abs_pos.mpr (sub_ne_zero.mpr ne))
  rw [diag_abs] at bad
  exact lt_irrefl _ bad

theorem st_diag (r : ℝ) : st U (diag U r) = r := by
  apply (tiny_iff_st U (bounded_diag U r) r).mp
  intro ε he
  rw [sub_self, abs_zero]
  exact diag_pos U he

theorem standardPart : Specs.JointFoundations.FND03.StandardPart.standardPart.{u} := by
  intro I U
  refine ⟨fun _ => rfl, ⟨finiteRing U, fun _ => Iff.rfl, bounded_diag U,
    infinitesimals U, fun _ => Iff.rfl, ?_⟩,
    fun _ h => ⟨1, zero_lt_one, (h 1 zero_lt_one).le⟩,
    fun _ hx => tiny_iff_st U hx, st_diag U⟩
  intro x y z hx hz hxy hyz
  change Tiny U x.val at hx
  change Tiny U z.val at hz
  change Tiny U y.val
  intro ε he
  exact abs_lt.mpr ⟨(abs_lt.mp (hx ε he)).1.trans_le hxy,
    lt_of_le_of_lt hyz (abs_lt.mp (hz ε he)).2⟩

end JointFoundations.FND03.StandardPart
