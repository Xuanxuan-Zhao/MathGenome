import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSeam

open Function Metric Set

namespace Geo05

variable {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
variable {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j)

theorem toGlueL_isometry : Isometry (toGlueL hi hj) :=
  Metric.toGlueL_isometry hi hj

theorem toGlueR_isometry : Isometry (toGlueR hi hj) :=
  Metric.toGlueR_isometry hi hj

theorem dist_toGlueL_toGlueR (x : X) (y : Y) :
    dist (toGlueL hi hj x) (toGlueR hi hj y) = ⨅ a : A, dist x (i a) + dist y (j a) := by
  change Metric.glueDist i j 0 (Sum.inl x) (Sum.inr y) = _
  rw [Metric.glueDist, add_zero]

theorem range_toGlueL_union_toGlueR :
    range (toGlueL hi hj) ∪ range (toGlueR hi hj) = univ := by
  refine eq_univ_of_forall fun z => ?_
  refine Quotient.inductionOn z ?_
  rintro (x | y)
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

section
variable [CompleteSpace A]

omit [Nonempty A] in
private theorem exists_pos_le_dist_of_notMem_range {M : Type*} [MetricSpace M]
    {f : A → M} (hf : Isometry f) {x : M} (hx : x ∉ range f) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : A, r ≤ dist x (f a) := by
  have hclosed : IsClosed (range f) := hf.isUniformInducing.isComplete_range.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hx
  refine ⟨r, hr, fun a => le_of_not_gt fun h => ?_⟩
  exact (hball (Metric.mem_ball'.2 h)) ⟨a, rfl⟩

theorem toGlueL_eq_toGlueR_iff (x : X) (y : Y) :
    toGlueL hi hj x = toGlueR hi hj y ↔ ∃ a : A, i a = x ∧ j a = y := by
  constructor
  · intro h
    have hx : x ∈ range i := by
      by_contra hx
      obtain ⟨r, hr, hbound⟩ := exists_pos_le_dist_of_notMem_range hi hx
      have hle : r ≤ dist (toGlueL hi hj x) (toGlueR hi hj y) := by
        rw [dist_toGlueL_toGlueR]
        exact le_ciInf fun a => (hbound a).trans (le_add_of_nonneg_right dist_nonneg)
      rw [h, dist_self] at hle
      exact hr.not_ge hle
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, rfl, (toGlueR_isometry hi hj).injective
      ((congrFun (toGlue_commute hi hj) a).symm.trans h)⟩
  · rintro ⟨a, rfl, rfl⟩
    exact congrFun (toGlue_commute hi hj) a

theorem range_toGlueL_inter_toGlueR :
    range (toGlueL hi hj) ∩ range (toGlueR hi hj) = range (toGlueL hi hj ∘ i) := by
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨a, ha, _⟩ := (toGlueL_eq_toGlueR_iff hi hj x y).mp hy.symm
    exact ⟨a, congrArg (toGlueL hi hj) ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨i a, rfl⟩, ⟨j a, (congrFun (toGlue_commute hi hj) a).symm⟩⟩

theorem isClosed_range_toGlueL : IsClosed (range (toGlueL hi hj)) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hcover : z ∈ range (toGlueL hi hj) ∪ range (toGlueR hi hj) :=
    (range_toGlueL_union_toGlueR hi hj).symm ▸ mem_univ z
  rcases hcover with hleft | ⟨y, rfl⟩
  · exact hleft
  by_cases hy : y ∈ range j
  · obtain ⟨a, rfl⟩ := hy
    exact ⟨i a, congrFun (toGlue_commute hi hj) a⟩
  · obtain ⟨r, hr, hbound⟩ := exists_pos_le_dist_of_notMem_range hj hy
    obtain ⟨_, ⟨x, rfl⟩, hlt⟩ := Metric.mem_closure_iff.mp hz r hr
    rw [dist_comm, dist_toGlueL_toGlueR] at hlt
    exact (hlt.not_ge (le_ciInf fun a =>
      (hbound a).trans (le_add_of_nonneg_left dist_nonneg))).elim

theorem isClosed_range_toGlueR : IsClosed (range (toGlueR hi hj)) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hcover : z ∈ range (toGlueL hi hj) ∪ range (toGlueR hi hj) :=
    (range_toGlueL_union_toGlueR hi hj).symm ▸ mem_univ z
  rcases hcover with ⟨x, rfl⟩ | hright
  · by_cases hx : x ∈ range i
    · obtain ⟨a, rfl⟩ := hx
      exact ⟨j a, (congrFun (toGlue_commute hi hj) a).symm⟩
    · obtain ⟨r, hr, hbound⟩ := exists_pos_le_dist_of_notMem_range hi hx
      obtain ⟨_, ⟨y, rfl⟩, hlt⟩ := Metric.mem_closure_iff.mp hz r hr
      rw [dist_toGlueL_toGlueR] at hlt
      exact (hlt.not_ge (le_ciInf fun a =>
        (hbound a).trans (le_add_of_nonneg_right dist_nonneg))).elim
  · exact hright

end

theorem glueSubspaces : Specs.glueSubspaces := by
  intro X Y _ _ S T _ _ _ e
  let hi : Isometry ((↑) : S → X) := isometry_subtype_coe
  let hj : Isometry (fun a : S => (e a : Y)) := isometry_subtype_coe.comp e.isometry
  exact ⟨toGlueL_isometry hi hj, toGlueR_isometry hi hj, dist_toGlueL_toGlueR hi hj,
    range_toGlueL_union_toGlueR hi hj, toGlueL_eq_toGlueR_iff hi hj,
    range_toGlueL_inter_toGlueR hi hj, isClosed_range_toGlueL hi hj, isClosed_range_toGlueR hi hj⟩

end Geo05
