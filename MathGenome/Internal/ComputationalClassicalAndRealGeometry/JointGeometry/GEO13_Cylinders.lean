import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cylinders
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCF
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

namespace JointGeometry.GEO13

abbrev Cell := @Specs.JointGeometry.GEO13_Cylinders.Cell
abbrev pointCell := @Specs.JointGeometry.GEO13_Cylinders.pointCell
abbrev Stack := @Specs.JointGeometry.GEO13_Cylinders.Stack
abbrev sectionCell := @Specs.JointGeometry.GEO13_Cylinders.sectionCell
abbrev bandCell := @Specs.JointGeometry.GEO13_Cylinders.bandCell
abbrev stackCell := @Specs.JointGeometry.GEO13_Cylinders.stackCell
abbrev liftCells := @Specs.JointGeometry.GEO13_Cylinders.liftCells
abbrev CylindricalLevels := @Specs.JointGeometry.GEO13_Cylinders.CylindricalLevels
abbrev CylindricalDecomposition := @Specs.JointGeometry.GEO13_Cylinders.CylindricalDecomposition
abbrev Compatible := @Specs.JointGeometry.GEO13_Cylinders.Compatible

universe u

variable {F : Type u} [LinearOrder F] {n : ℕ} {base : Cell F n}

private theorem exists_band_height [DenselyOrdered F] [NoMinOrder F]
    [NoMaxOrder F] [Nonempty F] (stack : Stack base) (x : base.carrier)
    (j : Fin (stack.count + 1)) :
    ∃ t, (∀ i : Fin stack.count, i.val < j.val → stack.cut i x < t) ∧
      (∀ i : Fin stack.count, j.val ≤ i.val → t < stack.cut i x) := by
  by_cases hu : j.val < stack.count
  · let upper : Fin stack.count := ⟨j.val, hu⟩
    by_cases hl : 0 < j.val
    · let lower : Fin stack.count := ⟨j.val - 1, by omega⟩
      have hlt : lower < upper := by
        change j.val - 1 < j.val
        omega
      obtain ⟨t, hlow, hupp⟩ := exists_between (stack.strictMono_cut x hlt)
      refine ⟨t, ?_, ?_⟩
      · intro i hi
        exact (stack.strictMono_cut x).monotone (show i ≤ lower by
          change i.val ≤ j.val - 1
          omega) |>.trans_lt hlow
      · intro i hi
        exact hupp.trans_le ((stack.strictMono_cut x).monotone hi)
    · obtain ⟨t, ht⟩ := exists_lt (stack.cut upper x)
      refine ⟨t, ?_, fun i hi => ht.trans_le ((stack.strictMono_cut x).monotone hi)⟩
      intro i hi
      omega
  · by_cases hn : 0 < stack.count
    · let lower : Fin stack.count := ⟨stack.count - 1, by omega⟩
      obtain ⟨t, ht⟩ := exists_gt (stack.cut lower x)
      refine ⟨t, ?_, ?_⟩
      · intro i _
        exact ((stack.strictMono_cut x).monotone (show i ≤ lower by
          change i.val ≤ stack.count - 1
          omega)).trans_lt ht
      · intro i hi
        have := i.isLt
        omega
    · refine ⟨Classical.choice ‹Nonempty F›, ?_, ?_⟩
      all_goals
        intro i _
        have := i.isLt
        omega

/-- Each graph and band projects onto all of its base cell. -/
theorem stackCellProject {F : Type u} [LinearOrder F] [DenselyOrdered F]
    [NoMinOrder F] [NoMaxOrder F] [Nonempty F] {n : ℕ} {base : Cell F n}
    (stack : Stack base) (i : Fin stack.count ⊕ Fin (stack.count + 1)) :
    Fin.init '' (stackCell stack i).carrier = base.carrier := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    cases i with
    | inl i => exact hz.1
    | inr j => exact hz.1
  · intro x hx
    cases i with
    | inl i =>
      refine ⟨Fin.snoc x (stack.cut i ⟨x, hx⟩), ?_, Fin.init_snoc _ _⟩
      change ∃ h : Fin.init (Fin.snoc (α := fun _ => F) x _) ∈ base.carrier, _
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact ⟨hx, trivial⟩
    | inr j =>
      obtain ⟨t, hl, hu⟩ := exists_band_height stack ⟨x, hx⟩ j
      refine ⟨Fin.snoc x t, ?_, Fin.init_snoc _ _⟩
      change ∃ h : Fin.init (Fin.snoc (α := fun _ => F) x t) ∈ base.carrier, _
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact ⟨hx, hl, hu⟩

private theorem stackCell_base (stack : Stack base)
    (i : Fin stack.count ⊕ Fin (stack.count + 1)) {z : Fin (n + 1) → F}
    (hz : z ∈ (stackCell stack i).carrier) : Fin.init z ∈ base.carrier := by
  cases i with
  | inl i => exact hz.1
  | inr j => exact hz.1

private theorem cut_ne_height_of_band (stack : Stack base) {z : Fin (n + 1) → F}
    {j : Fin (stack.count + 1)} (hz : z ∈ (bandCell stack j).carrier)
    (i : Fin stack.count) :
    z (Fin.last n) ≠ stack.cut i ⟨Fin.init z, hz.1⟩ := by
  rcases hz with ⟨_, hl, hu⟩
  rcases lt_or_ge i.val j.val with hij | hij
  · exact ne_of_gt (hl i hij)
  · exact ne_of_lt (hu i hij)

private theorem stackCell_unique (stack : Stack base) {z : Fin (n + 1) → F}
    {i j : Fin stack.count ⊕ Fin (stack.count + 1)}
    (hi : z ∈ (stackCell stack i).carrier) (hj : z ∈ (stackCell stack j).carrier) :
    i = j := by
  cases i with
  | inl i =>
    have hi' : z (Fin.last n) = stack.cut i ⟨Fin.init z, hi.1⟩ := hi.2
    cases j with
    | inl j =>
      exact congrArg Sum.inl ((stack.strictMono_cut _).injective (hi'.symm.trans hj.2))
    | inr j =>
      exact (cut_ne_height_of_band stack hj i hi').elim
  | inr i =>
    cases j with
    | inl j =>
      exact (cut_ne_height_of_band stack hi j hj.2).elim
    | inr j =>
      obtain ⟨_, hil, hiu⟩ := hi
      obtain ⟨_, hjl, hju⟩ := hj
      rcases lt_trichotomy i j with hij | hij | hij
      · have hcount := j.isLt
        have hlt : i.val < j.val := hij
        let k : Fin stack.count := ⟨i.val, by omega⟩
        exact (lt_asymm (hjl k hlt) (hiu k le_rfl)).elim
      · exact congrArg Sum.inr hij
      · have hcount := i.isLt
        have hlt : j.val < i.val := hij
        let k : Fin stack.count := ⟨j.val, by omega⟩
        exact (lt_asymm (hil k hlt) (hju k le_rfl)).elim

private theorem exists_stackCell (stack : Stack base) {z : Fin (n + 1) → F}
    (hx : Fin.init z ∈ base.carrier) :
    ∃ i, z ∈ (stackCell stack i).carrier := by
  let x : base.carrier := ⟨Fin.init z, hx⟩
  let t := z (Fin.last n)
  by_cases he : ∃ i, t = stack.cut i x
  · obtain ⟨i, hi⟩ := he
    exact ⟨Sum.inl i, hx, hi⟩
  · let above := Finset.univ.filter (fun i => t < stack.cut i x)
    by_cases ha : above.Nonempty
    · let j := above.min' ha
      have hj : t < stack.cut j x := by
        exact (Finset.mem_filter.mp (Finset.min'_mem above ha)).2
      refine ⟨Sum.inr j.castSucc, hx, ?_, ?_⟩
      · intro i hi
        apply lt_of_le_of_ne _ (fun h => he ⟨i, h.symm⟩)
        apply le_of_not_gt
        intro ht
        have hm : i ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        exact not_lt_of_ge (above.min'_le i hm) hi
      · intro i hi
        exact hj.trans_le ((stack.strictMono_cut x).monotone hi)
    · refine ⟨Sum.inr (Fin.last stack.count), hx, ?_, ?_⟩
      · intro i _
        apply lt_of_le_of_ne _ (fun h => he ⟨i, h.symm⟩)
        exact le_of_not_gt (fun ht => ha ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)
      · intro i hi
        exact (not_le_of_gt i.isLt hi).elim

private theorem levels_finite {cells : Set (Cell F n)} (levels : CylindricalLevels F cells) :
    cells.Finite := by
  induction levels with
  | zero => exact Set.finite_singleton _
  | succ previous stackOver ih =>
    let := ih.to_subtype
    apply Set.Finite.subset (Set.finite_iUnion
      (fun c => Set.finite_range (stackCell (stackOver c))))
    rintro d ⟨c, i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_range_self i⟩

/-- The recursive construction yields finitely many cells. -/
theorem decompositionFinite (d : CylindricalDecomposition F n) : d.1.Finite :=
  levels_finite d.2

private theorem levels_partition {cells : Set (Cell F n)}
    (levels : CylindricalLevels F cells) (z : Fin n → F) :
    ∃! c : cells, z ∈ c.val.carrier := by
  induction levels with
  | zero =>
    exact ⟨⟨pointCell F, rfl⟩, Set.mem_univ _, fun c _ => Subtype.ext c.property⟩
  | succ previous stackOver ih =>
    obtain ⟨c, hc, huniq⟩ := ih (Fin.init z)
    obtain ⟨i, hi⟩ := exists_stackCell (stackOver c) hc
    refine ⟨⟨stackCell (stackOver c) i, ⟨c, i, rfl⟩⟩, hi, ?_⟩
    rintro ⟨d, c', j, rfl⟩ hd
    have hbase := huniq c' (stackCell_base (stackOver c') j hd)
    subst c'
    exact Subtype.ext (congrArg (stackCell (stackOver c)) (stackCell_unique (stackOver c) hd hi))

/-- Each ambient point is in exactly one of the cells. -/
theorem decompositionPartition (d : CylindricalDecomposition F n) (z : Fin n → F) :
    ∃! c : d.1, z ∈ c.val.carrier :=
  levels_partition d.2 z

private theorem levels_nonempty [DenselyOrdered F] [NoMinOrder F] [NoMaxOrder F]
    [Nonempty F] {cells : Set (Cell F n)} (levels : CylindricalLevels F cells)
    (c : cells) : c.val.carrier.Nonempty := by
  induction levels with
  | zero =>
    have hc : c.val = pointCell F := c.property
    rw [hc]
    exact ⟨fun i => Fin.elim0 i, Set.mem_univ _⟩
  | succ previous stackOver ih =>
    rcases c with ⟨_, parent, i, rfl⟩
    obtain ⟨x, hx⟩ := ih parent
    rw [← stackCellProject (stackOver parent) i] at hx
    obtain ⟨y, hy, _⟩ := hx
    exact ⟨y, hy⟩

/-- Each cell in the decomposition is nonempty over a densely ordered
base with both unbounded ends, in particular over a real closed field. -/
theorem decompositionCellNonempty [DenselyOrdered F] [NoMinOrder F] [NoMaxOrder F]
    [Nonempty F] (d : CylindricalDecomposition F n) (c : d.1) : c.val.carrier.Nonempty :=
  levels_nonempty d.2 c

end JointGeometry.GEO13
