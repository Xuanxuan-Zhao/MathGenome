import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AN06.Geometry

variable {d : ℕ}

/-- An intersecting cube of at most the side length of Q lies in the concentric triple of Q. -/
theorem cubeSet_subset_triple_of_inter (R Q : Cube d) (hside : (R.2 : ℝ) ≤ (Q.2 : ℝ))
    (hinter : (cubeSet R ∩ cubeSet Q).Nonempty) :
    cubeSet R ⊆ cubeSet (cubeDilate 3 (by norm_num) Q) := by
  obtain ⟨z, hzR, hzQ⟩ := hinter
  intro x hx i
  change |x i - Q.1 i| ≤ 3 * (Q.2 : ℝ) / 2
  have hcenters : |R.1 i - Q.1 i| ≤ (R.2 : ℝ) / 2 + (Q.2 : ℝ) / 2 := by
    calc
      |R.1 i - Q.1 i| ≤ |R.1 i - z i| + |z i - Q.1 i| := abs_sub_le _ _ _
      _ ≤ (R.2 : ℝ) / 2 + (Q.2 : ℝ) / 2 := by
        rw [abs_sub_comm (R.1 i)]
        exact add_le_add (hzR i) (hzQ i)
  calc
    |x i - Q.1 i| ≤ |x i - R.1 i| + |R.1 i - Q.1 i| := abs_sub_le _ _ _
    _ ≤ (R.2 : ℝ) / 2 + ((R.2 : ℝ) / 2 + (Q.2 : ℝ) / 2) := add_le_add (hx i) hcenters
    _ ≤ 3 * (Q.2 : ℝ) / 2 := by linarith

/-- Select a disjoint subfamily by keeping a largest cube and repeating on the cubes disjoint
from it. Every original cube lies in the triple of a single selected cube. -/
theorem exists_disjoint_cube_triple_cover {ι : Type} (Q : ι → Cube d) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧ (t : Set ι).PairwiseDisjoint (fun i => cubeSet (Q i)) ∧
      ∀ i ∈ s, ∃ j ∈ t, cubeSet (Q i) ⊆ cubeSet (cubeDilate 3 (by norm_num) (Q j)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i => ((Q i).2 : ℝ)) hs
      let rest := s.filter fun i => Disjoint (cubeSet (Q m)) (cubeSet (Q i))
      have hcenter : (Q m).1 ∈ cubeSet (Q m) := by
        intro i
        change |(Q m).1 i - (Q m).1 i| ≤ ((Q m).2 : ℝ) / 2
        rw [sub_self, abs_zero]
        exact div_nonneg (Q m).2.property.le (by norm_num)
      have hrest : rest ⊂ s :=
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
          ⟨m, hm, fun h => Set.disjoint_left.mp (Finset.mem_filter.mp h).2 hcenter hcenter⟩
      obtain ⟨t, hts, hdisj, hcover⟩ := ih rest hrest
      refine ⟨insert m t, Finset.insert_subset hm (hts.trans hrest.le), ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact hdisj.insert fun i hi _ => (Finset.mem_filter.mp (hts hi)).2
      · intro i hi
        by_cases h : Disjoint (cubeSet (Q m)) (cubeSet (Q i))
        · obtain ⟨j, hj, hij⟩ := hcover i (Finset.mem_filter.mpr ⟨hi, h⟩)
          exact ⟨j, Finset.mem_insert_of_mem hj, hij⟩
        · exact ⟨m, Finset.mem_insert_self _ _,
            cubeSet_subset_triple_of_inter (Q i) (Q m) (hmax i hi)
              (not_disjoint_iff_nonempty_inter.mp fun h' => h h'.symm)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅, by simp, by simp, by simp⟩

private theorem cubeSet_subset_openCubeSet_dilate (Q : Cube d) {t : ℝ} (ht : 1 < t) :
    cubeSet Q ⊆ openCubeSet (cubeDilate t (zero_lt_one.trans ht) Q) := by
  intro x hx i
  change |x i - Q.1 i| < t * (Q.2 : ℝ) / 2
  calc
    |x i - Q.1 i| ≤ (Q.2 : ℝ) / 2 := hx i
    _ < t * (Q.2 : ℝ) / 2 := by
      simpa only [one_mul] using
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ht Q.2.property) (by norm_num : (0 : ℝ) < 2))

private theorem exists_large_average_openCube {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {a : ℝ≥0∞} (Q : Cube d) (hQ : a < absAverage f Q) :
    ∃ R : Cube d, cubeSet Q ⊆ openCubeSet R ∧ a < absAverage f R := by
  let N := ∫⁻ x in cubeSet Q, ‖f x‖ₑ
  let V := volume (cubeSet Q)
  have hV₀ : ∀ R : Cube d, volume (cubeSet R) ≠ 0 := by
    intro R
    rw [volume_cubeSet]
    exact ENNReal.pow_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr R.2.property)) d
  have hVtop : ∀ R : Cube d, volume (cubeSet R) ≠ ∞ := by
    intro R
    rw [volume_cubeSet]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have ha : a ≠ ∞ := ne_of_lt (hQ.trans_le le_top)
  have hstrict : a * V < N :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl (hV₀ Q)) (Or.inl (hVtop Q))).mp hQ
  -- The numerator cannot decrease under enlargement, so only the volume needs continuity.
  let g : ℝ → ℝ≥0∞ := fun t => a * ((ENNReal.ofReal t) ^ d * V)
  have hg : Continuous g :=
    (ENNReal.continuous_const_mul ha).comp
      ((ENNReal.continuous_mul_const (hVtop Q)).comp
        ((ENNReal.continuous_pow d).comp ENNReal.continuous_ofReal))
  have hg1 : g 1 < N := by simpa [g] using hstrict
  have hopen : IsOpen {t | g t < N} := isOpen_lt hg continuous_const
  have hnear : {t | g t < N} ∈ 𝓝[>] (1 : ℝ) := nhdsWithin_le_nhds (hopen.mem_nhds hg1)
  obtain ⟨t, ht, hgood⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin hnear)
  change 1 < t at ht
  let R := cubeDilate t (zero_lt_one.trans ht) Q
  have hsubset : cubeSet Q ⊆ openCubeSet R := cubeSet_subset_openCubeSet_dilate Q ht
  refine ⟨R, hsubset, (ENNReal.lt_div_iff_mul_lt (Or.inl (hV₀ R)) (Or.inl (hVtop R))).2 ?_⟩
  rw [volume_cubeDilate]
  exact (show g t < N from hgood).trans_le
    (lintegral_mono_set (hsubset.trans fun _ hx i => (hx i).le))

private theorem cubeMaximal_superlevel_eq_iUnion (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (a : ℝ≥0∞) :
    {x | a < cubeMaximal f x} = ⋃ (Q : Cube d) (_ : a < absAverage f Q), openCubeSet Q := by
  ext x
  constructor
  · intro hx
    change a < ⨆ (Q : Cube d) (_ : x ∈ cubeSet Q), absAverage f Q at hx
    obtain ⟨Q, hxQ, hQ⟩ := lt_iSup_iff.mp hx |>.imp fun _ h => lt_iSup_iff.mp h
    obtain ⟨R, hQR, hR⟩ := exists_large_average_openCube Q hQ
    exact mem_iUnion₂.2 ⟨R, hR, hQR hxQ⟩
  · intro hx
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.1 hx
    have hxClosed : x ∈ cubeSet Q := fun i => (hxQ i).le
    exact hQ.trans_le (le_iSup₂ (f := fun Q _ => absAverage f Q) Q hxClosed)

private theorem isOpen_openCubeSet (Q : Cube d) : IsOpen (openCubeSet Q) := by
  rw [← interior_cubeSet]
  exact isOpen_interior

theorem isOpen_cubeMaximal_superlevel {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (_hf : LocallyIntegrable f volume) (a : ℝ≥0∞) :
    IsOpen {x | a < cubeMaximal f x} := by
  rw [cubeMaximal_superlevel_eq_iUnion]
  exact isOpen_iUnion fun Q => isOpen_iUnion fun _ => isOpen_openCubeSet Q

theorem exists_finite_cube_cover_of_compact {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (_hf : LocallyIntegrable f volume) (a : ℝ≥0∞) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hlevel : K ⊆ {x | a < cubeMaximal f x}) :
    ∃ s : Finset (Cube d), (∀ Q ∈ s, a < absAverage f Q) ∧ K ⊆ ⋃ Q ∈ s, openCubeSet Q := by
  rw [cubeMaximal_superlevel_eq_iUnion] at hlevel
  obtain ⟨s, hs, hfin, hcover⟩ :=
    hK.elim_finite_subcover_image (b := {Q | a < absAverage f Q})
      (fun Q _ => isOpen_openCubeSet Q) hlevel
  refine ⟨hfin.toFinset, fun Q hQ => hs (hfin.mem_toFinset.mp hQ), ?_⟩
  simpa only [hfin.mem_toFinset] using hcover

theorem measurable_cubeMaximal {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : LocallyIntegrable f volume) : Measurable (cubeMaximal f) :=
  measurable_of_Ioi fun a => (isOpen_cubeMaximal_superlevel hf a).measurableSet

end AN06.Geometry
