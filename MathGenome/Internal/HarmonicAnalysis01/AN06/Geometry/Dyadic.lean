import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SingularIntegrals.CalderonZygmundDecomposition

open MeasureTheory Set
open scoped ENNReal

namespace AN06.Geometry

noncomputable section

open Specs.AN06.Geometry
open ExpandedFA.SingularIntegrals

abbrev DyadicIndex := DyadicIndexValue
abbrev DyadicGrid := DyadicGridData
abbrev IsDyadicGrid := @DyadicGridAxioms

abbrev dyadicBox := @dyadicBoxValue
abbrev cubeLower := @cubeLowerValue
abbrev cubeFromLower := @cubeFromLowerValue
abbrev bisectCube := @bisectCubeValue
abbrev latticeDyadicGrid := @latticeDyadicGridValue
abbrev standardDyadicGrid := standardDyadicGridValue
abbrev topDyadicGrid := @topDyadicGridValue
abbrev dyadicContaining := @dyadicContainingValue
abbrev dyadicAncestor := @dyadicAncestorValue
abbrev dyadicChildren := @dyadicChildrenValue
abbrev dyadicDescendants := @dyadicDescendantsValue
abbrev dyadicAverage := @dyadicAverageValue
abbrev dyadicNonnegAverage := @dyadicNonnegAverageValue
abbrev dyadicAbsAverage := @dyadicAbsAverageValue
abbrev dyadicMaximalOn := @dyadicMaximalOnValue
abbrev dyadicMaximal := @dyadicMaximalValue
abbrev localDyadicMaximal := @localDyadicMaximalValue

variable {d : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin d)

theorem mem_dyadicBox (Q : CubeValue d) (x : Point) :
    x ∈ dyadicBox Q ↔
      ∀ i, cubeLower Q i ≤ x i ∧ x i < cubeLower Q i + (Q.2 : ℝ) := by
  simp only [dyadicBox, dyadicBoxValue, halfOpenCubeSetValue, mem_ofPred_eq,
    ite_true, mem_Ico]
  refine forall_congr' fun i => ?_
  change (_ ≤ x i ∧ x i < _) ↔ (_ ≤ x i ∧ x i < _)
  simp only [cubeLower, cubeLowerValue, PiLp.toLp_apply]
  rw [show Q.1 i - (Q.2 : ℝ) / 2 + (Q.2 : ℝ) = Q.1 i + (Q.2 : ℝ) / 2 by ring]

theorem measurableSet_dyadicBox (Q : CubeValue d) : MeasurableSet (dyadicBox Q) := by
  have heq : dyadicBox Q =
      ⋂ i : Fin d, (fun x : Point => x i) ⁻¹' Ico (cubeLower Q i)
        (cubeLower Q i + (Q.2 : ℝ)) := by
    ext x
    simp [mem_dyadicBox]
  rw [heq]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable

theorem dyadicBox_ae_eq (Q : CubeValue d) :
    dyadicBox Q =ᵐ[(volume : Measure Point)] cubeSet Q :=
  halfOpenCubeSet_ae_eq Q (fun _ => true)

theorem volume_dyadicBox (Q : CubeValue d) :
    volume (dyadicBox Q) = (ENNReal.ofReal Q.2) ^ d :=
  (measure_congr (dyadicBox_ae_eq Q)).trans (volume_cubeSet Q)

theorem dyadicAverage_eq_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Point → E) (Q : CubeValue d) :
    dyadicAverage f Q = (volume (cubeSet Q)).toReal⁻¹ • ∫ x in cubeSet Q, f x := by
  change (volume (dyadicBox Q)).toReal⁻¹ • (∫ x in dyadicBox Q, f x) = _
  rw [measure_congr (dyadicBox_ae_eq Q), setIntegral_congr_set (dyadicBox_ae_eq Q)]

theorem dyadicNonnegAverage_eq_closed (f : Point → ℝ≥0∞) (Q : CubeValue d) :
    dyadicNonnegAverage f Q = (∫⁻ x in cubeSet Q, f x) / volume (cubeSet Q) := by
  change (∫⁻ x in dyadicBox Q, f x) / volume (dyadicBox Q) = _
  rw [measure_congr (dyadicBox_ae_eq Q), setLIntegral_congr (dyadicBox_ae_eq Q)]

theorem dyadicAverage_eq (f : Point → ℂ) (Q : CubeValue d) : dyadicAverage f Q = average f Q :=
  dyadicAverage_eq_closed f Q

theorem dyadicAbsAverage_eq (f : Point → ℂ) (Q : CubeValue d) :
    dyadicAbsAverage f Q = absAverage f Q :=
  dyadicNonnegAverage_eq_closed (fun x => ‖f x‖ₑ) Q

@[simp] theorem cubeLower_cubeFromLower (a : Point) (s : {r : ℝ // 0 < r}) :
    cubeLower (cubeFromLower a s) = a := by
  ext i
  change a i + (s : ℝ) / 2 - (s : ℝ) / 2 = a i
  ring

@[simp] theorem cubeFromLower_cubeLower (Q : CubeValue d) : cubeFromLower (cubeLower Q) Q.2 = Q := by
  refine Prod.ext ?_ rfl
  ext i
  change Q.1 i - (Q.2 : ℝ) / 2 + (Q.2 : ℝ) / 2 = Q.1 i
  ring

theorem cubeLower_mem_dyadicBox (Q : CubeValue d) : cubeLower Q ∈ dyadicBox Q :=
  (mem_dyadicBox Q _).mpr fun _ => ⟨le_rfl, lt_add_of_pos_right _ Q.2.property⟩

private theorem mem_latticeDyadicCube (a : Point) (s : {r : ℝ // 0 < r})
    (q : DyadicIndex d) (x : Point) :
    x ∈ dyadicBox ((latticeDyadicGrid a s).cube q) ↔
      ∀ i, a i + (s : ℝ) * (2 : ℝ) ^ q.1 * (q.2 i : ℝ) ≤ x i ∧
        x i < a i + (s : ℝ) * (2 : ℝ) ^ q.1 * ((q.2 i : ℝ) + 1) := by
  let t : {r : ℝ // 0 < r} :=
    ⟨(s : ℝ) * (2 : ℝ) ^ q.1, mul_pos s.property (zpow_pos zero_lt_two _)⟩
  change x ∈ dyadicBox (cubeFromLower
    (WithLp.toLp 2 (fun i => a i + (t : ℝ) * (q.2 i : ℝ))) t) ↔ _
  rw [mem_dyadicBox, cubeLower_cubeFromLower]
  refine forall_congr' fun i => ?_
  change (_ ≤ x i ∧ x i < a i + (t : ℝ) * (q.2 i : ℝ) + (t : ℝ)) ↔
    (_ ≤ x i ∧ x i < a i + (t : ℝ) * ((q.2 i : ℝ) + 1))
  rw [mul_add, mul_one, ← add_assoc]

theorem mem_standardDyadicCube (q : DyadicIndex d) (x : Point) :
    x ∈ dyadicBox ((standardDyadicGrid d).cube q) ↔
      ∀ i, (2 : ℝ) ^ q.1 * (q.2 i : ℝ) ≤ x i ∧
        x i < (2 : ℝ) ^ q.1 * ((q.2 i : ℝ) + 1) := by
  change x ∈ dyadicBox ((latticeDyadicGrid 0 ⟨1, zero_lt_one⟩).cube q) ↔ _
  simpa only [PiLp.zero_apply, Subtype.coe_mk, one_mul, zero_add] using
    (mem_latticeDyadicCube 0 ⟨1, zero_lt_one⟩ q x)

theorem standardDyadicGrid_box_eq (q : DyadicIndex d) :
    dyadicBox ((standardDyadicGrid d).cube q) = CZ.cube q :=
  Set.ext fun x => mem_standardDyadicCube q x

private theorem mem_lattice_iff_mem_standard (a : Point) (s : {r : ℝ // 0 < r})
    (q : DyadicIndex d) (x : Point) :
    x ∈ dyadicBox ((latticeDyadicGrid a s).cube q) ↔
      WithLp.toLp 2 (fun i => (x i - a i) / (s : ℝ)) ∈ CZ.cube q := by
  rw [mem_latticeDyadicCube]
  refine forall_congr' fun i => ?_
  let t := (2 : ℝ) ^ q.1
  change a i + (s : ℝ) * t * (q.2 i : ℝ) ≤ x i ∧
      x i < a i + (s : ℝ) * t * ((q.2 i : ℝ) + 1) ↔
    t * (q.2 i : ℝ) ≤ (x i - a i) / (s : ℝ) ∧
      (x i - a i) / (s : ℝ) < t * ((q.2 i : ℝ) + 1)
  rw [le_div_iff₀ s.property, div_lt_iff₀ s.property]
  constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩

theorem lattice_isDyadicGrid (a : Point) (s : {r : ℝ // 0 < r}) :
    IsDyadicGrid (latticeDyadicGrid a s) where
  countable := inferInstanceAs (Countable (DyadicIndex d))
  side_eq _ := rfl
  partition k x := by
    let y : Point := WithLp.toLp 2 (fun i => (x i - a i) / (s : ℝ))
    obtain ⟨q, hqk, hqx⟩ := CZ.exists_cube_at_level k y
    refine ⟨q, ⟨hqk, (mem_lattice_iff_mem_standard a s q x).mpr hqx⟩, ?_⟩
    rintro r ⟨hrk, hrx⟩
    exact CZ.cube_eq_of_same_level_of_mem (hrk.trans hqk.symm)
      ((mem_lattice_iff_mem_standard a s r x).mp hrx) hqx
  parent_level _ := rfl
  subset_parent q := by
    intro x hx
    exact (mem_lattice_iff_mem_standard a s (CZ.parent q) x).mpr
      (CZ.cube_subset_parent q ((mem_lattice_iff_mem_standard a s q x).mp hx))

theorem standard_isDyadicGrid (d : ℕ) : IsDyadicGrid (standardDyadicGrid d) :=
  lattice_isDyadicGrid 0 ⟨1, zero_lt_one⟩

theorem top_isDyadicGrid (Q : CubeValue d) : IsDyadicGrid (topDyadicGrid Q) :=
  lattice_isDyadicGrid (cubeLower Q) Q.2

theorem topDyadicGrid_root (Q : CubeValue d) : (topDyadicGrid Q).cube (0, fun _ => 0) = Q := by
  calc
    _ = cubeFromLower (cubeLower Q) Q.2 := by
      apply congrArg₂ cubeFromLower
      · ext i
        change cubeLower Q i + ((Q.2 : ℝ) * (2 : ℝ) ^ (0 : ℤ)) * (0 : ℤ) = cubeLower Q i
        simp
      · apply Subtype.ext
        change (Q.2 : ℝ) * (2 : ℝ) ^ (0 : ℤ) = (Q.2 : ℝ)
        simp
    _ = Q := cubeFromLower_cubeLower Q

variable (G : DyadicGrid d) (hG : IsDyadicGrid G)

include hG

theorem dyadicContaining_spec (k : ℤ) (x : Point) :
    G.level (dyadicContaining G hG k x) = k ∧
      x ∈ dyadicBox (G.cube (dyadicContaining G hG k x)) :=
  Classical.choose_spec (hG.partition k x).exists

private theorem eq_of_mem_same_level {q r : G.Index} {x : Point}
    (hl : G.level q = G.level r)
    (hq : x ∈ dyadicBox (G.cube q)) (hr : x ∈ dyadicBox (G.cube r)) : q = r :=
  (hG.partition (G.level r) x).unique ⟨hl, hq⟩ ⟨rfl, hr⟩

theorem dyadicContaining_unique (k : ℤ) (x : Point) (q : G.Index)
    (hk : G.level q = k) (hx : x ∈ dyadicBox (G.cube q)) :
    q = dyadicContaining G hG k x := by
  obtain ⟨hl, hm⟩ := dyadicContaining_spec G hG k x
  exact eq_of_mem_same_level G hG (hk.trans hl.symm) hx hm

theorem dyadicAncestor_spec (q : G.Index) (n : ℕ) :
    G.level (dyadicAncestor G q n) = G.level q + n ∧
      dyadicBox (G.cube q) ⊆ dyadicBox (G.cube (dyadicAncestor G q n)) := by
  induction n with
  | zero => exact ⟨(add_zero _).symm, Subset.rfl⟩
  | succ n ih =>
      change G.level (G.parent^[n + 1] q) = _ ∧ _ ⊆ dyadicBox (G.cube (G.parent^[n + 1] q))
      have hlevel : G.level (G.parent^[n] q) = G.level q + n := ih.1
      rw [Function.iterate_succ_apply', hG.parent_level, hlevel]
      exact ⟨by push_cast; ring, ih.2.trans (hG.subset_parent _)⟩

theorem dyadicParent_unique (q r : G.Index) (h : G.level r = G.level q + 1)
    (hs : dyadicBox (G.cube q) ⊆ dyadicBox (G.cube r)) : r = G.parent q := by
  have hx := cubeLower_mem_dyadicBox (G.cube q)
  exact eq_of_mem_same_level G hG (h.trans (hG.parent_level q).symm)
    (hs hx) (hG.subset_parent q hx)

theorem dyadicAncestor_of_inter (q r : G.Index) (h : G.level q ≤ G.level r)
    (hi : (dyadicBox (G.cube q) ∩ dyadicBox (G.cube r)).Nonempty) :
    dyadicAncestor G q (G.level r - G.level q).toNat = r := by
  obtain ⟨x, hq, hr⟩ := hi
  obtain ⟨hl, hs⟩ := dyadicAncestor_spec G hG q (G.level r - G.level q).toNat
  exact eq_of_mem_same_level G hG (by omega) (hs hq) hr

theorem dyadic_nested_or_disjoint (q r : G.Index) :
    dyadicBox (G.cube q) ⊆ dyadicBox (G.cube r) ∨
      dyadicBox (G.cube r) ⊆ dyadicBox (G.cube q) ∨
      Disjoint (dyadicBox (G.cube q)) (dyadicBox (G.cube r)) := by
  by_cases hd : Disjoint (dyadicBox (G.cube q)) (dyadicBox (G.cube r))
  · exact Or.inr (Or.inr hd)
  have hi := not_disjoint_iff_nonempty_inter.mp hd
  rcases le_total (G.level q) (G.level r) with h | h
  · left
    rw [← dyadicAncestor_of_inter G hG q r h hi]
    exact (dyadicAncestor_spec G hG q _).2
  · right
    left
    have he := dyadicAncestor_of_inter G hG r q h (by simpa only [inter_comm] using hi)
    rw [← he]
    exact (dyadicAncestor_spec G hG r _).2

private theorem side_dyadicParent (q : G.Index) :
    ((G.cube (G.parent q)).2 : ℝ) = 2 * ((G.cube q).2 : ℝ) := by
  rw [hG.side_eq (G.parent q), hG.side_eq q, hG.parent_level,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

theorem volume_dyadicParent (q : G.Index) :
    volume (dyadicBox (G.cube (G.parent q))) = (2 : ℝ≥0∞) ^ d * volume (dyadicBox (G.cube q)) := by
  rw [volume_dyadicBox, volume_dyadicBox, side_dyadicParent G hG q,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  norm_num

private theorem parent_eq_of_mem {q r : G.Index} {x : Point}
    (hl : G.level r + 1 = G.level q)
    (hr : x ∈ dyadicBox (G.cube r)) (hq : x ∈ dyadicBox (G.cube q)) :
    G.parent r = q :=
  eq_of_mem_same_level G hG ((hG.parent_level r).trans hl) (hG.subset_parent r hr) hq

private theorem child_level {q r : G.Index} (hr : G.parent r = q) :
    G.level r = G.level q - 1 := by
  have h := hG.parent_level r
  rw [hr] at h
  omega

theorem dyadicChildren_partition (q : G.Index) :
    (Pairwise fun r t : dyadicChildren G q =>
      Disjoint (dyadicBox (G.cube r.1)) (dyadicBox (G.cube t.1))) ∧
    (⋃ r : dyadicChildren G q, dyadicBox (G.cube r.1)) = dyadicBox (G.cube q) := by
  constructor
  · intro r t hrt
    apply Set.disjoint_left.mpr
    intro x hxr hxt
    have hl := (child_level G hG r.property).trans (child_level G hG t.property).symm
    exact hrt (Subtype.ext (eq_of_mem_same_level G hG hl hxr hxt))
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨r, hr⟩
      have hs := hG.subset_parent r.1 hr
      rwa [r.property] at hs
    · intro hq
      let r := dyadicContaining G hG (G.level q - 1) x
      have hr := dyadicContaining_spec G hG (G.level q - 1) x
      change G.level r = G.level q - 1 ∧ x ∈ dyadicBox (G.cube r) at hr
      exact ⟨⟨r, parent_eq_of_mem G hG (by omega) hr.2 hq⟩, hr.2⟩

omit hG in
private theorem dyadicBox_coord_bounds {R Q : CubeValue d}
    (h : dyadicBox R ⊆ dyadicBox Q) (i : Fin d) :
    cubeLower Q i ≤ cubeLower R i ∧
      cubeLower R i + (R.2 : ℝ) ≤ cubeLower Q i + (Q.2 : ℝ) := by
  classical
  apply (Ico_subset_Ico_iff (lt_add_of_pos_right (cubeLower R i) R.2.property)).mp
  intro t ht
  let y : Point := WithLp.toLp 2 (Function.update (WithLp.ofLp (cubeLower R)) i t)
  have hy : y ∈ dyadicBox R := by
    apply (mem_dyadicBox R y).mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [y, PiLp.toLp_apply, Function.update_self, mem_Ico] using ht
    · simpa only [y, PiLp.toLp_apply, Function.update_of_ne hj] using
        (mem_dyadicBox R _).mp (cubeLower_mem_dyadicBox R) j
  simpa only [y, PiLp.toLp_apply, Function.update_self, mem_Ico] using (mem_dyadicBox Q y).mp (h hy) i

private theorem child_side {q r : G.Index} (hr : G.parent r = q) :
    ((G.cube r).2 : ℝ) = ((G.cube q).2 : ℝ) / 2 := by
  have h := side_dyadicParent G hG r
  rw [hr] at h
  linarith

/-- Moving one coordinate to the bottom face detects the child that meets that face.
The intervals can intersect only if their cubes are the same. -/
private theorem child_lower_eq {q r : G.Index} (hr : G.parent r = q) (i : Fin d) :
    cubeLower (G.cube r) i = cubeLower (G.cube q) i ∨
    cubeLower (G.cube r) i = cubeLower (G.cube q) i + ((G.cube q).2 : ℝ) / 2 := by
  classical
  have hsub : dyadicBox (G.cube r) ⊆ dyadicBox (G.cube q) :=
    hr ▸ hG.subset_parent r
  have hb := dyadicBox_coord_bounds hsub i
  by_cases hlow : cubeLower (G.cube r) i = cubeLower (G.cube q) i
  · exact Or.inl hlow
  right
  apply le_antisymm
  · linarith [hb.2, child_side G hG hr]
  by_contra! hlt
  let x := cubeLower (G.cube r)
  let y : Point := WithLp.toLp 2
    (Function.update (WithLp.ofLp x) i (cubeLower (G.cube q) i))
  have hyi : y i = cubeLower (G.cube q) i := by
    simp only [y, Function.update_self]
  have hyj (j : Fin d) (hj : j ≠ i) : y j = x j := by
    simp only [y, Function.update_of_ne hj]
  have hx : x ∈ dyadicBox (G.cube r) := cubeLower_mem_dyadicBox (G.cube r)
  have hy : y ∈ dyadicBox (G.cube q) := by
    apply (mem_dyadicBox _ _).mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [hyi]
      exact ⟨le_rfl, lt_add_of_pos_right _ (G.cube q).2.property⟩
    · rw [hyj j hj]
      exact (mem_dyadicBox _ _).mp (hsub hx) j
  let t := dyadicContaining G hG (G.level r) y
  have ht := dyadicContaining_spec G hG (G.level r) y
  change G.level t = G.level r ∧ y ∈ dyadicBox (G.cube t) at ht
  have htp : G.parent t = q :=
    parent_eq_of_mem G hG (by rw [ht.1, child_level G hG hr]; omega) ht.2 hy
  have htlo : cubeLower (G.cube t) i = cubeLower (G.cube q) i := by
    apply le_antisymm
    · simpa only [hyi] using ((mem_dyadicBox _ _).mp ht.2 i).1
    · have hs : dyadicBox (G.cube t) ⊆ dyadicBox (G.cube q) :=
        htp ▸ hG.subset_parent t
      exact (dyadicBox_coord_bounds hs i).1
  have hxt : x ∈ dyadicBox (G.cube t) := by
    apply (mem_dyadicBox _ _).mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [htlo, child_side G hG htp]
      exact ⟨hb.1, hlt⟩
    · rw [← hyj j hj]
      exact (mem_dyadicBox _ _).mp ht.2 j
  have he := eq_of_mem_same_level G hG ht.1.symm hx hxt
  exact hlow (he ▸ htlo)

omit hG in
private theorem cubeLower_bisectCube (Q : CubeValue d) (b : Fin d → Bool) (i : Fin d) :
    cubeLower (bisectCube Q b) i = cubeLower Q i + if b i then (Q.2 : ℝ) / 2 else 0 := by
  change cubeLower (cubeFromLower _ _) i = _
  rw [cubeLower_cubeFromLower]

omit hG in
private theorem side_bisectCube (Q : CubeValue d) (b : Fin d → Bool) :
    ((bisectCube Q b).2 : ℝ) = (Q.2 : ℝ) / 2 := rfl

omit hG in
private theorem bisectCube_subset (Q : CubeValue d) (b : Fin d → Bool) :
    dyadicBox (bisectCube Q b) ⊆ dyadicBox Q := by
  intro x hx
  apply (mem_dyadicBox Q x).mpr
  intro i
  have hi := (mem_dyadicBox (bisectCube Q b) x).mp hx i
  rw [cubeLower_bisectCube, side_bisectCube] at hi
  have hp := Q.2.property
  cases h : b i <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at hi <;>
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

omit hG in
private theorem bits_eq_of_mem_bisections (Q : CubeValue d) {b c : Fin d → Bool} {x : Point}
    (hb : x ∈ dyadicBox (bisectCube Q b)) (hc : x ∈ dyadicBox (bisectCube Q c)) : b = c := by
  funext i
  have h1 := (mem_dyadicBox _ _).mp hb i
  have h2 := (mem_dyadicBox _ _).mp hc i
  rw [cubeLower_bisectCube, side_bisectCube] at h1 h2
  cases hi : b i <;> cases hj : c i
  · rfl
  · simp only [hi, hj, Bool.false_eq_true, ite_false, ite_true, add_zero] at h1 h2
    exact False.elim (not_lt_of_ge h2.1 h1.2)
  · simp only [hi, hj, Bool.false_eq_true, ite_false, ite_true, add_zero] at h1 h2
    exact False.elim (not_lt_of_ge h1.1 h2.2)
  · rfl

private def childBits (q : G.Index) (r : dyadicChildren G q) : Fin d → Bool :=
  fun i => decide (cubeLower (G.cube q) i < cubeLower (G.cube r.1) i)

private theorem cube_eq_bisectCube_childBits (q : G.Index) (r : dyadicChildren G q) :
    G.cube r.1 = bisectCube (G.cube q) (childBits G q r) := by
  have hlo : cubeLower (G.cube r.1) = cubeLower (bisectCube (G.cube q) (childBits G q r)) := by
    ext i
    rw [cubeLower_bisectCube]
    rcases child_lower_eq G hG r.property i with h | h
    · simp [childBits, h]
    · have hpos := (G.cube q).2.property
      have hlt : cubeLower (G.cube q) i < cubeLower (G.cube r.1) i := by linarith
      simpa only [childBits, decide_eq_true hlt, ite_true] using h
  have hside : (G.cube r.1).2 = (bisectCube (G.cube q) (childBits G q r)).2 :=
    Subtype.ext ((child_side G hG r.property).trans (side_bisectCube _ _).symm)
  calc
    G.cube r.1 = cubeFromLower (cubeLower (G.cube r.1)) (G.cube r.1).2 :=
      (cubeFromLower_cubeLower _).symm
    _ = cubeFromLower (cubeLower (bisectCube (G.cube q) (childBits G q r)))
        (bisectCube (G.cube q) (childBits G q r)).2 := congrArg₂ cubeFromLower hlo hside
    _ = bisectCube (G.cube q) (childBits G q r) := cubeFromLower_cubeLower _

theorem dyadicChildren_bisection (q : G.Index) :
    ∃ e : (Fin d → Bool) ≃ dyadicChildren G q,
      ∀ b, G.cube (e b).1 = bisectCube (G.cube q) b := by
  have hinj : Function.Injective (childBits G q) := by
    intro r t he
    have hc := (cube_eq_bisectCube_childBits G hG q r).trans
      ((congrArg (bisectCube (G.cube q)) he).trans (cube_eq_bisectCube_childBits G hG q t).symm)
    have hx := cubeLower_mem_dyadicBox (G.cube r.1)
    have ht : cubeLower (G.cube r.1) ∈ dyadicBox (G.cube t.1) := hc ▸ hx
    have hl := (child_level G hG r.property).trans (child_level G hG t.property).symm
    exact Subtype.ext (eq_of_mem_same_level G hG hl hx ht)
  have hsurj : Function.Surjective (childBits G q) := by
    intro b
    let x := cubeLower (bisectCube (G.cube q) b)
    have hx : x ∈ dyadicBox (bisectCube (G.cube q) b) := cubeLower_mem_dyadicBox _
    have hq := bisectCube_subset (G.cube q) b hx
    rw [← (dyadicChildren_partition G hG q).2] at hq
    obtain ⟨r, hr⟩ := mem_iUnion.mp hq
    refine ⟨r, bits_eq_of_mem_bisections (G.cube q) ?_ hx⟩
    exact cube_eq_bisectCube_childBits G hG q r ▸ hr
  let e := Equiv.ofBijective (childBits G q) ⟨hinj, hsurj⟩
  refine ⟨e.symm, fun b => ?_⟩
  calc
    _ = bisectCube (G.cube q) (e (e.symm b)) := cube_eq_bisectCube_childBits G hG q _
    _ = _ := by rw [Equiv.apply_symm_apply]

theorem dyadicChildren_card (q : G.Index) : Nat.card (dyadicChildren G q) = 2 ^ d := by
  obtain ⟨e, _⟩ := dyadicChildren_bisection G hG q
  rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_fin]

omit hG in
theorem dyadicDescendant_step (q r : G.Index) (n : ℕ) :
    dyadicAncestor G r (n + 1) = q ↔
      ∃ t : dyadicChildren G q, dyadicAncestor G r n = t.1 := by
  change G.parent^[n + 1] r = q ↔ _
  rw [Function.iterate_succ_apply']
  constructor
  · intro h
    exact ⟨⟨_, h⟩, rfl⟩
  · rintro ⟨t, ht⟩
    change G.parent^[n] r = t.1 at ht
    rw [ht]
    exact t.property

theorem dyadicDescendant_partition (q : G.Index) (n : ℕ) (x : Point) :
    x ∈ dyadicBox (G.cube q) ↔
      ∃! r : G.Index, dyadicAncestor G r n = q ∧ x ∈ dyadicBox (G.cube r) := by
  constructor
  · intro hx
    let k := G.level q - (n : ℤ)
    let r := dyadicContaining G hG k x
    have hr := dyadicContaining_spec G hG k x
    change G.level r = k ∧ x ∈ dyadicBox (G.cube r) at hr
    obtain ⟨hl, hs⟩ := dyadicAncestor_spec G hG r n
    refine ⟨r, ⟨eq_of_mem_same_level G hG (by dsimp only [k] at hr; omega) (hs hr.2) hx, hr.2⟩, ?_⟩
    rintro t ⟨ht, htx⟩
    have htl := (dyadicAncestor_spec G hG t n).1
    rw [ht] at htl
    exact eq_of_mem_same_level G hG (by dsimp only [k] at hr; omega) htx hr.2
  · rintro ⟨r, ⟨h, hx⟩, _⟩
    have hm := (dyadicAncestor_spec G hG r n).2 hx
    rwa [h] at hm

end

end AN06.Geometry
