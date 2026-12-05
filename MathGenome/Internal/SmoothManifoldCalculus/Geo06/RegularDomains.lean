import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.RegularDomains
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularDomains
import Batteries.Tactic.OpenPrivate

namespace Geo06.RegularDomains

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.SliceData _root_.SmoothManifolds.RegularDomainData
open Specs.Geo06.RegularDomains
open Specs.Geo06.EmbeddedSubmanifoldSlices (asMixed)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)
open Specs.Geo06.ManifoldMapClasses
  (IsContDiffEmbeddingValue IsRegularValueValue)
open _root_.SmoothManifolds.RegularDomains
  (exists_nonzero_coordinate isSliceChart_of_mem_iff full_sliceProjection full_slice_source_subset)
open _root_.SmoothManifolds.SliceStructures (coordinateSlice_full sliceProjection_embedding)
open _root_.SmoothManifolds.InteriorInverse (ambientChart euclidean_inverse)
open _root_.Geo06.EmbeddedSubmanifoldSlices
  (CompatibleChart HasSliceCharts interior_slice boundary_slice slice_structure)
open Set Filter
open scoped ContDiff Topology


open private atlas_mono asMixed_atlas interior_of_empty_boundary compatible_change compatible_restrOpen
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices

universe u

abbrev IsRegularDomain : IsRegularDomainType.{u} := @IsRegularDomainValue

private theorem half_slice_face_not_interior {n : ℕ} {M : Type u} [TopologicalSpace M]
    {D : Set M} {c : ModelChart n .euclidean M} (hc : IsSliceChart D n .halfSpace c)
    {x : M} (hx : x ∈ c.source)
    (hface : ∃ hnn : n ≤ n, sliceProjection hnn (c x).val ∈ halfSpaceFace n) :
    x ∉ interior D :=
  _root_.SmoothManifolds.RegularDomains.half_slice_face_not_interior
    coordinateSlice_full sliceProjection_embedding hc hx hface

theorem regular_domain_topology : regular_domain_topologyType.{u} := by
  intro n a b M _ _ _ D A B hA hB hBdry hD
  have hinc : IsContDiffEmbeddingValue A B (Subtype.val : D → M) 1 :=
    ⟨hD.2, fun p => (hD.2.1 p).1⟩
  have full (p : D) (hp : p ∈ mixedManifoldInteriorValue (asMixed A)) :
      p.val ∈ interior D := by
    obtain ⟨c, _, hpc, hc⟩ :=
      interior_slice 1 le_rfl hA hB hBdry Subtype.val hinc p hp
    rw [Subtype.range_coe] at hc
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (c.open_source.mem_nhds hpc)
        (full_slice_source_subset coordinateSlice_full hc))
  have face (p : D) (hp : p ∈ mixedIntrinsicBoundaryValue (asMixed A)) :
      p.val ∉ interior D := by
    obtain ⟨c, _, hpc, hc, hfp⟩ :=
      boundary_slice 1 le_rfl hA hB hBdry Subtype.val hinc p hp
    rw [Subtype.range_coe] at hc
    exact half_slice_face_not_interior hc hpc hfp
  have hcompl := _root_.Geo06.IntrinsicBoundary.compl_mixedIntrinsicBoundary
    (r := 1) le_rfl (asMixed_atlas hA)
  have hi (p : D) : p ∈ mixedManifoldInteriorValue (asMixed A) ↔ p.val ∈ interior D := by
    refine ⟨full p, fun hp => ?_⟩
    rw [← hcompl]
    exact fun hb => face p hb hp
  constructor
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hi p).mp hp
    · intro hx
      let p : D := ⟨x, interior_subset hx⟩
      exact ⟨p, (hi p).mpr hx, rfl⟩
  · rw [frontier, hD.1.closure_eq]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.property, face p hp⟩
    · rintro ⟨hxD, hx⟩
      let p : D := ⟨x, hxD⟩
      refine ⟨p, ?_, rfl⟩
      by_contra hp
      exact hx (full p (hcompl ▸ hp))

/-- Replace one coordinate by the negative of the scalar function and move it
to the last position. The derivative is invertible since its kernel is zero:
any vector in the kernel is supported on the replaced coordinate. -/
private theorem defining_coordinate {n : ℕ} {r : ℕ∞} (hr : 1 ≤ r)
    (F : Euclidean (n + 1) → ℝ) {U : Set (Euclidean (n + 1))} (hU : IsOpen U)
    (hF : ContDiffOn ℝ r F U) {x : Euclidean (n + 1)} (hx : x ∈ U)
    {L : Euclidean (n + 1) →L[ℝ] ℝ} (hL : HasFDerivAt F L x) (hL₀ : L ≠ 0) :
    ∃ A : OpenPartialHomeomorph (Euclidean (n + 1)) (Euclidean (n + 1)),
      x ∈ A.source ∧ ContDiffOn ℝ r A A.source ∧ ContDiffOn ℝ r A.symm A.target ∧
      ∀ z ∈ A.source, A z (Fin.last n) = -F z := by
  classical
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate L hL₀
  let G : Euclidean (n + 1) → Euclidean (n + 1) :=
    fun z j => if j = i then -F z else z j
  let D : Euclidean (n + 1) →L[ℝ] Euclidean (n + 1) :=
    ContinuousLinearMap.pi (fun j => if j = i then -L else ContinuousLinearMap.proj j)
  have hG : ContDiffOn ℝ r G U := by
    apply contDiffOn_pi.mpr
    intro j
    by_cases hji : j = i
    · simpa only [G, ite_eq_left hji] using hF.neg
    · simpa only [G, ite_eq_right hji] using
        (contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) j).contDiffOn
  have hdG : HasFDerivAt G D x := by
    apply hasFDerivAt_pi.mpr
    intro j
    by_cases hji : j = i
    · convert hL.neg using 1
      · simp [hji]
        rfl
      · simp [hji]
    · convert (ContinuousLinearMap.proj j : Euclidean (n + 1) →L[ℝ] ℝ).hasFDerivAt
        (x := x) using 1
      · simp [hji]
        rfl
      · simp [hji]
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro z hz
    have hzi : L z = 0 := by simpa [D] using congrFun hz i
    have hzj (j : Fin (n + 1)) (hji : j ≠ i) : z j = 0 := by
      simpa [D, hji] using congrFun hz j
    have hsingle : z = z i • Pi.single i (1 : ℝ) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [hzj j hji, Pi.single_eq_of_ne hji]
    have hzi' : z i = 0 := by
      have hproduct : z i * L (Pi.single i 1) = 0 := by
        calc
          z i * L (Pi.single i 1) = L (z i • Pi.single i 1) := by simp
          _ = L z := congrArg L hsingle.symm
          _ = 0 := hzi
      exact (mul_eq_zero.mp hproduct).resolve_right hi
    rw [hsingle, hzi', zero_smul]
  obtain ⟨j, hxj, hj, hji⟩ := euclidean_inverse r hr G U hU hG x hx D hdG
    ⟨hinj, D.toLinearMap.injective_iff_surjective.mp hinj⟩
  let P : Euclidean (n + 1) ≃L[ℝ] Euclidean (n + 1) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (n + 1) => ℝ) (Equiv.swap i (Fin.last n))
  let A := (j.restrOpen U hU).transHomeomorph P.toHomeomorph
  refine ⟨A, ⟨hxj, hx⟩, ?_, ?_, ?_⟩
  · change ContDiffOn ℝ r (fun z => P (j z)) (j.source ∩ U)
    rw [hj]
    exact P.contDiff.comp_contDiffOn (hG.mono inter_subset_right)
  · change ContDiffOn ℝ r (fun z => j.symm (P.symm z)) A.target
    exact hji.comp P.symm.contDiff.contDiffOn (fun _ hz => hz.1)
  · intro z _
    change (P (j z)) (Fin.last n) = -F z
    rw [hj]
    simp [P, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft, G]

private theorem negative_sublevel_chart {n : ℕ} {b : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {B : Set (ModelChart n b M)}
    (hB : IsContDiffAtlas r B) (hBdry : mixedIntrinsicBoundaryValue (asMixed B) = ∅)
    {f : M → ℝ} (hf : Continuous f) {p : M} (hp : f p < 0) :
    ∃ c : ModelChart n .euclidean M,
      CompatibleChart r B c ∧ p ∈ c.source ∧ IsSliceChart (sublevel f) n .euclidean c := by
  obtain ⟨⟨_, e⟩, ⟨d, hd, he⟩, hpe, hpi⟩ := interior_of_empty_boundary hB hBdry p
  cases he
  let c₀ : ModelChart n .euclidean M :=
    (ambientChart d).transHomeomorph (Homeomorph.Set.univ (Euclidean n)).symm
  have hc₀ : CompatibleChart r B c₀ :=
    compatible_change hB hd c₀ (OpenPartialHomeomorph.refl (Euclidean n))
      contDiffOn_id contDiffOn_id (fun _ hx => hx.1) (fun _ _ => ⟨mem_univ _, rfl⟩)
  let V := {x : M | f x < 0}
  have hV : IsOpen V := isOpen_lt hf continuous_const
  let c := c₀.restrOpen V hV
  refine ⟨c, compatible_restrOpen hc₀ V hV, ⟨⟨hpe, hpi⟩, hp⟩, ?_⟩
  apply isSliceChart_of_mem_iff c le_rfl (by intro h; cases h)
  intro x hx
  rw [coordinateSlice_full]
  exact ⟨fun _ => mem_univ _, fun _ => (show f x ≤ 0 from le_of_lt hx.2)⟩

private theorem zero_sublevel_chart {n : ℕ} {b : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} (hr : 1 ≤ r) {B : Set (ModelChart n b M)}
    (hB : IsContDiffAtlas r B) (hBdry : mixedIntrinsicBoundaryValue (asMixed B) = ∅)
    {f : M → ℝ} (hf : ManifoldContDiff r B {realChart} f)
    (hreg : IsRegularValueValue B {realChart} f 0) {p : M} (hp : f p = 0) :
    ∃ c : ModelChart n .euclidean M,
      CompatibleChart r B c ∧ p ∈ c.source ∧
      IsSliceChart (sublevel f) n .halfSpace c ∧ (c p).val ∈ halfSpaceFace n := by
  obtain ⟨⟨_, e⟩, ⟨d, hd, he⟩, hpd, hpi⟩ := interior_of_empty_boundary hB hBdry p
  cases he
  have hreal : IsContDiffAtlas 1 ({realChart} : Set (ModelChart 1 .euclidean ℝ)) :=
    atlas_mono _root_.SmoothManifolds.RegularDomains.realChart_isContDiffAtlas le_top
  obtain ⟨U, hU, hpU, G, hG, hrep⟩ :=
    (hf p).2 d hd realChart (mem_singleton _) hpd (mem_univ _)
  have hr₀ : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hdG : HasFDerivAt G (fderiv ℝ G (d p).val) (d p).val :=
    ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt hr₀).hasFDerivAt
  have hDG : chartDerivative d realChart f p = fderiv ℝ G (d p).val :=
    _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq d _ p hpd _ ⟨G, hdG, hrep⟩
  have hsurj := (_root_.Geo06.ManifoldMapClasses.chart_invariants
    (atlas_mono hB hr) hreal f p (hreg p hp).1 d realChart hd (mem_singleton _) hpd
      (mem_univ _)).2.2.mp (hreg p hp)
  rw [hDG] at hsurj
  obtain ⟨v, hv⟩ := hsurj (fun _ => 1)
  let P : Euclidean 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let F : Euclidean n → ℝ := fun z => P (G z)
  let L := P.comp (fderiv ℝ G (d p).val)
  have hF : ContDiffOn ℝ r F U := P.contDiff.comp_contDiffOn hG
  have hdF : HasFDerivAt F L (d p).val := P.hasFDerivAt.comp _ hdG
  have hL : L ≠ 0 := by
    intro hz
    have h : P (fderiv ℝ G (d p).val v) = 0 := DFunLike.congr_fun hz v
    rw [hv] at h
    exact one_ne_zero h
  cases n with
  | zero =>
    obtain ⟨i, _⟩ := exists_nonzero_coordinate L hL
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨A, hpA, hA, hAi, hlast⟩ := defining_coordinate hr F hU hF hpU hdF hL
    let c₀ : ModelChart (n + 1) .euclidean M :=
      ((ambientChart d).trans A).transHomeomorph (Homeomorph.Set.univ _).symm
    have hc₀ : CompatibleChart r B c₀ :=
      compatible_change hB hd c₀ A hA hAi (fun _ hx => hx.1.1)
        (fun _ hx => ⟨hx.2, rfl⟩)
    obtain ⟨V, hVrep, hV, hpV⟩ := mem_nhds_iff.mp hrep
    let c := c₀.restrOpen V hV
    have hcoord (z : M) (hz : z ∈ c.source) : (c z).val (Fin.last n) = -f z := by
      change A (d z).val (Fin.last n) = -f z
      rw [hlast (d z).val hz.1.2]
      exact congrArg (fun w : Euclidean 1 => -P w) (hVrep hz.2)
    have hpc : p ∈ c.source := ⟨⟨⟨hpd, hpi⟩, hpA⟩, hpV⟩
    refine ⟨c, compatible_restrOpen hc₀ V hV, hpc, ?_, ?_⟩
    · apply isSliceChart_of_mem_iff c le_rfl (fun _ => Nat.succ_pos _)
      intro z hz
      rw [coordinateSlice_full]
      change f z ≤ 0 ↔ 0 ≤ (c z).val (Fin.last n)
      rw [hcoord z hz, neg_nonneg]
    · change (c p).val (Fin.last n) = 0
      rw [hcoord p hpc, hp, neg_zero]

theorem regular_sublevel : regular_sublevelType.{u} := by
  intro n b M _ _ _ r hr B f hB hBdry hf hreg
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  have hclosed : IsClosed (sublevel f) := isClosed_le hfc continuous_const
  have hcharts : HasSliceCharts (k := n) (a := .halfSpace) r B (sublevel f) := by
    intro p hp
    rcases lt_or_eq_of_le (show f p ≤ 0 from hp) with hneg | hzero
    · obtain ⟨c, hc, hpc, hs⟩ := negative_sublevel_chart hB hBdry hfc hneg
      exact ⟨.euclidean, c, Or.inl rfl, hc, hpc, hs⟩
    · obtain ⟨c, hc, hpc, hs, _⟩ := zero_sublevel_chart hr hB hBdry hf hreg hzero
      exact ⟨.halfSpace, c, Or.inr rfl, hc, hpc, hs⟩
  obtain ⟨A, hA, hinc, _⟩ := slice_structure r hr (sublevel f) hB hBdry hcharts
  have hD : IsRegularDomain (sublevel f) A B := ⟨hclosed, hinc.1⟩
  have htop := regular_domain_topology (sublevel f) (atlas_mono hA.1 hr)
    (atlas_mono hB hr) hBdry hD
  have hi : interior (sublevel f) = {x | f x < 0} := by
    apply Subset.antisymm
    · intro p hp
      have hsub : p ∈ sublevel f := interior_subset hp
      rcases lt_or_eq_of_le (show f p ≤ 0 from hsub) with hneg | hzero
      · exact hneg
      · obtain ⟨c, _, hpc, hs, hface⟩ := zero_sublevel_chart hr hB hBdry hf hreg hzero
        have hproj : sliceProjection (le_rfl : n ≤ n) (c p).val ∈ halfSpaceFace n := by
          rwa [full_sliceProjection sliceProjection_embedding]
        exact (half_slice_face_not_interior hs hpc ⟨le_rfl, hproj⟩ hp).elim
    · exact interior_maximal (fun x hp => (show f x ≤ 0 from le_of_lt hp))
        (isOpen_lt hfc continuous_const)
  have hfront : frontier (sublevel f) = f ⁻¹' {0} := by
    rw [frontier, hclosed.closure_eq, hi]
    ext p
    change (f p ≤ 0 ∧ ¬ f p < 0) ↔ f p = 0
    rw [not_lt, le_antisymm_iff]
  exact ⟨A, hA, hinc, hD, htop.1.trans hi, htop.2.trans hfront, hi, hfront⟩

theorem smooth_regular_sublevel : smooth_regular_sublevelType.{u} :=
  _root_.SmoothManifolds.RegularDomains.regular_sublevel

end Geo06.RegularDomains
