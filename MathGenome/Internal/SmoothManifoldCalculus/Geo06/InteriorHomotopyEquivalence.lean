import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InteriorHomotopyEquivalence
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryBoundaryCollar
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothCutoffs
import Mathlib.Tactic.FunProp

namespace Geo06.InteriorHomotopyEquivalence

open _root_.SmoothManifolds (ModelKind LocalCoordinateExtension chartContDiffAt_of_compatible
  scalarContDiffAt_iff)
open _root_.SmoothManifolds.MapData (ManifoldSmooth openSubsetAtlas)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.CollarData _root_.SmoothManifolds.InteriorHomotopyData
  _root_.SmoothManifolds.PartitionData
open Set Filter
open scoped Topology ContDiff

universe u

private theorem extension_of_ambient {X : Type*} [TopologicalSpace X] {k l : ℕ}
    (coord : X → Euclidean k) (F : Euclidean k → Euclidean l)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : X) :
    LocalCoordinateExtension (⊤ : ℕ∞) coord (F ∘ coord) x :=
  ⟨univ, isOpen_univ, mem_univ _, F, hF.contDiffOn, EventuallyEq.rfl⟩

private theorem spatial_extension {X : Type*} [TopologicalSpace X] {n : ℕ}
    (e : X → Euclidean n) (z : HomotopyTime × X) :
    LocalCoordinateExtension (⊤ : ℕ∞) (fun w : HomotopyTime × X => Fin.cons w.1.val (e w.2))
      (fun w => e w.2) z := by
  have htail : ContDiff ℝ (⊤ : ℕ∞)
      (fun v : Euclidean (n + 1) => fun i : Fin n => v i.succ) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℝ _ i.succ)
  exact extension_of_ambient _ _ htail z

/-- Evaluate at a fixed time by inserting a constant time coordinate in the
ambient extension. This applies at either endpoint of the time interval. -/
private theorem smooth_slice {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {A : Set (ModelChart n a M)} {H : HomotopyTime × M → M}
    (hH : SmoothHomotopy A A H) (s : HomotopyTime) :
    ManifoldSmooth A A (fun x => H (s, x)) := by
  have hslice : Continuous (fun x : M => (s, x)) := continuous_const.prodMk continuous_id
  intro x
  refine ⟨hH.1.continuousAt.comp hslice.continuousAt, ?_⟩
  intro e he d hd hx hHx
  have h := LocalCoordinateExtension.precomp (hH.2 e he d hd (s, x) hx hHx)
    hslice.continuousAt rfl
  have hins : ContDiff ℝ (⊤ : ℕ∞)
      (fun v : Euclidean n => (Fin.cons s.val v : Euclidean (n + 1))) := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euclidean n => s.val))
    · simpa only [Fin.cons_succ] using (contDiff_apply ℝ (fun _ : Fin n => ℝ) j)
  exact h.comp (extension_of_ambient (fun y => (e y).val) _ hins x)

section
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- In a collar, the zero section coincides with the intrinsic boundary. -/
private theorem interior_iff_positive (C : SmoothCollar S) (p : CollarSource S) :
    (C.toHomeomorph p).val ∈ manifoldInterior S ↔ 0 < p.2.val := by
  rw [← Geo06.IntrinsicBoundary.compl_intrinsicBoundary S]
  have hboundary : (C.toHomeomorph p).val ∈ intrinsicBoundary S ↔ p.2.val = 0 := by
    constructor
    · intro hp
      let q : intrinsicBoundary S := ⟨(C.toHomeomorph p).val, hp⟩
      have h : C.toHomeomorph p = C.toHomeomorph (q, SmoothManifolds.CollarData.timeZero) :=
        Subtype.ext (C.zero_section q).symm
      exact congrArg (fun z : CollarSource S => z.2.val) (C.toHomeomorph.injective h)
    · intro hp
      have ht : p.2 = SmoothManifolds.CollarData.timeZero := Subtype.ext hp
      have h := C.zero_section p.1
      rw [← ht] at h
      rw [h]
      exact p.1.property
  exact (not_congr hboundary).trans
    ⟨fun h => lt_of_le_of_ne p.2.property.1 (Ne.symm h), ne_of_gt⟩

private noncomputable def displacedTime (s : HomotopyTime) (t : CollarTime)
    (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : CollarTime :=
  ⟨t.val + s.val * (1 - t.val) * (w / 4), by
    have hn := sub_nonneg.mpr t.property.2.le
    refine ⟨add_nonneg t.property.1
      (mul_nonneg (mul_nonneg s.property.1 hn) (div_nonneg hw.1 (by norm_num))), ?_⟩
    have hs : s.val * (1 - t.val) ≤ 1 - t.val := by
      simpa using mul_le_mul_of_nonneg_right s.property.2 hn
    have hmul : s.val * (1 - t.val) * (w / 4) ≤ (1 - t.val) * (1 / 4) :=
      mul_le_mul hs (by linarith [hw.2]) (div_nonneg hw.1 (by norm_num)) hn
    linarith [t.property.2]⟩

variable (C : SmoothCollar S) (χ : M → ℝ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)

private noncomputable def displacedPoint (z : HomotopyTime × C.neighborhood) : CollarSource S :=
  let p := C.toHomeomorph.symm z.2
  (p.1, displacedTime z.1 p.2 (χ z.2.val) (hχ z.2.val))

private theorem continuous_displacedPoint (hc : Continuous χ) :
    Continuous (displacedPoint C χ hχ) := by
  have hp := C.toHomeomorph.symm.continuous.comp
    (continuous_snd : Continuous (Prod.snd : HomotopyTime × C.neighborhood → C.neighborhood))
  have ht := continuous_subtype_val.comp (continuous_snd.comp hp)
  have hs : Continuous (fun z : HomotopyTime × C.neighborhood => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hw := hc.comp (continuous_subtype_val.comp
    (continuous_snd : Continuous (Prod.snd : HomotopyTime × C.neighborhood → C.neighborhood)))
  exact (continuous_fst.comp hp).prodMk
    ((ht.add ((hs.mul (continuous_const.sub ht)).mul (hw.div_const 4))).subtype_mk _)

private noncomputable def deform (z : HomotopyTime × M) : M := by
  classical
  exact if hx : z.2 ∈ C.neighborhood then
      (C.toHomeomorph (displacedPoint C χ hχ (z.1, ⟨z.2, hx⟩))).val
    else z.2

private theorem deform_on (s : HomotopyTime) (x : C.neighborhood) :
    deform C χ hχ (s, x.val) = (C.toHomeomorph (displacedPoint C χ hχ (s, x))).val := by
  simp [deform, x.property]

private theorem deform_eq_of_time_or_cutoff_zero (s : HomotopyTime) (x : M)
    (h : s.val = 0 ∨ χ x = 0) :
    deform C χ hχ (s, x) = x := by
  by_cases hx : x ∈ C.neighborhood
  · rw [deform_on C χ hχ s (⟨x, hx⟩ : C.neighborhood)]
    let p := C.toHomeomorph.symm ⟨x, hx⟩
    have hp : displacedPoint C χ hχ (s, ⟨x, hx⟩) = p := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      change p.2.val + s.val * (1 - p.2.val) * (χ x / 4) = p.2.val
      rcases h with hs | hzero <;> simp [*]
    rw [hp]
    exact congrArg Subtype.val (C.toHomeomorph.apply_symm_apply ⟨x, hx⟩)
  · simp [deform, hx]

private theorem deform_preserves_interior (s : HomotopyTime) (x : M)
    (hx : x ∈ manifoldInterior S) : deform C χ hχ (s, x) ∈ manifoldInterior S := by
  by_cases hU : x ∈ C.neighborhood
  · let y : C.neighborhood := ⟨x, hU⟩
    let p := C.toHomeomorph.symm y
    rw [deform_on C χ hχ s y, interior_iff_positive]
    have ht : 0 < p.2.val := (interior_iff_positive C p).mp (by simpa [p, y] using hx)
    change 0 < p.2.val + s.val * (1 - p.2.val) * (χ x / 4)
    exact add_pos_of_pos_of_nonneg ht (mul_nonneg
      (mul_nonneg s.property.1 (sub_nonneg.mpr p.2.property.2.le))
      (div_nonneg (hχ x).1 (by norm_num)))
  · simpa [deform, hU] using hx

private theorem deform_one_mem_interior
    (hboundary : ∀ x ∈ intrinsicBoundary S, χ x = 1) (x : M) :
    deform C χ hχ (timeOne, x) ∈ manifoldInterior S := by
  by_cases hx : x ∈ intrinsicBoundary S
  · let y : C.neighborhood := ⟨x, C.boundary_subset hx⟩
    let q : intrinsicBoundary S := ⟨x, hx⟩
    have hp : C.toHomeomorph.symm y = (q, SmoothManifolds.CollarData.timeZero) := by
      apply C.toHomeomorph.injective
      rw [C.toHomeomorph.apply_symm_apply]
      exact Subtype.ext (C.zero_section q).symm
    rw [deform_on C χ hχ timeOne y, interior_iff_positive]
    simp [displacedPoint, hp, displacedTime, timeOne, SmoothManifolds.CollarData.timeZero, y, hboundary x hx]
  · apply deform_preserves_interior C χ hχ timeOne x
    rwa [← Geo06.IntrinsicBoundary.compl_intrinsicBoundary S]

/-- A polynomial in the input time, collar coordinates and cutoff value. -/
private noncomputable def updateCoordinates (n : ℕ) :
    Euclidean (n + 1) × (Euclidean (n - 1 + 1) × Euclidean 1) → Euclidean (n - 1 + 1) :=
  fun v =>
    let c := v.2.1
    let t := c (Fin.last (n - 1))
    Fin.snoc (fun i => c i.castSucc) (t + v.1 0 * (1 - t) * (v.2.2 0 / 4))

private theorem contDiff_updateCoordinates :
    ContDiff ℝ (⊤ : ℕ∞) (updateCoordinates n) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [updateCoordinates, Fin.snoc_last]
    fun_prop
  · simp only [updateCoordinates, Fin.snoc_castSucc]
    fun_prop

private theorem local_deform_extension
    (hχsmooth : ScalarSmooth S.smoothStructure.val χ) (hcχ : Continuous χ)
    (e d : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) (z : HomotopyTime × C.neighborhood)
    (hz : z.2.val ∈ e.source) (hdz : (C.toHomeomorph (displacedPoint C χ hχ z)).val ∈ d.source) :
    LocalCoordinateExtension (⊤ : ℕ∞)
      (fun w : HomotopyTime × C.neighborhood => Fin.cons w.1.val (e w.2.val).val)
      (fun w => (d (C.toHomeomorph (displacedPoint C χ hχ w)).val).val) z := by
  let coord (w : HomotopyTime × C.neighborhood) : Euclidean (n + 1) :=
    Fin.cons w.1.val (e w.2.val).val
  obtain ⟨b, hb, hqb⟩ := S.smoothStructure.property.1.1 (C.toHomeomorph.symm z.2).1.val
  have hspatial := spatial_extension (fun x : C.neighborhood => (e x.val).val) z
  have hc := (LocalCoordinateExtension.precomp
    (C.smooth_inverse e b he hb z.2 hz hqb) continuous_snd.continuousAt rfl).comp hspatial
  have hw := (LocalCoordinateExtension.precomp ((hχsmooth z.2.val).2 e he hz)
    (continuous_subtype_val.comp continuous_snd).continuousAt rfl).comp hspatial
  have hupdate : LocalCoordinateExtension (⊤ : ℕ∞) coord
      (fun w => collarCoordinates b (displacedPoint C χ hχ w)) z := by
    obtain ⟨U, hU, hzU, G, hG, heqG⟩ := hc
    obtain ⟨V, hV, hzV, W, hW, heqW⟩ := hw
    refine ⟨U ∩ V, hU.inter hV, ⟨hzU, hzV⟩,
      fun v => updateCoordinates n (v, G v, W v), ?_, ?_⟩
    · apply contDiff_updateCoordinates.comp_contDiffOn
      exact contDiffOn_id.prodMk ((hG.mono inter_subset_left).prodMk (hW.mono inter_subset_right))
    · filter_upwards [heqG, heqW] with w hwG hwW
      rw [hwG, hwW]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [updateCoordinates, coord, collarCoordinates, displacedPoint, displacedTime]
  exact (LocalCoordinateExtension.precomp
    (C.smooth_forward b d hb hd (displacedPoint C χ hχ z) hqb hdz)
    (continuous_displacedPoint C χ hχ hcχ).continuousAt rfl).comp hupdate

/-- The polynomial update applies within the open collar. Off the collar,
the closed support supplies an open neighborhood where the map is projection. -/
private theorem smooth_deform (hχsmooth : ScalarSmooth S.smoothStructure.val χ)
    (hsupp : sectionSupport χ ⊆ C.neighborhood) :
    SmoothHomotopy S.smoothStructure.val S.smoothStructure.val (deform C χ hχ) := by
  have hcχ : Continuous χ := continuous_iff_continuousAt.mpr fun x =>
    ((scalarContDiffAt_iff _ _ _ _).mp (hχsmooth x)).1
  let j : HomotopyTime × C.neighborhood → HomotopyTime × M := fun z => (z.1, z.2.val)
  have hj : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.id.prodMap C.isOpen_neighborhood.isOpenEmbedding_subtypeVal
  have heq : deform C χ hχ ∘ j =
      fun z => (C.toHomeomorph (displacedPoint C χ hχ z)).val := by
    funext z
    exact deform_on C χ hχ z.1 z.2
  have hid (z : HomotopyTime × M) (hz : z.2 ∉ C.neighborhood) :
      deform C χ hχ =ᶠ[𝓝 z] Prod.snd := by
    have hzero : ∀ᶠ y in 𝓝 z.2, χ y = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun hy => hz (hsupp hy))] with y hy
      exact Function.notMem_support.mp (fun h => hy (subset_closure h))
    filter_upwards [continuous_snd.continuousAt.eventually hzero] with w hw
    exact deform_eq_of_time_or_cutoff_zero C χ hχ w.1 w.2 (Or.inr hw)
  refine ⟨continuous_iff_continuousAt.mpr (fun z => ?_), ?_⟩
  · by_cases hz : z.2 ∈ C.neighborhood
    · change ContinuousAt (deform C χ hχ) (j (z.1, ⟨z.2, hz⟩))
      apply hj.continuousAt_iff.mp
      rw [heq]
      exact (continuous_subtype_val.comp
        (C.toHomeomorph.continuous.comp (continuous_displacedPoint C χ hχ hcχ))).continuousAt
    · exact continuousAt_snd.congr (hid z hz).symm
  · intro e he d hd z hz hdz
    by_cases hU : z.2 ∈ C.neighborhood
    · let w : HomotopyTime × C.neighborhood := (z.1, ⟨z.2, hU⟩)
      obtain ⟨U, hOpen, hmem, F, hF, hEq⟩ := local_deform_extension C χ hχ hχsmooth hcχ
        e d he hd w hz (by simpa only [← deform_on C χ hχ] using hdz)
      refine ⟨U, hOpen, hmem, F, hF, ?_⟩
      change _ =ᶠ[𝓝 (j w)] _
      rw [← hj.map_nhds_eq w]
      apply eventually_map.mpr
      filter_upwards [hEq] with y hy
      change F (Fin.cons y.1.val (e y.2.val).val) =
        (d (deform C χ hχ (y.1, y.2.val))).val
      rw [deform_on]
      exact hy
    · have hproj := hid z hU
      have hz' : z.2 ∈ d.source := hproj.eq_of_nhds ▸ hdz
      have htransition := LocalCoordinateExtension.precomp
        (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 e he d hd) hz hz')
        continuous_snd.continuousAt rfl
      exact (htransition.comp (spatial_extension (fun x => (e x).val) z)).congr
        (hproj.fun_comp (fun x => (d x).val)).symm

end

/-- GEO-06 D01.01. The endpoint of the collar deformation is a smooth inverse
up to homotopy of the intrinsic interior inclusion. -/
theorem interior_inclusion_homotopy_equivalence :
    Specs.Geo06.InteriorHomotopyEquivalence.interior_inclusion_homotopy_equivalenceType.{u} := by
  intro n a M _ S
  obtain ⟨C⟩ := Geo06.OrdinaryBoundaryCollar.collar_exists S
  obtain ⟨χ, hχsmooth, hχ, ⟨V, _, hBV, hχV⟩, hsupp⟩ :=
    Geo06.SmoothCutoffs.exists_smooth_cutoff S (intrinsicBoundary S) C.neighborhood
      (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S) C.isOpen_neighborhood C.boundary_subset
  let H := deform C χ hχ
  have hH := smooth_deform C χ hχ hχsmooth hsupp
  have hI := Geo06.IntrinsicBoundary.isOpen_manifoldInterior S
  have hone := deform_one_mem_interior C χ hχ (fun x hx => hχV (hBV hx))
  let r : M → manifoldInterior S := fun x => ⟨H (timeOne, x), hone x⟩
  have hpres (s : HomotopyTime) (x : manifoldInterior S) :
      H (s, x.val) ∈ manifoldInterior S := deform_preserves_interior C χ hχ s x.val x.property
  refine ⟨{
    isOpen_interior := hI
    inverse := r
    smooth_inverse := ?_
    smooth_inclusion := ?_
    homotopy := H
    smooth_homotopy := hH
    homotopy_zero := fun x => deform_eq_of_time_or_cutoff_zero C χ hχ
      SmoothManifolds.InteriorHomotopyData.timeZero x (Or.inl rfl)
    homotopy_one := fun _ => rfl
    preserves_interior := hpres
    smooth_restricted_homotopy := ?_ }⟩
  · have hr := smooth_slice hH timeOne
    intro x
    refine ⟨tendsto_subtype_rng.mpr (hr x).1, ?_⟩
    rintro e he _ ⟨hne, d, hd, rfl⟩ hx hrx
    exact (hr x).2 e he d hd hx (by simpa using hrx)
  · intro x
    refine ⟨continuousAt_subtype_val, ?_⟩
    rintro _ ⟨hne, e, he, rfl⟩ d hd hx hdx
    exact LocalCoordinateExtension.precomp
      (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 e he d hd)
        (by simpa using hx) hdx) continuousAt_subtype_val rfl
  · have hc : Continuous (fun z : HomotopyTime × manifoldInterior S => (z.1, z.2.val)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    refine ⟨(hH.1.comp hc).subtype_mk _, ?_⟩
    rintro _ ⟨hne, e, he, rfl⟩ _ ⟨hne', d, hd, rfl⟩ z hz hHz
    exact LocalCoordinateExtension.precomp
      (hH.2 e he d hd (z.1, z.2.val) (by simpa using hz) (by simpa using hHz))
      hc.continuousAt rfl

end Geo06.InteriorHomotopyEquivalence
