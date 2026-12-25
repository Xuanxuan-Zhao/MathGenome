import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Collars
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Smooth
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble
import Mathlib.Analysis.Convex.Basic
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Collars

open Set Topology
open JointGeometry.Smooth
open SmoothManifolds (ModelKind)
open SmoothManifolds.CollarData (SmoothCollar CollarTime timeZero)
open Specs.Geo06.CollarDouble Specs.JointGeometry.GEO13_Collars

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {c : SmoothCollar S}

open private copy_eq_iff collar_boundary_iff signedTime_surj unsignedTime
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble

theorem collarExists : collarExistsType.{u} := by
  intro n a M _ _ S
  obtain ⟨B, hB, hCharts⟩ := inducedBoundaryExists S
  exact ⟨B, hB, hCharts, Geo06.OrdinaryBoundaryCollar.collar_exists S⟩

theorem smoothDoubleExists : smoothDoubleExistsType.{u} := by
  intro n a M _ _ S
  obtain ⟨c, j, T, hT, hReflect⟩ := Geo06.CollarDouble.exists_double S
  obtain ⟨_, _, hCopy, hUnion, hInter, _, _⟩ := Geo06.CollarDouble.double_topology S
  have hCompact : IsCompact (univ : Set (Double S)) := by
    rw [← hUnion]
    exact (isCompact_range (hCopy true).continuous).union
      (isCompact_range (hCopy false).continuous)
  exact ⟨c, j, T, ⟨⟨hCompact⟩, SmoothManifolds.intrinsicBoundary_euclidean T⟩,
    hT, hCopy, hUnion, hInter, hReflect⟩

theorem doubleRetraction : doubleRetractionType.{u} := by
  intro n a M _ S
  let r : Double S → M := Quotient.lift Prod.snd (fun _ _ h => h.1)
  refine ⟨r, isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_snd, ?_⟩
  intro s x
  rfl

private abbrev SignedTime := ↥(Ioo (-1 : ℝ) 1)

private abbrev signedZero : SignedTime := signedTime true timeZero

private theorem signed_zero_mem (j : SignedCollar c) (q : boundary S) :
    (j.toHomeomorph (q, signedZero)).val ∈ seam S := by
  rw [j.on_copy, c.zero_section]
  exact ⟨q.val, q.property, rfl⟩

private theorem seam_subset_collar : seam S ⊆ collarImage c := by
  rintro _ ⟨p, hp, rfl⟩
  exact Or.inl ⟨p, c.boundary_subset hp, rfl⟩

theorem signedCollarSeam : signedCollarSeamType.{u} := by
  intro n a M _ S c j
  obtain ⟨_, _, hCopy, _, _, _, _⟩ := Geo06.CollarDouble.double_topology S
  refine ⟨?_, ?_⟩
  · intro q t
    constructor
    · rintro ⟨p, hp, he⟩
      have hz := j.on_copy true (⟨p, hp⟩ : boundary S) timeZero
      rw [c.zero_section] at hz
      exact congrArg (fun x => x.2.val) (j.toHomeomorph.injective
        (Subtype.ext (he.symm.trans hz.symm)))
    · intro ht
      have he : t = signedZero := Subtype.ext ht
      rw [he]
      exact signed_zero_mem j q
  · let f : boundary S → seam S := fun q => ⟨copy S true q.val, q.val, q.property, rfl⟩
    have hf : IsEmbedding f :=
      IsEmbedding.subtypeVal.of_comp_iff.mp
        ((hCopy true).isEmbedding.comp IsEmbedding.subtypeVal)
    have hs : Function.Surjective f := by
      rintro ⟨p, q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
    refine ⟨hf.toHomeomorphOfSurjective hs, fun q => ?_⟩
    change copy S true q.val = _
    rw [j.on_copy, c.zero_section]

private def onSide (s : Bool) (t : SignedTime) : Prop :=
  if s then 0 ≤ t.val else t.val ≤ 0

private theorem signedTime_onSide (s : Bool) (t : CollarTime) :
    onSide s (signedTime s t) := by
  cases s
  · change -t.val ≤ 0
    exact neg_nonpos.mpr t.property.1
  · exact t.property.1

private theorem mem_half_iff (j : SignedCollar c) (s : Bool)
    (q : boundary S) (t : SignedTime) :
    (j.toHomeomorph (q, t)).val ∈ range (copy S s) ↔ onSide s t := by
  obtain ⟨b, hb⟩ := signedTime_surj t
  rw [← hb, j.on_copy]
  constructor
  · rintro ⟨p, hp⟩
    have he := copy_eq_iff.mp hp
    rcases he.2 with rfl | hp'
    · exact signedTime_onSide s _
    · have hz := (collar_boundary_iff c (q, unsignedTime t)).mp (he.1 ▸ hp')
      change unsignedTime t = timeZero at hz
      rw [hz]
      cases s <;> cases b <;> simp [onSide, signedTime, reflectTime, timeZero]
  · intro h
    by_cases he : b = s
    · subst b
      exact ⟨_, rfl⟩
    · have hz : unsignedTime t = timeZero := by
        apply Subtype.ext
        have hnonneg := (unsignedTime t).property.1
        cases s <;> cases b <;> simp [onSide, signedTime, reflectTime] at h he
        all_goals exact le_antisymm h hnonneg
      exact ⟨_, (copy_eq_iff.mpr ⟨rfl, Or.inr
        ((collar_boundary_iff c (q, unsignedTime t)).mpr hz)⟩)⟩

private def slideTime (f : SignedTime → SignedTime) (r : unitInterval) (t : SignedTime) :
    SignedTime :=
  ⟨(1 - r.val) * t.val + r.val * (f t).val,
    (convex_Ioo (𝕜 := ℝ) (-1 : ℝ) 1) t.property (f t).property
      (sub_nonneg.mpr r.property.2) r.property.1 (sub_add_cancel 1 r.val)⟩

private theorem continuous_slideTime (f : SignedTime → SignedTime) (hf : Continuous f) :
    Continuous (fun z : unitInterval × SignedTime => slideTime f z.1 z.2) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (hf.comp continuous_snd)))).subtype_mk _

@[simp] private theorem slideTime_zero (f : SignedTime → SignedTime) (t : SignedTime) :
    slideTime f 0 t = t := by
  apply Subtype.ext
  change (1 - 0) * t.val + 0 * (f t).val = t.val
  ring

@[simp] private theorem slideTime_one (f : SignedTime → SignedTime) (t : SignedTime) :
    slideTime f 1 t = f t := by
  apply Subtype.ext
  change (1 - 1) * t.val + 1 * (f t).val = (f t).val
  ring

private theorem slideTime_fixed {f : SignedTime → SignedTime} {t : SignedTime}
    (h : f t = t) (r : unitInterval) : slideTime f r t = t := by
  apply Subtype.ext
  change (1 - r.val) * t.val + r.val * (f t).val = t.val
  rw [h]
  ring

private def clampTime (s : Bool) (t : SignedTime) : SignedTime :=
  if s then
    ⟨max 0 t.val, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) t.property.2⟩
  else
    ⟨min 0 t.val, lt_min (by norm_num) t.property.1,
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩

private theorem continuous_clampTime (s : Bool) : Continuous (clampTime s) := by
  cases s
  · exact (continuous_const.min continuous_subtype_val).subtype_mk _
  · exact (continuous_const.max continuous_subtype_val).subtype_mk _

private theorem clampTime_onSide (s : Bool) (t : SignedTime) : onSide s (clampTime s t) := by
  cases s
  · exact min_le_left _ _
  · exact le_max_left _ _

private theorem clampTime_fixed (s : Bool) (t : SignedTime) (h : onSide s t) :
    clampTime s t = t := by
  apply Subtype.ext
  cases s
  · exact min_eq_right h
  · exact max_eq_right h

/-- Interpolate in the signed coordinate, using the identity off the collar.
On the other open set the interpolation is the identity throughout. -/
private theorem deformAlongCollar (j : SignedCollar c)
    {A U V : Set (Double S)} (hU : U = V ∪ collarImage c) (hV : IsOpen V)
    (hVA : V ⊆ A) (hAU : A ⊆ U)
    (f : SignedTime → SignedTime) (hf : Continuous f)
    (hend : ∀ q t, (j.toHomeomorph (q, f t)).val ∈ A)
    (hfix : ∀ q t, (j.toHomeomorph (q, t)).val ∈ A → f t = t) :
    StrongDeformationRetract A U := by
  classical
  let N := collarImage c
  let G : unitInterval × N → Double S := fun (r, x) =>
    let y := j.toHomeomorph.symm x
    (j.toHomeomorph (y.1, slideTime f r y.2)).val
  have hG : Continuous G := by
    have hy := j.toHomeomorph.symm.continuous.comp
      (continuous_snd : Continuous (Prod.snd : unitInterval × N → N))
    exact continuous_subtype_val.comp (j.toHomeomorph.continuous.comp
      (hy.fst.prodMk ((continuous_slideTime f hf).comp (continuous_fst.prodMk hy.snd))))
  have hGfixed (r : unitInterval) (x : N) (hx : x.val ∈ A) : G (r, x) = x.val := by
    let y := j.toHomeomorph.symm x
    have hy : (j.toHomeomorph y).val = x.val :=
      congrArg Subtype.val (j.toHomeomorph.apply_symm_apply x)
    change (j.toHomeomorph (y.1, slideTime f r y.2)).val = x.val
    rw [slideTime_fixed (hfix _ _ (hy.symm ▸ hx))]
    exact hy
  let F : unitInterval × Double S → Double S := fun (r, x) =>
    if h : x ∈ N then G (r, ⟨x, h⟩) else x
  have hFfixed (r : unitInterval) (x : Double S) (hx : x ∈ A) : F (r, x) = x := by
    by_cases h : x ∈ N
    · simpa only [F, dite_eq_left h] using hGfixed r ⟨x, h⟩ hx
    · simp [F, h]
  have hFcont : ContinuousOn F (Prod.snd ⁻¹' U) := by
    rw [hU, preimage_union]
    apply ContinuousOn.union_of_isOpen _ _ (hV.preimage continuous_snd)
      (j.isOpen_image.preimage continuous_snd)
    · exact continuous_snd.continuousOn.congr (fun z hz => hFfixed z.1 z.2 (hVA hz))
    · rw [continuousOn_iff_continuous_domRestrict]
      let P : Set (unitInterval × Double S) := Prod.snd ⁻¹' N
      have hpair : Continuous (fun z : P => (z.val.1, (⟨z.val.2, z.property⟩ : N))) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      refine (hG.comp hpair).congr (fun z => ?_)
      change G (z.val.1, ⟨z.val.2, z.property⟩) = F (z.val.1, z.val.2)
      have hz : z.val.2 ∈ N := z.property
      simp only [F, dite_eq_left hz]
  have hFN (r : unitInterval) (x : Double S) (hx : x ∈ N) : F (r, x) ∈ N := by
    rw [show F (r, x) = G (r, ⟨x, hx⟩) from dite_eq_left hx]
    exact (j.toHomeomorph _).property
  have hFU (z : unitInterval × U) : F (z.1, z.2.val) ∈ U := by
    have hx : z.2.val ∈ V ∪ N := hU ▸ z.2.property
    rcases hx with hVx | hNx
    · rw [hFfixed _ _ (hVA hVx)]
      exact z.2.property
    · exact hU.symm ▸ (show F (z.1, z.2.val) ∈ V ∪ N from Or.inr (hFN _ _ hNx))
  let H : unitInterval × U → U := fun z => ⟨F (z.1, z.2.val), hFU z⟩
  refine ⟨hAU, H, ?_, ?_, ?_, ?_⟩
  · have hpair : Continuous (fun z : unitInterval × U => (z.1, z.2.val)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hpair_mem : MapsTo (fun z : unitInterval × U => (z.1, z.2.val)) univ
        (Prod.snd ⁻¹' U) := fun z _ => z.2.property
    exact (continuousOn_univ.mp (hFcont.comp hpair.continuousOn hpair_mem)).subtype_mk _
  · intro x
    apply Subtype.ext
    change F (0, x.val) = x.val
    by_cases hx : x.val ∈ N
    · simp only [F, dite_eq_left hx, G, slideTime_zero, Prod.eta, Homeomorph.apply_symm_apply]
    · simp [F, hx]
  · intro x
    change F (1, x.val) ∈ A
    have hx : x.val ∈ V ∪ N := hU ▸ x.property
    rcases hx with hVx | hNx
    · rw [hFfixed _ _ (hVA hVx)]
      exact hVA hVx
    · simpa only [F, dite_eq_left hNx, G, slideTime_one] using
        hend (j.toHomeomorph.symm ⟨x.val, hNx⟩).1 (j.toHomeomorph.symm ⟨x.val, hNx⟩).2
  · intro r x hx
    exact Subtype.ext (hFfixed r x.val hx)

theorem collarOpenCover : collarOpenCoverType.{u} := by
  intro n a M _ S c j
  obtain ⟨_, _, hCopy, hCover, hSeam, _, _⟩ := Geo06.CollarDouble.double_topology S
  let V (s : Bool) := (range (copy S (!s)))ᶜ
  have hVopen (s : Bool) : IsOpen (V s) := (hCopy (!s)).isClosed_range.isOpen_compl
  have hAll (s : Bool) : range (copy S s) ∪ range (copy S (!s)) = univ := by
    cases s
    · exact (union_comm _ _).trans hCover
    · exact hCover
  have hVsub (s : Bool) : V s ⊆ range (copy S s) := by
    intro x hx
    have hw : x ∈ range (copy S s) ∪ range (copy S (!s)) := hAll s ▸ mem_univ x
    exact hw.resolve_right hx
  have hSeam' (s : Bool) : range (copy S s) ∩ range (copy S (!s)) = seam S := by
    cases s
    · exact (inter_comm _ _).trans hSeam
    · exact hSeam
  have hOpenForm (s : Bool) : enlargedHalf c s = V s ∪ collarImage c := by
    apply Subset.antisymm _ (union_subset_union (hVsub s) (Subset.rfl))
    rintro p (hp | hp)
    · by_cases ho : p ∈ range (copy S (!s))
      · exact Or.inr (seam_subset_collar (hSeam' s ▸ (show p ∈ _ ∩ _ from ⟨hp, ho⟩)))
      · exact Or.inl ho
    · exact Or.inr hp
  have hInter : enlargedHalf c true ∩ enlargedHalf c false = collarImage c := by
    change (_ ∪ collarImage c) ∩ (_ ∪ collarImage c) = _
    rw [← inter_union_distrib_right, hSeam, union_eq_right.mpr seam_subset_collar]
  refine ⟨fun s => hOpenForm s ▸ (hVopen s).union j.isOpen_image, ?_, hInter, ?_, ?_⟩
  · apply eq_univ_of_univ_subset
    intro x hx
    rw [← hCover] at hx
    exact hx.imp Or.inl Or.inl
  · intro s
    exact deformAlongCollar j (hOpenForm s) (hVopen s) (hVsub s) subset_union_left
      (clampTime s) (continuous_clampTime s)
      (fun q t => (mem_half_iff j s q _).mpr (clampTime_onSide s t))
      (fun q t h => clampTime_fixed s t ((mem_half_iff j s q t).mp h))
  · rw [hInter]
    exact deformAlongCollar j (empty_union _).symm isOpen_empty (empty_subset _)
      seam_subset_collar (fun _ => signedZero) continuous_const
      (fun q _ => signed_zero_mem j q)
      (fun q t h => Subtype.ext (((signedCollarSeam j).1 q t).mp h).symm)

end JointGeometry.Collars
