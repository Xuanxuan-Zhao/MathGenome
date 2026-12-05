import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrthantStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary
import Batteries.Tactic.OpenPrivate

/-! Stokes on the resolved boundary and on its depth-one part. -/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators

namespace Geo06.CornerStokes

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.CornerData
  _root_.SmoothManifolds.CornerOrientationData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.CornerStokesData _root_.SmoothManifolds.CornerStokesResults
  _root_.SmoothManifolds.CornerFaceForms _root_.SmoothManifolds.LocalStokesData
  Set MeasureTheory
open Specs.Geo06.CornerDepth (Stratum depth IsStratumChart inactivePositive)
open Specs.Geo06.CornerForms (IsPullback coordinateDerivativeValue mapDomain)
open Specs.Geo06.CornerIntegration
  (integralValue sectorInteriorValue IsAbsoluteFormValue)
open Specs.Geo06.CornerStokes

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}

open private succAbove_lt_constraint from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.LocalAndResolvedGeometry

def depthOneCoefficient : depthOneCoefficientType.{u} := @depthOneCoefficientValue

private theorem face_coordinates_cover
    (hT : T.atlas = cornerMaximalExtension {e | IsResolvedFaceChart S e})
    (q : ResolvedFaceSpace S) :
    ∃ a : FaceCoordinates S T, q ∈ a.sheet.2.source := by
  obtain ⟨e, he, hq⟩ := (SmoothManifolds.Corners.resolved_face_atlas S).1 q
  have heT : e ∈ T.atlas := by
    rw [hT]
    exact SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension
      (SmoothManifolds.Corners.resolved_face_atlas S) he
  obtain ⟨c, hc, i, hi, hek, hes, hec⟩ := he
  exact ⟨⟨c, hc, i, hi, e, heT, hek, hes, hec⟩, hq⟩

private theorem finite_face_localization
    (hT : T.atlas = cornerMaximalExtension {e | IsResolvedFaceChart S e})
    (K : Set (ResolvedFaceSpace S)) (hK : IsCompact K) :
    Nonempty (FaceLocalization (T := T) K) := by
  let := T.hausdorff
  let := SmoothManifolds.Corners.locally_compact T
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun a : FaceCoordinates S T => a.sheet.2.source) (fun a => a.sheet.2.open_source) (by
      intro q _
      obtain ⟨a, hq⟩ := face_coordinates_cover hT q
      exact mem_iUnion.mpr ⟨a, hq⟩)
  let m := Fintype.card t
  let e : Fin m ≃ t := (Fintype.equivFin t).symm
  let a (j : Fin m) : FaceCoordinates S T := (e j).val
  have hcover : K ⊆ ⋃ j : Fin m, (a j).sheet.2.source := by
    intro q hq
    obtain ⟨b, hb, hqb⟩ := mem_iUnion₂.mp (ht hq)
    refine mem_iUnion.mpr ⟨e.symm ⟨b, hb⟩, ?_⟩
    change q ∈ (e (e.symm ⟨b, hb⟩)).val.sheet.2.source
    rw [e.apply_symm_apply]
    exact hqb
  obtain ⟨ρ, hsub, hsum, hn, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun j => (a j).sheet.2.open_source) hK hcover
  refine ⟨⟨m, a, fun j => ρ j, fun j => (ρ j).continuous, fun j q => (hn j q).1, hsub, ?_⟩⟩
  intro q hq
  simpa using hsum hq

private theorem face_point (a : FaceCoordinates S T) {q : ResolvedFaceSpace S}
    (hq : q ∈ a.sheet.2.source) :
    q.1 ∈ a.base.2.source ∧ (a.base.2 q.1).val a.normal = 0 ∧
      q.2.val = chartFaceGerm a.base q.1 a.normal := by
  rw [a.source] at hq
  exact hq.2

private theorem lift_face_point (a : FaceCoordinates S T) (q : ResolvedFaceSpace S)
    (hq : q ∈ a.sheet.2.source) :
    chartFaceLift S a.base a.base_mem a.normal a.constrained
      ⟨q.1, (face_point a hq).1, (face_point a hq).2.1⟩ = q := by
  cases q with
  | mk p g =>
    exact congrArg (Sigma.mk p) (Subtype.ext (face_point a hq).2.2.symm)

private theorem restore_coordinate (a : FaceCoordinates S T) {q : ResolvedFaceSpace S}
    (hq : q ∈ a.sheet.2.source) :
    a.normal.insertNth (0 : ℝ) (a.sheet.2 q).val = (a.base.2 q.1).val := by
  rw [a.coordinates q hq, ← (face_point a hq).2.1]
  exact Fin.insertNth_self_removeNth a.normal _

private theorem localized_depthOne_coefficient (a : FaceCoordinates S T)
    (o : CornerOrientation S) (b : CornerOrientation T) (hb : IsResolvedOrientation o b)
    (ω : Form S n) (β α : Form T n) (hβ : IsFaceRestriction ω β)
    (ρ : ResolvedFaceSpace S → ℝ)
    (hα : ∀ e he p, α.field e he p = ρ p.val • β.field e he p) :
    depthOneCoefficientValue o ω a ρ = chartCoefficient b a.sheet a.sheet_mem α := by
  funext y
  by_cases hm : y ∈ orthantSet n a.sheet.1
  · by_cases ht : (⟨y, hm⟩ : Orthant n a.sheet.1) ∈ a.sheet.2.target
    · let q := a.sheet.2.symm ⟨y, hm⟩
      have hq : q ∈ a.sheet.2.source := a.sheet.2.map_target ht
      have hp := (face_point a hq).1
      have heq : (a.sheet.2 q).val = y := congrArg Subtype.val (a.sheet.2.right_inv ht)
      have hxy : a.normal.insertNth (0 : ℝ) y = (a.base.2 q.1).val := heq ▸ restore_coordinate a hq
      have hx : a.normal.insertNth (0 : ℝ) y ∈ orthantSet (n + 1) a.base.1 :=
        hxy ▸ (a.base.2 q.1).property
      have hz : (⟨a.normal.insertNth 0 y, hx⟩ : Orthant (n + 1) a.base.1) = a.base.2 q.1 :=
        Subtype.ext hxy
      have hxt : (⟨a.normal.insertNth 0 y, hx⟩ : Orthant (n + 1) a.base.1) ∈ a.base.2.target :=
        hz ▸ a.base.2.map_source hp
      have hpbase : a.base.2.symm ⟨a.normal.insertNth 0 y, hx⟩ = q.1 := by
        rw [hz, a.base.2.left_inv hp]
      rw [chartCoefficient, dite_eq_left hm, dite_eq_left ht]
      change depthOneCoefficientValue o ω a ρ y =
        signValue (b.sign a.sheet a.sheet_mem ⟨q, hq⟩) * α.field a.sheet a.sheet_mem ⟨q, hq⟩ (frame n)
      rw [hα, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        hβ a.base a.base_mem a.normal a.constrained a.sheet a.sheet_mem
          a.count a.source a.coordinates q hq hp,
        hb.2 a.base a.base_mem a.normal a.constrained a.sheet a.sheet_mem
          a.count a.source a.coordinates q hq hp]
      unfold depthOneCoefficientValue
      dsimp only
      simp only [dite_eq_left hx, dite_eq_left hxt]
      let p' : ChartFacePatch a.base a.normal :=
        ⟨a.base.2.symm ⟨a.normal.insertNth 0 y, hx⟩, a.base.2.map_target hxt, by
          rw [a.base.2.right_inv hxt]
          simp⟩
      let p : ChartFacePatch a.base a.normal := ⟨q.1, hp, (face_point a hq).2.1⟩
      have hp' : p' = p := Subtype.ext hpbase
      change ρ (chartFaceLift S a.base a.base_mem a.normal a.constrained p') *
        (faceSign (signValue (o.sign a.base a.base_mem ⟨p'.val, p'.property.1⟩)) a.normal *
          ω.field a.base a.base_mem ⟨p'.val, p'.property.1⟩
            (fun j => faceInsertion a.normal (frame n j))) = _
      rw [hp']
      have hl : chartFaceLift S a.base a.base_mem a.normal a.constrained p = q :=
        lift_face_point a q hq
      rw [hl]
      ring
    · have hn : ¬ ∃ q : a.sheet.2.source, (a.sheet.2 q.val).val = y := by
        rintro ⟨q, h⟩
        have he : a.sheet.2 q.val = (⟨y, hm⟩ : Orthant n a.sheet.1) := Subtype.ext h
        exact ht (he ▸ a.sheet.2.map_source q.property)
      suffices depthOneCoefficientValue o ω a ρ y = 0 by
        simpa [chartCoefficient, hm, ht]
      unfold depthOneCoefficientValue
      dsimp only
      split_ifs with hx hxt
      · exfalso
        let z : Orthant (n + 1) a.base.1 := ⟨a.normal.insertNth 0 y, hx⟩
        let p := a.base.2.symm z
        have hp := a.base.2.map_target hxt
        have hzero : (a.base.2 p).val a.normal = 0 := by
          rw [a.base.2.right_inv hxt]
          simp
        let q := chartFaceLift S a.base a.base_mem a.normal a.constrained ⟨p, hp, hzero⟩
        have hq : q ∈ a.sheet.2.source := by
          rw [a.source]
          exact ⟨mem_univ _, hp, hzero, rfl⟩
        refine hn ⟨⟨q, hq⟩, ?_⟩
        rw [a.coordinates q hq]
        change a.normal.removeNth (a.base.2 p).val = y
        rw [a.base.2.right_inv hxt]
        exact Fin.removeNth_insertNth (α := fun _ => ℝ) a.normal 0 y
      all_goals rfl
  · have hx : a.normal.insertNth (0 : ℝ) y ∉ orthantSet (n+1) a.base.1 := by
      intro hx
      apply hm
      rw [a.count]
      intro j hj
      have hp := hx (a.normal.succAbove j)
        ((succAbove_lt_constraint a.base.1 a.normal a.constrained j).mpr hj)
      simpa only [Fin.insertNth_apply_succAbove] using hp
    simp [depthOneCoefficientValue, chartCoefficient, hm, hx]

theorem depth_one_integral : depth_one_integralType.{u} := by
  intro n M _ S T o b hb ω β hβ
  obtain ⟨γ, ⟨hγ, _⟩, _⟩ := Geo06.CornerIntegration.absolute_form b β
  refine ⟨γ, hγ, finite_face_localization hb.1 _ β.compact_support, ?_⟩
  intro L
  obtain ⟨α, hα, _, hint, hsigned, habs⟩ :=
    Geo06.CornerIntegration.interior_localization b β γ hγ L.size
      (fun j => (L.charts j).sheet) (fun j => (L.charts j).sheet_mem)
      L.weight L.continuous L.nonnegative L.subordinate L.sum_one
  have heq (j : Fin L.size) :=
    localized_depthOne_coefficient (L.charts j) o b hb ω β.form (α j).form hβ
      (L.weight j) (hα j)
  dsimp only
  simp_rw [heq]
  exact ⟨hint, hsigned, habs⟩


private theorem depth_at {d : ℕ} {X : Type u} [TopologicalSpace X]
    (R : CornerManifold d X) {c : CornerChart d X} (hc : c ∈ R.atlas)
    {p : X} (hp : p ∈ c.2.source) :
    depth R.atlas p = modelDepth (c.2 p) :=
  Geo06.CornerDepth.depth_eq_chart (r := ⊤) le_top R.maximal.1 hc hp

private theorem active_insert (a : FaceCoordinates S T) {q : ResolvedFaceSpace S}
    (hq : q ∈ a.sheet.2.source) :
    activeCoordinates (a.base.2 q.1) =
      insert a.normal ((activeCoordinates (a.sheet.2 q)).map a.normal.succAboveEmb) := by
  ext j
  refine Fin.succAboveCases a.normal ?_ (fun k => ?_) j
  · simp [activeCoordinates, a.constrained, (face_point a hq).2.1]
  · have hk : (a.sheet.2 q).val k = (a.base.2 q.1).val (a.normal.succAbove k) :=
      congrFun (a.coordinates q hq) k
    simp only [Finset.mem_insert, Fin.succAbove_ne, false_or, Finset.mem_map]
    constructor
    · intro hj
      refine ⟨k, ?_, rfl⟩
      simp only [activeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and] at *
      refine ⟨?_, hk.trans hj.2⟩
      rw [a.count]
      exact (succAbove_lt_constraint a.base.1 a.normal a.constrained k).mp hj.1
    · rintro ⟨l, hl, he⟩
      have heq : l = k := a.normal.succAboveEmb.injective he
      subst l
      simp only [activeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact ⟨(succAbove_lt_constraint a.base.1 a.normal a.constrained k).mpr
        (by simpa only [a.count] using hl.1), hk.symm.trans hl.2⟩

private theorem depth_succ
    (hT : T.atlas = cornerMaximalExtension {e | IsResolvedFaceChart S e})
    (q : ResolvedFaceSpace S) : depth S.atlas q.1 = depth T.atlas q + 1 := by
  obtain ⟨a, hq⟩ := face_coordinates_cover hT q
  rw [depth_at S a.base_mem (face_point a hq).1, depth_at T a.sheet_mem hq, modelDepth,
    active_insert a hq, Finset.card_insert_of_notMem, Finset.card_map]
  · rfl
  · simp

private theorem active_singleton {d : ℕ} {k : Fin (d+1)} {x : Orthant d k}
    (hdepth : modelDepth x = 1) {i : Fin d} (hi : i.val < k.val) (hz : x.val i = 0) :
    activeCoordinates x = {i} := by
  have hm : i ∈ activeCoordinates x := by simp [activeCoordinates, hi, hz]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hdepth
  rw [hj, Finset.mem_singleton] at hm
  simpa only [hm] using hj

private theorem sheet_at_depth_one
    (q : ResolvedFaceSpace S) (hdepth : depth S.atlas q.1 = 1)
    (c : CornerChart (n+1) M) (hc : c ∈ S.atlas) (i : Fin (n+1)) (hi : i.val < c.1.val)
    (U : Set M) :
    q ∈ faceSheet S c i U ↔ q.1 ∈ U ∧ q.1 ∈ c.2.source ∧
      ∀ j : Fin (n+1), j.val < c.1.val → j ≠ i → 0 < (c.2 q.1).val j := by
  constructor
  · intro hq
    refine ⟨hq.1, hq.2.1, ?_⟩
    have hcard := (depth_at S hc hq.2.1).symm.trans hdepth
    have hactive := active_singleton hcard hi hq.2.2.1
    intro j hj hne
    apply lt_of_le_of_ne ((c.2 q.1).property j hj)
    intro he
    have hm : j ∈ activeCoordinates (c.2 q.1) := by simp [activeCoordinates, hj, he.symm]
    exact hne (by simpa only [hactive, Finset.mem_singleton] using hm)
  · rintro ⟨hU, hp, hpositive⟩
    obtain ⟨j, hj⟩ := SmoothManifolds.Corners.localFaceGerm_chart_surjective S c hc q.1 hp q.2
    have hmem := (Finset.mem_filter.mp j.property).2
    have he : j.val = i := by
      by_contra hn
      exact (ne_of_gt (hpositive j.val hmem.1 hn)) hmem.2
    exact ⟨hU, hp, he ▸ hmem.2, he ▸ hj⟩

private theorem face_fiber_card (p : M) :
    Nat.card (LocalFaceGerm S p) = depth S.atlas p := by
  obtain ⟨c, hc, hp⟩ := S.maximal.1.1 p
  exact (SmoothManifolds.Corners.local_face_cardinality S c hc p hp).2.trans
    (depth_at S hc hp).symm

private theorem depth_one_homeomorph
    (hdepth : ∀ q : ResolvedFaceSpace S, depth S.atlas q.1 = depth T.atlas q + 1) :
    ∃ h : Stratum T.atlas 0 ≃ₜ Stratum S.atlas 1, ∀ q, (h q).val = q.val.1 := by
  let f (q : Stratum T.atlas 0) : Stratum S.atlas 1 :=
    ⟨q.val.1, by rw [hdepth, q.property]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨p, g⟩, hp⟩ ⟨⟨q, k⟩, hq⟩ he
      have hpq : p = q := congrArg Subtype.val he
      subst q
      have heq : Nat.card (LocalFaceGerm S p) = 1 := (face_fiber_card p).trans (f ⟨⟨p,g⟩, hp⟩).property
      let := (Nat.card_eq_one_iff_unique.mp heq).1
      have hgk : g = k := Subsingleton.elim _ _
      subst k
      rfl
    · intro p
      have heq := (face_fiber_card (S := S) p.val).trans p.property
      obtain ⟨g⟩ := (Nat.card_eq_one_iff_unique.mp heq).2
      let q : ResolvedFaceSpace S := ⟨p.val, g⟩
      have hq : depth T.atlas q = 0 := by
        have he : depth T.atlas q + 1 = 1 := (hdepth q).symm.trans p.property
        omega
      exact ⟨⟨q,hq⟩, Subtype.ext rfl⟩
  let E := Equiv.ofBijective f hf
  have hE (q : Stratum T.atlas 0) : (E q).val = q.val.1 := rfl
  have hg (p : Stratum S.atlas 1) : (E.symm p).val.1 = p.val := by
    rw [← hE, E.apply_symm_apply]
  have hcont : Continuous E := by
    apply Continuous.subtype_mk
    exact (SmoothManifolds.Corners.face_projection_continuous S).comp continuous_subtype_val
  have hinv : Continuous (fun p => (E.symm p).val) := by
    change @Continuous _ _ _ (TopologicalSpace.generateFrom _) _
    rw [continuous_generateFrom_iff]
    rintro _ ⟨c, hc, i, hi, U, hU, rfl⟩
    have heq :
        (fun p : Stratum S.atlas 1 => (E.symm p).val) ⁻¹' faceSheet S c i U =
          Subtype.val ⁻¹' (U ∩ (c.2.source ∩ c.2 ⁻¹' {x |
            ∀ j : Fin (n+1), j.val < c.1.val → j ≠ i → 0 < x.val j})) := by
      ext p
      have hd : depth S.atlas (E.symm p).val.1 = 1 := (congrArg (depth S.atlas) (hg p)).trans p.property
      exact (sheet_at_depth_one (E.symm p).val hd c hc i hi U).trans (by rw [hg]; rfl)
    have hopen : IsOpen {x : Orthant (n+1) c.1 |
        ∀ j : Fin (n+1), j.val < c.1.val → j ≠ i → 0 < x.val j} := by
      let J := {j : Fin (n+1) // j.val < c.1.val ∧ j ≠ i}
      have hJ : {x : Orthant (n+1) c.1 | ∀ j : Fin (n+1), j.val < c.1.val → j ≠ i → 0 < x.val j} =
          ⋂ j : J, {x | 0 < x.val j.val} := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h j => h j.val j.property.1 j.property.2,
          fun h j hj hne => h ⟨j, hj, hne⟩⟩
      rw [hJ]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const ((continuous_apply j.val).comp continuous_subtype_val)
    rw [heq]
    exact (hU.inter (c.2.continuousOn.isOpen_inter_preimage c.2.open_source hopen)).preimage
      continuous_subtype_val
  exact ⟨⟨E, hcont, hinv.subtype_mk _⟩, hE⟩

theorem depth_one_identification : depth_one_identificationType.{u} := by
  intro n M _ S T hT
  refine ⟨depth_succ hT, ?_⟩
  obtain ⟨h, hh⟩ := depth_one_homeomorph (depth_succ hT)
  refine ⟨h, hh, ?_⟩
  rintro a ⟨q₀, hq₀⟩
  let p := h q₀
  have hp : p.val ∈ a.base.2.source := by
    change (h q₀).val ∈ a.base.2.source
    rw [hh]
    exact (face_point a hq₀).1
  have hi : activeCoordinates (a.base.2 p.val) = {a.normal} := by
    apply active_singleton ((depth_at S a.base_mem hp).symm.trans p.property) a.constrained
    change (a.base.2 (h q₀).val).val a.normal = 0
    rw [hh]
    exact (face_point a hq₀).2.1
  let e : Fin n ≃ {j : Fin (n+1) // j ∉ activeCoordinates (a.base.2 p.val)} :=
    Equiv.ofBijective
      (fun k => ⟨a.normal.succAbove k, by simp [hi]⟩)
      ⟨fun _ _ he => Fin.succAbove_right_injective (congrArg Subtype.val he), by
        intro ⟨j, hj⟩
        rw [hi, Finset.mem_singleton] at hj
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
        exact ⟨k, Subtype.ext hk⟩⟩
  have he (k : Fin n) : (e k).val = a.normal.succAbove k := rfl
  obtain ⟨d, hd0, hds, _, hdc⟩ :=
    Geo06.CornerDepth.exists_stratumChart (r := ⊤) le_top S.maximal.1 a.base_mem p hp e
  have hsource : d.2.source = {p | (h.symm p).val ∈ a.sheet.2.source} := by
    rw [hds]
    ext z
    have hz : (h.symm z).val.1 = z.val := by rw [← hh, h.apply_symm_apply]
    have hdz := (congrArg (depth S.atlas) hz).trans z.property
    simp only [mem_ofPred_eq, a.source]
    rw [sheet_at_depth_one (h.symm z).val hdz a.base a.base_mem a.normal a.constrained univ, hz]
    simp only [mem_univ, true_and, inactivePositive, hi, Finset.mem_singleton]
  refine ⟨d, ⟨hd0, a.base, p, a.base_mem, hp, e, hds, hdc⟩, hsource, ?_⟩
  intro q hq
  have hdq : h q ∈ d.2.source := by
    rw [hsource]
    simpa only [mem_ofPred_eq, h.symm_apply_apply] using hq
  funext k
  rw [hdc (h q) hdq k, hh, he, a.coordinates q.val hq]
  rfl


private theorem derivative_on_face (a : FaceCoordinates S T)
    (q : ResolvedFaceSpace S) (hq : q ∈ a.sheet.2.source) :
    coordinateDerivativeValue (faceProjection S) a.sheet a.base q =
      (faceInsertion a.normal).toContinuousLinearMap := by
  let L := (faceInsertion a.normal).toContinuousLinearMap
  have hd : mapDomain (faceProjection S) a.sheet a.base = a.sheet.2.target := by
    ext x
    exact ⟨fun h => h.1, fun hx => ⟨hx, (face_point a (a.sheet.2.map_target hx)).1⟩⟩
  unfold coordinateDerivativeValue
  have hs : IsOpen (mapDomain (faceProjection S) a.sheet a.base) := hd ▸ a.sheet.2.open_target
  have hx : a.sheet.2 q ∈ mapDomain (faceProjection S) a.sheet a.base :=
    hd ▸ a.sheet.2.map_source hq
  rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv hs hx isOpen_univ (mem_univ _)
    L.differentiableAt]
  · exact L.fderiv
  · intro y hy _
    have hy' : y ∈ a.sheet.2.target := hd ▸ hy
    have hs' := restore_coordinate a (a.sheet.2.map_target hy')
    rw [a.sheet.2.right_inv hy'] at hs'
    exact hs'

private theorem pullback_is_face_restriction (ω : Form S n) (β : Form T n)
    (hβ : IsPullback (faceProjection S) ω β) :
    IsFaceRestriction ω β := by
  intro c hc i hi e he hek hes hec q hq hp v
  let a : FaceCoordinates S T := ⟨c, hc, i, hi, e, he, hek, hes, hec⟩
  have hd := derivative_on_face a q hq
  change coordinateDerivativeValue (faceProjection S) e c q =
    (faceInsertion i).toContinuousLinearMap at hd
  rw [hβ e he c hc ⟨q, hq⟩ hp, hd]
  rfl

theorem stokes : stokesType.{u} := by
  intro n M _ S o ω hω hcompact
  obtain ⟨T, b, hb⟩ := SmoothManifolds.CornerFaceOrientations.resolved_orientation o
  obtain ⟨η, β, hη, hηsupp, hβ, hβsupp, hStokes⟩ :=
    SmoothManifolds.CornerStokesResults.stokes S o T b hb
      (integralValue o) (integralValue b) (Geo06.CornerIntegration.integral_spec o)
      (Geo06.CornerIntegration.integral_spec b) ω hω hcompact
  have hf := SmoothManifolds.Corners.face_projection_smooth S T hb.1
  obtain ⟨β', _, hβ', _, _⟩ :=
    Geo06.CornerExteriorDerivative.boundary_restriction hb.1 ω η.form hω hη
  have hrestrict := pullback_is_face_restriction ω β' hβ'
  have hpullback : IsPullback (faceProjection S) ω β.form := by
    intro e he c hc p hp
    rw [faceRestriction_field_unique S T hb.1 ω β.form β' hβ hrestrict e he p]
    exact hβ' e he c hc p hp
  obtain ⟨γ, hγ, hstratum⟩ := depth_one_integral o b hb ω β hβ
  exact ⟨T, b, hb, hf, η, β, γ, hη, hηsupp, hpullback, hβ, hβsupp, hStokes, hγ, hstratum⟩

end Geo06.CornerStokes
