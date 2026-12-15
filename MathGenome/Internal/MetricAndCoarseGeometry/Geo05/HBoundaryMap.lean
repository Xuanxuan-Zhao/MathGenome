import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HImageRay
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSequenceSurjection
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlimTripod
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HProductTripod
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HBoundaryMap

/-! The boundary map induced by a quasi-isometric embedding. -/

namespace Geo05

open Metric Set
open BoundaryMapSpec (IsBoundaryMap IsRayRebase)

universe u v

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

private theorem finiteHausdorff_trans {s t r : Set X}
    (hst : hausdorffEDist s t < ⊤) (htr : hausdorffEDist t r < ⊤) :
    hausdorffEDist s r < ⊤ :=
  hausdorffEDist_triangle.trans_lt (ENNReal.add_lt_top.2 ⟨hst, htr⟩)

private theorem finiteHausdorff_symm {s t : Set X} (h : hausdorffEDist s t < ⊤) :
    hausdorffEDist t s < ⊤ :=
  (hausdorffEDist_comm (s := s) (t := t)) ▸ h

private theorem finiteHausdorff_iff {s t : Set X} :
    hausdorffEDist s t < ⊤ ↔ ∃ R : ℝ, 0 ≤ R ∧
      (∀ x ∈ s, ∃ y ∈ t, dist x y ≤ R) ∧ (∀ y ∈ t, ∃ x ∈ s, dist y x ≤ R) := by
  constructor
  · intro h
    have common {A B : Set X} (hAB : hausdorffEDist A B < ⊤) :
        ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ (hausdorffEDist A B).toReal + 1 := by
      have hR : hausdorffEDist A B < ENNReal.ofReal ((hausdorffEDist A B).toReal + 1) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
          ENNReal.ofReal_toReal hAB.ne, ENNReal.ofReal_one]
        exact ENNReal.lt_add_right hAB.ne one_ne_zero
      intro x hx
      obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt hx hR
      exact ⟨y, hy, (edist_lt_ofReal.mp hxy).le⟩
    refine ⟨_, add_nonneg ENNReal.toReal_nonneg zero_le_one, common h, ?_⟩
    simpa only [hausdorffEDist_comm (s := t) (t := s)] using common (finiteHausdorff_symm h)
  · rintro ⟨R, hR, hst, hts⟩
    refine (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal R) ?_ ?_).trans_lt
      ENNReal.ofReal_lt_top
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hst x hx
      exact ⟨y, hy, (edist_le_ofReal hR).2 hxy⟩
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := hts y hy
      exact ⟨x, hx, (edist_le_ofReal hR).2 hyx⟩

/-- The affine upper and lower controls preserve and reflect finite Hausdorff distance. -/
theorem hausdorffEDist_image_lt_top_iff : BoundaryMapSpec.hausdorffEDist_image_lt_top_iff.{u, v} := by
  intro X Y _ _ f hf s t
  obtain ⟨lam, ε, hlam, hε, hcontrol⟩ := hf
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  rw [finiteHausdorff_iff, finiteHausdorff_iff]
  constructor
  · rintro ⟨R, hR, hst, hts⟩
    have transfer {A B : Set X} (h : ∀ x ∈ f '' A, ∃ y ∈ f '' B, dist x y ≤ R) :
        ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ lam * (R + ε) := by
      intro a ha
      obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ := h (f a) (mem_image_of_mem f ha)
      refine ⟨b, hb, ?_⟩
      calc
        dist a b = lam * (lam⁻¹ * dist a b) := by
          rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
        _ ≤ lam * (R + ε) := by
          apply mul_le_mul_of_nonneg_left _ hlam_pos.le
          linarith only [(hcontrol a b).1, hab]
    exact ⟨_, mul_nonneg hlam_pos.le (add_nonneg hR hε), transfer hst, transfer hts⟩
  · rintro ⟨R, hR, hst, hts⟩
    have transfer {A B : Set X} (h : ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ R) :
        ∀ x ∈ f '' A, ∃ y ∈ f '' B, dist x y ≤ lam * R + ε := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := h a ha
      exact ⟨f b, mem_image_of_mem f hb,
        (hcontrol a b).2.trans (add_le_add (mul_le_mul_of_nonneg_left hab hlam_pos.le) le_rfl)⟩
    exact ⟨_, add_nonneg (mul_nonneg hlam_pos.le hR) hε, transfer hst, transfer hts⟩

private theorem rayBoundary_rep {o : X} (x : RayBoundary o) :
    ∃ a : GeodesicRay o, RayBoundary.ofRay a = x :=
  Quotient.exists_rep (s := raySetoid o) x

/-- The canonical change of origin is the transport of the sequence boundary equivalence. -/
theorem rayBoundary_rebase : BoundaryMapSpec.rayBoundary_rebase.{u} := by
  classical
  intro X _ _ hyp o o'
  obtain ⟨hgeo, δ, hδ⟩ := hyp
  have htripod := uniformTripodFiberBound_of_uniformlySlim hgeo δ hδ
  have hprod := productInequality_of_uniformTripodFiberBound hgeo htripod
  let E (p : X) : RayBoundary p ≃ SequenceBoundary p :=
    Equiv.ofBijective _ (RayBoundary.toSequenceBoundary_bijective hgeo (hprod p))
  let e := ((E o).trans (SequenceBoundary.changeOrigin o o')).trans (E o').symm
  have he : IsRayRebase e := by
    intro a b
    change (E o').symm (SequenceBoundary.changeOrigin o o' ((E o) (RayBoundary.ofRay a))) =
      RayBoundary.ofRay b ↔ _
    rw [Equiv.symm_apply_eq]
    change SequenceBoundary.ofSequence (rayGromovSequence o' a) =
      SequenceBoundary.ofSequence (rayGromovSequence o' b) ↔ _
    rw [SequenceBoundary.ofSequence_eq_iff (hprod o')]
    change MixedProductsDiverge o' (raySamples a) (raySamples b) ↔ _
    rw [← mixedProductsDiverge_basepoint_iff o o']
    exact raySamples_mixedProductsDiverge_iff (hprod o) a b
  refine ⟨e, he, ?_⟩
  intro e' he'
  ext x
  obtain ⟨a, rfl⟩ := rayBoundary_rep x
  obtain ⟨b, hb⟩ := rayBoundary_rep (e (RayBoundary.ofRay a))
  exact ((he' a b).2 ((he a b).1 hb.symm)).trans hb

private theorem finiteHausdorff_range_comp_iff {A B : Type*}
    {a : A → X} {b : B → X} {f : X → Y} (hf : IsQuasiIsometricEmbedding f) :
    hausdorffEDist (range (f ∘ a)) (range (f ∘ b)) < ⊤ ↔
      hausdorffEDist (range a) (range b) < ⊤ := by
  simpa only [range_comp] using hausdorffEDist_image_lt_top_iff hf (range a) (range b)

/-- A ray representative of the image exists for each source ray and target origin. -/
private theorem image_ray_at {o : X} {p : Y} [ProperSpace Y] (hY : Hyperbolic Y)
    {f : X → Y} (hf : IsQuasiIsometricEmbedding f) (a : GeodesicRay o) :
    ∃ b : GeodesicRay p, hausdorffEDist (range (f ∘ a.val)) (range b.val) < ⊤ := by
  obtain ⟨lam, ε, h⟩ := hf
  obtain ⟨hgeo, δ, hδ⟩ := hY
  obtain ⟨R, _, hR⟩ := image_ray.{u, v} δ lam ε hδ.1 h.1 h.2.1
  obtain ⟨b₀, _, _, hb₀⟩ := hR hgeo hδ f h a
  obtain ⟨e, he, _⟩ := rayBoundary_rebase (show Hyperbolic Y from ⟨hgeo, δ, hδ⟩) (f o) p
  obtain ⟨b, hb⟩ := rayBoundary_rep (e (RayBoundary.ofRay b₀))
  exact ⟨b, finiteHausdorff_trans (hb₀.trans_lt ENNReal.ofReal_lt_top) ((he b₀ b).1 hb.symm)⟩

/-- The induced map is uniquely determined by finite Hausdorff distance of ray images. -/
theorem boundaryMap_existsUnique : BoundaryMapSpec.boundaryMap_existsUnique.{u, v} := by
  classical
  intro X Y _ _ _ _ _ hY f hf o p
  let b (a : GeodesicRay o) : GeodesicRay p := Classical.choose (image_ray_at hY hf a)
  have hb (a : GeodesicRay o) :
      hausdorffEDist (range (f ∘ a.val)) (range (b a).val) < ⊤ :=
    Classical.choose_spec (image_ray_at hY hf a)
  let F : RayBoundary o → RayBoundary p :=
    Quotient.lift (fun a => RayBoundary.ofRay (b a)) (fun a a' haa' => by
      apply (RayBoundary.ofRay_eq_iff _ _).2
      exact finiteHausdorff_trans (finiteHausdorff_symm (hb a))
        (finiteHausdorff_trans ((finiteHausdorff_range_comp_iff hf).2 haa') (hb a')))
  have hF : IsBoundaryMap f F := by
    intro a c
    change RayBoundary.ofRay (b a) = RayBoundary.ofRay c ↔ _
    rw [RayBoundary.ofRay_eq_iff]
    exact ⟨finiteHausdorff_trans (hb a), finiteHausdorff_trans (finiteHausdorff_symm (hb a))⟩
  refine ⟨F, hF, ?_⟩
  intro F' hF'
  funext x
  obtain ⟨a, rfl⟩ := rayBoundary_rep x
  exact (hF' a (b a)).2 (hb a)

/-- Finite Hausdorff distance of image rays is reflected in the source. -/
theorem boundaryMap_injective : BoundaryMapSpec.boundaryMap_injective.{u, v} := by
  intro X Y _ _ f hf o p F hF x x' hxx'
  obtain ⟨a, rfl⟩ := rayBoundary_rep x
  obtain ⟨a', rfl⟩ := rayBoundary_rep x'
  obtain ⟨b, hb⟩ := rayBoundary_rep (F (RayBoundary.ofRay a'))
  apply (RayBoundary.ofRay_eq_iff a a').2
  apply (finiteHausdorff_range_comp_iff hf).1
  exact finiteHausdorff_trans ((hF a b).1 (hxx'.trans hb.symm))
    (finiteHausdorff_symm ((hF a' b).1 hb.symm))

/-- The induced map commutes with the canonical changes of either origin. -/
theorem boundaryMap_rebase : BoundaryMapSpec.boundaryMap_rebase.{u, v} := by
  intro X Y _ _ f o o' p p' F F' e e' hf hF hF' he he'
  funext x
  obtain ⟨a, rfl⟩ := rayBoundary_rep x
  obtain ⟨a', ha'⟩ := rayBoundary_rep (e (RayBoundary.ofRay a))
  obtain ⟨b, hb⟩ := rayBoundary_rep (F (RayBoundary.ofRay a))
  obtain ⟨b', hb'⟩ := rayBoundary_rep (e' (RayBoundary.ofRay b))
  have haa' := (he a a').1 ha'.symm
  have hbb' := (he' b b').1 hb'.symm
  have hab' := finiteHausdorff_trans ((hF a b).1 hb.symm) hbb'
  have ha'b' := finiteHausdorff_trans ((finiteHausdorff_range_comp_iff hf).2
    (finiteHausdorff_symm haa')) hab'
  change e' (F (RayBoundary.ofRay a)) = F' (e (RayBoundary.ofRay a))
  rw [← ha', ← hb, ← hb']
  exact ((hF' a' b').2 ha'b').symm

end Geo05
