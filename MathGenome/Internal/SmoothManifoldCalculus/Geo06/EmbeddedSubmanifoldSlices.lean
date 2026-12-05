import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EmbeddedSubmanifoldSlices
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryImmersionNormalForm
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SliceStructures
import Mathlib.Topology.LocallyClosed

namespace Geo06.EmbeddedSubmanifoldSlices

open _root_.SmoothManifolds (ModelKind chartContDiffAt_of_compatible
  contDiffCompatible_of_germs manifoldContDiffAt_iff_oneChart manifoldContDiff_of_le
  mem_modelFace_iff_not_mem_interior contDiffCompatible_symm)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.SliceData
  _root_.SmoothManifolds.FiniteRegularityData
open _root_.SmoothManifolds.SliceStructures (euclideanModelChart
  euclideanModelChart_val euclideanModelChart_source sliceProjection_embedding
  contDiff_sliceProjection contDiff_sliceEmbedding embedding_projection_of_mem
  localize_embedding_slice isEmbedding_of_range_homeomorph)
open Specs.Geo06.EmbeddedSubmanifoldSlices
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)
open Specs.Geo06.InteriorConstantRank (CompatibleCoordinates)
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddingValue IsContDiffEmbeddedInclusionValue
  IsImmersionAtValue IsSubmersionValue)
open Set Filter
open scoped Topology ContDiff

universe u v

abbrev CompatibleChart : CompatibleChartType.{u} := @CompatibleChartValue
abbrev HasSliceCharts : HasSliceChartsType.{u} := @HasSliceChartsValue
noncomputable abbrev euclideanAtlas : euclideanAtlasType := euclideanAtlasValue
abbrev normalCoordinates : normalCoordinatesType := @normalCoordinatesValue

private theorem atlas_mono {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {r q : ℕ∞} {A : Set (ModelChart n a M)}
    (hA : IsContDiffAtlas r A) (hqr : q ≤ r) : IsContDiffAtlas q A := by
  have lower {f : ModelSpace n a → ModelSpace n a} {s : Set (ModelSpace n a)}
      (h : ContDiffOnModel r f s) : ContDiffOnModel q f s := by
    intro x hx
    obtain ⟨U, hU, hxU, g, hg, heq⟩ := h x hx
    exact ⟨U, hU, hxU, g, hg.of_le (by exact_mod_cast hqr), heq⟩
  exact ⟨hA.1, fun e he d hd => ⟨lower (hA.2 e he d hd).1, lower (hA.2 e he d hd).2⟩⟩

private theorem interior_of_empty_boundary {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} (hA : IsContDiffAtlas r A)
    (hempty : mixedIntrinsicBoundaryValue (asMixed A) = ∅) (p : M) :
    p ∈ mixedManifoldInteriorValue (asMixed A) := by
  obtain ⟨e, he, hp⟩ := hA.1 p
  refine ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hp, ?_⟩
  by_contra h
  have hb : p ∈ mixedIntrinsicBoundaryValue (asMixed A) :=
    ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hp, (mem_modelFace_iff_not_mem_interior (e p)).mpr h⟩
  rw [hempty] at hb
  exact hb

private theorem interior_or_boundary {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} (hA : IsContDiffAtlas r A)
    (p : M) : p ∈ mixedManifoldInteriorValue (asMixed A) ∨
      p ∈ mixedIntrinsicBoundaryValue (asMixed A) := by
  obtain ⟨e, he, hp⟩ := hA.1 p
  by_cases hi : (e p).val ∈ interior (modelSet n a)
  · exact Or.inl ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hp, hi⟩
  · exact Or.inr ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hp,
      (mem_modelFace_iff_not_mem_interior (e p)).mpr hi⟩

private theorem compatible_original {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} (hA : IsContDiffAtlas r A)
    {c : ModelChart n a M} (hc : c ∈ A) : CompatibleChart r A c := by
  intro e he x hx hxe
  exact ⟨chartContDiffAt_of_compatible (hA.2 c hc e he) hx hxe,
    chartContDiffAt_of_compatible (hA.2 e he c hc) hxe hx⟩

private theorem compatible_change {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} (hA : IsContDiffAtlas r A)
    {e : ModelChart n a M} (he : e ∈ A) (c : ModelChart n .euclidean M)
    (h : OpenPartialHomeomorph (Euclidean n) (Euclidean n))
    (hforward : ContDiffOn ℝ r h h.source) (hback : ContDiffOn ℝ r h.symm h.target)
    (hsource : c.source ⊆ e.source)
    (hform : ∀ y ∈ c.source, (e y).val ∈ h.source ∧ (c y).val = h (e y).val) :
    CompatibleChart r A c := by
  intro d hd x hx hxd
  have hxe := hsource hx
  have hec : ChartContDiffAt r e c id x := by
    refine ⟨h.source, h.open_source, (hform x hx).1, h, hforward, ?_⟩
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact (hform y hy).2.symm
  have hce : ChartContDiffAt r c e id x := by
    refine ⟨h.target, h.open_target, ?_, h.symm, hback, ?_⟩
    · change (c x).val ∈ h.target
      rw [(hform x hx).2]
      exact h.map_source (hform x hx).1
    · filter_upwards [c.open_source.mem_nhds hx] with y hy
      rw [(hform y hy).2, h.left_inv (hform y hy).1]
      rfl
  exact ⟨_root_.SmoothManifolds.LocalCoordinateExtension.comp (chartContDiffAt_of_compatible (hA.2 e he d hd) hxe hxd) hce,
    _root_.SmoothManifolds.LocalCoordinateExtension.comp hec (chartContDiffAt_of_compatible (hA.2 d hd e he) hxd hxe)⟩

private theorem compatible_euclidean_coordinates {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} (hA : IsContDiffAtlas r A)
    {e : ModelChart n a M} (he : e ∈ A) {c : OpenPartialHomeomorph M
      (Specs.Geo06.InteriorConstantRank.E n)}
    (hc : CompatibleCoordinates r e c) :
    CompatibleChart r A (euclideanModelChart
      (c.transHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph)) := by
  let L := (EuclideanSpace.equiv (Fin n) ℝ)
  let J : Specs.Geo06.InteriorConstantRank.E n ≃L[ℝ] Euclidean n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
  obtain ⟨h, hf, hg, hsub, hform, _, _⟩ := hc
  apply compatible_change hA he _ (h.transHomeomorph L.toHomeomorph)
  · exact J.contDiff.comp_contDiffOn hf
  · exact hg.comp J.symm.contDiff.contDiffOn (fun _ hz => hz)
  · exact fun _ hx => (hsub hx).1
  · exact fun y hy => ⟨(hform y hy).1, congrArg L (hform y hy).2⟩

private theorem compatible_restrOpen {n : ℕ} {a q : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} {c : ModelChart n q M}
    (hc : CompatibleChart r A c) (U : Set M) (hU : IsOpen U) :
    CompatibleChart r A (c.restrOpen U hU) :=
  fun e he p hp hpe => hc e he p hp.1 hpe

private theorem interior_inclusion_coordinates {k n : ℕ} {a b : ModelKind}
    {P : Type u} {M : Type v} [TopologicalSpace P] [TopologicalSpace M] {r : ℕ∞}
    (hr : 1 ≤ r) {A : Set (ModelChart k a P)} {B : Set (ModelChart n b M)}
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    {f : P → M} (hf : ManifoldContDiff r A B f) (p : P)
    (hi : IsImmersionAtValue A B f p)
    (hp : p ∈ mixedManifoldInteriorValue (asMixed A))
    (hfp : f p ∈ mixedManifoldInteriorValue (asMixed B)) :
    ∃ (_hkn : k ≤ n) (c : ModelChart k .euclidean P) (d : ModelChart n .euclidean M),
      CompatibleChart r A c ∧ CompatibleChart r B d ∧ p ∈ c.source ∧
      ∀ x ∈ c.source, f x ∈ d.source ∧ (d (f x)).val = sliceEmbedding k n (c x).val := by
  obtain ⟨hkn, ⟨e, he, d, hd, c, t, hc, ht, hpc, _, _, _, hmaps, hform⟩, _⟩ :=
    Geo06.InteriorConstantRank.interior_immersion r hr hA hB f hf p hp hfp hi
  let c' := euclideanModelChart
    (c.transHomeomorph (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph)
  let t' := euclideanModelChart
    (t.transHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph)
  refine ⟨hkn, c', t', compatible_euclidean_coordinates hA he hc,
    compatible_euclidean_coordinates hB hd ht, hpc, fun x hx => ⟨hmaps hx, ?_⟩⟩
  have h := hform (c x) (c.map_source hx)
  rw [c.left_inv hx] at h
  have hh := congrArg (EuclideanSpace.equiv (Fin n) ℝ) h
  rw [show (t' (f x)).val = EuclideanSpace.equiv (Fin n) ℝ (t (f x)) from rfl, hh]
  funext j
  simp [Specs.Geo06.InteriorConstantRank.normalProjection,
    Specs.D04.C04.ConstantRank.normalProjection, sliceEmbedding, c']

private theorem asMixed_atlas {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} (hA : IsContDiffAtlas r A) :
    Specs.Geo06.SmoothAtlases.IsMixedContDiffAtlas r (asMixed A) := by
  constructor
  · intro p
    obtain ⟨e, he, hp⟩ := hA.1 p
    exact ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hp⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    obtain ⟨hforward, hback⟩ := hA.2 e he d hd
    constructor
    · intro x
      obtain ⟨U, hU, hx, g, hg, heq⟩ := hforward x.val x.property
      exact ⟨U, hU, hx, g, hg, fun y hy => heq y.val y.property hy⟩
    · intro x
      obtain ⟨U, hU, hx, g, hg, heq⟩ := hback x.val x.property
      exact ⟨U, hU, hx, g, hg, fun y hy => heq y.val y.property hy⟩

private theorem boundary_inclusion_coordinates {k n : ℕ} {a b : ModelKind}
    {P : Type u} {M : Type v} [TopologicalSpace P] [TopologicalSpace M] {r : ℕ∞}
    (hr : 1 ≤ r) {A : Set (ModelChart k a P)} {B : Set (ModelChart n b M)}
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    {f : P → M} (hf : ManifoldContDiff r A B f) (p : P)
    (hi : IsImmersionAtValue A B f p)
    (hp : p ∈ mixedIntrinsicBoundaryValue (asMixed A))
    (hfp : f p ∈ mixedManifoldInteriorValue (asMixed B)) :
    ∃ (_hkn : k ≤ n) (c : ModelChart k a P) (d : ModelChart n .euclidean M),
      a = .halfSpace ∧ 0 < k ∧ CompatibleChart r A c ∧ CompatibleChart r B d ∧
      p ∈ c.source ∧ (c p).val ∈ halfSpaceFace k ∧
      ∀ x ∈ c.source, f x ∈ d.source ∧ (d (f x)).val = sliceEmbedding k n (c x).val := by
  obtain ⟨_, ⟨e, he, rfl⟩, hpe, hface⟩ := hp
  obtain ⟨_, ⟨j, hj, rfl⟩, hfpj, hjint⟩ := hfp
  have hf1 := manifoldContDiff_of_le r 1 A B f hr hf
  have hinj := (Geo06.ManifoldMapClasses.chart_invariants (atlas_mono hA hr)
    (atlas_mono hB hr) f p (hf1 p) e j he hj hpe hfpj).2.1.mp hi
  have hfm : ∀ x, Specs.Geo06.ManifoldMaps.mixedManifoldContDiffAtValue r
      (asMixed A) (asMixed B) f x := by
    intro x
    refine ⟨(hf x).1, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hx hfx
    exact (hf x).2 c hc d hd hx hfx
  obtain ⟨hkn, hk, ha, Hform⟩ :=
    Geo06.BoundaryImmersionNormalForm.mixed_boundary_immersion r hr
      (asMixed_atlas hA) (asMixed_atlas hB) f hfm p ⟨a, e⟩ ⟨b, j⟩
      ⟨e, he, rfl⟩ ⟨j, hj, rfl⟩ hpe hfpj hface hjint hinj
  change a = .halfSpace at ha
  subst a
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left] at Hform
  obtain ⟨d, _, hsub, h, hhs, hhi, hform, _, V, hV, hpV, _, hVform⟩ := Hform
  let L := _root_.SmoothManifolds.appendCoordinates k l
  let c := e.restrOpen V hV
  let t := euclideanModelChart (d.transHomeomorph L.toHomeomorph)
  have htc : CompatibleChart r B t := by
    apply compatible_change hB hj t (h.transHomeomorph L.toHomeomorph)
    · exact L.contDiff.comp_contDiffOn hhs
    · exact hhi.comp L.symm.contDiff.contDiffOn (fun _ hz => hz)
    · exact fun _ hz => (hsub hz).1
    · intro y hy
      have hh := hform y hy
      exact ⟨hh.1, congrArg L hh.2⟩
  refine ⟨hkn, c, t, rfl, hk, compatible_restrOpen (compatible_original hA he) _ _, htc,
    ⟨hpe, hpV⟩, hface, ?_⟩
  intro x hx
  obtain ⟨hxd, hxdval⟩ := hVform x hx.2
  refine ⟨hxd, ?_⟩
  change L (d (f x)) = sliceEmbedding k (k + l) (e x).val
  rw [hxdval]
  exact _root_.SmoothManifolds.SliceStructures.appendCoordinates_zero k l (e x).val

theorem interior_slice : interior_sliceType.{u,v} := by
  intro k n a b P M _ _ r hr A B hA hB hboundary f hf p hp
  obtain ⟨hkn, c, d, _, hd, hpc, hform⟩ :=
    interior_inclusion_coordinates hr hA hB hf.2 p (hf.1.1 p) hp
      (interior_of_empty_boundary hB hboundary (f p))
  obtain ⟨U, hU, hsrc, hs⟩ := localize_embedding_slice f
    (isEmbedding_of_range_homeomorph hf.1.2.2) c d p hpc hkn
    (fun h => ModelKind.noConfusion h) (fun x hx => (hform x hx).1)
    (fun x hx => (hform x hx).2)
  exact ⟨d.restrOpen U hU, compatible_restrOpen hd U hU, hsrc, hs⟩

theorem boundary_slice : boundary_sliceType.{u,v} := by
  intro k n a b P M _ _ r hr A B hA hB hboundary f hf p hp
  obtain ⟨hkn, c, d, ha, hk, _, hd, hpc, hface, hform⟩ :=
    boundary_inclusion_coordinates hr hA hB hf.2 p (hf.1.1 p) hp
      (interior_of_empty_boundary hB hboundary (f p))
  subst a
  obtain ⟨U, hU, hsrc, hs⟩ := localize_embedding_slice f
    (isEmbedding_of_range_homeomorph hf.1.2.2) c d p hpc hkn
    (fun _ => hk) (fun x hx => (hform x hx).1) (fun x hx => (hform x hx).2)
  refine ⟨d.restrOpen U hU, compatible_restrOpen hd U hU, hsrc, hs, hkn, ?_⟩
  change sliceProjection hkn (d (f p)).val ∈ halfSpaceFace k
  rwa [(hform p hpc).2, sliceProjection_embedding]

theorem circle_boundary_distinction : circle_boundary_distinctionType := by
  refine ⟨_root_.SmoothManifolds.SliceStructures.circle_boundary_distinction, ?_⟩
  exact NormedSpace.sphere_nonempty.mpr (by norm_num : (0 : ℝ) ≤ 1)

private theorem compatible_transition {n : ℕ} {a q q' : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} (hA : IsAtlas A)
    {c : ModelChart n q M} {d : ModelChart n q' M}
    (hc : CompatibleChart r A c) (hd : CompatibleChart r A d)
    {p : M} (hp : p ∈ c.source) (hp' : p ∈ d.source) : ChartContDiffAt r c d id p := by
  obtain ⟨e, he, hpe⟩ := hA p
  exact _root_.SmoothManifolds.LocalCoordinateExtension.comp (hd e he p hp' hpe).2 (hc e he p hp hpe).1

open _root_.SmoothManifolds.SliceStructures
  (restrictedSliceChart restrictedSliceChart_isSliceRestriction restrictedSliceChart_inclusion
   restrictedSliceChart_projection model_refinement RefinesChart)

section Converse

variable {k n : ℕ} {a b q q' : ModelKind} {M : Type u} [TopologicalSpace M]
  {r : ℕ∞} {B : Set (ModelChart n b M)} {s : Set M}

private theorem projected_transition (hB : IsAtlas B)
    {d d' : ModelChart n .euclidean M}
    (hd : CompatibleChart r B d) (hd' : CompatibleChart r B d')
    (hs : IsSliceChart s k q d) (hs' : IsSliceChart s k q' d')
    (hne : Nonempty {p : s // p.val ∈ d.source})
    (hne' : Nonempty {p : s // p.val ∈ d'.source})
    (p : s) (hp : p.val ∈ d.source) (hp' : p.val ∈ d'.source) :
    ChartContDiffAt r (restrictedSliceChart d hs hne)
      (restrictedSliceChart d' hs' hne') id p := by
  have hmid : LocalCoordinateExtension r (fun y : s => (d y.val).val)
      (fun y => (d' y.val).val) p :=
    _root_.SmoothManifolds.LocalCoordinateExtension.precomp (compatible_transition hB hd hd' hp hp') continuous_subtype_val.continuousAt rfl
  exact _root_.SmoothManifolds.LocalCoordinateExtension.comp
    (_root_.SmoothManifolds.LocalCoordinateExtension.of_le (restrictedSliceChart_projection d' hs' hne' p hp') le_top)
    (_root_.SmoothManifolds.LocalCoordinateExtension.comp hmid (_root_.SmoothManifolds.LocalCoordinateExtension.of_le (restrictedSliceChart_inclusion d hs hne p hp) le_top))

private def sliceAtlas (r : ℕ∞) (B : Set (ModelChart n b M)) (s : Set M) :
    Set (ModelChart k a s) :=
  {c | ∃ (q : ModelKind), (q = .euclidean ∨ q = a) ∧
    ∃ (d : ModelChart n .euclidean M), CompatibleChart r B d ∧
    ∃ (hs : IsSliceChart s k q d) (hne : Nonempty {p : s // p.val ∈ d.source}),
      RefinesChart c (restrictedSliceChart d hs hne)}

private theorem sliceAtlas_isContDiffAtlas (hB : IsAtlas B)
    (hs : HasSliceCharts (k := k) (a := a) r B s) :
    IsContDiffAtlas r (sliceAtlas r B s : Set (ModelChart k a s)) := by
  constructor
  · intro p
    obtain ⟨q, d, hq, hd, hp, hs'⟩ := hs p.val p.property
    let hne : Nonempty {x : s // x.val ∈ d.source} := ⟨⟨p, hp⟩⟩
    obtain ⟨c, hc, href⟩ := model_refinement (restrictedSliceChart d hs' hne) hq p hp
    exact ⟨c, ⟨q, hq, d, hd, hs', hne, href⟩, hc⟩
  · have step (c c' : ModelChart k a s) (hc : c ∈ sliceAtlas r B s)
        (hc' : c' ∈ sliceAtlas r B s) (p : s) (hp : p ∈ c.source) (hp' : p ∈ c'.source) :
        ChartContDiffAt r c c' id p := by
      obtain ⟨q, _, d, hd, hs, hne, href⟩ := hc
      obtain ⟨q', _, d', hd', hs', hne', href'⟩ := hc'
      have h := href p hp
      have h' := href' p hp'
      exact _root_.SmoothManifolds.LocalCoordinateExtension.comp (_root_.SmoothManifolds.LocalCoordinateExtension.of_le h'.2.2 le_top) (_root_.SmoothManifolds.LocalCoordinateExtension.comp
        (projected_transition hB hd hd' hs hs' hne hne' p h.1 h'.1)
        (_root_.SmoothManifolds.LocalCoordinateExtension.of_le h.2.1 le_top))
    intro c hc c' hc'
    exact contDiffCompatible_of_germs (step c c' hc hc') (step c' c hc' hc)

private theorem sliceAtlas_inclusion_retraction
    {c : ModelChart k a s} (hc : c ∈ sliceAtlas r B s) {p : s} (hp : p ∈ c.source)
    {e : ModelChart n b M} (he : e ∈ B) (hpe : p.val ∈ e.source) :
    ChartContDiffAt r c e Subtype.val p ∧
      LocalCoordinateExtension r (fun y : s => (e y.val).val) (fun y => (c y).val) p := by
  obtain ⟨q, _, d, hd, hs, hne, href⟩ := hc
  have h := href p hp
  have hde : LocalCoordinateExtension r (fun y : s => (d y.val).val)
      (fun y => (e y.val).val) p :=
    _root_.SmoothManifolds.LocalCoordinateExtension.precomp (hd e he p.val h.1 hpe).1 continuous_subtype_val.continuousAt rfl
  have hed : LocalCoordinateExtension r (fun y : s => (e y.val).val)
      (fun y => (d y.val).val) p :=
    _root_.SmoothManifolds.LocalCoordinateExtension.precomp (hd e he p.val h.1 hpe).2 continuous_subtype_val.continuousAt rfl
  exact ⟨_root_.SmoothManifolds.LocalCoordinateExtension.comp hde
      (_root_.SmoothManifolds.LocalCoordinateExtension.comp
        (_root_.SmoothManifolds.LocalCoordinateExtension.of_le (restrictedSliceChart_inclusion d hs hne p h.1) le_top)
        (_root_.SmoothManifolds.LocalCoordinateExtension.of_le h.2.1 le_top)),
    _root_.SmoothManifolds.LocalCoordinateExtension.comp
      (_root_.SmoothManifolds.LocalCoordinateExtension.of_le h.2.2 le_top)
      (_root_.SmoothManifolds.LocalCoordinateExtension.comp
        (_root_.SmoothManifolds.LocalCoordinateExtension.of_le (restrictedSliceChart_projection d hs hne p h.1) le_top) hed)⟩

private theorem projected_compatible_with_maximal
    (hB : IsAtlas B) (hA : IsAtlas (sliceAtlas r B s : Set (ModelChart k a s)))
    {d : ModelChart n .euclidean M} (hd : CompatibleChart r B d)
    (hs : IsSliceChart s k q d) (hne : Nonempty {p : s // p.val ∈ d.source}) :
    CompatibleChart r (maximalExtension r (sliceAtlas r B s : Set (ModelChart k a s)))
      (restrictedSliceChart d hs hne) := by
  intro c hc p hp hpc
  obtain ⟨e, he, hpe⟩ := hA p
  have hce : ContDiffCompatible r c e := hc e he
  obtain ⟨q', _, d', hd', hs', hne', href⟩ := he
  have h := href p hpe
  exact ⟨_root_.SmoothManifolds.LocalCoordinateExtension.comp
      (chartContDiffAt_of_compatible (contDiffCompatible_symm hce) hpe hpc)
      (_root_.SmoothManifolds.LocalCoordinateExtension.comp
        (_root_.SmoothManifolds.LocalCoordinateExtension.of_le h.2.2 le_top)
        (projected_transition hB hd hd' hs hs' hne hne' p hp h.1)),
    _root_.SmoothManifolds.LocalCoordinateExtension.comp
      (_root_.SmoothManifolds.LocalCoordinateExtension.comp
        (projected_transition hB hd' hd hs' hs hne' hne p h.1 hp)
        (_root_.SmoothManifolds.LocalCoordinateExtension.of_le h.2.1 le_top))
      (chartContDiffAt_of_compatible hce hpc hpe)⟩

end Converse

open _root_.SmoothManifolds.FiniteRegularity
  (coordinateDerivative_eq chartDerivative_exists chartDerivative_id chartDerivative_comp)

private theorem immersion_of_coordinate_retraction {k n : ℕ} {a b : ModelKind}
    {P : Type u} {M : Type v} [TopologicalSpace P] [TopologicalSpace M] {r : ℕ∞}
    (hr : 1 ≤ r) {A : Set (ModelChart k a P)} {B : Set (ModelChart n b M)}
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    {f : P → M} (hf : ManifoldContDiff r A B f) (p : P)
    {c : ModelChart k a P} {d : ModelChart n b M} (hc : c ∈ A) (hd : d ∈ B)
    (hp : p ∈ c.source) (hfp : f p ∈ d.source)
    (hret : LocalCoordinateExtension r (fun y => (d (f y)).val) (fun y => (c y).val) p) :
    IsImmersionAtValue A B f p := by
  obtain ⟨F, hF, heF⟩ := chartDerivative_exists r hr c d f p ((hf p).2 c hc d hd hp hfp)
  obtain ⟨U, hU, hpU, G, hG, heG⟩ := hret
  have hpos : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hGd := ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hpos))).hasFDerivAt
  have hbase : F (c p).val = (d (f p)).val := heF.eq_of_nhds
  have hGd' : HasFDerivAt G (fderiv ℝ G (d (f p)).val) (F (c p).val) := by
    rw [hbase]
    exact hGd
  have hcomp := coordinateDerivative_eq c (fun y => (c y).val) p hp
    ((fderiv ℝ G (d (f p)).val).comp (chartDerivative c d f p))
    ⟨G ∘ F, hGd'.comp _ hF, (heF.fun_comp G).trans heG⟩
  change chartDerivative c c id p = _ at hcomp
  rw [chartDerivative_id c p hp] at hcomp
  have hinj : Function.Injective (chartDerivative c d f p) := by
    intro u v huv
    have h (w : Euclidean k) := congrArg (fun L : Euclidean k →L[ℝ] Euclidean k => L w) hcomp
    exact (h u).trans ((congrArg (fderiv ℝ G (d (f p)).val) huv).trans (h v).symm)
  exact (Geo06.ManifoldMapClasses.chart_invariants (atlas_mono hA hr) (atlas_mono hB hr)
    f p (manifoldContDiff_of_le r 1 A B f hr hf p) c d hc hd hp hfp).2.1.mpr hinj

theorem slice_structure : slice_structureType.{u} := by
  intro k n a b M _ _ _ r hr B s hB _ hs
  let C := (sliceAtlas r B s : Set (ModelChart k a s))
  have hC : IsContDiffAtlas r C := sliceAtlas_isContDiffAtlas hB.1 hs
  let A := maximalExtension r C
  have hA : IsMaximalContDiffAtlas r A := _root_.SmoothManifolds.maximalExtension_isMaximal hC
  have hsub : C ⊆ A := _root_.SmoothManifolds.subset_maximalExtension hC
  have hf : ManifoldContDiff r A B (Subtype.val : s → M) := by
    intro p
    obtain ⟨c, hc, hp⟩ := hC.1 p
    obtain ⟨e, he, hpe⟩ := hB.1 p.val
    apply (manifoldContDiffAt_iff_oneChart r A B hA.1 hB _ p).mpr
    exact ⟨continuous_subtype_val.continuousAt, c, hsub hc, e, he, hp, hpe,
      (sliceAtlas_inclusion_retraction hc hp he hpe).1⟩
  refine ⟨A, hA, ⟨⟨?_, Subtype.val_injective, ?_⟩, hf⟩, ?_⟩
  · intro p
    obtain ⟨c, hc, hp⟩ := hC.1 p
    obtain ⟨e, he, hpe⟩ := hB.1 p.val
    exact immersion_of_coordinate_retraction hr hA.1 hB hf p (hsub hc) he hp hpe
      (sliceAtlas_inclusion_retraction hc hp he hpe).2
  · exact ⟨Topology.IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩
  · intro q d hq hd hs hne
    exact ⟨hs.1, restrictedSliceChart d hs hne, restrictedSliceChart_isSliceRestriction d hs hne,
      projected_compatible_with_maximal hB.1 hC.1 hd hs hne⟩


private theorem inclusion_coordinates_at {k n : ℕ} {a b : ModelKind}
    {P : Type u} {M : Type v} [TopologicalSpace P] [TopologicalSpace M] {r : ℕ∞}
    (hr : 1 ≤ r) {A : Set (ModelChart k a P)} {B : Set (ModelChart n b M)}
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    {f : P → M} (hf : ManifoldContDiff r A B f) (p : P)
    (hi : IsImmersionAtValue A B f p)
    (hfp : f p ∈ mixedManifoldInteriorValue (asMixed B)) :
    ∃ (_hkn : k ≤ n) (q : ModelKind) (c : ModelChart k q P) (d : ModelChart n .euclidean M),
      CompatibleChart r A c ∧ CompatibleChart r B d ∧ p ∈ c.source ∧
      ∀ x ∈ c.source, f x ∈ d.source ∧ (d (f x)).val = sliceEmbedding k n (c x).val := by
  rcases interior_or_boundary hA p with hp | hp
  · obtain ⟨hkn, c, d, hc, hd, hpc, hform⟩ :=
      interior_inclusion_coordinates hr hA hB hf p hi hp hfp
    exact ⟨hkn, .euclidean, c, d, hc, hd, hpc, hform⟩
  · obtain ⟨hkn, c, d, _, _, hc, hd, hpc, _, hform⟩ :=
      boundary_inclusion_coordinates hr hA hB hf p hi hp hfp
    exact ⟨hkn, a, c, d, hc, hd, hpc, hform⟩

private theorem embedded_identity_one_way {k n : ℕ} {a a' b : ModelKind}
    {M : Type u} [TopologicalSpace M] {r : ℕ∞} (hr : 1 ≤ r)
    {s : Set M} {A : Set (ModelChart k a s)} {A' : Set (ModelChart k a' s)}
    {B : Set (ModelChart n b M)} (hA' : IsContDiffAtlas r A') (hB : IsContDiffAtlas r B)
    (hboundary : mixedIntrinsicBoundaryValue (asMixed B) = ∅)
    (hf : ManifoldContDiff r A B (Subtype.val : s → M))
    (hf' : IsContDiffEmbeddedInclusionValue A' B r) :
    ManifoldContDiff r A A' id := by
  intro p
  obtain ⟨hkn, q, c, d, hc, hd, hpc, hform⟩ :=
    inclusion_coordinates_at hr hA' hB hf'.2 p (hf'.1.1 p)
      (interior_of_empty_boundary hB hboundary p.val)
  refine ⟨continuousAt_id, ?_⟩
  intro e he j hj hpe hpj
  obtain ⟨l, hl, hpl⟩ := hB.1 p.val
  have hld : LocalCoordinateExtension r (fun y : s => (l y.val).val)
      (fun y => (d y.val).val) p :=
    _root_.SmoothManifolds.LocalCoordinateExtension.precomp (hd l hl p.val (hform p hpc).1 hpl).2
      continuous_subtype_val.continuousAt rfl
  have hdc : LocalCoordinateExtension r (fun y : s => (d y.val).val)
      (fun y => (c y).val) p := by
    refine ⟨univ, isOpen_univ, mem_univ _, sliceProjection hkn,
      ((contDiff_sliceProjection hkn).of_le (by exact_mod_cast (le_top : r ≤ ⊤))).contDiffOn, ?_⟩
    filter_upwards [c.open_source.mem_nhds hpc] with y hy
    rw [(hform y hy).2, sliceProjection_embedding]
  exact _root_.SmoothManifolds.LocalCoordinateExtension.comp (hc j hj p hpc hpj).1
    (_root_.SmoothManifolds.LocalCoordinateExtension.comp hdc
      (_root_.SmoothManifolds.LocalCoordinateExtension.comp hld ((hf p).2 e he l hl hpe hpl)))

theorem embedded_structure_identity : embedded_structure_identityType.{u} := by
  intro k n a a' b M _ r hr s A A' B hA hA' hB hb hf hf'
  exact ⟨embedded_identity_one_way hr hA' hB hb hf.2 hf',
         embedded_identity_one_way hr hA hB hb hf'.2 hf⟩

theorem embedded_maximal_atlas_eq : embedded_maximal_atlas_eqType.{u} := by
  intro k n a b M _ r hr s A A' B hA hA' hB hb hf hf'
  obtain ⟨hid, hid'⟩ := embedded_structure_identity r hr s hA hA' hB hb hf hf'
  have transfer {C D : Set (ModelChart k a s)}
      (hD : IsAtlas D) (hCD : ManifoldContDiff r C D id)
      (hDC : ManifoldContDiff r D C id) : maximalExtension r D ⊆ maximalExtension r C := by
    intro c hc e he
    have h (p : s) (hp : p ∈ c.source) (hpe : p ∈ e.source) :
        ChartContDiffAt r c e id p ∧ ChartContDiffAt r e c id p := by
      obtain ⟨d, hd, hpd⟩ := hD p
      exact ⟨_root_.SmoothManifolds.LocalCoordinateExtension.comp ((hDC p).2 d hd e he hpd hpe)
          (chartContDiffAt_of_compatible (hc d hd) hp hpd),
        _root_.SmoothManifolds.LocalCoordinateExtension.comp
          (chartContDiffAt_of_compatible (contDiffCompatible_symm (hc d hd)) hpd hp)
          ((hCD p).2 e he d hd hpe hpd)⟩
    exact contDiffCompatible_of_germs (fun p hp hpe => (h p hp hpe).1)
      (fun p hpe hp => (h p hp hpe).2)
  exact (transfer hA.1 hid' hid).antisymm (transfer hA'.1 hid hid')

private theorem coordinateSlice_closed {k n : ℕ} (hkn : k ≤ n) (q : ModelKind) :
    IsClosed (coordinateSlice k n q) := by
  have hproj := (contDiff_sliceProjection hkn).continuous
  have hins := (contDiff_sliceEmbedding k n).continuous
  have heq : coordinateSlice k n q =
      sliceProjection hkn ⁻¹' modelSet k q ∩ {z | sliceEmbedding k n (sliceProjection hkn z) = z} := by
    ext z
    exact ⟨embedding_projection_of_mem hkn, fun hz => ⟨_, hz.1, hz.2⟩⟩
  rw [heq]
  exact ((_root_.SmoothManifolds.isClosed_modelSet k q).preimage hproj).inter
    (isClosed_eq (hins.comp hproj) continuous_id)

private theorem slice_preimage_iff {k n : ℕ} {q : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {d : ModelChart n .euclidean M} (hs : IsSliceChart s k q d)
    {x : M} (hx : x ∈ d.source) : x ∈ s ↔ (d x).val ∈ coordinateSlice k n q := by
  constructor
  · intro h
    have hm : d x ∈ d '' (s ∩ d.source) := ⟨x, ⟨h, hx⟩, rfl⟩
    rw [hs.2.2] at hm
    exact hm.2
  · intro h
    have hm : d x ∈ d '' (s ∩ d.source) := by
      rw [hs.2.2]
      exact ⟨d.map_source hx, h⟩
    obtain ⟨y, ⟨hy, hyd⟩, eq⟩ := hm
    have := d.injOn hyd hx eq
    rwa [this] at hy

private theorem slice_locally_closed_at {k n : ℕ} {q : ModelKind} {M : Type u}
    [TopologicalSpace M] {s : Set M} {d : ModelChart n .euclidean M} {x : M}
    (hs : IsSliceChart s k q d) (hx : x ∈ d.source) : IsLocallyClosedAt s x := by
  apply isLocallyClosedAt_iff_exists_isClosed_preimage_val.mpr
  refine ⟨d.source, d.open_source.mem_nhds hx, ?_⟩
  let t : d.source → Euclidean n := fun y => (d y.val).val
  have ht : Continuous t := continuous_subtype_val.comp d.continuousOn.domRestrict
  have heq : (Subtype.val ⁻¹' s : Set d.source) = t ⁻¹' coordinateSlice k n q :=
    Set.ext fun y => slice_preimage_iff hs y.property
  rw [heq]
  exact (coordinateSlice_closed hs.1 q).preimage ht

theorem locally_closed_image : locally_closed_imageType.{u,v} := by
  intro k n a b P M _ _ r hr A B hA hB hb f hf
  have h : IsLocallyClosed (range f) := by
    apply isLocallyClosed_iff_isLocallyClosedAt.mpr
    rintro _ ⟨p, rfl⟩
    rcases interior_or_boundary hA p with hp | hp
    · obtain ⟨d, _, hpd, hd⟩ := interior_slice r hr hA hB hb f hf p hp
      exact slice_locally_closed_at hd hpd
    · obtain ⟨d, _, hpd, hd, _⟩ := boundary_slice r hr hA hB hb f hf p hp
      exact slice_locally_closed_at hd hpd
  exact ⟨coborder (range f), h.isOpen_coborder, subset_coborder, isClosed_preimage_val_coborder⟩


section NormalProjection

private def standardChart (n : ℕ) : ModelChart n .euclidean (Euclidean n) :=
  (Homeomorph.Set.univ (Euclidean n)).symm.toOpenPartialHomeomorph

private theorem standard_atlas (r : ℕ∞) (n : ℕ) : IsContDiffAtlas r (euclideanAtlas n) := by
  constructor
  · intro x
    exact ⟨standardChart n, rfl, mem_univ x⟩
  · intro e he d hd
    have he' : e = standardChart n := he
    have hd' : d = standardChart n := hd
    subst e d
    apply contDiffCompatible_of_germs <;> intro x _ _
    exacts [_root_.SmoothManifolds.LocalCoordinateExtension.self r id x,
      _root_.SmoothManifolds.LocalCoordinateExtension.self r id x]

private def normalLinear {k n : ℕ} (hkn : k ≤ n) : Euclidean n →L[ℝ] Euclidean (n - k) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ⟨k + j.val, by have := j.isLt; omega⟩

private theorem normal_surjective {k n : ℕ} (hkn : k ≤ n) :
    Function.Surjective (normalLinear hkn) := by
  intro z
  refine ⟨fun i => if h : k ≤ i.val then z ⟨i.val - k, by have := i.isLt; omega⟩ else 0, ?_⟩
  funext j
  change (if h : k ≤ k + j.val then z ⟨k + j.val - k, _⟩ else 0) = z j
  rw [dite_eq_left (by omega : k ≤ k + j.val)]
  congr 1
  apply Fin.ext
  simp

private theorem mem_full_slice_iff {k n : ℕ} (hkn : k ≤ n) (z : Euclidean n) :
    z ∈ coordinateSlice k n .euclidean ↔ normalCoordinates hkn z = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    funext j
    change (if h : k + j.val < k then x ⟨k + j.val, h⟩ else 0) = 0
    exact dite_eq_right (by omega)
  · intro hz
    refine ⟨sliceProjection hkn z, mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val < k
    · simp [sliceEmbedding, sliceProjection, hi]
    · have hki : k ≤ i.val := by omega
      let j : Fin (n - k) := ⟨i.val - k, by have := i.isLt; omega⟩
      have hj := congrFun hz j
      have he : (⟨k + j.val, by have := j.isLt; omega⟩ : Fin n) = i := by
        apply Fin.ext
        change k + (i.val - k) = i.val
        omega
      change z ⟨k + j.val, _⟩ = 0 at hj
      rw [he] at hj
      simpa [sliceEmbedding, hi] using hj.symm

private theorem normal_coordinate_germ {k n : ℕ} {M : Type u} [TopologicalSpace M]
    (hkn : k ≤ n) (r : ℕ∞) (d : ModelChart n .euclidean M) (x : M) :
    ChartContDiffAt r d (standardChart (n - k)) (fun y => normalCoordinates hkn (d y).val) x := by
  exact ⟨univ, isOpen_univ, mem_univ _, normalLinear hkn,
    (normalLinear hkn).contDiff.contDiffOn, Eventually.of_forall fun _ => rfl⟩

private theorem normal_map_at {k n : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} {B : Set (ModelChart n b M)} (hkn : k ≤ n)
    {d : ModelChart n .euclidean M} (hd : CompatibleChart r B d)
    (x : M) (hx : x ∈ d.source) :
    ManifoldContDiffAt r B (euclideanAtlas (n - k)) (fun y => normalCoordinates hkn (d y).val) x := by
  refine ⟨(normalLinear hkn).continuous.continuousAt.comp
    (continuous_subtype_val.continuousAt.comp (d.continuousAt hx)), ?_⟩
  intro e he t ht hxe _
  have ht' : t = standardChart (n - k) := ht
  subst t
  exact _root_.SmoothManifolds.LocalCoordinateExtension.comp (normal_coordinate_germ hkn r d x)
    (hd e he x hx hxe).2

private theorem normal_chart_surjective {k n : ℕ} {b : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {B : Set (ModelChart n b M)} (hkn : k ≤ n)
    (hr : 1 ≤ r) {d : ModelChart n .euclidean M} (hd : CompatibleChart r B d)
    {x : M} (hx : x ∈ d.source) {e : ModelChart n b M} (he : e ∈ B) (hxe : x ∈ e.source) :
    Function.Surjective (chartDerivative e (standardChart (n - k))
      (fun y => normalCoordinates hkn (d y).val) x) := by
  let g : M → Euclidean (n - k) := fun y => normalCoordinates hkn (d y).val
  have hg : chartDerivative d (standardChart (n - k)) g x = normalLinear hkn :=
    coordinateDerivative_eq d _ x hx _ ⟨normalLinear hkn, (normalLinear hkn).hasFDerivAt,
      Eventually.of_forall fun _ => rfl⟩
  have hright := chartDerivative_comp r hr d e d id id x hx continuousAt_id
    (hd e he x hx hxe).1 (hd e he x hx hxe).2
  change chartDerivative d d id x = _ at hright
  rw [chartDerivative_id d x hx] at hright
  have hsurj : Function.Surjective (chartDerivative e d id x) := by
    intro v
    refine ⟨chartDerivative d e id x v, ?_⟩
    exact (congrArg (fun L : Euclidean n →L[ℝ] Euclidean n => L v) hright).symm
  have heq := chartDerivative_comp r hr e d (standardChart (n - k)) id g x hxe
    continuousAt_id (hd e he x hx hxe).2 (normal_coordinate_germ hkn r d x)
  change chartDerivative e (standardChart (n - k)) g x = _ at heq
  rw [heq, id_eq, hg]
  exact (normal_surjective hkn).comp hsurj

private theorem normal_on_open_source {k n : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} {B : Set (ModelChart n b M)} (hB : IsContDiffAtlas r B)
    (hkn : k ≤ n) (hr : 1 ≤ r) {d : ModelChart n .euclidean M} (hd : CompatibleChart r B d) :
    let g : d.source → Euclidean (n - k) := fun y => normalCoordinates hkn (d y.val).val
    let D := openSubsetAtlas B d.source d.open_source
    ManifoldContDiff r D (euclideanAtlas (n - k)) g ∧
      IsSubmersionValue D (euclideanAtlas (n - k)) g := by
  let g : M → Euclidean (n - k) := fun y => normalCoordinates hkn (d y).val
  let E := euclideanAtlas (n - k)
  let D := openSubsetAtlas B d.source d.open_source
  have hD : IsContDiffAtlas r D :=
    _root_.SmoothManifolds.openSubsetAtlas_isContDiffAtlas r B hB d.source d.open_source
  have hg : ManifoldContDiff r D E (g ∘ Subtype.val) := by
    intro p
    have h := normal_map_at hkn hd p.val p.property
    refine ⟨h.1.comp continuous_subtype_val.continuousAt, ?_⟩
    rintro e ⟨hne, e', he', rfl⟩ t ht hp hgp
    exact _root_.SmoothManifolds.LocalCoordinateExtension.precomp
      (h.2 e' he' t ht (by simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
        using hp) hgp) continuous_subtype_val.continuousAt rfl
  refine ⟨hg, ?_⟩
  intro p
  obtain ⟨e, he, hp⟩ := hB.1 p.val
  let e' := e.subtypeRestr (s := ⟨d.source, d.open_source⟩) ⟨p⟩
  have he' : e' ∈ D := ⟨⟨p⟩, e, he, rfl⟩
  have hp' : p ∈ e'.source := by
    simpa only [e', OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  have hpg : g p.val ∈ (standardChart (n - k)).source := mem_univ _
  have hJ : chartDerivative e' (standardChart (n - k)) (g ∘ Subtype.val) p =
      chartDerivative e (standardChart (n - k)) g p.val := by
    obtain ⟨F, hF, heF⟩ := chartDerivative_exists r hr e (standardChart (n - k)) g p.val
      ((normal_map_at hkn hd p.val p.property).2 e he _ rfl hp hpg)
    exact coordinateDerivative_eq e' _ p hp' _
      ⟨F, hF, heF.comp_tendsto continuous_subtype_val.continuousAt⟩
  apply (Geo06.ManifoldMapClasses.chart_invariants (atlas_mono hD hr) (standard_atlas 1 _)
    (g ∘ Subtype.val) p (manifoldContDiff_of_le r 1 D E _ hr hg p)
    e' (standardChart (n - k)) he' rfl hp' hpg).2.2.mpr
  exact hJ.symm ▸ normal_chart_surjective hkn hr hd p.property he hp


open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Geo06.FiniteRegularityTangent (coordinateDifferential_comp)

private theorem finrank_coordinates {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (E : V ≃ₗ[ℝ] Euclidean n) : Module.finrank ℝ V = n := by
  rw [E.finrank_eq]
  simp [Euclidean, Module.finrank_fintype_fun_eq_card]

private theorem normal_kernel {k n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} {s : Set M} {A : Set (ModelChart k a s)} {B : Set (ModelChart n b M)}
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    (hr : 1 ≤ r) (hkn : k ≤ n) (hf : IsContDiffEmbeddedInclusionValue A B r)
    {d : ModelChart n .euclidean M} (hd : CompatibleChart r B d)
    (hs : IsSliceChart s k .euclidean d) (p : s) (hp : p.val ∈ d.source)
    (F : FiberModel A p) (G : FiberModel B p.val)
    (H : FiberModel (euclideanAtlas (n - k)) (normalCoordinates hkn (d p.val).val)) :
    let g : M → Euclidean (n - k) := fun y => normalCoordinates hkn (d y).val
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module
    LinearMap.ker (coordinateDifferential hB.1 (standard_atlas 1 (n - k)).1 g p.val G H) =
      LinearMap.range (coordinateDifferential hA.1 hB.1 (Subtype.val : s → M) p F G) := by
  let g : M → Euclidean (n - k) := fun y => normalCoordinates hkn (d y).val
  let E := euclideanAtlas (n - k)
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  let := H.group
  let := H.module
  have hA₁ := atlas_mono hA hr
  have hB₁ := atlas_mono hB hr
  have hE := standard_atlas 1 (n - k)
  let L := coordinateDifferential hA.1 hB.1 (Subtype.val : s → M) p F G
  let K := coordinateDifferential hB.1 hE.1 g p.val G H
  change LinearMap.ker K = LinearMap.range L
  have hf₁ := (hf.1.1 p).1
  have hg₁ : ManifoldContDiffAt 1 B E g p.val := by
    obtain ⟨hc, h⟩ := normal_map_at hkn hd p.val hp
    exact ⟨hc, fun e he t ht he' ht' =>
      _root_.SmoothManifolds.LocalCoordinateExtension.of_le (h e he t ht he' ht') hr⟩
  obtain ⟨d₀, hd₀, hpd₀⟩ := hB.1 p.val
  have hsub : Specs.Geo06.ManifoldMapClasses.IsSubmersionAtValue B E g p.val :=
    (Geo06.ManifoldMapClasses.chart_invariants hB₁ hE g p.val hg₁ d₀ (standardChart (n - k))
      hd₀ rfl hpd₀ (mem_univ _)).2.2.mpr (normal_chart_surjective hkn hr hd hp hd₀ hpd₀)
  have hL : Function.Injective L :=
    (Geo06.ManifoldMapClasses.full_tangent_invariants hA₁ hB₁ Subtype.val p hf₁ F G).2.1.mp
      (hf.1.1 p)
  have hK : Function.Surjective K :=
    (Geo06.ManifoldMapClasses.full_tangent_invariants hB₁ hE g p.val hg₁ G H).2.2.mp hsub
  have hzero : (g ∘ (Subtype.val : s → M)) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [(d.open_source.preimage continuous_subtype_val).mem_nhds hp] with y hy
    exact (mem_full_slice_iff hkn _).mp ((slice_preimage_iff hs hy).mp y.property)
  have hcomp := coordinateDifferential_comp hA₁ hB₁ hE Subtype.val g p hf₁ hg₁ F G H
  have hcomp₀ : coordinateDifferential hA₁.1 hE.1 (g ∘ Subtype.val) p F H = 0 := by
    let e := (hA₁.1 p).choose
    let t := (hE.1 (g p.val)).choose
    have he := (hA₁.1 p).choose_spec.2
    have ht : t = standardChart (n - k) := (hE.1 (g p.val)).choose_spec.1
    have hJ : chartDerivative e t (g ∘ Subtype.val) p = 0 := by
      rw [ht]
      apply coordinateDerivative_eq e _ p he
      exact ⟨fun _ => 0, hasFDerivAt_const 0 _, hzero.symm⟩
    unfold coordinateDifferential
    change (H.coordinates t _ _).symm.toLinearMap.comp
      ((chartDerivative e t (g ∘ Subtype.val) p).toLinearMap.comp
        (F.coordinates e _ _).toLinearMap) = 0
    simp [hJ]
  have hKL : K.comp L = 0 := hcomp.symm.trans hcomp₀
  obtain ⟨e₀, he₀, hpe₀⟩ := hA.1 p
  let C₁ := F.coordinates e₀ he₀ hpe₀
  let C₂ := G.coordinates d₀ hd₀ hpd₀
  let C₃ := H.coordinates (standardChart (n - k)) rfl (mem_univ _)
  let : FiniteDimensional ℝ (CoordinateTangent B p.val) :=
    FiniteDimensional.of_injective C₂.toLinearMap C₂.injective
  have hdimL : Module.finrank ℝ (LinearMap.range L) = k :=
    (LinearMap.finrank_range_of_inj hL).trans (finrank_coordinates C₁)
  have hdimK : Module.finrank ℝ (LinearMap.ker K) = k := by
    have hdim := LinearMap.finrank_range_add_finrank_ker K
    rw [LinearMap.range_eq_top.mpr hK, finrank_top, finrank_coordinates C₃,
      finrank_coordinates C₂] at hdim
    omega
  symm
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [hdimL, hdimK])
  rintro _ ⟨v, rfl⟩
  exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hKL v)

theorem local_defining_submersion : local_defining_submersionType.{u} := by
  intro k n a b M _ r hr s A B hA hB hboundaryS hboundaryM hf p
  obtain ⟨d, hd, hp, hs⟩ := interior_slice r hr hA hB hboundaryM Subtype.val hf p
    (interior_of_empty_boundary hA hboundaryS p)
  have hrange : Set.range (Subtype.val : s → M) = s := Subtype.range_coe
  rw [hrange] at hs
  exact ⟨hs.1, d, hd, hp, (normal_on_open_source hB hs.1 hr hd).1,
    (normal_on_open_source hB hs.1 hr hd).2,
    fun x hx => (slice_preimage_iff hs hx).trans (mem_full_slice_iff hs.1 _),
    fun x hx => normal_kernel hA hB hr hs.1 hf hd hs x hx⟩

end NormalProjection

end Geo06.EmbeddedSubmanifoldSlices
