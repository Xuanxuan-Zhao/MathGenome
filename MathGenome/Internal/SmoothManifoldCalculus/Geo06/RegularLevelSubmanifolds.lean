import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.RegularLevelSubmanifolds
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import Batteries.Tactic.OpenPrivate

namespace Geo06.RegularLevelSubmanifolds

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.FiniteRegularityData
  SmoothManifolds.BoundaryConstruction
open Specs.Geo06.RegularLevelSubmanifolds
open Specs.Geo06.IntrinsicBoundary (faceRestrictionAtlasValue)
open Specs.Geo06.ManifoldMapClasses (IsRegularValueValue IsContDiffEmbeddedInclusionValue)
open Set Filter
open scoped ContDiff Topology

set_option linter.style.haveILetI false

universe u v

theorem smooth_fiber : smooth_fiberType.{u} := by
  intro m n a b M N _ _ S T f hT hf y
  obtain ⟨B, hB⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists S
  refine ⟨SmoothManifolds.BoundaryRegularLevels.fiber_closed S T f hf y, B, hB, ?_⟩
  intro hy hyB
  obtain ⟨_, hlt, hb⟩ :=
    SmoothManifolds.BoundaryRegularLevels.regular_fiber_dimension S T f B hB hT hf y hy hyB
  obtain ⟨R, hR, hface, hcodim⟩ :=
    SmoothManifolds.BoundaryRegularLevels.regular_fiber_structure S T f B hB hT hf y hy hyB
  obtain ⟨C, hC⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists R
  exact ⟨hlt, hb, R, C, hC, hR, hcodim, hface,
    SmoothManifolds.BoundaryRegularLevels.regular_fiber_tangent S T f hf y hy R hR,
    SmoothManifolds.BoundaryRegularLevels.boundary_fiber_tangent S T f B hB hT hf y hy hyB
      R hR hface C hC⟩

theorem zero_target_clopen : zero_target_clopenType.{u,v} :=
  SmoothManifolds.BoundaryRegularLevels.zero_target_clopen

theorem euclidean_boundary_coordinates : euclidean_boundary_coordinatesType := by
  intro n k r hr g U hU hg p hp L hL hs
  obtain ⟨K, hK⟩ := exists_boundary_linear L hs
  let drop := (ContinuousLinearMap.fst ℝ (Euclidean (n + k)) ℝ).comp
    (snocEquiv (n + k)).symm.toContinuousLinearMap
  let normal := (ContinuousLinearMap.snd ℝ (Euclidean (n + k)) ℝ).comp
    (snocEquiv (n + k)).symm.toContinuousLinearMap
  let H := boundaryChange (fun z => g z - g p) K
  have hHs : ContDiffOn ℝ r H U :=
    (snocEquiv (n + k)).contDiff.comp_contDiffOn
      (((appendEquiv n k).contDiff.comp_contDiffOn
        ((hg.sub contDiffOn_const).prodMk (K.contDiff.comp drop.contDiff).contDiffOn)).prodMk
        normal.contDiff.contDiffOn)
  have hHD : HasFDerivAt H (boundaryLinear L K) p :=
    (snocEquiv (n + k)).hasFDerivAt.comp p
      (((appendEquiv n k).hasFDerivAt.comp p
        ((hL.sub_const (g p)).prodMk (K.hasFDerivAt.comp p drop.hasFDerivAt))).prodMk
        normal.hasFDerivAt)
  obtain ⟨j, hpj, hj, hji⟩ :=
    SmoothManifolds.InteriorInverse.euclidean_inverse r hr H U hU hHs p hp _ hHD hK
  refine ⟨j.restrOpen U hU, ⟨hpj, hp⟩, inter_subset_right, ?_, ?_, ?_, ?_⟩
  · exact (hj ▸ hHs).mono inter_subset_right
  · exact hji.mono inter_subset_left
  · intro z _
    change j z (Fin.last (n + k)) = z (Fin.last (n + k))
    rw [hj]
    exact Fin.snoc_last _ _
  · intro z _ i
    change j z (Fin.castSucc (Fin.castAdd k i)) = (g z - g p) i
    rw [hj]
    exact (Fin.snoc_castSucc _ _ _).trans (Fin.append_left _ _ _)

open private restrictedFaceChart contDiff_insertZero contDiff_dropLast
  mem_modelFace_iff_not_mem_interior restrict_germ from MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary

private theorem mem_atlasBoundary {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {A : Set (ModelChart m a M)} {p : M} :
    p ∈ atlasBoundary A ↔ ∃ e ∈ A, p ∈ e.source ∧ (e p).val ∈ modelFace m a := by
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hp, hface⟩
    exact ⟨e, he, hp, hface⟩
  · rintro ⟨e, he, hp, hface⟩
    exact ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hp, hface⟩

private theorem face_iff {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas r A)
    {e : ModelChart m a M} (he : e ∈ A) {p : M} (hp : p ∈ e.source) :
    p ∈ atlasBoundary A ↔ (e p).val ∈ modelFace m a := by
  rw [mem_atlasBoundary]
  constructor
  · rintro ⟨d, hd, hpd, hface⟩
    apply (Geo06.IntrinsicBoundary.modelFace_chart_independent hr d e p hpd hp
      (SmoothManifolds.chartContDiffAt_of_compatible (hA.2 d hd e he) hpd hp)
      (SmoothManifolds.chartContDiffAt_of_compatible (hA.2 e he d hd) hp hpd)).mp hface
  · exact fun hf => ⟨e, he, hp, hf⟩

private theorem faceChart_exists {m : ℕ} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) {A : Set (ModelChart (m + 1) .halfSpace M)}
    (hA : IsContDiffAtlas r A) {e : ModelChart (m + 1) .halfSpace M} (he : e ∈ A)
    (hne : (Subtype.val ⁻¹' e.source : Set (atlasBoundary A)).Nonempty) :
    ∃ d ∈ boundaryAtlas A, d.source = Subtype.val ⁻¹' e.source ∧
      ∀ p ∈ d.source, ∀ i : Fin m, (d p).val i = (e p.val).val i.castSucc :=
  ⟨restrictedFaceChart e (fun _ hp => face_iff hr hA he hp) hne,
    ⟨hne, e, he, rfl, rfl, fun _ _ _ => rfl⟩, rfl, fun _ _ _ => rfl⟩

private theorem face_insertion {m : ℕ} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) {A : Set (ModelChart (m + 1) .halfSpace M)}
    (hA : IsContDiffAtlas r A) {e : ModelChart (m + 1) .halfSpace M} (he : e ∈ A)
    {d : ModelChart m .euclidean (atlasBoundary A)}
    (hsource : d.source = Subtype.val ⁻¹' e.source)
    (hcoords : ∀ p ∈ d.source, ∀ i : Fin m, (d p).val i = (e p.val).val i.castSucc)
    {p : atlasBoundary A} (hp : p ∈ d.source) :
    (fun q : atlasBoundary A => Fin.snoc (d q).val 0) =ᶠ[𝓝 p]
      (fun q => (e q.val).val) := by
  filter_upwards [d.open_source.mem_nhds hp] with q hq
  have heq : (d q).val = Fin.init (e q.val).val := funext (hcoords q hq)
  have hqe : q.val ∈ e.source := by simpa only [hsource, mem_preimage] using hq
  have hzero : (e q.val).val (Fin.last m) = 0 := (face_iff hr hA he hqe).mp q.property
  rw [heq, ← hzero, Fin.snoc_init_self]

private theorem face_germs {m : ℕ} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) {A : Set (ModelChart (m + 1) .halfSpace M)}
    (hA : IsContDiffAtlas r A) {e : ModelChart (m + 1) .halfSpace M} (he : e ∈ A)
    {d : ModelChart m .euclidean (atlasBoundary A)}
    (hsource : d.source = Subtype.val ⁻¹' e.source)
    (hcoords : ∀ p ∈ d.source, ∀ i : Fin m, (d p).val i = (e p.val).val i.castSucc)
    {p : atlasBoundary A} (hp : p ∈ d.source) :
    ChartContDiffAt r d e Subtype.val p ∧
    LocalCoordinateExtension r (fun q : atlasBoundary A => (e q.val).val)
      (fun q => (d q).val) p := by
  refine ⟨⟨univ, isOpen_univ, mem_univ _, _, (contDiff_insertZero.of_le (by exact_mod_cast (show r ≤ ⊤ from le_top))).contDiffOn,
    face_insertion hr hA he hsource hcoords hp⟩,
    ⟨univ, isOpen_univ, mem_univ _, _, (contDiff_dropLast.of_le (by exact_mod_cast (show r ≤ ⊤ from le_top))).contDiffOn, ?_⟩⟩
  filter_upwards [d.open_source.mem_nhds hp] with q hq
  exact (funext (hcoords q hq)).symm

private theorem boundary_atlas_half {m : ℕ} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) {A : Set (ModelChart (m + 1) .halfSpace M)}
    (hA : IsContDiffAtlas r A) :
    IsContDiffAtlas r (boundaryAtlas A) ∧
    ManifoldContDiff r (boundaryAtlas A) A Subtype.val := by
  have hcover : IsAtlas (boundaryAtlas A) := by
    intro p
    obtain ⟨e, he, hp⟩ := hA.1 p.val
    obtain ⟨d, hd, hsource, _⟩ := faceChart_exists hr hA he ⟨p, hp⟩
    exact ⟨d, hd, hsource.symm ▸ hp⟩
  have incl (d : ModelChart m .euclidean (atlasBoundary A)) (hd : d ∈ boundaryAtlas A)
      (e : ModelChart (m + 1) .halfSpace M) (he : e ∈ A)
      (p : atlasBoundary A) (hdp : p ∈ d.source) (hep : p.val ∈ e.source) :
      ChartContDiffAt r d e Subtype.val p ∧
        LocalCoordinateExtension r (fun q : atlasBoundary A => (e q.val).val)
            (fun q => (d q).val) p := by
    obtain ⟨_, c, hc, hsource, _, hcoords⟩ := hd
    have hcp : p.val ∈ c.source := by simpa only [hsource, mem_preimage] using hdp
    have hce := SmoothManifolds.chartContDiffAt_of_compatible (hA.2 c hc e he) hcp hep
    have hec := SmoothManifolds.chartContDiffAt_of_compatible (hA.2 e he c hc) hep hcp
    have hd := face_germs hr hA hc hsource hcoords hdp
    exact ⟨SmoothManifolds.LocalCoordinateExtension.comp
      (restrict_germ (p := p) hce) hd.1,
      SmoothManifolds.LocalCoordinateExtension.comp hd.2
        (restrict_germ (p := p) hec)⟩
  have htrans (c d : ModelChart m .euclidean (atlasBoundary A))
      (hc : c ∈ boundaryAtlas A) (hd : d ∈ boundaryAtlas A)
      (p : atlasBoundary A) (hp : p ∈ c.source) (hq : p ∈ d.source) :
      ChartContDiffAt r c d id p := by
    obtain ⟨e, he, hep⟩ := hA.1 p.val
    exact SmoothManifolds.LocalCoordinateExtension.comp (incl d hd e he p hq hep).2 (incl c hc e he p hp hep).1
  exact ⟨⟨hcover, fun c hc d hd =>
    SmoothManifolds.contDiffCompatible_of_germs (htrans c d hc hd) (htrans d c hd hc)⟩,
    fun p => ⟨continuous_subtype_val.continuousAt,
      fun d hd e he hdp hep => (incl d hd e he p hdp hep).1⟩⟩

private theorem atlasBoundary_euclidean {m : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (ModelChart m .euclidean M)) : atlasBoundary A = ∅ := by
  ext p
  simp [mem_atlasBoundary, modelFace]

private theorem atlasBoundary_zero {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : Set (ModelChart 0 a M)) : atlasBoundary A = ∅ :=
  Geo06.IntrinsicBoundary.mixedIntrinsicBoundary_zero _

private theorem atlas_on_empty {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} (hM : IsEmpty M) (A : Set (ModelChart m a M)) : IsContDiffAtlas r A := by
  refine ⟨fun p => hM.elim p, ?_⟩
  intro c _ d _
  exact SmoothManifolds.contDiffCompatible_of_germs
    (fun p => hM.elim p) (fun p => hM.elim p)

theorem finite_boundary_atlas : finite_boundary_atlasType.{u} := by
  intro m a M _ r hr A hA
  cases m with
  | zero =>
    have hempty : IsEmpty (atlasBoundary A) :=
      ⟨fun p => (Set.ext_iff.mp (atlasBoundary_zero A) p.val).mp p.property⟩
    exact ⟨atlas_on_empty hempty _, fun p => hempty.elim p⟩
  | succ m =>
    cases a with
    | euclidean =>
      have hempty : IsEmpty (atlasBoundary A) :=
        ⟨fun p => (Set.ext_iff.mp (atlasBoundary_euclidean A) p.val).mp p.property⟩
      exact ⟨atlas_on_empty hempty _, fun p => hempty.elim p⟩
    | halfSpace => exact boundary_atlas_half hr hA

open SmoothManifolds.BoundaryRegularLevels (snocZero snocZero_apply)
open Specs.Geo06.ManifoldMapClasses (IsSubmersionAtValue IsImmersionAtValue)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferentialValue)
open private atlas_one from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank

private theorem map_at_one {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)} {f : M → N} {p : M}
    (hf : ManifoldContDiffAt r A B f p) : ManifoldContDiffAt 1 A B f p :=
  ⟨hf.1, fun e he d hd hp hq =>
    SmoothManifolds.LocalCoordinateExtension.of_le (hf.2 e he d hd hp hq) hr⟩

private theorem boundary_chart_surjective {m n : ℕ} {b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {r : ℕ∞} (hr : 1 ≤ r) {A : Set (ModelChart (m + 1) .halfSpace M)}
    {B : Set (ModelChart n b N)} (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    {f : M → N} (hf : ManifoldContDiff r A B f) (p : atlasBoundary A)
    (hreg : IsSubmersionAtValue (boundaryAtlas A) B (fun q => f q.val) p)
    {e : ModelChart (m + 1) .halfSpace M} {d : ModelChart n b N}
    (he : e ∈ A) (hd : d ∈ B) (hep : p.val ∈ e.source) (hdp : f p.val ∈ d.source) :
    Function.Surjective (fun x : Euclidean m => chartDerivative e d f p.val (Fin.snoc x 0)) := by
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  obtain ⟨c, hc, hsource, hcoords⟩ := faceChart_exists hr hA he ⟨p, hep⟩
  have hcp : p ∈ c.source := hsource.symm ▸ hep
  have hC := atlas_one hr' (boundary_atlas_half hr hA).1
  have hB₁ := atlas_one hr' hB
  have hs := (Geo06.ManifoldMapClasses.chart_invariants hC hB₁
    (fun q : atlasBoundary A => f q.val) p hreg.1 c d hc hd hcp hdp).2.2.mp hreg
  have hins : chartDerivative c e Subtype.val p = snocZero m :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ p hcp _
      ⟨snocZero m, (snocZero m).hasFDerivAt, by
        simpa only [snocZero_apply] using face_insertion hr hA he hsource hcoords hcp⟩
  have hchain := SmoothManifolds.FiniteRegularity.chartDerivative_comp r hr
    c e d Subtype.val f p hcp continuous_subtype_val.continuousAt
    (face_germs hr hA he hsource hcoords hcp).1 ((hf p.val).2 e he d hd hep hdp)
  rw [hins] at hchain
  intro z
  obtain ⟨x, hx⟩ := hs z
  change chartDerivative c d (f ∘ Subtype.val) p x = z at hx
  rw [hchain] at hx
  exact ⟨x, by simpa only [ContinuousLinearMap.comp_apply, snocZero_apply] using hx⟩

private theorem compatible_of_model_change {m : ℕ} {a b : ModelKind}
    {M : Type u} [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart m a M)}
    (hA : IsContDiffAtlas r A) {e : ModelChart m a M} (he : e ∈ A)
    (c : ModelChart m b M) (j : OpenPartialHomeomorph (Euclidean m) (Euclidean m))
    (hj : ContDiffOn ℝ r j j.source) (hji : ContDiffOn ℝ r j.symm j.target)
    (hsub : c.source ⊆ e.source)
    (hform : ∀ x ∈ c.source, (e x).val ∈ j.source ∧ (c x).val = j (e x).val) :
    CompatibleChart r A c := by
  intro d hd p hpd hp
  have hpe := hsub hp
  have hec : ChartContDiffAt r e c id p := by
    refine ⟨j.source, j.open_source, (hform p hp).1, j, hj, ?_⟩
    filter_upwards [c.open_source.mem_nhds hp] with x hx
    exact (hform x hx).2.symm
  have hce : ChartContDiffAt r c e id p := by
    refine ⟨j.target, j.open_target, ?_, j.symm, hji, ?_⟩
    · change (c p).val ∈ j.target
      rw [(hform p hp).2]
      exact j.map_source (hform p hp).1
    · filter_upwards [c.open_source.mem_nhds hp] with x hx
      change j.symm (c x).val = (e x).val
      rw [(hform x hx).2, j.left_inv (hform x hx).1]
  exact ⟨SmoothManifolds.LocalCoordinateExtension.comp hec
      (SmoothManifolds.chartContDiffAt_of_compatible (hA.2 d hd e he) hpd hpe),
    SmoothManifolds.LocalCoordinateExtension.comp
      (SmoothManifolds.chartContDiffAt_of_compatible (hA.2 e he d hd) hpe hpd) hce⟩

/-- The boundary normal form needs surjectivity of the boundary restriction
at the chosen point. -/
theorem boundary_submersion_coordinates {n k : ℕ} {b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart ((n + k) + 1) .halfSpace M)} {B : Set (ModelChart n b N)}
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    {f : M → N} (hf : ManifoldContDiff r A B f) (p : atlasBoundary A)
    (hreg : IsSubmersionAtValue (boundaryAtlas A) B (fun q => f q.val) p)
    (e : ModelChart ((n + k) + 1) .halfSpace M) (he : e ∈ A)
    (d : ModelChart n b N) (hd : d ∈ B) (hep : p.val ∈ e.source) (hdp : f p.val ∈ d.source) :
    ∃ c : ModelChart ((n + k) + 1) .halfSpace M,
      CompatibleChart r A c ∧ p.val ∈ c.source ∧ c.source ⊆ e.source ∧
      MapsTo f c.source d.source ∧
      ∀ x ∈ c.source,
        (c x).val (Fin.last (n + k)) = (e x).val (Fin.last (n + k)) ∧
        ∀ i : Fin n, (c x).val (Fin.castSucc (Fin.castAdd k i)) =
          ((d (f x)).val - (d (f p.val)).val) i := by
  obtain ⟨U, hU, hpU, G, hG, heq⟩ := (hf p.val).2 e he d hd hep hdp
  have hD := (hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt
    (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
  have hder : chartDerivative e d f p.val = fderiv ℝ G (e p.val).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ p.val hep _
      ⟨G, hD.hasFDerivAt, heq⟩
  have hsur : Function.Surjective
      (fun x : Euclidean (n + k) => fderiv ℝ G (e p.val).val (Fin.snoc x 0)) := by
    rw [← hder]
    exact boundary_chart_surjective hr hA hB hf p hreg he hd hep hdp
  obtain ⟨j, hpj, _, hj, hji, hjlast, hjfirst⟩ :=
    euclidean_boundary_coordinates r hr G U hU hG (e p.val).val hpU _ hD.hasFDerivAt hsur
  have hsame : j.IsImage (halfSpaceSet ((n + k) + 1)) (halfSpaceSet ((n + k) + 1)) := by
    intro z hz
    change 0 ≤ j z (Fin.last (n + k)) ↔ 0 ≤ z (Fin.last (n + k))
    rw [hjlast z hz]
  let jH := SmoothManifolds.BoundaryInverse.restrictInvariant j _ hsame (e p.val)
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp
    (heq.and ((hf p.val).1.preimage_mem_nhds (d.open_source.mem_nhds hdp)))
  let c : ModelChart ((n + k) + 1) .halfSpace M := (e.restrOpen V hV).trans jH
  have hform (x : M) (hx : x ∈ c.source) :
      (e x).val ∈ j.source ∧ (c x).val = j (e x).val :=
    ⟨hx.2, SmoothManifolds.BoundaryInverse.restrictInvariant_val j _ hsame (e p.val) (e x) hx.2⟩
  refine ⟨c, compatible_of_model_change hA he c j hj hji (fun _ hx => hx.1.1) hform,
    ⟨⟨hep, hpV⟩, hpj⟩, fun _ hx => hx.1.1, fun _ hx => (hVsub hx.1.2).2, ?_⟩
  intro x hx
  rw [(hform x hx).2]
  have hxj := (hform x hx).1
  refine ⟨hjlast _ hxj, fun i => ?_⟩
  have hGx : G (e x).val = (d (f x)).val := (hVsub hx.1.2).1
  have hGp : G (e p.val).val = (d (f p.val)).val := heq.eq_of_nhds
  rw [hjfirst _ hxj i, hGx, hGp]

theorem boundary_level_coordinates : boundary_level_coordinatesType.{u,v} := by
  intro n k b M N _ _ r hr A B hA hB f hf p hreg e he d hd hep hdp
  exact boundary_submersion_coordinates hr hA hB hf p (hreg p rfl) e he d hd hep hdp

private theorem fiber_dimension {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {A : Set (ModelChart m a M)} (hA : IsAtlas A) (p : M) (Q : FiberModel A p) :
    letI := Q.group; letI := Q.module
    FiniteDimensional ℝ (CoordinateTangent A p) ∧ Module.finrank ℝ (CoordinateTangent A p) = m := by
  letI := Q.group; letI := Q.module
  obtain ⟨e, he, hp⟩ := hA p
  let E := Q.coordinates e he hp
  exact ⟨E.symm.finiteDimensional, E.finrank_eq.trans (Module.finrank_fin_fun ℝ)⟩

private theorem submersion_dimension {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {A : Set (ModelChart m a M)}
    {B : Set (ModelChart n b N)} (hA : IsAtlas A) (hB : IsAtlas B)
    {f : M → N} {p : M} (hs : IsSubmersionAtValue A B f p) : n ≤ m := by
  obtain ⟨_, P, Q, L, hL, hsur⟩ := hs
  letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
  letI := (fiber_dimension hA p P).1
  have h := LinearMap.finrank_le_finrank_of_surjective (f := L) hsur
  simpa only [(fiber_dimension hA p P).2, (fiber_dimension hB (f p) Q).2] using h

private theorem constant_chartDerivative {m n : ℕ} {a b : ModelKind} {M : Type u}
    {N : Type v} [TopologicalSpace M] [TopologicalSpace N] (f : M → N) (p : M)
    (hf : ∀ x, f x = f p) (e : ModelChart m a M) (d : ModelChart n b N)
    (hp : p ∈ e.source) : chartDerivative e d f p = 0 :=
  SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ p hp _
    ⟨fun _ => (d (f p)).val, hasFDerivAt_const _ _, Eventually.of_forall fun x => congrArg (fun z => (d z).val) (hf x).symm⟩

private theorem constant_coordinateDifferential {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)} (hA : IsAtlas A) (hB : IsAtlas B)
    (f : M → N) (p : M) (hf : ∀ x, f x = f p) (P : FiberModel A p) (Q : FiberModel B (f p)) :
    letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
    coordinateDifferentialValue hA hB f p P Q = 0 := by
  letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
  unfold coordinateDifferentialValue Specs.Geo06.FiniteRegularityTangent.coordinateDifferential
  dsimp only
  rw [constant_chartDerivative f p hf _ _ (hA p).choose_spec.2]
  simp

theorem finite_fiber_tangent : finite_fiber_tangentType.{u,v} := by
  intro m n a b c M N _ _ r hr A B hA hB f hf y hy R hR hemb p P Q T
  letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
  letI := T.group; letI := T.module
  dsimp only
  let K := coordinateDifferentialValue hR.1 hA.1 Subtype.val p P Q
  let L := coordinateDifferentialValue hA.1 hB.1 f p.val Q T
  change Function.Injective K ∧ LinearMap.range K = LinearMap.ker L
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hR₁ := atlas_one hr' hR
  have hA₁ := atlas_one hr' hA
  have hB₁ := atlas_one hr' hB
  have hι := map_at_one hr (hemb.2 p)
  have hf₁ := map_at_one hr (hf p.val)
  have hi : Function.Injective K :=
    (Geo06.ManifoldMapClasses.full_tangent_invariants hR₁ hA₁ Subtype.val p hι P Q).2.1.mp
      (hemb.1.1 p)
  have hs : Function.Surjective L :=
    (Geo06.ManifoldMapClasses.full_tangent_invariants hA₁ hB₁ f p.val hf₁ Q T).2.2.mp
      (hy p.val p.property)
  have hzero : L.comp K = 0 :=
    (Geo06.FiniteRegularityTangent.coordinateDifferential_comp
      hR₁ hA₁ hB₁ Subtype.val f p hι hf₁ P Q T).symm.trans
      (constant_coordinateDifferential hR.1 hB.1 _ p
        (fun x => x.property.trans p.property.symm) P T)
  have hle : LinearMap.range K ≤ LinearMap.ker L := LinearMap.range_le_ker_iff.mpr hzero
  have hPd := fiber_dimension hR.1 p P
  have hQd := fiber_dimension hA.1 p.val Q
  have hTd := fiber_dimension hB.1 (f p.val) T
  letI := hQd.1
  have hker := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hTd.2, hQd.2] at hker
  have hK := (LinearMap.finrank_range_of_inj hi).trans hPd.2
  exact ⟨hi, Submodule.eq_of_le_of_finrank_eq hle (by omega)⟩

open SmoothManifolds.LocalCoordinateExtension (comp of_le)
open SmoothManifolds.SliceData
open Specs.Geo06.InteriorConstantRank (CompatibleCoordinates)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.IntrinsicBoundary (mixedManifoldInteriorValue)

private theorem compatible_full_coordinates {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas r A)
    {e : ModelChart m a M} (he : e ∈ A)
    (c : OpenPartialHomeomorph M (Specs.Geo06.InteriorConstantRank.E m))
    (B : Specs.Geo06.InteriorConstantRank.E m ≃L[ℝ] Euclidean m)
    (hc : CompatibleCoordinates r e c) :
    CompatibleChart r A (SmoothManifolds.RegularLevels.chartOfCoordinates c B) := by
  obtain ⟨j, hj, hji, hsub, hforward, htarget, hinverse⟩ := hc
  intro d hd p hpd hp
  have hpe := (hsub hp).1
  have hpc : c p ∈ j.target := htarget (c.map_source hp)
  let C := SmoothManifolds.RegularLevels.chartOfCoordinates c B
  have hec : ChartContDiffAt r e C id p := by
    refine ⟨j.source, j.open_source, (hforward p hp).1,
      (fun z => B (j z)), B.contDiff.comp_contDiffOn hj, ?_⟩
    filter_upwards [c.open_source.mem_nhds hp] with x hx
    change B (j (e x).val) = B (c x)
    rw [(hforward x hx).2]
  have hce : ChartContDiffAt r C e id p := by
    refine ⟨B.symm ⁻¹' j.target, j.open_target.preimage B.symm.continuous, ?_,
      (fun z => j.symm (B.symm z)), hji.comp B.symm.contDiff.contDiffOn (fun _ h => h), ?_⟩
    · change B.symm (B (c p)) ∈ j.target
      simpa only [B.symm_apply_apply] using hpc
    · filter_upwards [c.open_source.mem_nhds hp] with x hx
      change j.symm (B.symm (B (c x))) = (e x).val
      rw [B.symm_apply_apply]
      have h := hinverse (c x) (c.map_source hx)
      rw [c.left_inv hx] at h
      exact h.symm
  exact ⟨comp hec (SmoothManifolds.chartContDiffAt_of_compatible (hA.2 d hd e he) hpd hpe),
    comp (SmoothManifolds.chartContDiffAt_of_compatible (hA.2 e he d hd) hpe hpd) hce⟩

private theorem interior_of_not_boundary {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {A : Set (ModelChart m a M)} (hA : IsAtlas A)
    {p : M} (hp : p ∉ atlasBoundary A) :
    p ∈ mixedManifoldInteriorValue ((fun e => (⟨a, e⟩ : MixedModelChartValue m M)) '' A) := by
  obtain ⟨e, he, hep⟩ := hA p
  refine ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hep, ?_⟩
  have hnf : (e p).val ∉ modelFace m a :=
    fun h => hp (mem_atlasBoundary.mpr ⟨e, he, hep, h⟩)
  simpa only [mem_modelFace_iff_not_mem_interior, not_not] using hnf

/-- At an interior point the exact local fiber is the full coordinate slice. -/
theorem full_level_slice {n k : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart (n + k) a M)} {B : Set (ModelChart n b N)}
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B) (hTb : atlasBoundary B = ∅)
    {f : M → N} (hf : ManifoldContDiff r A B f) {y : N} (hy : IsRegularValueValue A B f y)
    (p : fiber f y) (hp : p.val ∉ atlasBoundary A) :
    ∃ d : ModelChart (n + k) .euclidean M,
      CompatibleChart r A d ∧ p.val ∈ d.source ∧ IsSliceChart (fiber f y) k .euclidean d := by
  have hpEq : f p.val = y := p.property
  have hfp : f p.val ∉ atlasBoundary B := by simp [hTb]
  obtain ⟨_, ⟨e, he, _, _, c, t, hcoords, _⟩, _⟩ :=
    Geo06.InteriorConstantRank.interior_submersion r hr hA hB f hf p.val
      (interior_of_not_boundary hA.1 hp) (interior_of_not_boundary hB.1 hfp) (hy _ hpEq)
  obtain ⟨hc, _, hpc, _, hpt, ht0, hmap, hform⟩ := hcoords
  let P := (SmoothManifolds.InteriorConstantRank.toL2 (n + k)).symm.trans
    (SmoothManifolds.RegularLevels.blockLinear n k)
  let C := SmoothManifolds.RegularLevels.chartOfCoordinates c P
  have hslice (x : M) (hx : x ∈ C.source) :
      x ∈ fiber f y ↔ (C x).val ∈ coordinateSlice k (n + k) .euclidean := by
    have hn := hform (c x) (c.map_source hx)
    rw [c.left_inv hx] at hn
    change f x = y ↔ SmoothManifolds.RegularLevels.blockLinear n k
      ((SmoothManifolds.InteriorConstantRank.toL2 (n + k)).symm (c x)) ∈ _
    rw [SmoothManifolds.RegularLevels.blockLinear_slice_iff]
    change f x = y ↔ Specs.Geo06.InteriorConstantRank.normalProjection (n + k) n n (c x) = 0
    rw [← hn]
    constructor
    · intro h
      rw [h, ← hpEq, ht0]
    · intro h
      apply t.injOn (hmap hx) (hpEq ▸ hpt)
      rw [h, ← hpEq, ht0]
  refine ⟨C, compatible_full_coordinates hA he c P hc, hpc, by omega, by simp, ?_⟩
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
    exact ⟨C.map_source hxc, (hslice x hxc).mp hx⟩
  · rintro ⟨hz, hs⟩
    refine ⟨C.symm z, ⟨(hslice _ (C.map_target hz)).mpr ?_, C.map_target hz⟩, C.right_inv hz⟩
    rw [C.right_inv hz]
    exact hs

/-- Local inclusion and coordinate projection on the subtype, tested in each
ambient chart. The local projection supplies a left inverse on coordinates. -/
private def LevelChart {k m : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞) (A : Set (ModelChart m b M)) {s : Set M} (c : ModelChart k a s) : Prop :=
  (∀ p ∈ c.source, ∀ e ∈ A, p.val ∈ e.source →
    ChartContDiffAt r c e Subtype.val p ∧
    LocalCoordinateExtension r (fun q : s => (e q.val).val) (fun q => (c q).val) p) ∧
  ∀ p ∈ c.source, (c p).val ∈ modelFace k a ↔ p.val ∈ atlasBoundary A

private theorem local_inclusion_germs {k m : ℕ} {a b d : ModelKind}
    {M : Type u} [TopologicalSpace M] {A : Set (ModelChart m b M)} {s : Set M}
    {r : ℕ∞} {C : ModelChart m d M} (hC : CompatibleChart r A C)
    {c : ModelChart k a s} {p : s} (hp : p.val ∈ C.source)
    (hi : ChartContDiffAt r c C Subtype.val p)
    (hj : LocalCoordinateExtension r (fun q : s => (C q.val).val) (fun q => (c q).val) p)
    {e : ModelChart m b M} (he : e ∈ A) (hep : p.val ∈ e.source) :
    ChartContDiffAt r c e Subtype.val p ∧
    LocalCoordinateExtension r (fun q : s => (e q.val).val) (fun q => (c q).val) p :=
  ⟨comp (restrict_germ (p := p) (hC e he p.val hep hp).2) hi,
    comp hj (restrict_germ (p := p) (hC e he p.val hep hp).1)⟩

private theorem compatible_face {m : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas r A)
    {c : ModelChart m b M} (hc : CompatibleChart r A c) {p : M} (hp : p ∈ c.source) :
    (c p).val ∈ modelFace m b ↔ p ∈ atlasBoundary A := by
  obtain ⟨e, he, hep⟩ := hA.1 p
  exact (Geo06.IntrinsicBoundary.modelFace_chart_independent hr c e p hp hep
    (hc e he p hep hp).2 (hc e he p hep hp).1).trans (face_iff hr hA he hep).symm

private theorem interior_level_chart {n k : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart (n + k) a M)} {B : Set (ModelChart n b N)}
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B) (hTb : atlasBoundary B = ∅)
    {f : M → N} (hf : ManifoldContDiff r A B f) {y : N} (hy : IsRegularValueValue A B f y)
    (p : fiber f y) (hp : p.val ∉ atlasBoundary A) :
    ∃ c : ModelChart k a (fiber f y), p ∈ c.source ∧ LevelChart r A c := by
  obtain ⟨d, hd, hpd, hs⟩ := full_level_slice hr hA hB hTb hf hy p hp
  let hne : Nonempty {z : fiber f y // z.val ∈ d.source} := ⟨⟨p, hpd⟩⟩
  let C := SmoothManifolds.SliceStructures.restrictedSliceChart d hs hne
  obtain ⟨c, hpc, href⟩ := SmoothManifolds.SliceStructures.model_refinement
    (a := a) C (Or.inl rfl) p hpd
  refine ⟨c, hpc, ?_, ?_⟩
  · intro z hz e he hze
    obtain ⟨hzC, hcd, hdc⟩ := href z hz
    apply local_inclusion_germs hd hzC _ _ he hze
    · exact comp (of_le (SmoothManifolds.SliceStructures.restrictedSliceChart_inclusion
        d hs hne z hzC) le_top) (of_le hcd le_top)
    · exact comp (of_le hdc le_top) (of_le
        (SmoothManifolds.SliceStructures.restrictedSliceChart_projection d hs hne z hzC) le_top)
  · intro z hz
    obtain ⟨hzC, hcd, hdc⟩ := href z hz
    have hc := Geo06.IntrinsicBoundary.modelFace_chart_independent hr c C z hz hzC
      (of_le hcd le_top) (of_le hdc le_top)
    rw [hc, ← compatible_face hr hA hd hzC]
    simp [modelFace]

private theorem boundary_level_chart {n k : ℕ} {b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart ((n + k) + 1) .halfSpace M)} {B : Set (ModelChart n b N)}
    (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    {f : M → N} (hf : ManifoldContDiff r A B f) {y : N}
    (hy : IsRegularValueValue (boundaryAtlas A) B (fun q => f q.val) y)
    (p : fiber f y) (hp : p.val ∈ atlasBoundary A) :
    ∃ c : ModelChart (k + 1) .halfSpace (fiber f y), p ∈ c.source ∧ LevelChart r A c := by
  let q : atlasBoundary A := ⟨p.val, hp⟩
  have hpEq : f p.val = y := p.property
  obtain ⟨e, he, hep⟩ := hA.1 p.val
  obtain ⟨d, hd, hdp⟩ := hB.1 (f p.val)
  obtain ⟨C, hC, hpC, _, hmap, hcoords⟩ :=
    boundary_submersion_coordinates hr hA hB hf q (hy q hpEq) e he d hd hep hdp
  have hs (x : M) (hx : x ∈ C.source) :
      x ∈ fiber f y ↔ ∀ i : Fin n, (C x).val (Fin.castAdd (k + 1) i) = 0 := by
    have hfirst (i : Fin n) : (C x).val (Fin.castAdd (k + 1) i) =
        ((d (f x)).val - (d (f p.val)).val) i := hcoords x hx |>.2 i
    constructor
    · intro h i
      rw [hfirst, (show f x = y from h), hpEq, sub_self]
      rfl
    · intro hz
      change f x = y
      rw [← hpEq]
      apply d.injOn (hmap hx) hdp
      apply Subtype.ext
      funext i
      exact sub_eq_zero.mp ((hfirst i).symm.trans (hz i))
  let hne : Nonempty {z : fiber f y // z.val ∈ C.source} := ⟨⟨p, hpC⟩⟩
  let c := SmoothManifolds.BoundaryRegularLevels.restrictedHalfSpaceSliceChart (n := n) (k := k) C hs hne
  refine ⟨c, hpC, ?_, ?_⟩
  · intro z hz e he hze
    exact local_inclusion_germs hC hz
      (of_le (SmoothManifolds.BoundaryRegularLevels.restrictedHalfSpaceSliceChart_inclusion (n := n) (k := k)
        C hs hne z hz) le_top)
      (of_le (SmoothManifolds.BoundaryRegularLevels.restrictedHalfSpaceSliceChart_projection (n := n) (k := k)
        C hs hne z) le_top) he hze
  · intro z hz
    exact (SmoothManifolds.BoundaryRegularLevels.restrictedHalfSpaceSliceChart_face (n := n) (k := k) C hs hne z).trans
      (compatible_face hr hA hC hz)

private theorem injective_of_coordinate_retraction {k m : ℕ} {a b : ModelKind} {M : Type u}
    [TopologicalSpace M] {s : Set M} {r : ℕ∞} (hr : 1 ≤ r)
    (c : ModelChart k a s) (e : ModelChart m b M) (p : s) (hp : p ∈ c.source)
    (hi : ChartContDiffAt r c e Subtype.val p)
    (hj : LocalCoordinateExtension r (fun q : s => (e q.val).val) (fun q => (c q).val) p) :
    Function.Injective (chartDerivative c e Subtype.val p) := by
  obtain ⟨F, hF, hFe⟩ :=
    SmoothManifolds.FiniteRegularity.chartDerivative_exists r hr c e Subtype.val p hi
  obtain ⟨V, hV, hpV, G, hG, hGc⟩ := hj
  have hDG := (hG.contDiffAt (hV.mem_nhds hpV)).differentiableAt
    (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
  have hbase := hFe.eq_of_nhds
  have hD₀ : HasFDerivAt G (fderiv ℝ G (e p.val).val) (F (c p).val) := by
    rw [hbase]
    exact hDG.hasFDerivAt
  have hid := SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c
    (fun q => (c q).val) p hp _ ⟨G ∘ F, hD₀.comp _ hF, (hFe.fun_comp G).trans hGc⟩
  have hin := SmoothManifolds.FiniteRegularity.chartDerivative_id c p hp
  change coordinateDerivative c (fun q => (c q).val) p = _ at hin
  rw [hin] at hid
  intro z w h
  have hw := congrArg (fderiv ℝ G (e p.val).val) h
  change ((fderiv ℝ G (e p.val).val).comp (chartDerivative c e Subtype.val p)) z =
    ((fderiv ℝ G (e p.val).val).comp (chartDerivative c e Subtype.val p)) w at hw
  rw [← hid] at hw
  exact hw

private theorem glue_level_charts {k m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {s : Set M} {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas r A)
    (hlocal : ∀ p : s, ∃ c : ModelChart k a s, p ∈ c.source ∧ LevelChart r A c) :
    ∃ R : Set (ModelChart k a s), IsContDiffAtlas r R ∧
      IsContDiffEmbeddedInclusionValue R A r ∧ atlasBoundary R = Subtype.val ⁻¹' atlasBoundary A := by
  let R : Set (ModelChart k a s) := {c | LevelChart r A c}
  have hcover : IsAtlas R := by
    intro p
    obtain ⟨c, hp, hc⟩ := hlocal p
    exact ⟨c, hc, hp⟩
  have htrans (c d : ModelChart k a s) (hc : c ∈ R) (hd : d ∈ R)
      (p : s) (hp : p ∈ c.source) (hq : p ∈ d.source) : ChartContDiffAt r c d id p := by
    obtain ⟨e, he, hep⟩ := hA.1 p.val
    exact comp (hd.1 p hq e he hep).2 (hc.1 p hp e he hep).1
  have hR : IsContDiffAtlas r R :=
    ⟨hcover, fun c hc d hd =>
      SmoothManifolds.contDiffCompatible_of_germs (htrans c d hc hd) (htrans d c hd hc)⟩
  have hf : ManifoldContDiff r R A Subtype.val := fun p =>
    ⟨continuous_subtype_val.continuousAt, fun c hc e he hp hep => (hc.1 p hp e he hep).1⟩
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have himm (p : s) : IsImmersionAtValue R A Subtype.val p := by
    obtain ⟨c, hc, hp⟩ := hcover p
    obtain ⟨e, he, hep⟩ := hA.1 p.val
    obtain ⟨hi, hj⟩ := hc.1 p hp e he hep
    exact (Geo06.ManifoldMapClasses.chart_invariants (atlas_one hr' hR) (atlas_one hr' hA)
      Subtype.val p (map_at_one hr (hf p)) c e hc he hp hep).2.1.mpr
      (injective_of_coordinate_retraction hr c e p hp hi hj)
  refine ⟨R, hR, ⟨⟨himm, Subtype.val_injective,
    Topology.IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩, hf⟩, ?_⟩
  ext p
  obtain ⟨c, hc, hp⟩ := hcover p
  exact (face_iff hr hR hc hp).trans (hc.2 p hp)

theorem finite_fiber_structure : finite_fiber_structureType.{u,v} := by
  intro m n a b M N _ _ _ _ _ _ r hr A B hA hB hTb f hf y hy hyB
  have hAb := finite_boundary_atlas r hr A hA
  have hcl : IsClosed (fiber f y) := isClosed_singleton.preimage (continuous_iff_continuousAt.mpr
    fun p => (hf p).1)
  have hdim (p : fiber f y) : n ≤ m := submersion_dimension hA.1 hB.1 (hy p.val p.property)
  have hbdim (p : fiber f y) (hp : p.val ∈ atlasBoundary A) : 0 < m ∧ n ≤ m - 1 := by
    refine ⟨?_, submersion_dimension hAb.1.1 hB.1 (hyB ⟨p.val, hp⟩ p.property)⟩
    by_contra h
    have hm : m = 0 := by omega
    subst m
    exact (Set.ext_iff.mp (atlasBoundary_zero A) p.val).mp hp
  refine ⟨hcl, fun h => Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
    (not_le_of_gt h) (hdim ⟨p, hp⟩), fun ⟨p, hp, hpb⟩ => hbdim ⟨p, hp⟩ hpb, ?_⟩
  have hlocal (p : fiber f y) : ∃ c : ModelChart (m - n) a (fiber f y),
      p ∈ c.source ∧ LevelChart r A c := by
    by_cases hp : p.val ∈ atlasBoundary A
    · cases a with
      | euclidean => exact False.elim ((Set.ext_iff.mp (atlasBoundary_euclidean A) p.val).mp hp)
      | halfSpace =>
        have hb := hbdim p hp
        obtain ⟨k, hm⟩ : ∃ k, m = (n + k) + 1 := ⟨m - 1 - n, by omega⟩
        subst m
        have h : (n + k + 1) - n = k + 1 := by omega
        rw [h]
        exact boundary_level_chart hr hA hB hf hyB p hp
    · obtain ⟨k, hm⟩ : ∃ k, m = n + k := ⟨m - n, by have := hdim p; omega⟩
      subst m
      have h : (n + k) - n = k := by omega
      rw [h]
      exact interior_level_chart hr hA hB hTb hf hy p hp
  obtain ⟨R, hR, hemb, hb⟩ := glue_level_charts hr hA hlocal
  exact ⟨R, hR, hemb, hb, fun ⟨p, hp⟩ => Nat.sub_add_cancel (hdim ⟨p, hp⟩),
    finite_boundary_atlas r hr R hR⟩

private theorem boundary_projection {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas r A)
    {p : atlasBoundary A} {d : ModelChart (m - 1) .euclidean (atlasBoundary A)}
    (hd : d ∈ boundaryAtlas A) (hp : p ∈ d.source) :
    ∃ e ∈ A, p.val ∈ e.source ∧
      LocalCoordinateExtension r (fun q : atlasBoundary A => (e q.val).val)
        (fun q => (d q).val) p := by
  cases m with
  | zero => exact False.elim ((Set.ext_iff.mp (atlasBoundary_zero A) p.val).mp p.property)
  | succ m =>
    cases a with
    | euclidean =>
      exact False.elim ((Set.ext_iff.mp (atlasBoundary_euclidean A) p.val).mp p.property)
    | halfSpace =>
      obtain ⟨_, e, he, hs, _, hc⟩ := hd
      have hep : p.val ∈ e.source := by simpa only [hs, mem_preimage] using hp
      exact ⟨e, he, hep, (face_germs hr hA he hs hc hp).2⟩

private theorem boundary_lift_regular {m k : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas r A)
    {B : Set (ModelChart k b N)} {g : N → M} (hg : ManifoldContDiff r B A g)
    (hface : ∀ z, g z ∈ atlasBoundary A) :
    ManifoldContDiff r B (boundaryAtlas A) (fun z => ⟨g z, hface z⟩) := by
  let lift : N → atlasBoundary A := fun z => ⟨g z, hface z⟩
  intro p
  have hcont : ContinuousAt lift p :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hg p).1
  refine ⟨hcont, ?_⟩
  intro c hc d hd hp hdp
  obtain ⟨e, he, hep, hproj⟩ := boundary_projection hr hA hd hdp
  have hrestr : LocalCoordinateExtension r (fun z : N => (e (g z)).val)
      (fun z => (d (lift z)).val) p := by
    obtain ⟨U, hU, hpU, F, hF, hFeq⟩ := hproj
    exact ⟨U, hU, hpU, F, hF, hFeq.comp_tendsto hcont⟩
  exact comp hrestr ((hg p).2 c hc e he hp hep)

private theorem boundary_differential_injective {m : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas r A)
    (hAb : IsContDiffAtlas r (boundaryAtlas A)) (p : atlasBoundary A)
    (P : FiberModel (boundaryAtlas A) p) (Q : FiberModel A p.val) :
    letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
    Function.Injective (coordinateDifferentialValue hAb.1 hA.1 Subtype.val p P Q) := by
  letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hA₁ := atlas_one hr' hA
  have hAb₁ := atlas_one hr' hAb
  have hf := (finite_boundary_atlas r hr A hA).2
  have hf₁ := map_at_one hr (hf p)
  obtain ⟨d, hd, hdp⟩ := hAb.1 p
  obtain ⟨e, he, hep, hproj⟩ := boundary_projection hr hA hd hdp
  have hi := (Geo06.ManifoldMapClasses.chart_invariants hAb₁ hA₁ Subtype.val p
    hf₁ d e hd he hdp hep).2.1.mpr
    (injective_of_coordinate_retraction hr d e p hdp ((hf p).2 d hd e he hdp hep) hproj)
  exact (Geo06.ManifoldMapClasses.full_tangent_invariants hAb₁ hA₁ Subtype.val p
    hf₁ P Q).2.1.mp hi

theorem finite_boundary_fiber_tangent : finite_boundary_fiber_tangentType.{u,v} := by
  intro m n a b c M N _ _ r hr A B hA hB f hf y hy hyB R hR hemb hface hAb hRb p
  dsimp only
  intro P Q T D
  letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
  letI := T.group; letI := T.module; letI := D.group; letI := D.module
  let q : atlasBoundary A := ⟨p.val.val, (Set.ext_iff.mp hface p.val).mp p.property⟩
  let g : atlasBoundary R → M := fun z => z.val.val
  let j : atlasBoundary R → atlasBoundary A :=
    fun z => ⟨g z, (Set.ext_iff.mp hface z.val).mp z.property⟩
  let J := coordinateDifferentialValue hRb.1 hA.1 g p P Q
  let I := coordinateDifferentialValue hAb.1 hA.1 Subtype.val q D Q
  let L := coordinateDifferentialValue hA.1 hB.1 f p.val.val Q T
  change Function.Injective J ∧ LinearMap.range J = LinearMap.ker L ⊓ LinearMap.range I
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hA₁ := atlas_one hr' hA
  have hB₁ := atlas_one hr' hB
  have hAb₁ := atlas_one hr' hAb
  have hR₁ := atlas_one hr' hR
  have hRb₁ := atlas_one hr' hRb
  have hιA := (finite_boundary_atlas r hr A hA).2
  have hιR := (finite_boundary_atlas r hr R hR).2
  have hg : ManifoldContDiff r (boundaryAtlas R) A g :=
    SmoothManifolds.manifoldContDiff_comp r _ _ _ hR.1 Subtype.val Subtype.val hιR hemb.2
  have hj : ManifoldContDiff r (boundaryAtlas R) (boundaryAtlas A) j :=
    boundary_lift_regular hr hA hg (fun z => (Set.ext_iff.mp hface z.val).mp z.property)
  have hiI : Function.Injective I := boundary_differential_injective hr hA hAb q D Q
  obtain ⟨E⟩ := Geo06.FiniteRegularityTangent.fiberModel_exists r hr R hR p.val
  letI := E.group; letI := E.module
  let H := coordinateDifferentialValue hRb.1 hR.1 Subtype.val p P E
  let K := coordinateDifferentialValue hR.1 hA.1 Subtype.val p.val E Q
  have hH : Function.Injective H := boundary_differential_injective hr hR hRb p P E
  have hK : Function.Injective K :=
    (finite_fiber_tangent r hr A B hA hB f hf y hy R hR hemb p.val E Q T).1
  have hJ : J = K.comp H := Geo06.FiniteRegularityTangent.coordinateDifferential_comp
    hRb₁ hR₁ hA₁ Subtype.val Subtype.val p (map_at_one hr (hιR p))
    (map_at_one hr (hemb.2 p.val)) P E Q
  have hiJ : Function.Injective J := hJ.symm ▸ hK.comp hH
  have hzero : L.comp J = 0 :=
    (Geo06.FiniteRegularityTangent.coordinateDifferential_comp hRb₁ hA₁ hB₁ g f p
      (map_at_one hr (hg p)) (map_at_one hr (hf p.val.val)) P Q T).symm.trans
      (constant_coordinateDifferential hRb.1 hB.1 _ p
        (fun z => z.val.property.trans p.val.property.symm) P T)
  have hJ' : J = I.comp (coordinateDifferentialValue hRb.1 hAb.1 j p P D) :=
    Geo06.FiniteRegularityTangent.coordinateDifferential_comp hRb₁ hAb₁ hA₁ j Subtype.val p
      (map_at_one hr (hj p)) (map_at_one hr (hιA q)) P D Q
  have hle : LinearMap.range J ≤ LinearMap.ker L ⊓ LinearMap.range I :=
    le_inf (LinearMap.range_le_ker_iff.mpr hzero) (hJ'.symm ▸ LinearMap.range_comp_le_range _ _)
  have hfB := SmoothManifolds.manifoldContDiffAt_comp hA.1
    (hιA q) (hf p.val.val)
  have hsur₀ := (Geo06.ManifoldMapClasses.full_tangent_invariants hAb₁ hB₁
      (f ∘ Subtype.val) q (map_at_one hr hfB) D T).2.2.mp (hyB q p.val.property)
  have hLI : coordinateDifferentialValue hAb.1 hB.1 (f ∘ Subtype.val) q D T = L.comp I :=
    Geo06.FiniteRegularityTangent.coordinateDifferential_comp hAb₁ hA₁ hB₁ Subtype.val f q
      (map_at_one hr (hιA q)) (map_at_one hr (hf p.val.val)) D Q T
  have hsur : Function.Surjective (L.comp I) := hLI ▸ hsur₀
  have hDd := fiber_dimension hAb.1 q D
  have hQd := fiber_dimension hA.1 p.val.val Q
  have hTd := fiber_dimension hB.1 (f p.val.val) T
  have hPd := fiber_dimension hRb.1 p P
  letI := hDd.1
  letI := hQd.1
  have hdim := SmoothManifolds.BoundaryRegularLevels.kernel_intersection_dimension I L hiI hsur
  rw [hTd.2, hDd.2] at hdim
  have hJdim := (LinearMap.finrank_range_of_inj hiJ).trans hPd.2
  have hsub : m - n - 1 = m - 1 - n := by omega
  have hdimJ : Module.finrank ℝ (LinearMap.range J) = m - n - 1 := hJdim
  have hdimI : Module.finrank ℝ (LinearMap.ker L ⊓ LinearMap.range I : Submodule ℝ _) =
      m - 1 - n := Nat.eq_sub_of_add_eq hdim
  exact ⟨hiJ, Submodule.eq_of_le_of_finrank_eq hle (hdimJ.trans (hsub.trans hdimI.symm))⟩

theorem finite_zero_target_clopen : finite_zero_target_clopenType.{u,v} := by
  intro m a b M N _ _ _ r A B hB f hf y
  obtain ⟨d, _, hy⟩ := hB y
  have hs : d.source = {y} := by
    ext x
    constructor
    · intro hx
      exact d.injOn hx hy (Subsingleton.elim _ _)
    · rintro rfl
      exact hy
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  exact ⟨(hs ▸ d.open_source).preimage hcont, isClosed_singleton.preimage hcont⟩

theorem smooth_tangent_transport : smooth_tangent_transportType.{u} := by
  intro k m n a b c P M N _ _ _ R S T g f hg hf p
  dsimp only
  intro F G H
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  letI := H.group; letI := H.module
  have h1 : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by simp
  have hA := atlas_one h1 R.smoothStructure.property.1
  have hB := atlas_one h1 S.smoothStructure.property.1
  have hC := atlas_one h1 T.smoothStructure.property.1
  obtain ⟨E₀, E, _, hE, hgE⟩ :=
    Geo06.ManifoldMapClasses.smooth_differential_comparison R S hA hB
      Subset.rfl Subset.rfl g hg p F G
  obtain ⟨E', E₁, hE', _, hfE⟩ :=
    Geo06.ManifoldMapClasses.smooth_differential_comparison S T hB hC
      Subset.rfl Subset.rfl f hf (g p) G H
  obtain ⟨e, he, hu⟩ := Geo06.FiniteRegularityTangent.smoothFiberComparison_exists
    S hB.1 Subset.rfl (g p) G
  have heq : E' = E := (hu E' hE').trans (hu E hE).symm
  rw [heq] at hfE
  let K := coordinateDifferentialValue hA.1 hB.1 g p F G
  let L := coordinateDifferentialValue hB.1 hC.1 f (g p) G H
  let Kg := Specs.Geo06.TangentDifferential.differentialValue R S g hg p
  let Lg := Specs.Geo06.TangentDifferential.differentialValue S T f hf (g p)
  refine ⟨E, hE, ?_, ?_⟩
  · change (LinearMap.range K).map E.toLinearMap = LinearMap.range Kg
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨E₀ x, (hgE x).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := E₀.surjective x
      exact ⟨K y, ⟨y, rfl⟩, hgE y⟩
  · change (LinearMap.ker L).map E.toLinearMap = LinearMap.ker Lg
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change Lg (E x) = 0
      rw [← hfE x, (show L x = 0 from hx), map_zero]
    · intro hz
      obtain ⟨x, rfl⟩ := E.surjective z
      refine ⟨x, ?_, rfl⟩
      change L x = 0
      apply E₁.injective
      rw [map_zero, hfE x]
      exact hz

/-- The finite-atlas face predicate specializes to the smooth intrinsic boundary. -/
theorem atlasBoundary_eq_intrinsicBoundary {m : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] (S : SmoothManifold m a M) :
    atlasBoundary S.smoothStructure.val = intrinsicBoundary S := by
  ext p
  exact mem_atlasBoundary

open Specs.Geo06.SmoothAtlases (chartToHalfSpace IsMixedContDiffAtlas ModelTransitionContDiff)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)

/-- Uniformizing a mixed atlas at its given order preserves the intrinsic
boundary. The model change has no face in its target, so the half-space charts
of the original atlas are exactly the converted charts that can contribute to
the boundary atlas. -/
theorem mixed_atlas_model_for_levels {m : ℕ} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} {A : Set (MixedModelChartValue m M)} (hA : IsMixedContDiffAtlas r A) :
    ∃ T : OpenPartialHomeomorph (ModelSpace m .euclidean) (ModelSpace m .halfSpace),
      T.source = univ ∧ ModelTransitionContDiff r T ∧
      IsContDiffAtlas r (chartToHalfSpace T '' A) ∧
      (∀ x ∈ T.target, x.val ∉ modelFace m .halfSpace) ∧
      atlasBoundary (chartToHalfSpace T '' A) = mixedIntrinsicBoundaryValue A := by
  obtain ⟨T, hT, hTs, hTarget⟩ := Geo06.SmoothAtlases.exists_modelChange m
  have hNoFace : ∀ x ∈ T.target, x.val ∉ modelFace m .halfSpace := by
    cases m with
    | zero => simp [modelFace, halfSpaceFace]
    | succ m =>
      intro x hx hface
      rw [hTarget.1] at hx
      exact (ne_of_gt hx) hface
  refine ⟨T, hT, hTs r, (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace
    hT (hTs r) A).mp hA, hNoFace, ?_⟩
  ext p
  rw [mem_atlasBoundary]
  constructor
  · rintro ⟨_, ⟨⟨kind, e⟩, he, rfl⟩, hp, hface⟩
    cases kind with
    | euclidean =>
      exact False.elim (hNoFace (T (e p)) (T.map_source hp.2) hface)
    | halfSpace =>
      exact ⟨⟨.halfSpace, e⟩, he, hp, hface⟩
  · rintro ⟨⟨kind, e⟩, he, hp, hface⟩
    cases kind with
    | euclidean => exact False.elim hface
    | halfSpace => exact ⟨e, ⟨⟨.halfSpace, e⟩, he, rfl⟩, hp, hface⟩

theorem boundaryAtlas_chartToHalfSpace {m : ℕ} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) (A : Set (MixedModelChartValue (m + 1) M))
    (T : OpenPartialHomeomorph (ModelSpace (m + 1) .euclidean) (ModelSpace (m + 1) .halfSpace))
    (hNoFace : ∀ x ∈ T.target, x.val ∉ modelFace (m + 1) .halfSpace)
    (hA : IsContDiffAtlas r (chartToHalfSpace T '' A)) :
    boundaryAtlas (chartToHalfSpace T '' A) =
      faceRestrictionAtlasValue (atlasBoundary (chartToHalfSpace T '' A))
        {e | (⟨.halfSpace, e⟩ : MixedModelChartValue (m + 1) M) ∈ A} := by
  ext d
  constructor
  · rintro ⟨hne, _, ⟨⟨kind, e⟩, he, rfl⟩, hs, ht, hcoords⟩
    cases kind with
    | euclidean =>
      obtain ⟨p, hp⟩ := hne
      rw [hs] at hp
      have hep : p.val ∈ (e.trans T).source := hp
      have he' : e.trans T ∈ chartToHalfSpace T '' A := ⟨⟨.euclidean, e⟩, he, rfl⟩
      exact False.elim (hNoFace _ (T.map_source hep.2) ((face_iff hr hA he' hep).mp p.property))
    | halfSpace => exact ⟨hne, e, he, hs, ht, hcoords⟩
  · rintro ⟨hne, e, he, hs, ht, hcoords⟩
    exact ⟨hne, e, ⟨⟨.halfSpace, e⟩, he, rfl⟩, hs, ht, hcoords⟩

end Geo06.RegularLevelSubmanifolds
