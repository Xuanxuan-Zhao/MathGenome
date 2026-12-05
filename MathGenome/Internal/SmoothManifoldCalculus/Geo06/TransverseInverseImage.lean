import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TransverseInverseImage
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiniteRegularityTangent
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDifferential
import Batteries.Tactic.OpenPrivate

namespace Geo06.TransverseInverseImage

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData SmoothManifolds.SliceData SmoothManifolds.BoundaryData
open Specs.Geo06.TransverseInverseImage
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.ManifoldMapClasses
  (IsContDiffEmbeddedInclusionValue IsSubmersionAtValue)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Geo06.FiniteRegularityTangent
  (coordinateDifferential_comp fiberModel_exists smoothFiberComparison_exists)
open Geo06.RegularLevelSubmanifolds (finite_boundary_atlas)
open Set Filter
open scoped ContDiff Topology

set_option linter.style.haveILetI false

universe u v

open private atlas_one from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank

private theorem map_range_of_intertwining {U V U' V' : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid U'] [Module ℝ U'] [AddCommMonoid V'] [Module ℝ V']
    (E : U ≃ₗ[ℝ] U') (D : V ≃ₗ[ℝ] V') (L : U →ₗ[ℝ] V) (L' : U' →ₗ[ℝ] V')
    (h : ∀ z, D (L z) = L' (E z)) :
    (LinearMap.range L).map D.toLinearMap = LinearMap.range L' := by
  rw [← LinearMap.range_comp]
  have he : D.toLinearMap.comp L = L'.comp E.toLinearMap := LinearMap.ext h
  rw [he, LinearMap.range_comp, LinearMap.range_eq_top.mpr E.surjective, Submodule.map_top]

private theorem smooth_transverseAt_subatlas_iff {m n k : ℕ} {a b c : ModelKind}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    {s : Set N} (R : SmoothManifold k c s)
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)} {C : Set (ModelChart k c s)}
    (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B) (hC : IsContDiffAtlas 1 C)
    (hSA : A ⊆ S.smoothStructure.val) (hTB : B ⊆ T.smoothStructure.val)
    (hRC : C ⊆ R.smoothStructure.val)
    {f : M → N} (hf : IsSmoothMap S T f) (hι : IsSmoothMap R T Subtype.val)
    (p : M) (hp : f p ∈ s) :
    TransverseAt hA.1 hB.1 hC.1 f p hp ↔
      SmoothManifolds.TransversePreimageData.IsTransverseAt S T R f p hp := by
  let L := Specs.Geo06.TangentDifferential.differentialValue S T f hf p
  let I := Specs.Geo06.TangentDifferential.differentialValue R T Subtype.val hι ⟨f p, hp⟩
  have hL := Geo06.TangentDifferential.differential_spec S T f hf p
  have hI := Geo06.TangentDifferential.differential_spec R T Subtype.val hι ⟨f p, hp⟩
  have htransport (F : FiberModel A p) (G : FiberModel B (f p))
      (H : FiberModel C ⟨f p, hp⟩) :
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      letI := H.group; letI := H.module
      LinearMap.range (coordinateDifferential hA.1 hB.1 f p F G) ⊔
        LinearMap.range (coordinateDifferential hC.1 hB.1 Subtype.val ⟨f p, hp⟩ H G) = ⊤ ↔
        LinearMap.range L ⊔ LinearMap.range I = ⊤ := by
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module
    obtain ⟨E, D, _, hD, he⟩ := Geo06.ManifoldMapClasses.smooth_differential_comparison
      S T hA hB hSA hTB f hf p F G
    obtain ⟨J, D', _, hD', hj⟩ := Geo06.ManifoldMapClasses.smooth_differential_comparison
      R T hC hB hRC hTB Subtype.val hι ⟨f p, hp⟩ H G
    obtain ⟨D₀, _, huniq⟩ := smoothFiberComparison_exists T hB.1 hTB (f p) G
    have heq : D' = D := (huniq D' hD').trans (huniq D hD).symm
    rw [heq] at hj
    have hmapL : (LinearMap.range (coordinateDifferential hA.1 hB.1 f p F G)).map
        D.toLinearMap = LinearMap.range L := by
      apply map_range_of_intertwining E D
      exact he
    have hmapI : (LinearMap.range
        (coordinateDifferential hC.1 hB.1 Subtype.val ⟨f p, hp⟩ H G)).map
        D.toLinearMap = LinearMap.range I := by
      apply map_range_of_intertwining J D
      exact hj
    let X := LinearMap.range (coordinateDifferential hA.1 hB.1 f p F G) ⊔
      LinearMap.range (coordinateDifferential hC.1 hB.1 Subtype.val ⟨f p, hp⟩ H G)
    have hmap : X.map D.toLinearMap = LinearMap.range L ⊔ LinearMap.range I := by
      dsimp only [X]
      rw [Submodule.map_sup, hmapL, hmapI]
    change X = ⊤ ↔ _
    rw [← hmap, ← LinearMap.range_eq_top.mpr D.surjective, ← Submodule.map_top]
    exact (Submodule.map_injective_of_injective D.injective).eq_iff.symm
  constructor
  · intro ht L' I' hL' hI'
    obtain ⟨_, _, uniqL⟩ := Geo06.TangentDifferential.differential_exists S T f hf p
    obtain ⟨_, _, uniqI⟩ := Geo06.TangentDifferential.differential_exists R T Subtype.val hι ⟨f p, hp⟩
    have eL : L' = L := (uniqL _ hL').trans (uniqL _ hL).symm
    have eI : I' = I := (uniqI _ hI').trans (uniqI _ hI).symm
    rw [eL, eI]
    obtain ⟨F⟩ := fiberModel_exists 1 le_rfl A hA p
    obtain ⟨G⟩ := fiberModel_exists 1 le_rfl B hB (f p)
    obtain ⟨H⟩ := fiberModel_exists 1 le_rfl C hC ⟨f p, hp⟩
    exact (htransport F G H).mp (ht F G H)
  · intro ht F G H
    exact (htransport F G H).mpr (ht L I hL hI)

theorem smooth_transverseAt_iff : smooth_transverseAt_iffType.{u} := by
  intro m n k a b c M N _ _ S T s R f hf hι p hp
  exact smooth_transverseAt_subatlas_iff S T R
    (atlas_one (by simp) S.smoothStructure.property.1)
    (atlas_one (by simp) T.smoothStructure.property.1)
    (atlas_one (by simp) R.smoothStructure.property.1)
    subset_rfl subset_rfl subset_rfl hf hι p hp

open private map_at_one fiber_dimension submersion_dimension from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds
open private standardChart standard_atlas normal_map_at normal_chart_surjective
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices

private theorem surjective_comp_of_range_sup {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (L : U →ₗ[ℝ] V) (G : V →ₗ[ℝ] W) (hG : Function.Surjective G)
    (h : LinearMap.range L ⊔ LinearMap.ker G = ⊤) :
    Function.Surjective (G.comp L) := by
  intro w
  obtain ⟨v, rfl⟩ := hG w
  have hv : v ∈ LinearMap.range L ⊔ LinearMap.ker G := h.symm ▸ Submodule.mem_top
  obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  exact ⟨x, by simp [LinearMap.mem_ker.mp hz]⟩

private theorem submersionAt_of_differential {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B) {f : M → N} {p : M}
    (hf : ManifoldContDiffAt 1 A B f p) (F : FiberModel A p) (G : FiberModel B (f p)) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    Function.Surjective (coordinateDifferential hA.1 hB.1 f p F G) →
      IsSubmersionAtValue A B f p :=
  (Geo06.ManifoldMapClasses.full_tangent_invariants hA hB f p hf F G).2.2.mpr

open Specs.Geo06.EmbeddedSubmanifoldSlices (euclideanAtlasValue normalCoordinatesValue)

private theorem normal_differential_surjective {n k : ℕ} {b : ModelKind} {N : Type v}
    [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r) (hkn : k ≤ n)
    {B : Set (ModelChart n b N)} (hB : IsContDiffAtlas r B)
    {d : ModelChart n .euclidean N}
    (hd : Specs.Geo06.EmbeddedSubmanifoldSlices.CompatibleChartValue r B d)
    {x : N} (hx : x ∈ d.source)
    (F : FiberModel B x)
    (G : FiberModel (euclideanAtlasValue (n - k)) (normalCoordinatesValue hkn (d x).val)) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    Function.Surjective (coordinateDifferential hB.1 (standard_atlas r _).1
      (fun y => normalCoordinatesValue hkn (d y).val) x F G) := by
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  let g : N → Euclidean (n - k) := fun y => normalCoordinatesValue hkn (d y).val
  have hB₁ := atlas_one (by exact_mod_cast hr) hB
  have hE₁ := standard_atlas 1 (n - k)
  have hg := map_at_one hr (normal_map_at hkn hd x hx)
  obtain ⟨e, he, hxe⟩ := hB.1 x
  have hsub : IsSubmersionAtValue B (euclideanAtlasValue (n - k)) g x :=
    (Geo06.ManifoldMapClasses.chart_invariants hB₁ hE₁ g x hg e
      (standardChart (n - k)) he rfl hxe (mem_univ _)).2.2.mpr
      (normal_chart_surjective hkn hr hd hx he hxe)
  exact (Geo06.ManifoldMapClasses.full_tangent_invariants hB₁ hE₁ g x hg F G).2.2.mp hsub

private theorem normal_composite {m n k l : ℕ} {a b c : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {s : Set N}
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {C : Set (ModelChart k c s)}
    (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B) (hC : IsAtlas C)
    {f : M → N} {g : N → Euclidean l} {p : M} {hp : f p ∈ s}
    (hf : ManifoldContDiffAt 1 A B f p)
    (hg : ManifoldContDiffAt 1 B (euclideanAtlasValue l) g (f p))
    (ht : TransverseAt hA.1 hB.1 hC f p hp)
    (F : FiberModel A p) (G : FiberModel B (f p)) (H : FiberModel C ⟨f p, hp⟩)
    (T : FiberModel (euclideanAtlasValue l) (g (f p))) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module; letI := T.group; letI := T.module
    let L := coordinateDifferential hA.1 hB.1 f p F G
    let I := coordinateDifferential hC hB.1 Subtype.val ⟨f p, hp⟩ H G
    let D := coordinateDifferential hB.1 (standard_atlas 1 l).1 g (f p) G T
    let J := coordinateDifferential hA.1 (standard_atlas 1 l).1 (fun q => g (f q)) p F T
    Function.Surjective D → LinearMap.ker D = LinearMap.range I →
    Function.Surjective J ∧ LinearMap.ker J = (LinearMap.range I).comap L := by
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  letI := H.group; letI := H.module; letI := T.group; letI := T.module
  dsimp only
  intro hsur hker
  have hcomp := coordinateDifferential_comp hA hB (standard_atlas 1 l) f g p hf hg F G T
  have hcomp' : coordinateDifferential hA.1 (standard_atlas 1 l).1
      (fun q => g (f q)) p F T = _ := hcomp
  rw [hcomp']
  refine ⟨surjective_comp_of_range_sup _ _ hsur (hker.symm ▸ ht F G H), ?_⟩
  rw [LinearMap.ker_comp, hker]

private theorem constant_germ_differential {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)} (hA : IsAtlas A) (hB : IsAtlas B)
    (f : M → N) (p : M) (hf : ∀ᶠ x in 𝓝 p, f x = f p)
    (F : FiberModel A p) (G : FiberModel B (f p)) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    coordinateDifferential hA hB f p F G = 0 := by
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  unfold coordinateDifferential
  dsimp only
  have hder (e : ModelChart m a M) (d : ModelChart n b N) (hp : p ∈ e.source) :
      chartDerivative e d f p = 0 :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ p hp _
      ⟨fun _ => (d (f p)).val, hasFDerivAt_const _ _,
        hf.mono fun x hx => congrArg (fun z => (d z).val) hx.symm⟩
  rw [hder _ _ (hA p).choose_spec.2]
  simp


open private LevelChart glue_level_charts local_inclusion_germs compatible_face
  compatible_full_coordinates interior_of_not_boundary atlasBoundary_euclidean atlasBoundary_zero
  faceChart_exists face_insertion compatible_of_model_change
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds
open private exists_representative Representative.submersion
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank
open SmoothManifolds.LocalCoordinateExtension (comp of_le)

private theorem restrict_compatible_chart {m : ℕ} {a b : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart m a M)} {d : ModelChart m b M}
    (hd : Specs.Geo06.RegularLevelSubmanifolds.CompatibleChart r A d) {V : Set M}
    (hV : IsOpen V) :
    Specs.Geo06.RegularLevelSubmanifolds.CompatibleChart r A (d.restrOpen V hV) := by
  intro e he p hep hp
  exact hd e he p hep hp.1

/-- An interior regular level germ gives a full slice on the actual subset. -/
private theorem local_full_level_chart {n k : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart (n + k) a M)} (hA : IsContDiffAtlas r A)
    {s : Set M} (p : s) (hp : p.val ∉ atlasBoundary A) (g : M → Euclidean n)
    (hg : ManifoldContDiffAt r A (euclideanAtlasValue n) g p.val)
    (hregular : IsSubmersionAtValue A (euclideanAtlasValue n) g p.val)
    (heq : ∀ᶠ x in 𝓝 p.val, x ∈ s ↔ g x = g p.val) :
    ∃ c : ModelChart k a s, p ∈ c.source ∧ LevelChart r A c := by
  let d := standardChart n
  have hpD : g p.val ∈ d.source := mem_univ _
  obtain ⟨_, ⟨e, he, rfl⟩, hpe, hpi⟩ := interior_of_not_boundary hA.1 hp
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hsur := (Geo06.ManifoldMapClasses.chart_invariants (atlas_one hr' hA)
    (standard_atlas 1 n) g p.val (map_at_one hr hg) e d he rfl hpe hpD).2.2.mp hregular
  obtain ⟨R⟩ := exists_representative r hr' e d g p.val ⟨hpe, hpi⟩
    ⟨hpD, by
      change (d (g p.val)).val ∈ interior (modelSet n .euclidean)
      simp [modelSet]⟩ hg.1 (hg.2 e he d rfl hpe hpD)
  obtain ⟨_, ⟨c, t, hc, _⟩, _⟩ := Representative.submersion R hr' hsur
  obtain ⟨hc, _, hpc, _, hpt, hzero, hmap, hform⟩ := hc
  let P := (SmoothManifolds.InteriorConstantRank.toL2 (n + k)).symm.trans
    (SmoothManifolds.RegularLevels.blockLinear n k)
  let D := SmoothManifolds.RegularLevels.chartOfCoordinates c P
  obtain ⟨V, hsub, hV, hpV⟩ := mem_nhds_iff.mp heq
  let d' := D.restrOpen V hV
  have hd' := restrict_compatible_chart (compatible_full_coordinates hA he c P hc) hV
  have hp' : p.val ∈ d'.source := ⟨hpc, hpV⟩
  have hs (x : M) (hx : x ∈ d'.source) :
      x ∈ s ↔ (d' x).val ∈ coordinateSlice k (n + k) .euclidean := by
    have hn := hform (c x) (c.map_source hx.1)
    rw [c.left_inv hx.1] at hn
    rw [show x ∈ s ↔ g x = g p.val from hsub hx.2]
    change g x = g p.val ↔ SmoothManifolds.RegularLevels.blockLinear n k
      ((SmoothManifolds.InteriorConstantRank.toL2 (n + k)).symm (c x)) ∈ _
    rw [SmoothManifolds.RegularLevels.blockLinear_slice_iff]
    change g x = g p.val ↔ Specs.Geo06.InteriorConstantRank.normalProjection (n + k) n n (c x) = 0
    rw [← hn, ← hzero]
    exact ⟨congrArg t, t.injOn (hmap hx.1) hpt⟩
  have hslice : IsSliceChart s k .euclidean d' := by
    refine ⟨by omega, by simp, ?_⟩
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxd⟩, rfl⟩
      exact ⟨d'.map_source hxd, (hs x hxd).mp hx⟩
    · rintro ⟨hz, hsz⟩
      refine ⟨d'.symm z, ⟨(hs _ (d'.map_target hz)).mpr ?_, d'.map_target hz⟩, d'.right_inv hz⟩
      rwa [d'.right_inv hz]
  let hne : Nonempty {x : s // x.val ∈ d'.source} := ⟨⟨p, hp'⟩⟩
  let C := SmoothManifolds.SliceStructures.restrictedSliceChart d' hslice hne
  obtain ⟨e', he', href⟩ := SmoothManifolds.SliceStructures.model_refinement
    (a := a) C (Or.inl rfl) p hp'
  refine ⟨e', he', ?_, ?_⟩
  · intro x hx e he hxe
    obtain ⟨hxC, hcd, hdc⟩ := href x hx
    exact local_inclusion_germs hd' hxC
      (comp (of_le (SmoothManifolds.SliceStructures.restrictedSliceChart_inclusion
        d' hslice hne x hxC) le_top) (of_le hcd le_top))
      (comp (of_le hdc le_top) (of_le
        (SmoothManifolds.SliceStructures.restrictedSliceChart_projection d' hslice hne x hxC) le_top))
      he hxe
  · intro x hx
    obtain ⟨hxC, hcd, hdc⟩ := href x hx
    rw [Geo06.IntrinsicBoundary.modelFace_chart_independent hr e' C x hx hxC
      (of_le hcd le_top) (of_le hdc le_top), ← compatible_face hr hA hd' hxC]
    simp [modelFace]

/-- Boundary regularity straightens the level while preserving the last coordinate. -/
private theorem local_boundary_level_chart {n k : ℕ} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (ModelChart ((n + k) + 1) .halfSpace M)} (hA : IsContDiffAtlas r A)
    (hAb : IsContDiffAtlas r (boundaryAtlas A))
    {s : Set M} (p : s) (hp : p.val ∈ atlasBoundary A) (g : M → Euclidean n)
    (hg : ManifoldContDiffAt r A (euclideanAtlasValue n) g p.val)
    (hregular : IsSubmersionAtValue (boundaryAtlas A) (euclideanAtlasValue n)
      (fun q => g q.val) ⟨p.val, hp⟩)
    (heq : ∀ᶠ x in 𝓝 p.val, x ∈ s ↔ g x = g p.val) :
    ∃ c : ModelChart (k + 1) .halfSpace s, p ∈ c.source ∧ LevelChart r A c := by
  obtain ⟨e, he, hpe⟩ := hA.1 p.val
  let d := standardChart n
  let q : atlasBoundary A := ⟨p.val, hp⟩
  have hpd : g p.val ∈ d.source := mem_univ _
  obtain ⟨b, hb, hsource, hcoords⟩ := faceChart_exists hr hA he ⟨q, hpe⟩
  have hqb : q ∈ b.source := hsource.symm ▸ hpe
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hsur := (Geo06.ManifoldMapClasses.chart_invariants (atlas_one hr' hAb)
    (standard_atlas 1 n) (fun q : atlasBoundary A => g q.val) q hregular.1
    b d hb rfl hqb hpd).2.2.mp hregular
  obtain ⟨U, hU, hpU, G, hG, hGg⟩ := hg.2 e he d rfl hpe hpd
  have hder := ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hr'))).hasFDerivAt
  let Z := SmoothManifolds.BoundaryRegularLevels.snocZero (n + k)
  have hz : (Z (b q).val) = (e p.val).val := by
    simpa only [Z, SmoothManifolds.BoundaryRegularLevels.snocZero_apply] using
      (face_insertion hr hA he hsource hcoords hqb).eq_of_nhds
  have hder' : HasFDerivAt G (fderiv ℝ G (e p.val).val) (Z (b q).val) := hz.symm ▸ hder
  have hGface : (fun x : atlasBoundary A => G (Z (b x).val)) =ᶠ[𝓝 q]
      (fun x => (d (g x.val)).val) :=
    by
      filter_upwards [face_insertion hr hA he hsource hcoords hqb,
        hGg.comp_tendsto continuous_subtype_val.continuousAt] with x hface hx
      have hx' : G (e x.val).val = (d (g x.val)).val := hx
      dsimp only [Z]
      rw [SmoothManifolds.BoundaryRegularLevels.snocZero_apply, hface, hx']
  have hD : chartDerivative b d (fun x : atlasBoundary A => g x.val) q =
      (fderiv ℝ G (e p.val).val).comp Z :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq b _ q hqb _
      ⟨G ∘ Z, hder'.comp _ Z.hasFDerivAt, hGface⟩
  rw [hD] at hsur
  obtain ⟨j, hpj, _, hj, hji, hjlast, hjfirst⟩ :=
    Geo06.RegularLevelSubmanifolds.euclidean_boundary_coordinates r hr G U hU hG
      (e p.val).val hpU _ hder (by
        intro z
        obtain ⟨x, hx⟩ := hsur z
        refine ⟨x, ?_⟩
        change fderiv ℝ G (e p.val).val (Z x) = z at hx
        simpa only [Z, SmoothManifolds.BoundaryRegularLevels.snocZero_apply] using hx)
  have hsame : j.IsImage (halfSpaceSet ((n + k) + 1)) (halfSpaceSet ((n + k) + 1)) := by
    intro z hz
    change 0 ≤ j z (Fin.last (n + k)) ↔ 0 ≤ z (Fin.last (n + k))
    rw [hjlast z hz]
  let jH := SmoothManifolds.BoundaryInverse.restrictInvariant j _ hsame (e p.val)
  obtain ⟨V, hsub, hV, hpV⟩ := mem_nhds_iff.mp (hGg.and heq)
  let D : ModelChart ((n + k) + 1) .halfSpace M := (e.restrOpen V hV).trans jH
  have hform (x : M) (hx : x ∈ D.source) :
      (e x).val ∈ j.source ∧ (D x).val = j (e x).val :=
    ⟨hx.2, SmoothManifolds.BoundaryInverse.restrictInvariant_val j _ hsame (e p.val) (e x) hx.2⟩
  have hD := compatible_of_model_change hA he D j hj hji (fun _ hx => hx.1.1) hform
  have hpD : p.val ∈ D.source := ⟨⟨hpe, hpV⟩, hpj⟩
  have hs (x : M) (hx : x ∈ D.source) :
      x ∈ s ↔ ∀ i : Fin n, (D x).val (Fin.castAdd (k + 1) i) = 0 := by
    have hfirst (i : Fin n) : (D x).val (Fin.castAdd (k + 1) i) = (g x - g p.val) i := by
      rw [(hform x hx).2]
      change j (e x).val (Fin.castSucc (Fin.castAdd k i)) = _
      have hxg : G (e x).val = g x := (hsub hx.1.2).1
      have hpg : G (e p.val).val = g p.val := hGg.eq_of_nhds
      rw [hjfirst _ (hform x hx).1 i, hxg, hpg]
    rw [show x ∈ s ↔ g x = g p.val from (hsub hx.1.2).2]
    exact ⟨fun h i => by rw [hfirst, h, sub_self]; rfl,
      fun h => funext fun i => sub_eq_zero.mp ((hfirst i).symm.trans (h i))⟩
  let hne : Nonempty {x : s // x.val ∈ D.source} := ⟨⟨p, hpD⟩⟩
  let c := SmoothManifolds.BoundaryRegularLevels.restrictedHalfSpaceSliceChart
    (n := n) (k := k) D hs hne
  refine ⟨c, hpD, ?_, ?_⟩
  · intro x hx e he hxe
    exact local_inclusion_germs hD hx
      (of_le (SmoothManifolds.BoundaryRegularLevels.restrictedHalfSpaceSliceChart_inclusion
        (n := n) (k := k) D hs hne x hx) le_top)
      (of_le (SmoothManifolds.BoundaryRegularLevels.restrictedHalfSpaceSliceChart_projection
        (n := n) (k := k) D hs hne x) le_top) he hxe
  · intro x hx
    exact (SmoothManifolds.BoundaryRegularLevels.restrictedHalfSpaceSliceChart_face
      (n := n) (k := k) D hs hne x).trans (compatible_face hr hA hD hx)


/-- The defining map is used as a germ on the original target atlas. -/
private structure DefiningMap {n k : ℕ} {b c : ModelKind} {N : Type v}
    [TopologicalSpace N] {s : Set N} {B : Set (ModelChart n b N)} {C : Set (ModelChart k c s)}
    {r : ℕ∞} (hB : IsContDiffAtlas r B) (hC : IsContDiffAtlas r C) (y : s) where
  toFun : N → Euclidean (n - k)
  regular : ManifoldContDiffAt r B (euclideanAtlasValue (n - k)) toFun y.val
  level : ∀ᶠ z in 𝓝 y.val, z ∈ s ↔ toFun z = toFun y.val
  differential (G : FiberModel B y.val) (H : FiberModel C y)
      (T : FiberModel (euclideanAtlasValue (n - k)) (toFun y.val)) :
    letI := G.group; letI := G.module; letI := H.group; letI := H.module
    letI := T.group; letI := T.module
    let D := coordinateDifferential hB.1 (standard_atlas r _).1 toFun y.val G T
    Function.Surjective D ∧
      LinearMap.ker D = LinearMap.range (coordinateDifferential hC.1 hB.1 Subtype.val y H G)

private theorem defining_map_exists {n k : ℕ} {b c : ModelKind} {N : Type v}
    [TopologicalSpace N] {s : Set N} {B : Set (ModelChart n b N)} {C : Set (ModelChart k c s)}
    {r : ℕ∞} (hr : 1 ≤ r) (hB : IsContDiffAtlas r B) (hC : IsContDiffAtlas r C)
    (hBb : atlasBoundary B = ∅) (hCb : atlasBoundary C = ∅)
    (hemb : IsContDiffEmbeddedInclusionValue C B r) (y : s) :
    Nonempty (DefiningMap hB hC y) := by
  obtain ⟨hkn, d, hd, hy, _, _, hlevel, hker⟩ :=
    Geo06.EmbeddedSubmanifoldSlices.local_defining_submersion r hr s hC hB hCb hBb hemb y
  let g : N → Euclidean (n - k) := fun x => normalCoordinatesValue hkn (d x).val
  have hzero : g y.val = 0 := (hlevel _ hy).mp y.property
  refine ⟨⟨g, normal_map_at hkn hd y.val hy, ?_, ?_⟩⟩
  · filter_upwards [d.open_source.mem_nhds hy] with z hz
    exact hzero.symm ▸ hlevel z hz
  · intro G H T
    exact ⟨normal_differential_surjective hr hkn hB hd hy G T, hker y hy H G T⟩

private theorem defining_composite_submersion {m n k : ℕ} {a b c : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {s : Set N}
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {C : Set (ModelChart k c s)}
    {r : ℕ∞} (hr : 1 ≤ r) (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    (hC : IsContDiffAtlas r C) {f : M → N} {p : M} {hp : f p ∈ s}
    (hf : ManifoldContDiffAt r A B f p) (ht : TransverseAt hA.1 hB.1 hC.1 f p hp)
    (D : DefiningMap hB hC ⟨f p, hp⟩) :
    IsSubmersionAtValue A (euclideanAtlasValue (n - k)) (D.toFun ∘ f) p := by
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  obtain ⟨F⟩ := fiberModel_exists r hr A hA p
  obtain ⟨G⟩ := fiberModel_exists r hr B hB (f p)
  obtain ⟨H⟩ := fiberModel_exists r hr C hC ⟨f p, hp⟩
  obtain ⟨T⟩ := fiberModel_exists 1 le_rfl _ (standard_atlas 1 (n - k)) (D.toFun (f p))
  have hD := D.differential G H T
  have hreg := normal_composite (atlas_one hr' hA) (atlas_one hr' hB) hC.1
    (map_at_one hr hf) (map_at_one hr D.regular) ht F G H T hD.1 hD.2
  exact submersionAt_of_differential (atlas_one hr' hA) (standard_atlas 1 _)
    (map_at_one hr (SmoothManifolds.manifoldContDiffAt_comp hB.1 hf D.regular)) F T hreg.1

private theorem preimage_tangent_from_defining_map {m n k : ℕ} {a b c : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {s : Set N}
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {C : Set (ModelChart k c s)}
    {r : ℕ∞} (hr : 1 ≤ r) (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    (hC : IsContDiffAtlas r C) {f : M → N} (hf : ManifoldContDiff r A B f)
    (ht : ∀ p (hp : f p ∈ s), TransverseAt hA.1 hB.1 hC.1 f p hp)
    {P : Set (ModelChart (m - (n - k)) a (f ⁻¹' s))} (hP : IsContDiffAtlas r P)
    (hemb : IsContDiffEmbeddedInclusionValue P A r)
    (localMap : ∀ p : f ⁻¹' s, DefiningMap hB hC ⟨f p.val, p.property⟩) :
    PreimageTangent hA.1 hB.1 hC.1 hP.1 := by
  intro p F G H K
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  letI := H.group; letI := H.module; letI := K.group; letI := K.module
  let D := localMap p
  let g : M → Euclidean (n - k) := fun x => D.toFun (f x)
  let W := euclideanAtlasValue (n - k)
  have hW := standard_atlas 1 (n - k)
  obtain ⟨T⟩ := fiberModel_exists 1 le_rfl W hW (g p.val)
  letI := T.group; letI := T.module
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hA₁ := atlas_one hr' hA
  have hB₁ := atlas_one hr' hB
  have hP₁ := atlas_one hr' hP
  let L := coordinateDifferential hA.1 hB.1 f p.val F G
  let I := coordinateDifferential hC.1 hB.1 Subtype.val ⟨f p.val, p.property⟩ H G
  let J := coordinateDifferential hP.1 hA.1 Subtype.val p K F
  let E := coordinateDifferential hA.1 hW.1 g p.val F T
  change Function.Injective J ∧ LinearMap.range J = (LinearMap.range I).comap L
  have hι := map_at_one hr (hemb.2 p)
  have hiJ : Function.Injective J :=
    (Geo06.ManifoldMapClasses.full_tangent_invariants hP₁ hA₁ Subtype.val p hι K F).2.1.mp
      (hemb.1.1 p)
  have hD := D.differential G H T
  have ⟨hsur, hker⟩ : Function.Surjective E ∧
      LinearMap.ker E = (LinearMap.range I).comap L :=
    normal_composite hA₁ hB₁ hC.1 (map_at_one hr (hf p.val)) (map_at_one hr D.regular)
      (ht p.val p.property) F G H T hD.1 hD.2
  have hconst : ∀ᶠ q : f ⁻¹' s in 𝓝 p, g q.val = g p.val := by
    have hcont : ContinuousAt (fun q : f ⁻¹' s => f q.val) p :=
      (hf p.val).1.comp continuous_subtype_val.continuousAt
    exact (Filter.Tendsto.eventually hcont D.level).mono fun q hq => hq.mp q.property
  have hg : ManifoldContDiffAt 1 A W g p.val :=
    map_at_one hr (SmoothManifolds.manifoldContDiffAt_comp hB.1 (hf p.val) D.regular)
  have hzero : E.comp J = 0 :=
    (coordinateDifferential_comp hP₁ hA₁ hW Subtype.val g p hι hg K F T).symm.trans
      (constant_germ_differential hP.1 hW.1 (fun q : f ⁻¹' s => g q.val) p hconst K T)
  refine ⟨hiJ, ?_⟩
  rw [← hker]
  have hFdim := fiber_dimension hA.1 p.val F
  letI := hFdim.1
  have hdim := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, (fiber_dimension hW.1 (g p.val) T).2,
    hFdim.2] at hdim
  have hJ := (LinearMap.finrank_range_of_inj hiJ).trans (fiber_dimension hP.1 p K).2
  exact Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.mpr hzero)
    (hJ.trans (Nat.eq_sub_of_add_eq (Nat.add_comm _ _ ▸ hdim)).symm)


open private boundary_lift_regular boundary_differential_injective
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds

private theorem boundary_preimage_tangent_from_defining_map {m n k : ℕ} {a b c : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {s : Set N}
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {C : Set (ModelChart k c s)}
    {r : ℕ∞} (hr : 1 ≤ r) (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    (hC : IsContDiffAtlas r C) {f : M → N} (hf : ManifoldContDiff r A B f)
    (hAb : IsContDiffAtlas r (boundaryAtlas A))
    (htb : ∀ (q : atlasBoundary A) (hq : f q.val ∈ s),
      TransverseAt hAb.1 hB.1 hC.1 (fun z => f z.val) q hq)
    {P : Set (ModelChart (m - (n - k)) a (f ⁻¹' s))} (hP : IsContDiffAtlas r P)
    (hemb : IsContDiffEmbeddedInclusionValue P A r)
    (hface : atlasBoundary P = Subtype.val ⁻¹' atlasBoundary A)
    (hPb : IsContDiffAtlas r (boundaryAtlas P))
    (htan : PreimageTangent hA.1 hB.1 hC.1 hP.1)
    (localMap : ∀ p : f ⁻¹' s, DefiningMap hB hC ⟨f p.val, p.property⟩) :
    BoundaryPreimageTangent hA.1 hB.1 hC.1 hAb.1 hPb.1 hface := by
  intro p
  dsimp only
  intro F G H D K
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  letI := H.group; letI := H.module; letI := D.group; letI := D.module
  letI := K.group; letI := K.module
  let q : atlasBoundary A := ⟨p.val.val, (Set.ext_iff.mp hface p.val).mp p.property⟩
  let L := coordinateDifferential hA.1 hB.1 f q.val F G
  let I := coordinateDifferential hC.1 hB.1 Subtype.val ⟨f q.val, p.val.property⟩ H G
  let E := coordinateDifferential hAb.1 hA.1 Subtype.val q D F
  let i : atlasBoundary P → M := fun z => z.val.val
  let J := coordinateDifferential hPb.1 hA.1 i p K F
  change Function.Injective J ∧
    LinearMap.range J = (LinearMap.range I).comap L ⊓ LinearMap.range E
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hA₁ := atlas_one hr' hA
  have hB₁ := atlas_one hr' hB
  have hP₁ := atlas_one hr' hP
  have hAb₁ := atlas_one hr' hAb
  have hPb₁ := atlas_one hr' hPb
  have hιA := (finite_boundary_atlas r hr _ hA).2
  have hιP := (finite_boundary_atlas r hr _ hP).2
  have hi := SmoothManifolds.manifoldContDiff_comp r _ _ _ hP.1
    Subtype.val Subtype.val hιP hemb.2
  let j : atlasBoundary P → atlasBoundary A :=
    fun z => ⟨i z, (Set.ext_iff.mp hface z.val).mp z.property⟩
  have hj := boundary_lift_regular hr hA hi (fun z => (Set.ext_iff.mp hface z.val).mp z.property)
  obtain ⟨U⟩ := fiberModel_exists r hr P hP p.val
  letI := U.group; letI := U.module
  let J₁ := coordinateDifferential hP.1 hA.1 Subtype.val p.val U F
  let J₂ := coordinateDifferential hPb.1 hP.1 Subtype.val p K U
  have hJ : J = J₁.comp J₂ :=
    coordinateDifferential_comp hPb₁ hP₁ hA₁ Subtype.val Subtype.val p
      (map_at_one hr (hιP p)) (map_at_one hr (hemb.2 p.val)) K U F
  have hT := htan p.val F G H U
  have hiJ : Function.Injective J :=
    hJ.symm ▸ hT.1.comp (boundary_differential_injective hr hP hPb p K U)
  have hJ' : J = E.comp (coordinateDifferential hPb.1 hAb.1 j p K D) :=
    coordinateDifferential_comp hPb₁ hAb₁ hA₁ j Subtype.val p
      (map_at_one hr (hj p)) (map_at_one hr (hιA q)) K D F
  have hle : LinearMap.range J ≤ (LinearMap.range I).comap L ⊓ LinearMap.range E :=
    le_inf (hT.2 ▸ (hJ.symm ▸ LinearMap.range_comp_le_range _ _))
      (hJ'.symm ▸ LinearMap.range_comp_le_range _ _)
  let normal := localMap p.val
  let g : M → Euclidean (n - k) := fun x => normal.toFun (f x)
  let W := euclideanAtlasValue (n - k)
  have hW := standard_atlas 1 (n - k)
  obtain ⟨T⟩ := fiberModel_exists 1 le_rfl W hW (g q.val)
  letI := T.group; letI := T.module
  let V := coordinateDifferential hA.1 hW.1 g q.val F T
  have hn := normal.differential G H T
  have hng := map_at_one hr normal.regular
  have hf₁ := map_at_one hr (hf q.val)
  have hg := SmoothManifolds.manifoldContDiffAt_comp hB.1 hf₁ hng
  have hcomp : V =
      (coordinateDifferential hB.1 hW.1 normal.toFun (f q.val) G T).comp L :=
    coordinateDifferential_comp hA₁ hB₁ hW f normal.toFun q.val hf₁ hng F G T
  have hker : LinearMap.ker V = (LinearMap.range I).comap L := by
    rw [hcomp, LinearMap.ker_comp, hn.2]
  have hfb := SmoothManifolds.manifoldContDiffAt_comp hA.1 (map_at_one hr (hιA q)) hf₁
  have hsur := (normal_composite hAb₁ hB₁ hC.1 hfb hng (htb q p.val.property)
    D G H T hn.1 hn.2).1
  have he : coordinateDifferential hAb.1 hW.1 (fun z : atlasBoundary A => g z.val) q D T =
      V.comp E :=
    coordinateDifferential_comp hAb₁ hA₁ hW Subtype.val g q
      (map_at_one hr (hιA q)) hg D F T
  have hsur' : Function.Surjective (V.comp E) := he ▸ hsur
  have hDdim := fiber_dimension hAb.1 q D
  have hFdim := fiber_dimension hA.1 q.val F
  letI := hDdim.1
  letI := hFdim.1
  have hd := SmoothManifolds.BoundaryRegularLevels.kernel_intersection_dimension
    E V (boundary_differential_injective hr hA hAb q D F) hsur'
  rw [hker, (fiber_dimension hW.1 (g q.val) T).2, hDdim.2] at hd
  have hJdim := (LinearMap.finrank_range_of_inj hiJ).trans (fiber_dimension hPb.1 p K).2
  have hsub : m - (n - k) - 1 = m - 1 - (n - k) := by omega
  exact ⟨hiJ, Submodule.eq_of_le_of_finrank_eq hle
    (hJdim.trans (hsub.trans (Nat.eq_sub_of_add_eq hd).symm))⟩

theorem transverse_preimage : transverse_preimageType.{u,v} := by
  intro m n k a b c M N _ _ _ _ _ _ r hr s f A B C hA hB hC hBb hCb hemb hf hAb ht htb
  classical
  let localMap (p : f ⁻¹' s) : DefiningMap hB hC ⟨f p.val, p.property⟩ :=
    Classical.choice (defining_map_exists hr hB hC hBb hCb hemb ⟨f p.val, p.property⟩)
  have hιA := (finite_boundary_atlas r hr A hA).2
  have hreg (p : f ⁻¹' s) :
      IsSubmersionAtValue A (euclideanAtlasValue (n - k)) ((localMap p).toFun ∘ f) p.val :=
    defining_composite_submersion hr hA hB hC (hf p.val) (ht p.val p.property) (localMap p)
  have hregb (p : f ⁻¹' s) (hp : p.val ∈ atlasBoundary A) :
      IsSubmersionAtValue (boundaryAtlas A) (euclideanAtlasValue (n - k))
        (fun q => (localMap p).toFun (f q.val)) ⟨p.val, hp⟩ :=
    defining_composite_submersion hr hAb hB hC
      (SmoothManifolds.manifoldContDiffAt_comp hA.1 (hιA ⟨p.val, hp⟩) (hf p.val))
      (htb ⟨p.val, hp⟩ p.property) (localMap p)
  have hdim (p : f ⁻¹' s) : n - k ≤ m :=
    submersion_dimension hA.1 (standard_atlas r _).1 (hreg p)
  have hbdim (p : f ⁻¹' s) (hp : p.val ∈ atlasBoundary A) : 0 < m ∧ n - k ≤ m - 1 := by
    refine ⟨?_, submersion_dimension hAb.1 (standard_atlas r _).1 (hregb p hp)⟩
    by_contra h
    have hm : m = 0 := by omega
    subst m
    exact (Set.ext_iff.mp (atlasBoundary_zero A) p.val).mp hp
  have hlocal (p : f ⁻¹' s) : ∃ d : ModelChart (m - (n - k)) a (f ⁻¹' s),
      p ∈ d.source ∧ LevelChart r A d := by
    let D := localMap p
    let g : M → Euclidean (n - k) := fun x => D.toFun (f x)
    have hg : ManifoldContDiffAt r A (euclideanAtlasValue (n - k)) g p.val :=
      SmoothManifolds.manifoldContDiffAt_comp hB.1 (hf p.val) D.regular
    have heq : ∀ᶠ x in 𝓝 p.val, x ∈ f ⁻¹' s ↔ g x = g p.val :=
      Filter.Tendsto.eventually (hf p.val).1 D.level
    by_cases hp : p.val ∈ atlasBoundary A
    · cases a with
      | euclidean => exact False.elim ((Set.ext_iff.mp (atlasBoundary_euclidean A) p.val).mp hp)
      | halfSpace =>
        have hb := hbdim p hp
        obtain ⟨l, hm⟩ : ∃ l, m = (n - k + l) + 1 := ⟨m - 1 - (n - k), by omega⟩
        subst m
        rw [show (n - k + l + 1) - (n - k) = l + 1 by omega]
        exact local_boundary_level_chart hr hA hAb p hp g hg (hregb p hp) heq
    · have hd := hdim p
      obtain ⟨l, hm⟩ : ∃ l, m = n - k + l := ⟨m - (n - k), by omega⟩
      subst m
      rw [show n - k + l - (n - k) = l by omega]
      exact local_full_level_chart hr hA p hp g hg (hreg p) heq
  obtain ⟨P, hP, hPA, hface⟩ := glue_level_charts hr hA hlocal
  obtain ⟨hPb, hiPb⟩ := finite_boundary_atlas r hr P hP
  have htan := preimage_tangent_from_defining_map hr hA hB hC hf ht hP hPA localMap
  have hbtan := boundary_preimage_tangent_from_defining_map hr hA hB hC hf hAb htb
    hP hPA hface hPb htan localMap
  exact ⟨P, hP, hPA, fun ⟨p, hp⟩ => Nat.sub_add_cancel (hdim ⟨p, hp⟩),
    fun ⟨p, hp, hpb⟩ => hbdim ⟨p, hp⟩ hpb, hface, hPb, hiPb, htan, hbtan⟩


open Specs.Geo06.TangentDifferential (differentialValue)

private noncomputable def germComparison {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold m a M) {A : Set (ModelChart m a M)}
    (hA : IsAtlas A) (hAS : A ⊆ S.smoothStructure.val) (p : M) (F : FiberModel A p) :
    letI := F.group; letI := F.module; CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p :=
  Classical.choose (smoothFiberComparison_exists S hA hAS p F).exists

private theorem map_comap_of_intertwining {U V U' V' : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid U'] [Module ℝ U'] [AddCommMonoid V'] [Module ℝ V']
    (E : U ≃ₗ[ℝ] U') (D : V ≃ₗ[ℝ] V') (L : U →ₗ[ℝ] V) (L' : U' →ₗ[ℝ] V')
    (h : ∀ z, D (L z) = L' (E z)) (Q : Submodule ℝ V) :
    (Q.comap L).map E.toLinearMap = (Q.map D.toLinearMap).comap L' := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨L z, hz, h z⟩
  · intro hw
    obtain ⟨z, rfl⟩ := E.surjective w
    obtain ⟨y, hy, he⟩ := hw
    have hyz : y = L z := D.injective (he.trans (h z).symm)
    exact ⟨z, show L z ∈ Q from hyz ▸ hy, rfl⟩

private theorem smooth_differential_transport {m n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B)
    (hAS : A ⊆ S.smoothStructure.val) (hBT : B ⊆ T.smoothStructure.val)
    (f : M → N) (hf : IsSmoothMap S T f) (p : M) (F : FiberModel A p)
    (G : FiberModel B (f p)) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    let E := germComparison S hA.1 hAS p F
    let D := germComparison T hB.1 hBT (f p) G
    let L := coordinateDifferential hA.1 hB.1 f p F G
    let L' := differentialValue S T f hf p
    (Function.Injective L → Function.Injective L') ∧
    (LinearMap.range L).map D.toLinearMap = LinearMap.range L' ∧
    ∀ Q : Submodule ℝ (CoordinateTangent B (f p)),
      (Q.comap L).map E.toLinearMap = (Q.map D.toLinearMap).comap L' := by
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  dsimp only
  obtain ⟨E, D, hE, hD, h⟩ := Geo06.ManifoldMapClasses.smooth_differential_comparison
    S T hA hB hAS hBT f hf p F G
  obtain ⟨E₀, _, huniqE⟩ := smoothFiberComparison_exists S hA.1 hAS p F
  obtain ⟨D₀, _, huniqD⟩ := smoothFiberComparison_exists T hB.1 hBT (f p) G
  have eE : germComparison S hA.1 hAS p F = E :=
    (huniqE _ (Classical.choose_spec
      (smoothFiberComparison_exists S hA.1 hAS p F).exists)).trans (huniqE E hE).symm
  have eD : germComparison T hB.1 hBT (f p) G = D :=
    (huniqD _ (Classical.choose_spec
      (smoothFiberComparison_exists T hB.1 hBT (f p) G).exists)).trans (huniqD D hD).symm
  rw [eE, eD]
  refine ⟨?_, map_range_of_intertwining E D _ _ h, map_comap_of_intertwining E D _ _ h⟩
  intro hi x y hxy
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  rw [← h, ← h] at hxy
  exact congrArg E (hi (D.injective hxy))

private def smoothFromAtlas {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas ⊤ A) : SmoothManifold m a M :=
  ⟨⟨inferInstance, inferInstance, A, hA.1⟩,
    ⟨maximalExtension ⊤ A, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩

open private face_iff from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds

private theorem atlasBoundary_maximal {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas ⊤ A) :
    atlasBoundary (maximalExtension ⊤ A) = atlasBoundary A := by
  ext p
  obtain ⟨d, hd, hp⟩ := hA.1 p
  exact (face_iff le_top (SmoothManifolds.maximalExtension_isContDiffAtlas hA)
    (SmoothManifolds.subset_maximalExtension hA hd) hp).trans
    (face_iff le_top hA hd hp).symm

private theorem smoothFromAtlas_map {m n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [TopologicalSpace N]
    {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas ⊤ A)
    (T : SmoothManifold n b N) (f : M → N) (hf : ManifoldContDiff ⊤ A T.smoothStructure.val f) :
    IsSmoothMap (smoothFromAtlas hA) T f := by
  let B := T.smoothStructure.val
  have hB := T.smoothStructure.property
  have hmax : maximalExtension ⊤ B = B :=
    hB.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hB.1)
      (SmoothManifolds.subset_maximalExtension hB.1)
  have h := (SmoothManifolds.manifoldContDiff_maximalExtension_iff ⊤ A B hA hB.1 f).mpr hf
  change ManifoldContDiff ⊤ (maximalExtension ⊤ A) (maximalExtension ⊤ B) f at h
  rw [hmax] at h
  exact h


theorem smooth_transverse_preimage : smooth_transverse_preimageType.{u} := by
  intro m n k a b c M N _ _ S T s R f hf hi hTb hRb
  letI := S.topologicalManifold.hausdorff
  letI := S.topologicalManifold.secondCountable
  letI := T.topologicalManifold.hausdorff
  letI := T.topologicalManifold.secondCountable
  let A := S.smoothStructure.val
  let B := T.smoothStructure.val
  let C := R.smoothStructure.val
  have hr : (1 : ℕ∞) ≤ ⊤ := le_top
  have hr' : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
  have hA : IsContDiffAtlas ⊤ A := S.smoothStructure.property.1
  have hB : IsContDiffAtlas ⊤ B := T.smoothStructure.property.1
  have hC : IsContDiffAtlas ⊤ C := R.smoothStructure.property.1
  have hA₁ := atlas_one hr' hA
  have hB₁ := atlas_one hr' hB
  have hC₁ := atlas_one hr' hC
  obtain ⟨hAb, hAbA⟩ := finite_boundary_atlas ⊤ hr A hA
  let U := smoothFromAtlas hAb
  have hUs : boundaryAtlas A ⊆ U.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension hAb
  have hU : IsSmoothMap U S Subtype.val := smoothFromAtlas_map hAb S _ hAbA
  refine ⟨U, rfl, hU, ?_⟩
  intro ht htb
  have hUf : IsSmoothMap U T (fun q => f q.val) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ hA.1 Subtype.val f hU hf
  have ht₀ (p : M) (hp : f p ∈ s) : TransverseAt hA.1 hB.1 hC.1 f p hp :=
    (smooth_transverseAt_iff S T s R f hf hi.1 p hp).mpr (ht p hp)
  have htb₀ (p : atlasBoundary A) (hp : f p.val ∈ s) :
      TransverseAt hAb.1 hB.1 hC.1 (fun q => f q.val) p hp :=
    (smooth_transverseAt_subatlas_iff U T R (atlas_one hr' hAb) hB₁ hC₁
      hUs subset_rfl subset_rfl hUf hi.1 p hp).mpr (htb p hp)
  have hi₀ : IsContDiffEmbeddedInclusionValue C B ⊤ :=
    (Geo06.ManifoldMapClasses.smoothEmbedding_iff_pinned R T Subtype.val).mpr hi
  have hBb : atlasBoundary B = ∅ :=
    (Geo06.RegularLevelSubmanifolds.atlasBoundary_eq_intrinsicBoundary T).trans hTb
  have hCb : atlasBoundary C = ∅ :=
    (Geo06.RegularLevelSubmanifolds.atlasBoundary_eq_intrinsicBoundary R).trans hRb
  obtain ⟨P₀, hP₀, hPA, hdim, _, hface, hPb, hPb₀, htan, hbtan⟩ :=
    transverse_preimage ⊤ hr s f A B C hA hB hC hBb hCb hi₀ hf hAb ht₀ htb₀
  let P := smoothFromAtlas hP₀
  let V := smoothFromAtlas hPb
  have hPs : P₀ ⊆ P.smoothStructure.val := SmoothManifolds.subset_maximalExtension hP₀
  have hVs : boundaryAtlas P₀ ⊆ V.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension hPb
  have hPi : IsSmoothMap P S Subtype.val := smoothFromAtlas_map hP₀ S _ hPA.2
  have hVi : IsSmoothMap V P Subtype.val :=
    (SmoothManifolds.manifoldContDiff_maximalExtension_iff ⊤
      (boundaryAtlas P₀) P₀ hPb hP₀ Subtype.val).mpr hPb₀
  have hVP : IsSmoothMap V S (fun q => q.val.val) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ P.smoothStructure.property.1.1
      Subtype.val Subtype.val hVi hPi
  have hP₁ := atlas_one hr' hP₀
  have hfull (p : f ⁻¹' s) :
      let L := differentialValue S T f hf p.val
      let J := differentialValue R T Subtype.val hi.1 ⟨f p.val, p.property⟩
      let K := differentialValue P S Subtype.val hPi p
      Function.Injective K ∧ LinearMap.range K = (LinearMap.range J).comap L := by
    dsimp only
    obtain ⟨F⟩ := fiberModel_exists 1 le_rfl A hA₁ p.val
    obtain ⟨G⟩ := fiberModel_exists 1 le_rfl B hB₁ (f p.val)
    obtain ⟨H⟩ := fiberModel_exists 1 le_rfl C hC₁ ⟨f p.val, p.property⟩
    obtain ⟨K⟩ := fiberModel_exists 1 le_rfl P₀ hP₁ p
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module; letI := K.group; letI := K.module
    have h := htan p F G H K
    have hL := smooth_differential_transport S T hA₁ hB₁
      subset_rfl subset_rfl f hf p.val F G
    have hJ := smooth_differential_transport R T hC₁ hB₁
      subset_rfl subset_rfl Subtype.val hi.1 ⟨f p.val, p.property⟩ H G
    have hK := smooth_differential_transport P S hP₁ hA₁
      hPs subset_rfl Subtype.val hPi p K F
    refine ⟨hK.1 h.1, ?_⟩
    let E := germComparison S hA.1 subset_rfl p.val F
    have hmap := congrArg (Submodule.map E.toLinearMap) h.2
    rw [hK.2.1, hL.2.2, hJ.2.1] at hmap
    exact hmap
  have hPE : SmoothManifolds.MapClassData.IsSmoothEmbedding P S Subtype.val := by
    refine ⟨hPi, hPA.1.2.1, ?_, hPA.1.2.2⟩
    intro p
    exact (Geo06.ManifoldMapClasses.smooth_tangent_invariants P S Subtype.val hPi p).2.1.mpr
      (hfull p).1
  have hPface : intrinsicBoundary P = atlasBoundary P₀ :=
    (Geo06.RegularLevelSubmanifolds.atlasBoundary_eq_intrinsicBoundary P).symm.trans
      (atlasBoundary_maximal hP₀)
  refine ⟨P, P₀, hP₀, rfl, hPface, hdim, hface, V, rfl, hVi, hPE, hVP, hfull, ?_⟩
  intro p
  dsimp only
  let q : atlasBoundary A := ⟨p.val.val, (Set.ext_iff.mp hface p.val).mp p.property⟩
  have hAb₁ := atlas_one hr' hAb
  have hPb₁ := atlas_one hr' hPb
  obtain ⟨F⟩ := fiberModel_exists 1 le_rfl A hA₁ q.val
  obtain ⟨G⟩ := fiberModel_exists 1 le_rfl B hB₁ (f q.val)
  obtain ⟨H⟩ := fiberModel_exists 1 le_rfl C hC₁ ⟨f q.val, p.val.property⟩
  obtain ⟨D⟩ := fiberModel_exists 1 le_rfl _ hAb₁ q
  obtain ⟨K⟩ := fiberModel_exists 1 le_rfl _ hPb₁ p
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  letI := H.group; letI := H.module; letI := D.group; letI := D.module
  letI := K.group; letI := K.module
  have h := hbtan p F G H D K
  have hL := smooth_differential_transport S T hA₁ hB₁
    subset_rfl subset_rfl f hf q.val F G
  have hJ := smooth_differential_transport R T hC₁ hB₁
    subset_rfl subset_rfl Subtype.val hi.1 ⟨f q.val, p.val.property⟩ H G
  have hE := smooth_differential_transport U S hAb₁ hA₁
    hUs subset_rfl Subtype.val hU q D F
  have hK := smooth_differential_transport V S hPb₁ hA₁
    hVs subset_rfl (fun z => z.val.val) hVP p K F
  refine ⟨hK.1 h.1, ?_⟩
  let E := germComparison S hA.1 subset_rfl q.val F
  have hmap := congrArg (Submodule.map E.toLinearMap) h.2
  rw [hK.2.1, Submodule.map_inf _ E.injective, hL.2.2, hJ.2.1, hE.2.1] at hmap
  exact hmap

end Geo06.TransverseInverseImage
