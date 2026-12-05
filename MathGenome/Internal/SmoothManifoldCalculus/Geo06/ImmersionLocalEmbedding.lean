import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ImmersionLocalEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryImmersionNormalForm
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import Batteries.Tactic.OpenPrivate

namespace Geo06.ImmersionLocalEmbedding

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.FiniteRegularityData
open Specs.Geo06.ManifoldMapClasses (IsImmersionAtValue IsImmersionValue)
open Specs.Geo06.ImmersionLocalEmbedding (local_embeddingType)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Set Filter
open scoped Topology ContDiff

open private straightenEuclidean from MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryImmersionNormalForm

universe u v

private theorem atlasOfLE {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {A : Set (ModelChart m a M)} {r q : ℕ∞} (hA : IsContDiffAtlas r A) (hq : q ≤ r) :
    IsContDiffAtlas q A := by
  have hqr : (q : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hq
  have lower {g : ModelSpace m a → ModelSpace m a} {s : Set (ModelSpace m a)}
      (hg : ContDiffOnModel r g s) : ContDiffOnModel q g s := by
    intro x hx
    obtain ⟨D, hD, hxD, G, hG, heq⟩ := hg x hx
    exact ⟨D, hD, hxD, G, hG.of_le hqr, heq⟩
  refine ⟨hA.1, fun e he d hd => ?_⟩
  exact ⟨lower (hA.2 e he d hd).1, lower (hA.2 e he d hd).2⟩

private theorem immersionOnOpenSubset {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B)
    {f : M → N} (hi : IsImmersionValue A B f) {U : Set M} (hU : IsOpen U) :
    IsImmersionValue (openSubsetAtlas A U hU) B (fun x : U => f x.val) := by
  intro x
  obtain ⟨hx, S, T, L, hL, hiL⟩ := hi x.val
  have hAs := SmoothManifolds.openSubsetAtlas_isContDiffAtlas 1 A hA U hU
  obtain ⟨S'⟩ := Geo06.FiniteRegularityTangent.fiberModel_exists 1 le_rfl _ hAs x
  let := S.group
  let := S.module
  let := S'.group
  let := S'.module
  let := T.group
  let := T.module
  obtain ⟨hAs', E, hx', _, hcomp⟩ :=
    Geo06.FiniteRegularityTangent.coordinateDifferential_restrict hA hB U hU f x hx S S' T
  have hcanon :=
    (Geo06.FiniteRegularityTangent.coordinateDifferential_spec hA hB f x.val hx S T).2 L hL
  let g : U → N := fun y => f y.val
  have hg :=
    (Geo06.FiniteRegularityTangent.coordinateDifferential_spec hAs' hB g x hx' S' T).1
  refine ⟨hx', S', T, coordinateDifferential hAs'.1 hB.1 g x S' T, hg, ?_⟩
  rw [hcomp, ← hcanon]
  exact hiL.comp E.injective

/-- Ambient straightening supplies a topological embedding on an open source
neighborhood. The target chart may take its values in either model. -/
private theorem existsEmbeddingRestriction {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {r : ℕ∞} (hr : 1 ≤ r) (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B)
    {f : M → N} (hf : ManifoldContDiff r A B f) {p : M}
    (hi : IsImmersionAtValue A B f p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ Topology.IsEmbedding (fun x : U => f x.val) := by
  obtain ⟨e, he, hp⟩ := hA.1 p
  obtain ⟨d, hd, hfp⟩ := hB.1 (f p)
  obtain ⟨D, hD, hepD, g, hg, heq⟩ := (hf p).2 e he d hd hp hfp
  have hr0 : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hdg := ((hg.contDiffAt (hD.mem_nhds hepD)).differentiableAt hr0).hasFDerivAt
  have hderiv : chartDerivative e d f p = fderiv ℝ g (e p).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ p hp _ ⟨g, hdg, heq⟩
  have hgi : Function.Injective (fderiv ℝ g (e p).val) := by
    rw [← hderiv]
    exact ((Geo06.ManifoldMapClasses.chart_invariants hA hB f p hi.1
      e d he hd hp hfp).2.1).mp hi
  obtain ⟨_, j, _, _, O, hO, hepO, hform⟩ := straightenEuclidean r hr hD hg hepD hdg hgi
  let W : Set N := {y | y ∈ d.source ∧ (d y).val ∈ j.source}
  have hW : IsOpen W :=
    (continuous_subtype_val.comp_continuousOn d.continuousOn).isOpen_inter_preimage
      d.open_source j.open_source
  have hfpW : f p ∈ W := by
    refine ⟨hfp, ?_⟩
    rw [← heq.eq_of_nhds]
    exact (hform _ hepO).1
  have hecont : ContinuousAt (fun y => (e y).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  have hnear : ∀ᶠ y in 𝓝 p, y ∈ e.source ∧ f y ∈ W ∧
      (e y).val ∈ O ∧ g (e y).val = (d (f y)).val := by
    filter_upwards [e.open_source.mem_nhds hp,
      (hf p).1.preimage_mem_nhds (hW.mem_nhds hfpW),
      hecont.preimage_mem_nhds (hO.mem_nhds hepO), heq] with y hy hfy hyO hgy
    exact ⟨hy, hfy, hyO, hgy⟩
  obtain ⟨U, hsub, hU, hpU⟩ := mem_nhds_iff.mp hnear
  let F : U → W := fun x => ⟨f x.val, (hsub x.property).2.1⟩
  let k : W → Euclidean m × Euclidean (n - m) := fun y => j (d y.val).val
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).1)
  have hF : Continuous F := (hfcont.comp continuous_subtype_val).subtype_mk _
  have hdW : Continuous (fun y : W => (d y.val).val) :=
    continuous_subtype_val.comp (d.continuousOn.comp_continuous continuous_subtype_val
      (fun y => y.property.1))
  have hk : Continuous k :=
    j.continuousOn.comp_continuous hdW (fun y => y.property.2)
  have heU : Topology.IsEmbedding (fun x : U => e x.val) :=
    e.toPartialHomeomorph.isEmbedding_restrict.comp
      (Topology.IsEmbedding.subtypeVal.codRestrict e.source (fun x : U => (hsub x.property).1))
  have hcoord : Topology.IsEmbedding (fun x : U => ((e x.val).val, (0 : Euclidean (n - m)))) :=
    (isEmbedding_prodMkLeft (0 : Euclidean (n - m))).comp
      (Topology.IsEmbedding.subtypeVal.comp heU)
  have hcomp : k ∘ F = fun x : U => ((e x.val).val, (0 : Euclidean (n - m))) := by
    funext x
    obtain ⟨_, _, hxO, hgx⟩ := hsub x.property
    change j (d (f x.val)).val = _
    rw [← hgx]
    exact (hform _ hxO).2
  exact ⟨U, hU, hpU,
    Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.of_comp hF hk (hcomp ▸ hcoord))⟩

/-- Every C^r immersion is locally a C^r embedding onto its actual image. -/
theorem local_embedding : local_embeddingType.{u,v} := by
  intro m n a b M N _ _ _ _ _ _ r hr A B hA hB f hf hi p
  have hA₁ := atlasOfLE hA hr
  have hB₁ := atlasOfLE hB hr
  obtain ⟨U, hU, hpU, hE⟩ := existsEmbeddingRestriction hr hA₁ hB₁ hf (hi p)
  have hAs := SmoothManifolds.openSubsetAtlas_isContDiffAtlas r A hA U hU
  have hfU := (Geo06.ManifoldMaps.manifoldContDiff_restrict_open r A B f U hU).mp (fun x _ => hf x)
  exact ⟨U, hU, hpU, hAs,
    ⟨immersionOnOpenSubset hA₁ hB₁ hi hU, hE.injective, hE.toHomeomorph, fun _ => rfl⟩, hfU⟩

end Geo06.ImmersionLocalEmbedding
