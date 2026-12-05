import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EuclideanRetraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.WhitneyProperEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EuclideanTubular
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothQuotientDescent
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The closed Euclidean image and the retraction of GEO-06 D04.02. -/

set_option autoImplicit false

namespace Geo06.EuclideanRetraction

open _root_.SmoothManifolds (ModelKind manifoldContDiff_of_le)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.EmbeddedData _root_.SmoothManifolds.FiniteRegularityData
open _root_.SmoothManifolds.FiniteRegularity (chartDerivative_comp chartDerivative_id)
open Specs.Geo06.EuclideanRetraction
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddingValue IsSmoothEmbeddingValue)
open Geo06.ManifoldMaps (manifoldContDiff_comp manifoldContDiffAt_iff_oneChart
  transportAtlas_isContDiffAtlas transportAtlas_maps contDiffDiffeomorph_transportAtlas)
open Set

open private standard_atlas atlas_mono from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices

universe u v w

private theorem embedding_into_standard_manifold
    {n d : ℕ} {a : ModelKind} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold n a N) (A : SmoothManifold d .euclidean (Euclidean d))
    (hA : euclideanChart d ∈ A.smoothStructure.val) {e : N → Euclidean d}
    (he : IsContDiffEmbeddingValue S.smoothStructure.val {euclideanChart d} e ⊤) :
    IsSmoothEmbeddingValue S A e := by
  let C : Set (ModelChart d .euclidean (Euclidean d)) := {euclideanChart d}
  have hC (r : ℕ∞) : IsContDiffAtlas r C := standard_atlas r d
  have hs : IsSmoothMap S A e := by
    intro x
    obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x
    exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      A.smoothStructure.property.1 e x).mpr
      ⟨(he.2 x).1, c, hc, euclideanChart d, hA, hx, mem_univ _,
        (he.2 x).2 c hc (euclideanChart d) (mem_singleton _) hx (mem_univ _)⟩
  refine ⟨⟨?_, he.1.2⟩, hs⟩
  intro x
  obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x
  have hS₁ := atlas_mono S.smoothStructure.property.1 (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hA₁ := atlas_mono A.smoothStructure.property.1 (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have he₁ := manifoldContDiff_of_le ⊤ 1 S.smoothStructure.val C e le_top he.2
  have hs₁ := manifoldContDiff_of_le ⊤ 1 S.smoothStructure.val A.smoothStructure.val e le_top hs
  have hinj := (Geo06.ManifoldMapClasses.chart_invariants hS₁ (hC 1) e x (he₁ x)
    c (euclideanChart d) hc (mem_singleton _) hx (mem_univ _)).2.1.mp (he.1.1 x)
  exact (Geo06.ManifoldMapClasses.chart_invariants hS₁ hA₁ e x (hs₁ x)
    c (euclideanChart d) hc hA hx (mem_univ _)).2.1.mpr hinj

private theorem transported_range_structure
    {n d : ℕ} {a : ModelKind} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold n a N) {e : N → Euclidean d} (H : N ≃ₜ range e) :
    ∃ Q : SmoothManifold n a (range e),
      Q.smoothStructure.val = transportAtlas H S.smoothStructure.val ∧
      IsSmoothMap S Q H ∧ IsSmoothMap Q S H.symm := by
  let B := transportAtlas H S.smoothStructure.val
  have hB : IsContDiffAtlas ⊤ B :=
    transportAtlas_isContDiffAtlas ⊤ S.smoothStructure.val H S.smoothStructure.property.1
  let Q : SmoothManifold n a (range e) :=
    ⟨⟨inferInstance, inferInstance, B, hB.1⟩,
      ⟨maximalExtension ⊤ B, Geo06.SmoothAtlases.maximalExtension_isMaximal hB⟩⟩
  have hBsub := Geo06.SmoothAtlases.subset_maximalExtension hB
  obtain ⟨hH, hHi⟩ :=
    transportAtlas_maps ⊤ S.smoothStructure.val H S.smoothStructure.property.1
  have hHQ : IsSmoothMap S Q H := by
    intro x
    obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x
    obtain ⟨d, hd, hdx⟩ := hB.1 (H x)
    exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      Q.smoothStructure.property.1 H x).mpr
      ⟨(hH x).1, c, hc, d, hBsub hd, hx, hdx, (hH x).2 c hc d hd hx hdx⟩
  have hQH : IsSmoothMap Q S H.symm := by
    intro y
    obtain ⟨c, hc, hy⟩ := hB.1 y
    obtain ⟨d, hd, hdy⟩ := S.smoothStructure.property.1.1 (H.symm y)
    exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ Q.smoothStructure.property.1
      S.smoothStructure.property.1 H.symm y).mpr
      ⟨(hHi y).1, c, hBsub hc, d, hd, hy, hdy, (hHi y).2 c hc d hd hy hdy⟩
  let D : Diffeomorph S.smoothStructure.val Q.smoothStructure.val := ⟨H.toEquiv, hHQ, hQH⟩
  have hDH : D.toHomeomorph = H := Homeomorph.ext (fun _ => rfl)
  have heq := contDiffDiffeomorph_transportAtlas ⊤ S.smoothStructure.val Q.smoothStructure.val
    S.smoothStructure.property Q.smoothStructure.property D
  rw [hDH] at heq
  exact ⟨Q, heq.symm, hHQ, hQH⟩

private theorem range_boundaryless
    {n : ℕ} {a : ModelKind} {N : Type u} [TopologicalSpace N]
    {S : SmoothManifold n a N} (hS : intrinsicBoundary S = ∅)
    {d : ℕ} {e : N → Euclidean d} {H : N ≃ₜ range e}
    {Q : SmoothManifold n a (range e)}
    (hQ : Q.smoothStructure.val = transportAtlas H S.smoothStructure.val) :
    intrinsicBoundary Q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro p ⟨c, hc, hp, hf⟩
  rw [hQ] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  have hx : H.symm p ∈ intrinsicBoundary S := ⟨b, hb, hp.2, hf⟩
  simp [hS] at hx

private theorem range_inclusion_embedding
    {n d : ℕ} {a : ModelKind} {N : Type u} [TopologicalSpace N]
    {S : SmoothManifold n a N} {A : SmoothManifold d .euclidean (Euclidean d)}
    {e : N → Euclidean d} (he : IsSmoothEmbeddingValue S A e)
    {Q : SmoothManifold n a (range e)} (H : N ≃ₜ range e)
    (hval : ∀ x, (H x).val = e x)
    (hH : IsSmoothMap S Q H) (hHi : IsSmoothMap Q S H.symm) :
    IsSmoothEmbeddingValue Q A Subtype.val := by
  let j : range e → Euclidean d := Subtype.val
  have hj : e ∘ H.symm = j := by
    funext p
    exact (hval (H.symm p)).symm.trans (congrArg Subtype.val (H.apply_symm_apply p))
  have hs : IsSmoothMap Q A j := hj ▸
    manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1 _ _ hHi he.2
  refine ⟨⟨?_, Subtype.val_injective, Topology.IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩, hs⟩
  intro p
  obtain ⟨c, hc, hp⟩ := Q.smoothStructure.property.1.1 p
  obtain ⟨b, hb, hpb⟩ := S.smoothStructure.property.1.1 (H.symm p)
  obtain ⟨d, hd, hpd⟩ := A.smoothStructure.property.1.1 (j p)
  have hped : e (H.symm p) ∈ d.source := by
    change (e ∘ H.symm) p ∈ d.source
    rwa [hj]
  have he₁ := manifoldContDiff_of_le ⊤ 1 S.smoothStructure.val A.smoothStructure.val e le_top he.2
  have hj₁ := manifoldContDiff_of_le ⊤ 1 Q.smoothStructure.val A.smoothStructure.val j le_top hs
  have hS₁ := atlas_mono S.smoothStructure.property.1 (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hQ₁ := atlas_mono Q.smoothStructure.property.1 (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hA₁ := atlas_mono A.smoothStructure.property.1 (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hinj := (Geo06.ManifoldMapClasses.chart_invariants hS₁ hA₁ e (H.symm p)
    (he₁ (H.symm p)) b d hb hd hpb hped).2.1.mp (he.1.1 (H.symm p))
  apply (Geo06.ManifoldMapClasses.chart_invariants hQ₁ hA₁ j p (hj₁ p)
    c d hc hd hp hpd).2.1.mpr
  have hleft : Function.LeftInverse (chartDerivative b c H (H.symm p))
      (chartDerivative c b H.symm p) := by
    have hchain := chartDerivative_comp ⊤ le_top c b c H.symm H p hp (hHi p).1
      ((hHi p).2 c hc b hb hp hpb)
      ((hH (H.symm p)).2 b hb c hc hpb (by rw [H.apply_symm_apply]; exact hp))
    rw [show (H : N → range e) ∘ H.symm = id from funext H.apply_symm_apply,
      chartDerivative_id c p hp] at hchain
    intro z
    exact DFunLike.congr_fun hchain.symm z
  rw [← hj, chartDerivative_comp ⊤ le_top c b d H.symm e p hp (hHi p).1
    ((hHi p).2 c hc b hb hp hpb) ((he.2 (H.symm p)).2 b hb d hd hpb hped)]
  exact hinj.comp hleft.injective

private theorem smooth_open_corestrict
    {m n : ℕ} {b a : ModelKind} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set (ModelChart m b X)} {A : Set (ModelChart n a Y)}
    {U : Set Y} (hU : IsOpen U) {f : X → Y} (hf : ManifoldSmooth B A f)
    (hmem : ∀ x, f x ∈ U) :
    ManifoldSmooth B (openSubsetAtlas A U hU) (fun x => ⟨f x, hmem x⟩) := by
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  intro x
  refine ⟨(hfcont.subtype_mk hmem).continuousAt, ?_⟩
  rintro c hc _ ⟨hne, d, hd, rfl⟩ hx hfx
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hfx
  exact (hf x).2 c hc d hd hx hfx

private theorem exists_range_retraction
    {n d : ℕ} {a : ModelKind} {B : Set (Euclidean d)}
    {Q : SmoothManifold n a B} (A : SmoothManifold d .euclidean (Euclidean d))
    (hA : euclideanChart d ∈ A.smoothStructure.val) (hbdy : intrinsicBoundary Q = ∅)
    (hj : IsSmoothEmbeddingValue Q A Subtype.val) :
    ∃ (U : Set (Euclidean d)) (hU : IsOpen U) (hBU : B ⊆ U) (R : U → B),
      ManifoldSmooth (openSubsetAtlas A.smoothStructure.val U hU) Q.smoothStructure.val R ∧
      ∀ p : B, R ⟨p.val, hBU p.property⟩ = p := by
  obtain ⟨_, _, _, normal, _, _, tube, _, ⟨R, hR, _, hRetract⟩, _⟩ :=
    Geo06.EuclideanTubular.euclidean_tubular Q A hA hbdy hj
  letI := Specs.Geo06.TubularParametrizations.normalTopology normal
  have hBU : B ⊆ tube.tube.target := by
    intro y hy
    let p : B := ⟨y, hy⟩
    simpa only [tube.tube.zero_eq p] using tube.tube.bijOn.mapsTo (tube.tube.zero_mem p)
  exact ⟨tube.tube.target, tube.tube.open_target, hBU, R, hR, fun p => hRetract p _⟩

private theorem smooth_test
    {n d m : ℕ} {a b : ModelKind} {N : Type u} {X : Type v}
    [TopologicalSpace N] [TopologicalSpace X]
    {S : SmoothManifold n a N} {A : SmoothManifold d .euclidean (Euclidean d)}
    {e : N → Euclidean d} (he : IsSmoothMap S A e)
    {Q : SmoothManifold n a (range e)} (H : N ≃ₜ range e)
    (hval : ∀ x, (H x).val = e x) (hHi : IsSmoothMap Q S H.symm)
    {U : Set (Euclidean d)} (hU : IsOpen U) (hQU : range e ⊆ U) (R : U → range e)
    (hR : ManifoldSmooth (openSubsetAtlas A.smoothStructure.val U hU) Q.smoothStructure.val R)
    (hRetract : ∀ p : range e, R ⟨p.val, hQU p.property⟩ = p)
    (T : SmoothManifold m b X) (f : X → N) :
    IsSmoothMap T S f ↔ IsSmoothMap T A (e ∘ f) := by
  constructor
  · intro hf
    exact manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1 f e hf he
  · intro hef
    let hmem (x : X) : e (f x) ∈ U := hQU (mem_range_self (f x))
    let F : X → U := fun x => ⟨e (f x), hmem x⟩
    have hF := smooth_open_corestrict hU hef hmem
    have hcover :=
      (_root_.SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _
        A.smoothStructure.property.1 U hU).1
    have hRF : ManifoldSmooth T.smoothStructure.val Q.smoothStructure.val (R ∘ F) :=
      manifoldContDiff_comp ⊤ _ _ _ hcover F R hF hR
    have hcomp := manifoldContDiff_comp ⊤ _ _ _ Q.smoothStructure.property.1.1
      (R ∘ F) H.symm hRF hHi
    have hEq : H.symm ∘ (R ∘ F) = f := by
      funext x
      have hFx : F x = ⟨(H (f x)).val, hQU (H (f x)).property⟩ :=
        Subtype.ext (hval (f x)).symm
      change H.symm (R (F x)) = f x
      rw [hFx, hRetract, H.symm_apply_apply]
    exact hEq ▸ hcomp

theorem exists_euclidean_retraction : exists_euclidean_retractionType.{u,v,w} := by
  intro n a N _ S hbdy
  let d := 2 * n + 1
  let C : Set (ModelChart d .euclidean (Euclidean d)) := {euclideanChart d}
  have hC : IsContDiffAtlas ⊤ C := standard_atlas ⊤ d
  let A : SmoothManifold d .euclidean (Euclidean d) :=
    ⟨⟨inferInstance, inferInstance, C, hC.1⟩,
      ⟨maximalExtension ⊤ C, Geo06.SmoothAtlases.maximalExtension_isMaximal hC⟩⟩
  have hA : euclideanChart d ∈ A.smoothStructure.val :=
    Geo06.SmoothAtlases.subset_maximalExtension hC (mem_singleton _)
  obtain ⟨e, heC, hproper⟩ := Geo06.WhitneyProperEmbedding.exists_proper_embedding S
  have he := embedding_into_standard_manifold S A hA heC
  have hecont : Continuous e := continuous_iff_continuousAt.mpr fun x => (he.2 x).1
  have heproper : IsProperMap e :=
    isProperMap_iff_isCompact_preimage.mpr ⟨hecont, fun {K} hK => hproper K hK⟩
  have hclosed : IsClosed (range e) := by
    simpa only [image_univ] using heproper.isClosedMap (univ : Set N) isClosed_univ
  obtain ⟨H, hval⟩ := he.1.2.2
  obtain ⟨Q, htransport, hH, hHi⟩ := transported_range_structure S H
  have hj := range_inclusion_embedding he H hval hH hHi
  obtain ⟨U, hU, hQU, R, hR, hRetract⟩ :=
    exists_range_retraction A hA (range_boundaryless hbdy htransport) hj
  refine ⟨A, e, rfl, he, hproper, hclosed, Q, H, hval, htransport, hH, hHi, hj,
    U, hU, hQU, R, hR, hRetract, ?_⟩
  intro m b X _ T f
  refine ⟨smooth_test he.2 H hval hHi hU hQU R hR hRetract T f, ?_⟩
  intro k c Y _ P q hsurj hq hlocal hefq
  have hfq : IsSmoothMap P S (f ∘ q) :=
    (smooth_test he.2 H hval hHi hU hQU R hR hRetract P (f ∘ q)).mpr hefq
  obtain ⟨g, ⟨hg, hgq⟩, _⟩ := Geo06.SmoothQuotientDescent.descent P T S q hsurj hq hlocal
    (f ∘ q) hfq (fun y z hyz => congrArg f hyz)
  have hgf : g = f := by
    funext x
    obtain ⟨y, rfl⟩ := hsurj x
    exact congrFun hgq y
  exact hgf ▸ hg

end Geo06.EuclideanRetraction
