import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EquivariantTubularRetraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.WhitneyProperEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanTubular
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import Batteries.Tactic.OpenPrivate

namespace Geo06.EquivariantTubularRetraction

open _root_.SmoothManifolds (manifoldContDiffAt_iff_oneChart manifoldContDiff_comp
  manifoldContDiff_id manifoldContDiff_restrict_open openSubsetAtlas_isContDiffAtlas
  manifoldContDiff_of_le)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.EmbeddedData
  _root_.SmoothManifolds.FiniteRegularityData
open _root_.SmoothManifolds.FiniteRegularity
  (chartDerivative_comp chartDerivative_exists coordinateDerivative_eq)
open _root_.SmoothManifolds.EuclideanTubularData
open Specs.Geo06.EquivariantTubularRetraction
open Set Filter
open scoped Topology

universe u

private theorem smooth_linear {d : ℕ}
    (E : SmoothManifold d .euclidean (Euclidean d))
    (hE : euclideanChart d ∈ E.smoothStructure.val) (A : Euclidean d →L[ℝ] Euclidean d) :
    IsSmoothMap E E A := by
  intro p
  apply (manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    E.smoothStructure.property.1 E.smoothStructure.property.1 A p).mpr
  exact ⟨A.continuous.continuousAt, euclideanChart d, hE, euclideanChart d, hE,
    mem_univ _, mem_univ _, univ, isOpen_univ, mem_univ _, A, A.contDiff.contDiffOn,
    Eventually.of_forall (fun _ => rfl)⟩

private theorem restrict_retraction {n d : ℕ} {Q : Set (Euclidean d)}
    (S : SmoothManifold n .euclidean Q) (E : SmoothManifold d .euclidean (Euclidean d))
    {U W : Set (Euclidean d)} (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W)
    (r : W → Q)
    (hr : ManifoldSmooth (openSubsetAtlas E.smoothStructure.val W hW) S.smoothStructure.val r) :
    ManifoldSmooth (openSubsetAtlas E.smoothStructure.val U hU) S.smoothStructure.val
      (fun y : U => r ⟨y.val, hUW y.property⟩) := by
  let g : U → W := fun y => ⟨y.val, hUW y.property⟩
  have hg : ManifoldSmooth (openSubsetAtlas E.smoothStructure.val U hU) E.smoothStructure.val
      (fun y : U => (g y).val) :=
    (manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ id U hU).mp
      (fun y _ => manifoldContDiff_id _ _ E.smoothStructure.property.1 y)
  have hg' := SmoothManifolds.EuclideanTubular.smooth_to_openSubset _ _ _ W hW g hg
  exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    (openSubsetAtlas_isContDiffAtlas _ _ E.smoothStructure.property.1 W hW).1 g r hg' hr

private theorem tangent_mapsto {n d : ℕ} {Q : Set (Euclidean d)}
    (S : SmoothManifold n .euclidean Q) (E : SmoothManifold d .euclidean (Euclidean d))
    (hE : euclideanChart d ∈ E.smoothStructure.val)
    (hi : IsSmoothMap S E (Subtype.val : Q → Euclidean d))
    (A : Euclidean d →L[ℝ] Euclidean d) (f : Q → Q) (hf : IsSmoothMap S S f)
    (hfi : ∀ p : Q, (f p).val = A p.val) (p : Q) :
    MapsTo A (ambientTangent S Subtype.val p) (ambientTangent S Subtype.val (f p)) := by
  let i : Q → Euclidean d := Subtype.val
  let c := tangentChart S p
  let b := tangentChart S (f p)
  let e := euclideanChart d
  have hc := SmoothManifolds.EuclideanTubular.tangentChart_mem S p
  have hp := SmoothManifolds.EuclideanTubular.mem_tangentChart_source S p
  have hb := SmoothManifolds.EuclideanTubular.tangentChart_mem S (f p)
  have hfp := SmoothManifolds.EuclideanTubular.mem_tangentChart_source S (f p)
  have hAp : ChartContDiffAt (⊤ : ℕ∞) e e A (i p) :=
    (smooth_linear E hE A (i p)).2 e hE e hE (mem_univ _) (mem_univ _)
  have hDA : chartDerivative e e A (i p) = A :=
    coordinateDerivative_eq e _ (i p) (mem_univ _) A
      ⟨A, A.hasFDerivAt, Eventually.of_forall (fun _ => rfl)⟩
  have h₁ := chartDerivative_comp (⊤ : ℕ∞) (by simp) c e e i A p hp (hi p).1
    ((hi p).2 c hc e hE hp (mem_univ _)) hAp
  have h₂ := chartDerivative_comp (⊤ : ℕ∞) (by simp) c b e f i p hp (hf p).1
    ((hf p).2 c hc b hb hp hfp) ((hi (f p)).2 b hb e hE hfp (mem_univ _))
  have heq : i ∘ f = A ∘ i := funext hfi
  have hchain : A.comp (chartDerivative c e i p) =
      (chartDerivative b e i (f p)).comp (chartDerivative c b f p) := by
    rw [← hDA, ← h₁, ← h₂, heq]
  rintro w ⟨v, rfl⟩
  exact ⟨chartDerivative c b f p v, (DFunLike.congr_fun hchain v).symm⟩

private theorem ambient_retraction_derivative {n d : ℕ} {Q : Set (Euclidean d)}
    (S : SmoothManifold n .euclidean Q) (E : SmoothManifold d .euclidean (Euclidean d))
    (hE : euclideanChart d ∈ E.smoothStructure.val)
    (hi : IsSmoothMap S E (Subtype.val : Q → Euclidean d))
    (U : Set (Euclidean d)) (hU : IsOpen U) (hQU : Q ⊆ U)
    (r : U → Q)
    (hr : ManifoldSmooth (openSubsetAtlas E.smoothStructure.val U hU) S.smoothStructure.val r)
    (hfix : ∀ (p : Q) (hp : p.val ∈ U), r ⟨p.val, hp⟩ = p) :
    ∃ R : Euclidean d → Euclidean d,
      ContDiffOn ℝ (⊤ : ℕ∞) R U ∧
      (∀ z : U, R z.val = (r z).val) ∧
      ∀ (q : Q) (c : ModelChart n .euclidean Q), c ∈ S.smoothStructure.val →
        q ∈ c.source → ∀ v : Euclidean n,
        let w := chartDerivative c (euclideanChart d) (Subtype.val : Q → Euclidean d) q v
        fderiv ℝ R q.val w = w := by
  classical
  let R : Euclidean d → Euclidean d := fun y => if hy : y ∈ U then (r ⟨y, hy⟩).val else 0
  have hR (z : U) : R z.val = (r z).val := dite_eq_left z.property
  have hrs := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ S.smoothStructure.property.1.1
    r Subtype.val hr hi
  have hloc := SmoothManifolds.EuclideanTubular.ambient_extension_of_smooth E hE U hU _ hrs
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) R U := by
    intro y hy
    obtain ⟨V, hV, hyV, F, hF, hEq⟩ := hloc ⟨y, hy⟩
    have hnear : F =ᶠ[𝓝 y] R := by
      filter_upwards [hV.mem_nhds hyV, hU.mem_nhds hy] with z hzV hzU
      exact (hEq ⟨z, hzU⟩ hzV).trans (hR ⟨z, hzU⟩).symm
    exact ((hF.contDiffAt (hV.mem_nhds hyV)).congr_of_eventuallyEq hnear.symm).contDiffWithinAt
  refine ⟨R, hdiff, hR, ?_⟩
  intro q c hc hq v
  let L := chartDerivative c (euclideanChart d) (Subtype.val : Q → Euclidean d) q
  obtain ⟨F, hF, heq⟩ := chartDerivative_exists (⊤ : ℕ∞) (by simp) c (euclideanChart d)
    (Subtype.val : Q → Euclidean d) q ((hi q).2 c hc _ hE hq (mem_univ _))
  have hb : F (c q).val = q.val := heq.eq_of_nhds
  have hDR : HasFDerivAt R (fderiv ℝ R q.val) q.val :=
    ((hdiff.contDiffAt (hU.mem_nhds (hQU q.property))).differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasCoordinateDerivative c (Subtype.val : Q → Euclidean d) q
      ((fderiv ℝ R q.val).comp L) := by
    have hDR' : HasFDerivAt R (fderiv ℝ R q.val) (F (c q).val) := by
      rw [hb]
      exact hDR
    refine ⟨R ∘ F, hDR'.comp _ hF, ?_⟩
    filter_upwards [heq] with x hx
    change R (F (c x).val) = x.val
    change F (c x).val = x.val at hx
    rw [hx, hR ⟨x.val, hQU x.property⟩, hfix x]
  exact (DFunLike.congr_fun (coordinateDerivative_eq c _ q hq _ hcomp) v).symm

theorem exists_equivariant_retraction : exists_equivariant_retractionType := by
  intro n d Q S E hE hi A hA hdot hAQ
  let i : Q → Euclidean d := Subtype.val
  let f : Q → Q := fun q => ⟨A q.val, hAQ q.property⟩
  have hfi (q : Q) : (f q).val = A q.val := rfl
  have hfA : Function.Involutive f := fun q => Subtype.ext (hA q.val)
  have hfm : Continuous f := (A.continuous.comp continuous_subtype_val).subtype_mk _
  have hpinned := (Geo06.ManifoldMapClasses.smoothEmbedding_iff_pinned S E i).mp hi
  obtain ⟨N, _, V, W, hV, hW, H, hzero, _, hadd, hQW, _, _, r, _, hr, hrproj, hrfix, _⟩ :=
    SmoothManifolds.EuclideanTubular.euclidean_tubular S E hE i hpinned
  have hQW' : Q ⊆ W := fun y hy => hQW ⟨⟨y, hy⟩, rfl⟩
  let g : Q → W := fun q => ⟨A q.val, hQW' (f q).property⟩
  have hg : ManifoldSmooth S.smoothStructure.val (openSubsetAtlas E.smoothStructure.val W hW) g :=
    SmoothManifolds.EuclideanTubular.smooth_to_openSubset _ _ _ W hW g
      (manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ E.smoothStructure.property.1.1 i A
        hi.2 (smooth_linear E hE A))
  have hf : IsSmoothMap S S f := by
    have heq : r ∘ g = f := funext fun q => hrfix (f q) (g q).property
    rw [← heq]
    exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      (openSubsetAtlas_isContDiffAtlas _ _ E.smoothStructure.property.1 W hW).1 g r hg hr
  let Z := NormalTotal S i
  let act : Z → Z := fun z =>
    ⟨(f z.val.1, A z.val.2), by
      intro w hw
      have hAw := tangent_mapsto S E hE hi.2 A f hf hfi (f z.val.1) hw
      rw [hfA z.val.1] at hAw
      change dotProduct (A z.val.2) w = 0
      calc
        dotProduct (A z.val.2) w = dotProduct (A z.val.2) (A (A w)) := by rw [hA w]
        _ = dotProduct z.val.2 (A w) := hdot _ _
        _ = 0 := z.property (A w) hAw⟩
  have hact : Continuous act :=
    ((hfm.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (A.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hactA : Function.Involutive act := fun z =>
    Subtype.ext (Prod.ext (hfA z.val.1) (hA z.val.2))
  have hcomm (z : Z) : normalAddition S i (act z) = A (normalAddition S i z) :=
    (A.map_add z.val.1.val z.val.2).symm
  let V' := V ∩ act ⁻¹' V
  have hV' : IsOpen V' := hV.inter (hV.preimage hact)
  -- The image of the invariant domain under the existing tubular homeomorphism.
  let U : Set (Euclidean d) := normalAddition S i '' V'
  have hUeq : U = Subtype.val '' (H '' (Subtype.val ⁻¹' V' : Set V)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨H ⟨z, hz.1⟩, ⟨⟨z, hz.1⟩, hz, rfl⟩, hadd _⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z.val, hz, (hadd z).symm⟩
  have hU : IsOpen U := by
    rw [hUeq]
    exact hW.isOpenMap_subtype_val _ (H.isOpenMap _ (hV'.preimage continuous_subtype_val))
  have hUW : U ⊆ W := by
    rintro y ⟨z, hz, rfl⟩
    rw [← hadd ⟨z, hz.1⟩]
    exact (H ⟨z, hz.1⟩).property
  have hQU : Q ⊆ U := by
    intro y hy
    let p : Q := ⟨y, hy⟩
    refine ⟨normalZero S i p, ⟨?_, ?_⟩, by simp [normalAddition, normalZero, i, p]⟩
    · exact hzero p
    · have heq : act (normalZero S i p) = normalZero S i (f p) :=
        Subtype.ext (Prod.ext rfl (A.map_zero))
      change act (normalZero S i p) ∈ V
      rw [heq]
      exact hzero (f p)
  have hAV' : MapsTo act V' V' := fun z hz => ⟨hz.2, by
    show act (act z) ∈ V
    rw [hactA z]
    exact hz.1⟩
  have hAU : MapsTo A U U := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨act z, hAV' hz, hcomm z⟩
  let r' : U → Q := fun y => r ⟨y.val, hUW y.property⟩
  have hr' := restrict_retraction S E hU hW hUW r hr
  have hr'fix (q : Q) (hq : q.val ∈ U) : r' ⟨q.val, hq⟩ = q := hrfix q (hUW hq)
  refine ⟨U, hU, r', hQU, hAU, hr', hr'fix, ?_, ambient_retraction_derivative S E hE
    hi.2 U hU hQU r' hr' hr'fix⟩
  rintro ⟨y, z, hz, rfl⟩ hy
  have hrval (z : Z) (hz : z ∈ V') :
      r' ⟨normalAddition S i z, ⟨z, hz, rfl⟩⟩ = z.val.1 := by
    have heq : (⟨normalAddition S i z, hUW ⟨z, hz, rfl⟩⟩ : W) = H ⟨z, hz.1⟩ :=
      Subtype.ext (hadd ⟨z, hz.1⟩).symm
    change r _ = _
    rw [heq, hrproj, H.symm_apply_apply]
  change (r' ⟨A (normalAddition S i z), hy⟩).val =
    A (r' ⟨normalAddition S i z, ⟨z, hz, rfl⟩⟩).val
  have hpt : (⟨A (normalAddition S i z), hy⟩ : U) =
    ⟨normalAddition S i (act z), ⟨act z, hAV' hz, rfl⟩⟩ :=
    Subtype.ext (hcomm z).symm
  rw [hpt, hrval (act z) (hAV' hz), hrval z hz]

open Specs.Geo06.WhitneyProjectionDirections (IsContDiffImmersionIntoValue)
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue)
open Specs.Geo06.EmbeddedSubmanifoldSlices (asMixed HasSliceChartsValue)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Specs.Geo06.CollarDouble
open SmoothManifolds.BoundaryConstruction (appendEquiv)

open private transportManifold from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
open private atlas_mono from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
open private interior_of_empty_boundary from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices

private theorem embedding_of_local_extensions
    {n d : ℕ} {X : Type u} [TopologicalSpace X]
    (S : SmoothManifold n .euclidean X) (E : SmoothManifold d .euclidean (Euclidean d))
    (hE : euclideanChart d ∈ E.smoothStructure.val)
    (f : X → Euclidean d)
    (hf : IsContDiffImmersionIntoValue ⊤ S.smoothStructure.val f)
    (htop : Topology.IsEmbedding f) : IsSmoothEmbeddingValue S E f := by
  have hs : IsSmoothMap S E f := by
    intro p
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    obtain ⟨U, hU, hpU, F, hF, hEq, _⟩ := hf.2 p c hc hp
    apply (manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
      S.smoothStructure.property.1 E.smoothStructure.property.1 f p).mpr
    exact ⟨hf.1.continuousAt, c, hc, euclideanChart d, hE, hp, mem_univ _,
      U, hU, hpU, F, hF, hEq⟩
  refine ⟨⟨?_, htop.injective, htop.toHomeomorph, fun _ => rfl⟩, hs⟩
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  have hle : (1 : ℕ∞) ≤ ⊤ := le_top
  apply ((Geo06.ManifoldMapClasses.chart_invariants
    (atlas_mono S.smoothStructure.property.1 hle) (atlas_mono E.smoothStructure.property.1 hle)
    f p (manifoldContDiff_of_le _ _ _ _ f hle hs p) c (euclideanChart d) hc hE hp
    (mem_univ _)).2.1).mpr
  exact ((Geo06.WhitneyProjectionDirections.euclidean_immersion_iff
    (show (1 : ℕ∞) ≤ ⊤ from le_top)).mp hf).2 p c hc hp

private theorem transport_range_immersion
    {n d : ℕ} {X : Type u} [TopologicalSpace X]
    (S : SmoothManifold n .euclidean X) (f : X → Euclidean d) (H : X ≃ₜ range f)
    (hH : ∀ x, (H x).val = f x)
    (hf : IsContDiffImmersionIntoValue ⊤ S.smoothStructure.val f) :
    IsContDiffImmersionIntoValue ⊤ (transportManifold S H).smoothStructure.val
      (Subtype.val : range f → Euclidean d) := by
  refine ⟨continuous_subtype_val, ?_⟩
  intro y b hb hy
  change b ∈ transportAtlas H S.smoothStructure.val at hb
  obtain ⟨c, hc, rfl⟩ := hb
  let p := H.symm y
  have hp : p ∈ c.source := hy.2
  obtain ⟨U, hU, hpU, F, hF, hEq, hinj⟩ := hf.2 p c hc hp
  refine ⟨U, hU, hpU, F, hF, ?_, hinj⟩
  filter_upwards [hEq.comp_tendsto (H.symm.continuous.continuousAt (x := y))] with z hz
  change F (c (H.symm z)).val = z.val
  change F (c (H.symm z)).val = f (H.symm z) at hz
  rw [hz, ← hH, H.apply_symm_apply]

private theorem paired_immersion
    {n a : ℕ} {X : Type u} [TopologicalSpace X]
    (S : SmoothManifold n .euclidean X)
    (f g : X → Euclidean a)
    (hf : IsContDiffImmersionIntoValue ⊤ S.smoothStructure.val f)
    (hg : ManifoldContDiff (⊤ : ℕ∞) S.smoothStructure.val {euclideanChart a} g) :
    IsContDiffImmersionIntoValue ⊤ S.smoothStructure.val
      (fun x => Fin.append (f x) (g x)) := by
  let B := appendEquiv a a
  refine ⟨B.continuous.comp (hf.1.prodMk (continuous_iff_continuousAt.mpr (fun x => (hg x).1))), ?_⟩
  intro x c hc hx
  obtain ⟨U, hU, hxU, F, hF, hFeq, hFj⟩ := hf.2 x c hc hx
  obtain ⟨V, hV, hxV, G, hG, hGeq⟩ := (hg x).2 c hc _ rfl hx (mem_univ _)
  let P : Euclidean n → Euclidean (a + a) := fun y => B (F y, G y)
  have hP := B.toContinuousLinearMap.contDiff.comp_contDiffOn
    ((hF.mono (inter_subset_left : U ∩ V ⊆ U)).prodMk
      (hG.mono (inter_subset_right : U ∩ V ⊆ V)))
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, P, hP, ?_, ?_⟩
  · filter_upwards [hFeq, hGeq] with y hyF hyG
    change B (F (c y).val, G (c y).val) = B (f y, g y)
    exact congrArg B (Prod.ext hyF hyG)
  · have hFD := ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have hGD := ((hG.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
    have hPD : HasFDerivAt P _ (c x).val :=
      B.toContinuousLinearMap.hasFDerivAt.comp (c x).val (hFD.prodMk hGD)
    rw [hPD.fderiv]
    intro v w hvw
    exact hFj (congrArg Prod.fst (B.injective hvw))

private noncomputable def swapLinear (a : ℕ) : Euclidean (a + a) ≃L[ℝ] Euclidean (a + a) :=
  ((appendEquiv a a).symm.trans
    (ContinuousLinearEquiv.prodComm ℝ (Euclidean a) (Euclidean a))).trans (appendEquiv a a)

private theorem swapLinear_apply (a : ℕ) (z : Euclidean (a + a)) :
    swapLinear a z = swapBlocks a z := rfl

private theorem swapLinear_involutive (a : ℕ) : Function.Involutive (swapLinear a) := by
  intro z
  apply (appendEquiv a a).symm.injective
  change (appendEquiv a a).symm (appendEquiv a a
    (Prod.swap ((appendEquiv a a).symm (appendEquiv a a
      (Prod.swap ((appendEquiv a a).symm z)))))) = (appendEquiv a a).symm z
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, Prod.swap_swap]

private theorem swapLinear_dotProduct (a : ℕ) (v w : Euclidean (a + a)) :
    dotProduct (swapLinear a v) (swapLinear a w) = dotProduct v w := by
  rw [swapLinear_apply, swapLinear_apply]
  unfold dotProduct
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [swapBlocks, Fin.append_left, Fin.append_right]
  exact add_comm _ _

private theorem mixed_boundaryless {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : Set (ModelChart n .euclidean X)) : mixedIntrinsicBoundaryValue (asMixed A) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨_, ⟨c, _, rfl⟩, _, hx⟩
  exact hx

theorem double_equivariant_retraction : double_equivariant_retractionType.{u} := by
  intro n b M _ S c j D hD
  let a := 2 * n + 1
  obtain ⟨e, he, heProper⟩ := Geo06.WhitneyProperEmbedding.exists_proper_embedding D
  let J : Double S → Euclidean (a + a) := fun x => Fin.append (e x) (e (reflect S x))
  have heLocal : IsContDiffImmersionIntoValue ⊤ D.smoothStructure.val e :=
    (Geo06.WhitneyProjectionDirections.euclidean_immersion_iff_manifold
      D.smoothStructure.property.1 le_top).mpr ⟨he.2, he.1.1⟩
  have hrSmooth := hD.smooth_reflect
  have heg : ManifoldContDiff (⊤ : ℕ∞) D.smoothStructure.val {euclideanChart a} (e ∘ reflect S) :=
    manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ D.smoothStructure.property.1.1
      (reflect S) e hrSmooth he.2
  have hJLocal : IsContDiffImmersionIntoValue ⊤ D.smoothStructure.val J :=
    paired_immersion D e (e ∘ reflect S) heLocal heg
  obtain ⟨eHome, hHome⟩ := he.1.2.2
  have heTop : Topology.IsEmbedding e :=
    SmoothManifolds.SliceStructures.isEmbedding_of_range_homeomorph ⟨eHome, hHome⟩
  let first : Euclidean (a + a) → Euclidean a := fun z => ((appendEquiv a a).symm z).1
  have hfirst : Continuous first := continuous_fst.comp (appendEquiv a a).symm.continuous
  have hfirstJ : first ∘ J = e := by
    funext x
    change ((appendEquiv a a).symm (appendEquiv a a (e x, e (reflect S x)))).1 = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hJTop : Topology.IsEmbedding J :=
    Topology.IsEmbedding.of_comp hJLocal.1 hfirst (hfirstJ ▸ heTop)
  obtain ⟨E, hE⟩ := SmoothManifolds.standardEuclidean_exists (a + a)
  have hJ := embedding_of_local_extensions D E hE J hJLocal hJTop
  let H := hJTop.toHomeomorph
  have hH (x) : (H x).val = J x := rfl
  let Q := transportManifold D H
  have hQ : Q.smoothStructure.val = transportAtlas H D.smoothStructure.val := rfl
  have ⟨hDH, hHD⟩ := Geo06.ManifoldMaps.transportAtlas_maps (⊤ : ℕ∞)
    D.smoothStructure.val H D.smoothStructure.property.1
  have hinc : IsSmoothEmbeddingValue Q E Subtype.val :=
    embedding_of_local_extensions Q E hE Subtype.val
      (transport_range_immersion D J H hH hJLocal) Topology.IsEmbedding.subtypeVal
  have hslice : HasSliceChartsValue (k := n) (a := .euclidean) ⊤ E.smoothStructure.val (range J) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, hd, hx, hs⟩ := Geo06.EmbeddedSubmanifoldSlices.interior_slice
      (⊤ : ℕ∞) le_top D.smoothStructure.property.1 E.smoothStructure.property.1
      (mixed_boundaryless _) J hJ x
      (interior_of_empty_boundary D.smoothStructure.property.1 (mixed_boundaryless _) x)
    exact ⟨.euclidean, d, Or.inl rfl, hd, hx, hs⟩
  letI := E.topologicalManifold.hausdorff
  letI := E.topologicalManifold.secondCountable
  have hEmpty := mixed_boundaryless E.smoothStructure.val
  obtain ⟨B, hB, hBi, hProjected⟩ := Geo06.EmbeddedSubmanifoldSlices.slice_structure
    (⊤ : ℕ∞) le_top (range J) E.smoothStructure.property.1 hEmpty hslice
  have hAtlasEq := Geo06.EmbeddedSubmanifoldSlices.embedded_maximal_atlas_eq
    (⊤ : ℕ∞) le_top (range J) hB.1 Q.smoothStructure.property.1
    E.smoothStructure.property.1 hEmpty hBi hinc
  have maximal_eq (A : Set (ModelChart n .euclidean (range J)))
      (hA : IsMaximalContDiffAtlas ⊤ A) : maximalExtension ⊤ A = A :=
    hA.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hA.1)
      (SmoothManifolds.subset_maximalExtension hA.1)
  rw [maximal_eq _ hB, maximal_eq _ Q.smoothStructure.property] at hAtlasEq
  rw [hAtlasEq] at hProjected
  have hReflection := (Geo06.CollarDouble.double_topology S).2.2.2.2.2.1
  have hJcomm (x) : J (reflect S x) = swapBlocks a (J x) := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
      simp only [J, swapBlocks, Fin.append_left, Fin.append_right, hReflection x]
  have hAQ : MapsTo (swapLinear a) (range J) (range J) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨reflect S x, (hJcomm x).trans (swapLinear_apply a (J x)).symm⟩
  have hr := exists_equivariant_retraction Q E hE hinc
    (swapLinear a) (swapLinear_involutive a) (swapLinear_dotProduct a) hAQ
  exact ⟨e, he, heProper, E, Q, H, hE, hJ, hH, hQ, hDH, hHD, hinc, hslice,
    (fun d => hProjected .euclidean d (Or.inl rfl)), hJcomm, hr⟩

end Geo06.EquivariantTubularRetraction
