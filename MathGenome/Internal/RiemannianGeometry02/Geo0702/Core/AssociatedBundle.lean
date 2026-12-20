import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.AssociatedBundle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Bundles
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleGluing
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.StandardCoverings
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Associated vector bundles for principal right bundles. The comparison maps
use local section representatives and preserve the topology of the balanced quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.AssociatedBundle

open Set Bundle Topology
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle

universe u v w z
variable {M P G F : Type u} [TopologicalSpace M] [TopologicalSpace P]
  [TopologicalSpace G] [Group G]
  {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem transition : transitionType := by
  intro 𝕜 _ M P G F _ _ _ _ _ _ B R i j x hi hj v
  unfold chartPoint
  rw [Geo0702.sectionTransition B j.val i.val ⟨x, hj, hi⟩]
  exact Geo0702.associatedRelation B R.action.rep (j.val.section ⟨x, hj⟩) _ v

private theorem proj_chartPoint (B : PrincipalBundle G M P) (R : Representation 𝕜 G F)
    (i : ChartIndex B) (x : i.val.baseSet) (v : F) :
    proj B R (chartPoint B R i x v) = x.val :=
  i.val.section_proj x

private theorem mk_eq_chartPoint (B : PrincipalBundle G M P) (R : Representation 𝕜 G F)
    (i : ChartIndex B) (p : P) (hp : B.proj p ∈ i.val.baseSet) (v : F) :
    mk B R p v = chartPoint B R i ⟨B.proj p, hp⟩
      (R.linear (i.val.trivialization ⟨p, hp⟩).2 v) := by
  let c := i.val
  let t := c.trivialization ⟨p, hp⟩
  let x : c.baseSet := ⟨B.proj p, hp⟩
  let s := c.trivialization.symm (x, (1 : G))
  have hs : c.trivialization s = (x, 1) := c.trivialization.apply_symm_apply _
  have hm : B.proj (B.action.act s.val t.2) ∈ c.baseSet := by
    rw [B.proj_act]
    exact s.property
  have h : B.action.act s.val t.2 = p := by
    refine congrArg Subtype.val (c.trivialization.injective
      (a₁ := ⟨B.action.act s.val t.2, hm⟩) (a₂ := ⟨p, hp⟩) ?_)
    apply Prod.ext
    · apply Subtype.ext
      rw [c.over_base, c.over_base, B.proj_act]
      exact c.section_proj x
    · rw [c.equivariant s t.2 hm, hs, one_mul]
  change mk B R p v = mk B R s.val (R.linear t.2 v)
  rw [← h]
  exact Geo0702.associatedRelation B R.action.rep s.val t.2 v

private theorem chartCover (B : PrincipalBundle G M P) (x : M) :
    ∃ i : ChartIndex B, x ∈ i.val.baseSet := by
  obtain ⟨c, hc, hx⟩ := B.covers x
  exact ⟨⟨c, hc⟩, hx⟩

section LocalCoordinates

variable {X : Type v} {Y : Type w} {V : Type z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
  {I : Type*} (U : I → Set M)

private structure LocalCoordinates (p : X → M) where
  continuous_proj : Continuous p
  chart : ∀ i, (p ⁻¹' U i) ≃ₜ (U i × V)
  chart_proj : ∀ i x, (chart i x).1.val = p x.val

variable {U} {p : X → M} (A : LocalCoordinates (V := V) U p)

private def LocalCoordinates.point (i : I) (x : U i) (v : V) : X :=
  ((A.chart i).symm (x, v)).val

private theorem LocalCoordinates.point_proj (i : I) (x : U i) (v : V) :
    p (A.point i x v) = x.val := by
  have h := A.chart_proj i ((A.chart i).symm (x, v))
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

private def LocalCoordinates.coord (i : I) (x : X) (hx : p x ∈ U i) : V :=
  (A.chart i ⟨x, hx⟩).2

private theorem LocalCoordinates.point_coord (i : I) (x : X) (hx : p x ∈ U i) :
    A.point i ⟨p x, hx⟩ (A.coord i x hx) = x := by
  unfold LocalCoordinates.point LocalCoordinates.coord
  have h : (A.chart i ⟨x, hx⟩).1 = ⟨p x, hx⟩ :=
    Subtype.ext (A.chart_proj i ⟨x, hx⟩)
  rw [← h, Prod.mk.eta, Homeomorph.symm_apply_apply]

private theorem LocalCoordinates.coord_point (i : I) (x : U i) (v : V)
    (h : p (A.point i x v) ∈ U i) : A.coord i (A.point i x v) h = v := by
  change (A.chart i ((A.chart i).symm (x, v))).2 = v
  rw [Homeomorph.apply_symm_apply]

private theorem LocalCoordinates.continuous_point (i : I) :
    Continuous (fun z : U i × V => A.point i z.1 z.2) :=
  continuous_subtype_val.comp (A.chart i).symm.continuous

private theorem LocalCoordinates.continuous_coord (i : I) :
    Continuous (fun x : p ⁻¹' U i => A.coord i x.val x.property) :=
  continuous_snd.comp (A.chart i).continuous

private theorem continuous_of_local_cover (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x : M, ∃ i, x ∈ U i) (hp : Continuous p) {f : X → Y}
    (hf : ∀ i, Continuous (fun x : p ⁻¹' U i => f x.val)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i, hi⟩ := hcover (p x)
  exact ((hU i |>.preimage hp).isOpenEmbedding_subtypeVal.continuousAt_iff
    (x := ⟨x, hi⟩)).mp ((hf i).continuousAt)

variable {q : Y → M} (D : LocalCoordinates (V := V) U q)

private def LocalCoordinates.compareFun (cover : ∀ x : M, ∃ i, x ∈ U i) (x : X) : Y :=
  let i := (cover (p x)).choose
  let h := (cover (p x)).choose_spec
  D.point i ⟨p x, h⟩ (A.coord i x h)

private theorem LocalCoordinates.compareFun_eq
    (h : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) v,
      A.coord j (A.point i ⟨x, hi⟩ v) ((A.point_proj i ⟨x, hi⟩ v).symm ▸ hj) =
      D.coord j (D.point i ⟨x, hi⟩ v) ((D.point_proj i ⟨x, hi⟩ v).symm ▸ hj))
    (cover : ∀ x : M, ∃ i, x ∈ U i) (i : I) (x : X) (hi : p x ∈ U i) :
    A.compareFun D cover x = D.point i ⟨p x, hi⟩ (A.coord i x hi) := by
  let j := (cover (p x)).choose
  let hj := (cover (p x)).choose_spec
  let v := A.coord j x hj
  let y := D.point j ⟨p x, hj⟩ v
  have hy : q y = p x := D.point_proj j _ _
  have ha : A.point j ⟨p x, hj⟩ v = x := A.point_coord j x hj
  have hh := h j i (p x) hj hi v
  change y = _
  have eq : A.coord i x hi = D.coord i y (hy.symm ▸ hi) := by
    convert hh using 2
    exact ha.symm
  rw [eq]
  have hbase : (⟨q y, hy.symm ▸ hi⟩ : U i) = ⟨p x, hi⟩ := Subtype.ext hy
  rw [← hbase]
  exact (D.point_coord i y (hy.symm ▸ hi)).symm

private def LocalCoordinates.compare (hU : ∀ i, IsOpen (U i))
    (cover : ∀ x : M, ∃ i, x ∈ U i)
    (h : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) v,
      A.coord j (A.point i ⟨x, hi⟩ v) ((A.point_proj i ⟨x, hi⟩ v).symm ▸ hj) =
      D.coord j (D.point i ⟨x, hi⟩ v) ((D.point_proj i ⟨x, hi⟩ v).symm ▸ hj)) : X ≃ₜ Y := by
  have hex : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) v,
      D.coord j (D.point i ⟨x, hi⟩ v) ((D.point_proj i ⟨x, hi⟩ v).symm ▸ hj) =
      A.coord j (A.point i ⟨x, hi⟩ v) ((A.point_proj i ⟨x, hi⟩ v).symm ▸ hj) :=
    fun i j x hi hj v => (h i j x hi hj v).symm
  have hf := A.compareFun_eq D h cover
  have hg := D.compareFun_eq A hex cover
  refine ⟨⟨A.compareFun D cover, D.compareFun A cover, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := cover (p x)
    rw [hf i x hi, hg i _ ((D.point_proj i _ _).symm ▸ hi)]
    rw [D.coord_point]
    convert A.point_coord i x hi using 3
    exact D.point_proj i _ _
  · intro y
    obtain ⟨i, hi⟩ := cover (q y)
    rw [hg i y hi, hf i _ ((A.point_proj i _ _).symm ▸ hi)]
    rw [A.coord_point]
    convert D.point_coord i y hi using 3
    exact A.point_proj i _ _
  · apply continuous_of_local_cover hU cover A.continuous_proj
    intro i
    have hc := (D.continuous_point i).comp
      (((A.continuous_proj.comp continuous_subtype_val).subtype_mk (fun x => x.property)).prodMk
        (A.continuous_coord i))
    convert hc using 1
    funext x
    exact hf i x.val x.property
  · apply continuous_of_local_cover hU cover D.continuous_proj
    intro i
    have hc := (A.continuous_point i).comp
      (((D.continuous_proj.comp continuous_subtype_val).subtype_mk (fun x => x.property)).prodMk
        (D.continuous_coord i))
    convert hc using 1
    funext x
    exact hg i x.val x.property

end LocalCoordinates

private def quotientCoordinates (B : PrincipalBundle G M P) (R : Representation 𝕜 G F) :
    LocalCoordinates (V := F) (fun i : ChartIndex B => i.val.baseSet) (proj B R) where
  continuous_proj := continuous_associatedProj B R.action.rep
  chart i := associatedChart B R.action i.val
  chart_proj i x := by
    let e := associatedChart B R.action i.val
    have h := congrArg Subtype.val (e.symm_apply_apply x)
    change chartPoint B R i (e x).1 (e x).2 = x.val at h
    rw [← h]
    exact (proj_chartPoint B R i (e x).1 (e x).2).symm

set_option maxHeartbeats 800000 in
private theorem quotientCoord_mk (B : PrincipalBundle G M P) (R : Representation 𝕜 G F)
    (i : ChartIndex B) (p : P) (v : F) (hp : B.proj p ∈ i.val.baseSet) :
    (quotientCoordinates B R).coord i (mk B R p v) hp =
      R.linear (i.val.trivialization ⟨p, hp⟩).2 v := by
  let T := quotientCoordinates B R
  let w := R.linear (i.val.trivialization ⟨p, hp⟩).2 v
  have h : mk B R p v = T.point i ⟨B.proj p, hp⟩ w :=
    mk_eq_chartPoint B R i p hp v
  have hm : proj B R (T.point i ⟨B.proj p, hp⟩ w) ∈ i.val.baseSet := h ▸ hp
  have eq : (⟨mk B R p v, hp⟩ : proj B R ⁻¹' i.val.baseSet) =
      ⟨T.point i ⟨B.proj p, hp⟩ w, hm⟩ := Subtype.ext h
  exact (congrArg (fun y => T.coord i y.val y.property) eq).trans (T.coord_point i _ _ hm)

theorem pairing : pairingType := by
  intro 𝕜 _ M P G F W _ _ _ _ _ _ _ B R b hb hinv
  let T := quotientCoordinates B R
  let β : FiberPairs B R → W := fun z =>
    let c := chartCover B (proj B R z.val.1)
    b (T.coord c.choose z.val.1 c.choose_spec)
      (T.coord c.choose z.val.2 (z.property ▸ c.choose_spec))
  have hβ (p : P) (v w : F) : β ⟨(mk B R p v, mk B R p w), rfl⟩ = b v w := by
    let i := (chartCover B (B.proj p)).choose
    let hi := (chartCover B (B.proj p)).choose_spec
    change b ((quotientCoordinates B R).coord i (mk B R p v) hi)
      ((quotientCoordinates B R).coord i (mk B R p w) hi) = b v w
    rw [quotientCoord_mk, quotientCoord_mk, hinv]
  refine ⟨β, ?_, hβ⟩
  let f : FiberPairs B R → M := fun z => proj B R z.val.1
  have hf : Continuous f := T.continuous_proj.comp (continuous_fst.comp continuous_subtype_val)
  apply continuous_of_local_cover (fun i : ChartIndex B => i.val.isOpen_baseSet)
    (chartCover B) hf
  intro i
  let a₁ : (f ⁻¹' i.val.baseSet) → (proj B R ⁻¹' i.val.baseSet) :=
     fun z => ⟨z.val.val.1, z.property⟩
  let a₂ : (f ⁻¹' i.val.baseSet) → (proj B R ⁻¹' i.val.baseSet) :=
     fun z => ⟨z.val.val.2, by
       change proj B R z.val.val.2 ∈ i.val.baseSet
       exact z.val.property ▸ z.property⟩
  have ha₁ : Continuous a₁ :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have ha₂ : Continuous a₂ :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hc := hb.comp (((T.continuous_coord i).comp ha₁).prodMk ((T.continuous_coord i).comp ha₂))
  convert hc using 1
  funext z
  let x : i.val.baseSet := ⟨f z.val, z.property⟩
  let v := T.coord i (a₁ z).val (a₁ z).property
  let w := T.coord i (a₂ z).val (a₂ z).property
  have h₁ : T.point i x v = z.val.val.1 := T.point_coord i _ _
  have h₂ : T.point i x w = z.val.val.2 := by
    have hx : x = (⟨proj B R z.val.val.2, (a₂ z).property⟩ : i.val.baseSet) :=
      Subtype.ext z.val.property
    rw [hx]
    exact T.point_coord i _ _
  change β z.val = b v w
  rw [← hβ (i.val.section x) v w]
  congr 1
  exact Subtype.ext (Prod.ext h₁.symm h₂.symm)


private def bundleCoordinates {V E : Type*} [TopologicalSpace V] {Fib : M → Type*}
    [TopologicalSpace (TotalSpace E Fib)] [TopologicalSpace E]
    {I : Type*} {U : I → Set M} (e : I → Trivialization E (TotalSpace.proj (F := E) (E := Fib)))
    (h : ∀ i, U i ⊆ (e i).baseSet) (hp : Continuous (TotalSpace.proj (F := E) (E := Fib)))
    (a : V ≃ₜ E) : LocalCoordinates (V := V) U (TotalSpace.proj (F := E) (E := Fib)) where
  continuous_proj := hp
  chart i := ((e i).preimageHomeomorph (h i)).trans ((Homeomorph.refl _).prodCongr a.symm)
  chart_proj i x := by
    change ((e i).preimageHomeomorph (h i) x).1.val = x.val.proj
    rw [Trivialization.preimageHomeomorph_apply]

private theorem bundleCoord_eq {V E : Type*} [TopologicalSpace V] {Fib : M → Type*}
    [TopologicalSpace (TotalSpace E Fib)] [TopologicalSpace E]
    {I : Type*} {U : I → Set M} (e : I → Trivialization E (TotalSpace.proj (F := E) (E := Fib)))
    (h : ∀ i, U i ⊆ (e i).baseSet) (hp : Continuous (TotalSpace.proj (F := E) (E := Fib)))
    (a : V ≃ₜ E) (i : I) (x : TotalSpace E Fib) (hx : x.proj ∈ U i) :
    (bundleCoordinates e h hp a).coord i x hx = a.symm ((e i) x).2 := by
  change a.symm (((e i).preimageHomeomorph (h i)) ⟨x, hx⟩).2 = _
  rw [Trivialization.preimageHomeomorph_apply]

private theorem bundlePoint_eq {V E : Type*} [TopologicalSpace V] {Fib : M → Type*}
    [TopologicalSpace (TotalSpace E Fib)] [TopologicalSpace E] [∀ x, Zero (Fib x)]
    {I : Type*} {U : I → Set M} (e : I → Trivialization E (TotalSpace.proj (F := E) (E := Fib)))
    (h : ∀ i, U i ⊆ (e i).baseSet) (hp : Continuous (TotalSpace.proj (F := E) (E := Fib)))
    (a : V ≃ₜ E) (i : I) (x : U i) (v : V) :
    (bundleCoordinates e h hp a).point i x v = ⟨x.val, (e i).symm x.val (a v)⟩ := by
  change (e i).toOpenPartialHomeomorph.symm (x.val, a v) = _
  exact ((e i).mk_symm (h i x.property) (a v)).symm

private theorem quotientCoords_transition (B : PrincipalBundle G M P)
    (R : Representation 𝕜 G F) (i j : ChartIndex B) (x : M)
    (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) (v : F)
    (hmem : proj B R ((quotientCoordinates B R).point i ⟨x, hi⟩ v) ∈ j.val.baseSet) :
    (quotientCoordinates B R).coord j ((quotientCoordinates B R).point i ⟨x, hi⟩ v) hmem =
      R.linear (j.val.transition i.val ⟨x, hj, hi⟩) v := by
  let A := quotientCoordinates B R
  let w := R.linear (j.val.transition i.val ⟨x, hj, hi⟩) v
  have h : A.point i ⟨x, hi⟩ v = A.point j ⟨x, hj⟩ w := transition B R i j x hi hj v
  have hm : proj B R (A.point j ⟨x, hj⟩ w) ∈ j.val.baseSet :=
    (A.point_proj j ⟨x, hj⟩ w).symm ▸ hj
  have heq :
      (⟨A.point i ⟨x, hi⟩ v, hmem⟩ : proj B R ⁻¹' j.val.baseSet) =
        ⟨A.point j ⟨x, hj⟩ w, hm⟩ := Subtype.ext h
  exact (congrArg (fun y => A.coord j y.val y.property) heq).trans (A.coord_point j _ _ _)

private theorem realizeQuotient (B : PrincipalBundle G M P) (R : Representation 𝕜 G F)
    {E : Type*} [TopologicalSpace E] {Fib : M → Type*} [∀ p, Zero (Fib p)]
    [TopologicalSpace (TotalSpace E Fib)]
    (e : ChartIndex B → Trivialization E (TotalSpace.proj (F := E) (E := Fib)))
    (h : ∀ i, i.val.baseSet ⊆ (e i).baseSet) (hp : Continuous (TotalSpace.proj (F := E) (E := Fib)))
    (a : F ≃ₜ E)
    (ht : ∀ i j x (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) (v : F),
      (e j ⟨x, (e i).symm x (a v)⟩).2 = a (R.linear (j.val.transition i.val ⟨x, hj, hi⟩) v)) :
    ∃ L : TotalSpace E Fib ≃ₜ Total B R,
      (∀ p, proj B R (L p) = p.proj) ∧
      ∀ i (x : i.val.baseSet) v, L ⟨x.val, (e i).symm x.val (a v)⟩ = chartPoint B R i x v := by
  let A := bundleCoordinates e h hp a
  let D := quotientCoordinates B R
  have hAD : ∀ i j x (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) v,
      A.coord j (A.point i ⟨x, hi⟩ v) ((A.point_proj i ⟨x, hi⟩ v).symm ▸ hj) =
      D.coord j (D.point i ⟨x, hi⟩ v) ((D.point_proj i ⟨x, hi⟩ v).symm ▸ hj) := by
    intro i j x hi hj v
    rw [bundleCoord_eq, quotientCoords_transition B R i j x hi hj v]
    have he := bundlePoint_eq e h hp a i ⟨x, hi⟩ v
    change a.symm ((e j) (A.point i ⟨x, hi⟩ v)).2 = _
    rw [he, ht i j x hi hj v, Homeomorph.symm_apply_apply]
  let L := A.compare D (fun i => i.val.isOpen_baseSet) (chartCover B) hAD
  have hL := A.compareFun_eq D hAD (chartCover B)
  refine ⟨L, ?_, ?_⟩
  · intro p
    obtain ⟨i, hi⟩ := chartCover B p.proj
    change proj B R (A.compareFun D (chartCover B) p) = p.proj
    rw [hL i p hi]
    exact D.point_proj i _ _
  · intro i x v
    change A.compareFun D (chartCover B) _ = _
    rw [← bundlePoint_eq e h hp a i x v]
    have hm : (A.point i x v).proj ∈ i.val.baseSet := (A.point_proj i x v).symm ▸ x.property
    rw [hL i _ hm, A.coord_point]
    have hx : (⟨(A.point i x v).proj, hm⟩ : i.val.baseSet) = x :=
      Subtype.ext (A.point_proj i x v)
    exact congrArg (fun y => D.point i y v) hx

private def linearOperator (R : Representation 𝕜 G F) [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] (g : G) :
    F →L[𝕜] F := (R.linear g).toLinearMap.toContinuousLinearMap

private theorem continuous_linearOperator (R : Representation 𝕜 G F) [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] :
    Continuous (linearOperator R) := by
  let b := Module.finBasis 𝕜 F
  have ht : linearOperator R = fun g => ∑ j,
      ContinuousLinearMap.smulRightL 𝕜 F F ((b.coord j).toContinuousLinearMap)
        (R.linear g (b j)) := by
    funext g
    ext x
    change R.linear g x = _
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, sum_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  rw [ht]
  exact continuous_finsetSum _ (fun j _ =>
    (ContinuousLinearMap.smulRightL 𝕜 F F ((b.coord j).toContinuousLinearMap)).continuous.comp
      (R.continuous_apply.comp (continuous_id.prodMk continuous_const)))

private theorem transition_self (B : PrincipalBundle G M P) (i : ChartIndex B) (x : i.val.baseSet) :
    i.val.transition i.val ⟨x.val, x.property, x.property⟩ = 1 := by
  change (i.val.trivialization (i.val.trivialization.symm (x, 1))).2 = 1
  rw [Homeomorph.apply_symm_apply]

private def vectorCore (B : PrincipalBundle G M P) (R : Representation 𝕜 G F)
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] : VectorBundleCore 𝕜 M F (ChartIndex B) := by
  classical
  let C : (i j : ChartIndex B) → M → (F →L[𝕜] F) := fun i j x =>
    if h : x ∈ i.val.baseSet ∩ j.val.baseSet then
      linearOperator R (j.val.transition i.val ⟨x, h.2, h.1⟩)
    else ContinuousLinearMap.id 𝕜 F
  have hC (i j : ChartIndex B) (x : M) (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) :
      C i j x = linearOperator R (j.val.transition i.val ⟨x, hj, hi⟩) :=
    dite_eq_left (show x ∈ i.val.baseSet ∩ j.val.baseSet from ⟨hi,hj⟩)
  refine ⟨fun i => i.val.baseSet, fun i => i.val.isOpen_baseSet,
    fun x => (chartCover B x).choose, fun x => (chartCover B x).choose_spec,
    C, ?_, ?_, ?_⟩
  · intro i x hi v
    rw [hC i i x hi hi, transition_self B i ⟨x, hi⟩]
    change R.linear 1 v = v
    rw [map_one]
    rfl
  · intro i j
    rw [continuousOn_iff_continuous_domRestrict]
    let s : ↥(i.val.baseSet ∩ j.val.baseSet) → ↥(j.val.baseSet ∩ i.val.baseSet) :=
      fun x => ⟨x.val, x.property.2, x.property.1⟩
    have hs : Continuous s := continuous_subtype_val.subtype_mk _
    have hc := (continuous_linearOperator R).comp
      ((Geo0702.continuous_principalTransition j.val i.val).comp hs)
    convert hc using 1
    funext x
    exact hC i j x.val x.property.1 x.property.2
  · intro i j k x hx v
    rcases hx with ⟨⟨hi, hj⟩, hk⟩
    rw [hC j k x hj hk, hC i j x hi hj, hC i k x hi hk]
    change R.linear (k.val.transition j.val ⟨x, hk, hj⟩)
        (R.linear (j.val.transition i.val ⟨x, hj, hi⟩) v) = _
    rw [← LinearEquiv.mul_apply, ← map_mul,
      Geo0702.transitionCocycle B k.val j.val i.val x hk hj hi]
    rfl

theorem vectorBundle : vectorBundleType := by
  intro 𝕜 _ M P G F _ _ _ _ _ _ _ B R
  let Z := vectorCore B R
  have he (i : ChartIndex B) : (Z.localTriv i).baseSet = i.val.baseSet := rfl
  obtain ⟨L, hp, hL⟩ := realizeQuotient B R Z.localTriv (fun i => (he i).symm ▸ subset_rfl)
    (FiberBundle.continuous_proj (F := F) (E := Z.Fiber)) (Homeomorph.refl F) (by
      intro i j x hi hj v
      have hx : x ∈ Z.baseSet i ∩ Z.baseSet (Z.indexAt x) ∩ Z.baseSet j :=
        ⟨⟨hi, Z.mem_baseSet_at x⟩, hj⟩
      rw [Z.localTriv_apply]
      change Z.coordChange (Z.indexAt x) j x ((Z.localTriv i).symm x v) = _
      rw [Z.localTriv_symm_apply i hi, Z.coordChange_comp i (Z.indexAt x) j x hx]
      classical
      change (if h : x ∈ i.val.baseSet ∩ j.val.baseSet then
        linearOperator R (j.val.transition i.val ⟨x,h.2,h.1⟩) else ContinuousLinearMap.id 𝕜 F) v = _
      rw [dite_eq_left (show x ∈ i.val.baseSet ∩ j.val.baseSet from ⟨hi,hj⟩)]
      rfl)
  exact ⟨⟨Z.Fiber, Z.addCommGroupFiber, Z.moduleFiber, inferInstance, Z.topologicalSpaceFiber,
    inferInstance, inferInstance, L, hp, Z.localTriv, he, fun _ => inferInstance, hL⟩⟩


set_option maxHeartbeats 800000 in
theorem pullback : Specs.Geo0702.Core.AssociatedBundle.pullbackType := by
  intro 𝕜 _ M N P G F _ _ _ _ _ _ _ B R f hf
  let D := Specs.Geo0702.Core.Principal.pullback B f hf
  let rep := R.action.rep
  let toRep : PullbackTotal B f × F → PullbackQuotient B R f :=
    fun z => ⟨(z.1.val.1, mk B R z.1.val.2 z.2), z.1.property⟩
  have hrep : ∀ x y, (associatedSetoid D rep).r x y → toRep x = toRep y := by
    rintro x y ⟨g, hg, hv⟩
    have hpair := congrArg Subtype.val hg
    change y.1.val = (x.1.val.1, B.action.act x.1.val.2 g) at hpair
    apply Subtype.ext
    refine Prod.ext (congrArg Prod.fst hpair).symm ?_
    exact Quotient.sound ⟨g, congrArg Prod.snd hpair, hv⟩
  let map : Total D R → PullbackQuotient B R f := Quotient.lift toRep hrep
  have hc : Continuous map := by
    have hq : Continuous (fun z : PullbackTotal B f × F => mk B R z.1.val.2 z.2) :=
      continuous_quotient_mk'.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
    have h : Continuous toRep := (((continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk hq).subtype_mk _
    exact h.quotient_lift hrep
  have hinj : Function.Injective map := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    have hxy : (a.1.val.1, mk B R a.1.val.2 a.2) = (b.1.val.1, mk B R b.1.val.2 b.2) :=
      congrArg Subtype.val h
    have hn := congrArg (Prod.fst : N × Total B R → N) hxy
    have hclasses := congrArg (Prod.snd : N × Total B R → Total B R) hxy
    have hr : (associatedSetoid B rep).r (a.1.val.2, a.2) (b.1.val.2, b.2) :=
      Quotient.exact hclasses
    obtain ⟨g, hg, hv⟩ := hr
    exact Quotient.sound ⟨g, Subtype.ext (Prod.ext hn.symm hg), hv⟩
  have hsurj : Function.Surjective map := by
    rintro ⟨⟨x, q⟩, hq⟩
    revert hq
    refine Quotient.inductionOn q ?_
    rintro ⟨p, v⟩ hp
    exact ⟨mk D R ⟨(x, p), hp⟩ v, rfl⟩
  let L := Equiv.ofBijective map ⟨hinj, hsurj⟩
  refine ⟨⟨L, hc, ?_⟩, fun _ _ => rfl⟩
  let p : PullbackQuotient B R f → M := fun z => f z.val.1
  have hp : Continuous p := hf.comp (continuous_fst.comp continuous_subtype_val)
  apply continuous_of_local_cover (fun i : ChartIndex B => i.val.isOpen_baseSet)
    (chartCover B) hp
  intro i
  let A := quotientCoordinates B R
  let x : (p ⁻¹' i.val.baseSet) → i.val.baseSet := fun z => ⟨p z.val, z.property⟩
  let y : (p ⁻¹' i.val.baseSet) → (proj B R ⁻¹' i.val.baseSet) := fun z => ⟨z.val.val.2, by
    change proj B R z.val.val.2 ∈ i.val.baseSet
    exact z.val.property ▸ z.property⟩
  let t : (p ⁻¹' i.val.baseSet) → PullbackTotal B f := fun z =>
    ⟨(z.val.val.1, i.val.section (x z)), (i.val.section_proj (x z)).symm⟩
  have hx : Continuous x := (hp.comp continuous_subtype_val).subtype_mk _
  have hy : Continuous y :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have ht : Continuous t :=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      ((Geo0702.continuous_chartSection i.val).comp hx)).subtype_mk _
  have hlocal : Continuous (fun z => mk D R (t z) (A.coord i (y z).val (y z).property)) :=
    continuous_quotient_mk'.comp (ht.prodMk ((A.continuous_coord i).comp hy))
  convert hlocal using 1
  funext z
  apply L.injective
  change L (L.symm z.val) = _
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change (z.val.val.1, z.val.val.2) =
    (z.val.val.1, A.point i (x z) (A.coord i (y z).val (y z).property))
  refine Prod.ext rfl ?_
  change z.val.val.2 = A.point i (x z) (A.coord i (y z).val (y z).property)
  have he : x z = ⟨proj B R (y z).val, (y z).property⟩ := Subtype.ext z.val.property
  rw [he, A.point_coord]


section Smooth

open Filter
open scoped Topology
open SmoothManifolds (ModelKind subset_maximalExtension productChart_source productChart_val)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.ProductData SmoothManifolds.BundleData SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.PrincipalGluing (Cover Charts)
open private inducedCocycle_smooth openChart_mem smooth_open_inclusion from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a M}
  {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}

private theorem smoothTransition (D : SmoothPrincipalBundle S L H P)
    (i j : ChartIndex D.toPrincipalBundle) :
    IsSmoothMap (openManifold S (i.val.baseSet ∩ j.val.baseSet)
      (i.val.isOpen_baseSet.inter j.val.isOpen_baseSet)) L (i.val.transition j.val) := by
  let U : Cover (ChartIndex D.toPrincipalBundle) M :=
    ⟨fun i => i.val.baseSet, fun i => i.val.isOpen_baseSet, chartCover D.toPrincipalBundle⟩
  let A : Charts U D.toPrincipalBundle := ⟨Subtype.val, Subtype.property, fun _ => rfl⟩
  exact inducedCocycle_smooth D A i j

omit [Group G] in
private theorem smooth_pair_const {X : Type v} [TopologicalSpace X]
    {J : SmoothManifold n a X} {T : SmoothManifold r .euclidean (Euclidean r)}
    {C : ProductCoordinates d .euclidean r .euclidean .euclidean}
    {Z : SmoothManifold (d+r) .euclidean (G × Euclidean r)}
    (hz : Z.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C L.smoothStructure.val T.smoothStructure.val))
    {f : X → G} (hf : IsSmoothMap J L f) (hT : StandardModel T) (v : Euclidean r) :
    IsSmoothMap J Z (fun x => (f x, v)) := by
  intro p
  obtain ⟨c, hc, hcp⟩ := J.smoothStructure.property.1.1 p
  obtain ⟨b, hb, hbp⟩ := L.smoothStructure.property.1.1 (f p)
  let t := fiberChart r
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    J.smoothStructure.property.1 Z.smoothStructure.property.1 _ p).mpr
  have hct : productChart C b t ∈ Z.smoothStructure.val := by
    rw [hz]
    apply subset_maximalExtension
      (SmoothManifolds.productAtlas_isContDiffAtlas C _ _ _
        L.smoothStructure.property.1 T.smoothStructure.property.1)
    exact ⟨b, hb, t, hT, rfl⟩
  refine ⟨(hf p).1.prodMk continuousAt_const, c, hc, productChart C b t, hct, hcp, ?_, ?_⟩
  · rw [productChart_source]
    exact ⟨hbp, mem_univ v⟩
  obtain ⟨W, hW, hpW, E, hE, heE⟩ := (hf p).2 c hc b hb hcp hbp
  refine ⟨W, hW, hpW, fun z => C.linearEquiv (E z, (t v).val),
    C.linearEquiv.contDiff.contDiffOn.comp (hE.prodMk contDiffOn_const) (mapsTo_univ _ _), ?_⟩
  filter_upwards [heE] with q hq
  simp only [productChart_val, hq]

private def realMatrix [NormedSpace ℝ F] (lin : G →* (F ≃ₗ[ℝ] F))
    (e : F ≃L[ℝ] Euclidean r) (g : G) : Euclidean r ≃L[ℝ] Euclidean r :=
  ((e.symm.toLinearEquiv.trans (lin g)).trans e.toLinearEquiv).toContinuousLinearEquiv

omit [TopologicalSpace G] in
private theorem realMatrix_apply [NormedSpace ℝ F] (lin : G →* (F ≃ₗ[ℝ] F))
    (e : F ≃L[ℝ] Euclidean r) (g : G) (v : Euclidean r) :
    realMatrix lin e g v = e (lin g (e.symm v)) := rfl

private def columnOperator (j : Fin r) : Euclidean r →L[ℝ] Euclidean r →L[ℝ] Euclidean r :=
  ContinuousLinearMap.smulRightL ℝ (Euclidean r) (Euclidean r) (ContinuousLinearMap.proj j)

private theorem sum_columns (A : Euclidean r →L[ℝ] Euclidean r) :
    A = ∑ j : Fin r, columnOperator j (A ((Pi.basisFun ℝ (Fin r)) j)) := by
  apply ContinuousLinearMap.ext
  intro v
  conv_lhs => rw [← (Pi.basisFun ℝ (Fin r)).sum_repr v]
  simp only [map_sum, map_smul, sum_apply, columnOperator,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.basisFun_repr]

private theorem smooth_matrix [NormedSpace ℝ F] (R : Representation 𝕜 G F)
    (lin : G →* (F ≃ₗ[ℝ] F)) (hlin : ∀ g v, lin g v = R.linear g v)
    (e : F ≃L[ℝ] Euclidean r) (T : SmoothManifold r .euclidean (Euclidean r))
    (hT : StandardModel T) (hR : SmoothAction L T e R)
    {U : Set M} (hU : IsOpen U) (g : U → G)
    (hg : IsSmoothMap (openManifold S U hU) L g) (p : U) :
    ContinuousAt (fun q => (realMatrix lin e (g q)).toContinuousLinearMap) p ∧
      ∀ c ∈ S.smoothStructure.val, p.val ∈ c.source →
        ∃ W : Set (Euclidean n), IsOpen W ∧ (c p.val).val ∈ W ∧
          ∃ E : Euclidean n → (Euclidean r →L[ℝ] Euclidean r),
            ContDiffOn ℝ (⊤ : ℕ∞) E W ∧
              (fun q : U => E (c q.val).val) =ᶠ[𝓝 p]
                (fun q => (realMatrix lin e (g q)).toContinuousLinearMap) := by
  obtain ⟨C, Z, hZ, hsm⟩ := hR
  let A : U → Euclidean r →L[ℝ] Euclidean r :=
    fun q => (realMatrix lin e (g q)).toContinuousLinearMap
  let b := Pi.basisFun ℝ (Fin r)
  have hcol (j : Fin r) :
      IsSmoothMap (openManifold S U hU) T (fun q => A q (b j)) := by
    have hpair := smooth_pair_const hZ hg hT (b j)
    have hs := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      Z.smoothStructure.property.1.1 _ _ hpair hsm
    exact (show (fun q => e (R.linear (g q) (e.symm (b j)))) = (fun q => A q (b j)) from
      funext fun q => congrArg e (hlin (g q) _).symm) ▸ hs
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun q : U => ∑ j, columnOperator j (A q (b j))) :=
      continuous_finsetSum _ fun j _ => (columnOperator j).continuous.comp
        (continuous_iff_continuousAt.mpr (fun q => (hcol j q).1))
    change ContinuousAt A p
    rw [show A = fun q => ∑ j, columnOperator j (A q (b j)) from
      funext fun q => sum_columns (A q)]
    exact hc.continuousAt
  · intro c hc hcp
    let c' := c.subtypeRestr (s := ⟨U,hU⟩) ⟨p⟩
    have hc' : c' ∈ (openManifold S U hU).smoothStructure.val := openChart_mem hU p c hc
    have hs' : p ∈ c'.source := by
      simpa only [c', OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hcp
    have Hcols (j : Fin r) :
        ∃ W : Set (Euclidean n), IsOpen W ∧ (c p.val).val ∈ W ∧
          ∃ E : Euclidean n → Euclidean r, ContDiffOn ℝ (⊤ : ℕ∞) E W ∧
            (fun q : U => E (c q.val).val) =ᶠ[𝓝 p] (fun q => A q (b j)) :=
      (hcol j p).2 c' hc' (fiberChart r) hT hs' (mem_univ _)
    choose W hW hpW E hE heE using Hcols
    refine ⟨⋂ j, W j, isOpen_iInter_of_finite hW, mem_iInter.mpr hpW,
      fun y => ∑ j, columnOperator j (E j y), ?_, ?_⟩
    · exact ContDiffOn.sum fun j _ =>
        (columnOperator j).contDiff.contDiffOn.comp
          ((hE j).mono (iInter_subset W j)) (mapsTo_univ _ _)
    · filter_upwards [Filter.eventually_all.mpr heE] with q hq
      exact (Finset.sum_congr rfl (fun j _ => congrArg (columnOperator j) (hq j))).trans
        (sum_columns (A q)).symm

private def linearOverlap [NormedSpace ℝ F] (D : SmoothPrincipalBundle S L H P)
    (R : Representation 𝕜 G F) (lin : G →* (F ≃ₗ[ℝ] F))
    (hlin : ∀ g v, lin g v = R.linear g v)
    (e : F ≃L[ℝ] Euclidean r) (T : SmoothManifold r .euclidean (Euclidean r))
    (hT : StandardModel T) (hR : SmoothAction L T e R) :
    OverlapCocycle S r (ChartIndex D.toPrincipalBundle) where
  baseSet i := i.val.baseSet
  isOpen_baseSet i := i.val.isOpen_baseSet
  covers := chartCover D.toPrincipalBundle
  g i j x := realMatrix lin e (j.val.transition i.val ⟨x.val, x.property.2, x.property.1⟩)
  self i x hi := by
    apply ContinuousLinearEquiv.ext
    funext v
    change realMatrix lin e (i.val.transition i.val ⟨x, hi, hi⟩) v = v
    rw [transition_self D.toPrincipalBundle i ⟨x, hi⟩, realMatrix_apply, map_one]
    exact e.apply_symm_apply v
  comp i j k x hi hj hk := by
    apply ContinuousLinearMap.ext
    intro v
    change realMatrix lin e (k.val.transition j.val ⟨x, hk, hj⟩)
      (realMatrix lin e (j.val.transition i.val ⟨x, hj, hi⟩) v) =
      realMatrix lin e (k.val.transition i.val ⟨x, hk, hi⟩) v
    simp only [realMatrix_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [← LinearEquiv.mul_apply, ← map_mul,
      Geo0702.transitionCocycle D.toPrincipalBundle k.val j.val i.val x hk hj hi]
  smooth i j := by
    let U := i.val.baseSet ∩ j.val.baseSet
    let hU := i.val.isOpen_baseSet.inter j.val.isOpen_baseSet
    let g : U → G := fun x => j.val.transition i.val ⟨x.val, x.property.2, x.property.1⟩
    have hg : IsSmoothMap (openManifold S U hU) L g := by
      let hV := j.val.isOpen_baseSet.inter i.val.isOpen_baseSet
      have hinc : U ⊆ j.val.baseSet ∩ i.val.baseSet := fun _ h => ⟨h.2, h.1⟩
      exact SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
        (openManifold S _ hV).smoothStructure.property.1.1 _ _
        (smooth_open_inclusion hU hV hinc) (smoothTransition D j i)
    exact smooth_matrix R lin hlin e T hT hR hU g hg

private theorem smoothRealization [NormedSpace ℝ F] (D : SmoothPrincipalBundle S L H P)
    (R : Representation 𝕜 G F) (lin : G →* (F ≃ₗ[ℝ] F))
    (hlin : ∀ g v, lin g v = R.linear g v)
    (e : F ≃L[ℝ] Euclidean r) (T : SmoothManifold r .euclidean (Euclidean r))
    (hT : StandardModel T) (hR : SmoothAction L T e R) :
    Nonempty (SmoothRealization D.toPrincipalBundle R S e) := by
  let A := linearOverlap D R lin hlin e T hT hR
  obtain ⟨C, hC, hg, ⟨B⟩⟩ := SmoothManifolds.exists_gluedBundle_fromOverlap A
  letI := B.topology
  letI := B.addCommGroup
  letI := B.module
  let h i := ((B.realizes.1 i).trans (hC i))
  have hdom (i : ChartIndex D.toPrincipalBundle) : B.bundle.baseSet i = i.val.baseSet := h i
  have hsub (i : ChartIndex D.toPrincipalBundle) :
      i.val.baseSet ⊆ (B.bundle.trivialization i).baseSet :=
    ((B.bundle.trivialization_baseSet i).trans (hdom i)).symm ▸ subset_rfl
  obtain ⟨E, hE, he⟩ := realizeQuotient D.toPrincipalBundle R B.bundle.trivialization hsub
    (continuous_iff_continuousAt.mpr (fun p => (B.bundle.projection_smooth p).1))
    e.toHomeomorph (by
      intro i j x hi hj v
      have hi' : x ∈ C.baseSet i := (hC i).symm ▸ hi
      have hj' : x ∈ C.baseSet j := (hC j).symm ▸ hj
      rw [B.realizes.2 i j x hi' hj', hg i j x hi hj]
      change realMatrix lin e (j.val.transition i.val ⟨x, hj, hi⟩) (e v) = _
      rw [realMatrix_apply, e.symm_apply_apply, hlin]
      rfl)
  exact ⟨⟨B.Fiber, B.addCommGroup, B.module, B.topology, B.bundle, E, hE, hdom, he⟩⟩

theorem smoothReal : smoothRealType := by
  intro M P G F _ _ _ _ _ _ n d r a S L H D R e T hT hR
  exact smoothRealization D R R.linear (fun _ _ => rfl) e T hT hR

theorem smoothComplex : smoothComplexType := by
  intro M P G F _ _ _ _ _ _ n d k a S L H D R e T hI hT hR
  let lin : G →* (F ≃ₗ[ℝ] F) :=
    { toFun := fun g => (R.linear g).restrictScalars ℝ
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  obtain ⟨A⟩ := smoothRealization D R lin (fun _ _ => rfl) e T hT hR
  refine ⟨A, ?_⟩
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  apply Geo0702.complexStructureOfTransitions
  intro i j p hi hj z
  have hi' : p ∈ i.val.baseSet := A.chart_domain i ▸ hi
  have hj' : p ∈ j.val.baseSet := A.chart_domain j ▸ hj
  let g := j.val.transition i.val ⟨p, hj', hi'⟩
  have ht (v : F) :
      ((A.bundle.trivialization j) ⟨p, (A.bundle.trivialization i).symm p (e v)⟩).2 =
        e (R.linear g v) := by
    have he := transition D.toPrincipalBundle R i j p hi' hj' v
    rw [← A.chart_rep i ⟨p, hi'⟩ v, ← A.chart_rep j ⟨p, hj'⟩ (R.linear g v)] at he
    rw [A.toQuotient.injective he, (A.bundle.trivialization j).apply_mk_symm
      ((A.bundle.trivialization_baseSet j).symm ▸ hj)]
  let v := e.symm z
  have hz : z = e v := (e.apply_symm_apply z).symm
  rw [hz, ← hI v, ht, ht, (R.linear g).map_smul, hI]

end Smooth


open SmoothManifolds (ModelKind subset_maximalExtension)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
open _root_.Geo0702.BundleData (modelI)
open scoped Topology

theorem standardModel : standardModelType := by
  intro r
  obtain ⟨T, hT⟩ := SmoothManifolds.StandardCoverings.euclideanManifold r
  refine ⟨T, ?_⟩
  change fiberChart r ∈ T.smoothStructure.val
  rw [hT]
  exact subset_maximalExtension
    (SmoothManifolds.StandardCoverings.euclideanAtlas_isContDiffAtlas r) rfl

theorem realCoordinates : realCoordinatesType := by
  intro F _ _ _
  exact ⟨(Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv⟩

private def complexSplit (k : ℕ) : (Fin k → ℂ) ≃ₗ[ℝ] Euclidean (k+k) where
  toFun v := Fin.addCases (fun j => (v j).re) (fun j => (v j).im)
  invFun v j := ⟨v (Fin.castAdd k j), v (Fin.natAdd k j)⟩
  left_inv v := by
    funext j
    apply Complex.ext <;> simp only [Fin.addCases_left, Fin.addCases_right]
  right_inv v := by
    funext j
    induction j using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]
  map_add' v w := by
    funext j
    induction j using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Pi.add_apply, Complex.add_re, Complex.add_im]
  map_smul' c v := by
    funext j
    induction j using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, RingHom.id_apply, Pi.smul_apply,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, smul_eq_mul]

theorem complexCoordinates : complexCoordinatesType := by
  intro F _ _ _
  let k := Module.finrank ℂ F
  let a := (Module.finBasis ℂ F).equivFun
  let e := ((a.restrictScalars ℝ).trans (complexSplit k)).toContinuousLinearEquiv
  refine ⟨e, fun v => ?_⟩
  have h : a (Complex.I • v) = Complex.I • a v := a.map_smul _ _
  change complexSplit k (a (Complex.I • v)) = modelI k (complexSplit k (a v))
  rw [h]
  have hleft (w : Fin k → ℂ) (j : Fin k) :
      complexSplit k w (Fin.castAdd k j) = (w j).re := by
    change Fin.addCases (fun l => (w l).re) (fun l => (w l).im) (Fin.castAdd k j) = (w j).re
    rw [Fin.addCases_left]
  have hright (w : Fin k → ℂ) (j : Fin k) :
      complexSplit k w (Fin.natAdd k j) = (w j).im := by
    change Fin.addCases (fun l => (w l).re) (fun l => (w l).im) (Fin.natAdd k j) = (w j).im
    rw [Fin.addCases_right]
  funext j
  induction j using Fin.addCases <;>
    simp only [hleft, hright, Geo0702.modelI, Geo0702.BundleData.modelI,
      Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]

theorem smoothPairing : smoothPairingType := by
  intro 𝕜 _ M P G F W _ _ _ _ _ _ _ _ _ n r a S B R e A b hb hinv
  obtain ⟨β, hβ, hformula⟩ := pairing B R b hb hinv
  refine ⟨β, hβ, hformula, ?_⟩
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  intro i v w x hx
  let f : M → W := fun y => β (A.chartPair B R i y v w)
  let c := b (e.symm v) (e.symm w)
  have hU : IsOpen (A.bundle.baseSet i) := by
    rw [A.chart_domain]
    exact i.val.isOpen_baseSet
  have h : f =ᶠ[𝓝 x] (fun _ => c) := by
    filter_upwards [hU.mem_nhds hx] with p hp
    let y : i.val.baseSet := ⟨p, A.chart_domain i ▸ hp⟩
    have hv := A.chart_rep i y (e.symm v)
    have hw := A.chart_rep i y (e.symm w)
    rw [e.apply_symm_apply] at hv hw
    change f p = c
    exact (congrArg β (Subtype.ext (Prod.ext hv hw))).trans
      (hformula (i.val.section y) (e.symm v) (e.symm w))
  change ContinuousAt f x ∧ _
  exact ⟨continuousAt_const.congr h.symm, fun _ _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => c, contDiffOn_const, h.symm⟩⟩


theorem smoothBilinearPairing : smoothBilinearPairingType := by
  intro 𝕜 _ M P G F W _ _ _ _ _ _ _ _ _ n r a S B R e A b hb hinv
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  obtain ⟨β, _, hformula, hsmooth⟩ := smoothPairing B R A (fun v w => b v w) hb hinv
  let coord (i : ChartIndex B) (x : i.val.baseSet) : A.Fiber x.val ≃ₗ[ℝ] F :=
    letI := A.bundle.linear i
    ((A.bundle.trivialization i).linearEquivAt ℝ x.val
      ((A.bundle.trivialization_baseSet i).trans (A.chart_domain i) |>.symm ▸ x.property)).trans
        e.symm.toLinearEquiv
  let chart (x : M) := (chartCover B x).choose
  let xIn (x : M) : (chart x).val.baseSet := ⟨x, (chartCover B x).choose_spec⟩
  let ell (x : M) := (coord (chart x) (xIn x)).toLinearMap
  let form (x : M) : A.Fiber x →ₗ[ℝ] A.Fiber x →ₗ[ℝ] W :=
    (b.compl₂ (ell x)).comp (ell x)
  have hcoord (i : ChartIndex B) (x : i.val.baseSet) (v : F) :
      coord i x ((A.bundle.trivialization i).symm x.val (e v)) = v := by
    let t := A.bundle.trivialization i
    have hx : x.val ∈ t.baseSet :=
      ((A.bundle.trivialization_baseSet i).trans (A.chart_domain i)).symm ▸ x.property
    change e.symm (t ⟨x.val, t.symm x.val (e v)⟩).2 = v
    rw [t.apply_mk_symm hx, e.symm_apply_apply]
  have hrep (i : ChartIndex B) (x : i.val.baseSet) (v : A.Fiber x.val) :
      A.toQuotient ⟨x.val, v⟩ = chartPoint B R i x (coord i x v) := by
    have h := A.chart_rep i x (coord i x v)
    have h' := hcoord i x (coord i x v)
    have eq : (A.bundle.trivialization i).symm x.val (e (coord i x v)) = v :=
      (coord i x).injective h'
    rw [eq] at h
    exact h
  have hf (x : M) (v w : A.Fiber x) :
      form x v w =
        β ⟨(A.toQuotient ⟨x, v⟩, A.toQuotient ⟨x, w⟩),
          (A.over_base ⟨x, v⟩).trans (A.over_base ⟨x, w⟩).symm⟩ := by
    change b (coord (chart x) (xIn x) v) (coord (chart x) (xIn x) w) = _
    exact (hformula ((chart x).val.section (xIn x)) _ _).symm.trans
      (congrArg β (Subtype.ext (Prod.ext
        (hrep (chart x) (xIn x) v).symm (hrep (chart x) (xIn x) w).symm)))
  refine ⟨form, ?_, ?_⟩
  · intro i x v w
    exact (hf _ _ _).trans ((congrArg β (Subtype.ext (Prod.ext
      (A.chart_rep i x v) (A.chart_rep i x w)))).trans (hformula (i.val.section x) v w))
  · intro i v w
    have he : (fun x => form x ((A.bundle.trivialization i).symm x v)
            ((A.bundle.trivialization i).symm x w)) =
          (fun x => β (A.chartPair B R i x v w)) :=
      funext fun x => hf x _ _
    rw [he]
    exact hsmooth i v w

end Geo0702.AssociatedBundle
