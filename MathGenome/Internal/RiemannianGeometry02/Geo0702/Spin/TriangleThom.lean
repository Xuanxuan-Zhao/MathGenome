import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TriangleThom
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.WindingThom
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.LocallyFinite

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Topology Convexity
open P202Specs.SingularChains P202Specs.SpheresDisks
open P202.SingularChains
open Geo0702.CoverComplex.Spec Geo0702.TriangleThom.Spec
open Specs.Geo0702.Spin.Lines

namespace Geo0702.TriangleThom

abbrev Δ (n : ℕ) := P202.Cellular.StandardSimplex n

private theorem face_weight (i : Fin 3) (x : Δ 1) (j : Fin 2) :
    (faceInclusion i x).weights (i.succAbove j) = x.weights j := by
  rw [faceInclusion_weights, Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]

private theorem face_zero (i : Fin 3) (x : Δ 1) :
    (faceInclusion i x).weights i = 0 :=
  by
    rw [faceInclusion_weights, Finsupp.mapDomain_of_notMem_range]
    simp

private theorem face_injective (i : Fin 3) : Function.Injective (faceInclusion i) := by
  intro x y h
  apply StdSimplex.ext
  ext j
  rw [← face_weight i x j, ← face_weight i y j, h]

private theorem face_range (i : Fin 3) (x : Δ 2) (hx : x.weights i = 0) :
    ∃ y : Δ 1, faceInclusion i y = x := by
  have hi : (∑ j : Fin 2, x.weights (i.succAbove j)) = 1 := by
    have h := x.total_of_fintype
    rw [Fin.sum_univ_succAbove _ i, hx, zero_add] at h
    exact h
  let y : Δ 1 :=
    { weights := Finsupp.equivFunOnFinite.symm (fun j => x.weights (i.succAbove j))
      nonneg := fun j => x.weights_nonneg (i.succAbove j)
      total := by simpa [Finsupp.sum_fintype] using hi }
  refine ⟨y, StdSimplex.ext ?_⟩
  ext j
  by_cases hj : j = i
  · subst j
    exact (face_zero i y).trans hx.symm
  · have hmem : j ∈ Set.range i.succAbove := by simpa using hj
    obtain ⟨k, rfl⟩ := hmem
    rw [face_weight]
    simp [y]

private theorem two_zero_vertex {x : Δ 2} {i j : Fin 3} (hij : i ≠ j)
    (hi : x.weights i = 0) (hj : x.weights j = 0) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ x = StdSimplex.single k := by
  have choice : ∀ i j : Fin 3, i ≠ j →
      ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by decide
  obtain ⟨k, hki, hkj, hk⟩ := choice i j hij
  have hn : ∀ l : Fin 3, l ≠ k → x.weights l = 0 := by
    intro l hl
    rcases hk l with rfl | rfl | he
    · exact hi
    · exact hj
    · exact (hl he).elim
  have h1 : x.weights k = 1 := by
    rw [← x.total_of_fintype, Finset.sum_eq_single k (fun l _ => hn l)]
    simp
  refine ⟨k, hki, hkj, StdSimplex.ext ?_⟩
  ext l
  by_cases hl : l = k
  · subst l
    simpa using h1
  · simpa [StdSimplex.weights_single, Finsupp.single_eq_of_ne hl] using hn l hl

private theorem vertex_of_face_vertex {i k : Fin 3} (hk : k ≠ i)
    {x : Δ 1} (hx : faceInclusion i x = StdSimplex.single k) :
    ∃ j : Fin 2, x = StdSimplex.single j := by
  have hmem : k ∈ Set.range i.succAbove := by simpa using hk
  obtain ⟨j, rfl⟩ := hmem
  exact ⟨j, face_injective i (hx.trans (faceInclusion_vertex i j).symm)⟩

universe u v
variable {M : Type u} [TopologicalSpace M] {ι : Type v}
variable {L : HermitianLine M ι}

private theorem param_face (s : SmallSimplexOf L 2) (j : Fin 3) (x : Δ 1) :
    param (smallFaceOf s j) x = param s (faceInclusion j x) :=
  congrArg (fun f : BaseSimplex M 1 => f x) (simplexEquiv_face j s.val)

private theorem edge_agreement (S : BoundarySections L) (s : SmallSimplexOf L 2)
    (i j : Fin 3) (x y : Δ 1) (h : faceInclusion i x = faceInclusion j y) :
    S.edge (smallFaceOf s i) x = S.edge (smallFaceOf s j) y := by
  by_cases hij : i = j
  · subst j
    rw [face_injective i h]
  · obtain ⟨k, hki, hkj, hk⟩ := two_zero_vertex hij (face_zero i x)
      (h ▸ face_zero j y)
    obtain ⟨a, rfl⟩ := vertex_of_face_vertex hki hk
    obtain ⟨b, rfl⟩ := vertex_of_face_vertex hkj (h.symm.trans hk)
    rw [S.edge_vertex, S.edge_vertex, param_face, param_face, h]

private theorem frame_fst (i : ι) (x : (lineCore L).proj ⁻¹' L.baseSet i) :
    (frame L i x).1.val = x.val.proj := by
  rfl

private theorem unframe_proj (i : ι) (p : L.baseSet i × ℂ) :
    (unframe L i p).proj = p.1.val := by
  change ((frame L i).symm p).val.proj = p.1.val
  rw [← frame_fst i ((frame L i).symm p), Homeomorph.apply_symm_apply]

private theorem chart_frame_inv (i : ι) (x : (lineCore L).proj ⁻¹' L.baseSet i) :
    unframe L i (frame L i x) = x.val := by
  change ((frame L i).symm (frame L i x)).val = x.val
  rw [Homeomorph.symm_apply_apply]

local instance (L : HermitianLine M ι) : TopologicalSpace (UnitVectorSpace L) :=
  unitVectorSpaceTopology (K := ℂ) L

/-- The three prescribed unit sections paste and extend in complex coordinates. -/
theorem extendsBoundary : extendsBoundary_type.{u,v} := by
  classical
  intro M _ ι L S s
  obtain ⟨i, hi⟩ := s.property
  let base : C(Δ 2, L.baseSet i) :=
    ⟨fun x => ⟨param s x, hi ⟨x, rfl⟩⟩, (param s).continuous.subtype_mk (fun x => hi ⟨x, rfl⟩)⟩
  have edge_in_frame (j : Fin 3) (x : Δ 1) :
      (S.edge (smallFaceOf s j) x).val.proj ∈ L.baseSet i := by
    rw [S.edge_proj, param_face]
    exact (base (faceInclusion j x)).property
  let edgeTotal (j : Fin 3) : C(Δ 1, (lineCore L).proj ⁻¹' L.baseSet i) :=
    ⟨fun x => ⟨(S.edge (smallFaceOf s j) x).val, edge_in_frame j x⟩,
      ((show Continuous (fun p : UnitVectorSpace L => p.val) from continuous_subtype_val).comp
        (S.edge (smallFaceOf s j)).continuous).subtype_mk (edge_in_frame j)⟩
  let edgeCoord (j : Fin 3) : C(Δ 1, ℂ) :=
    ⟨fun x => (frame L i (edgeTotal j x)).2,
      continuous_snd.comp ((frame L i).continuous.comp (edgeTotal j).continuous)⟩
  let boundary : Set (Δ 2) := (simplexPair 2).subspace
  let cover (j : Fin 3) := Set.range (boundaryFace j)
  have emb (j : Fin 3) : IsClosedEmbedding (boundaryFace j) := by
    let : T2Space (Δ 2) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).t2Space
    let : T2Space (simplexPair 2).sub := inferInstanceAs (T2Space boundary)
    exact (boundaryFace j).continuous.isClosedEmbedding
      (fun x y h => face_injective j (congrArg Subtype.val h))
  have contained (x : boundary) : ∃ j, x ∈ cover j := by
    obtain ⟨j, hj⟩ := x.property
    obtain ⟨y, hy⟩ := face_range j x.val hj
    exact ⟨j, y, Subtype.ext hy⟩
  let glue (x : boundary) : ℂ :=
    let h := (contained x).choose_spec
    edgeCoord (contained x).choose h.choose
  have glue_apply (j : Fin 3) (x : Δ 1) : glue (boundaryFace j x) = edgeCoord j x := by
    let z : boundary := boundaryFace j x
    let h := (contained z).choose_spec
    change edgeCoord (contained z).choose h.choose = edgeCoord j x
    apply congrArg (fun p => (frame L i p).2)
    apply Subtype.ext
    exact congrArg (fun p : UnitVectorSpace L => p.val)
      (edge_agreement S s _ j _ x (congrArg Subtype.val h.choose_spec))
  have glue_cont : Continuous glue := by
    apply (locallyFinite_of_finite cover).continuous
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact contained x
    · exact fun j => (emb j).isClosed_range
    · intro j
      change ContinuousOn glue (Set.range (boundaryFace j))
      rw [← Set.image_univ, (emb j).isEmbedding.isInducing.continuousOn_image_iff]
      exact ((edgeCoord j).continuous.congr (fun x => (glue_apply j x).symm)).continuousOn
  have boundary_closed : IsClosed boundary := by
    have hc (j : Fin 3) : IsClosed {x : Δ 2 | x.weights j = 0} :=
      isClosed_eq (StdSimplex.continuous_weights_apply ℝ j) continuous_const
    convert isClosed_iUnion_of_finite hc using 1
    ext x
    change (∃ j : Fin 3, x.weights j = 0) ↔ x ∈ ⋃ j : Fin 3, {y : Δ 2 | y.weights j = 0}
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  let : NormalSpace (Δ 2) := by
    let := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).comapMetricSpace
    infer_instance
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq boundary_closed
    (⟨glue, glue_cont⟩ : C(boundary, ℂ))
  refine ⟨(unframe L i).comp (base.prodMk g), ?_, ?_⟩
  · intro x
    exact unframe_proj i (base x, g x)
  · intro j x
    change unframe L i (base (faceInclusion j x), g (faceInclusion j x)) = _
    have h := congrArg (fun m : C(boundary, ℂ) => m (boundaryFace j x)) hg
    change g (faceInclusion j x) = glue (boundaryFace j x) at h
    rw [h, glue_apply]
    have hp : (base (faceInclusion j x), edgeCoord j x) = frame L i (edgeTotal j x) := by
      apply Prod.ext
      · apply Subtype.ext
        rw [frame_fst]
        exact ((S.edge_proj _ x).trans (param_face s j x)).symm
      · rfl
    rw [hp, chart_frame_inv]
    rfl

open HomologicalComplex Opposite
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open Geo0702.Cohomology.Spec

private def absoluteCoordinates {P : Pair.{u}} {n : ℕ}
    (a : (relativeCochains ℤ ℤ P).X (n : ℤ)) : Chains ℤ P.space n →ₗ[ℤ] ℤ :=
  ordinaryCochainsEquiv ℤ ℤ P.space n ((relativeToAbsolute ℤ ℤ P).f (n : ℤ) a)

private theorem absoluteCoordinates_value {P : Pair.{u}} {n : ℕ}
    (a : (relativeCochains ℤ ℤ P).X (n : ℤ)) (s : Simplex P.space n) :
    absoluteCoordinates a (Finsupp.single s 1) = relativeSimplexValue P n a s :=
  (P202.CohomologyPairs.quotient_identification ℤ ℤ P n a _).symm

private theorem absoluteCoordinates_cycle {P : Pair.{u}} {n : ℕ}
    (a : (relativeCochains ℤ ℤ P).X (n : ℤ))
    (ha : (relativeCochains ℤ ℤ P).d (n : ℤ) ((n+1 : ℕ) : ℤ) a = 0)
    (c : Chains ℤ P.space (n+1)) :
    absoluteCoordinates a (boundary ℤ ℤ P.space n c) = 0 := by
  have hm := congrArg (fun f => f a)
    ((relativeToAbsolute ℤ ℤ P).comm (n : ℤ) ((n+1 : ℕ) : ℤ))
  simp only [ModuleCat.comp_apply, ha, map_zero] at hm
  have h := P202.CohomologyPairs.natural_coboundary ℤ ℤ P.space n
    (absoluteCoordinates a) c
  have hzero : (ordinaryCochains ℤ ℤ P.space).d (n : ℤ) ((n+1 : ℕ) : ℤ)
      ((relativeToAbsolute ℤ ℤ P).f (n : ℤ) a) = 0 := hm
  rw [show (ordinaryCochainsEquiv ℤ ℤ P.space n).symm (absoluteCoordinates a) =
    (relativeToAbsolute ℤ ℤ P).f (n : ℤ) a from LinearEquiv.symm_apply_apply _ _,
    hzero, map_zero, LinearMap.zero_apply] at h
  exact h.symm

private theorem absoluteCoordinates_vanish {P : Pair.{u}} {n : ℕ}
    (a : (relativeCochains ℤ ℤ P).X (n : ℤ)) (s : Simplex P.space n)
    (hs : InSubspace P n s) :
    absoluteCoordinates a (Finsupp.single s 1) = 0 := by
  rw [absoluteCoordinates_value]
  obtain ⟨t, rfl⟩ := (P202.RelativeSingularChains.simplex_image P n s).mpr hs
  have hmem : Finsupp.single
      ((TopCat.toSSet.map P.inclusion).app _ t) (1 : ℤ) ∈
      (((chainMap ℤ ℤ P.inclusion).f n).hom).range := by
    refine ⟨Finsupp.single t 1, ?_⟩
    exact chainMap_single ℤ ℤ _ _ _ _
  have hz := (Submodule.Quotient.mk_eq_zero
    (p := (((chainMap ℤ ℤ P.inclusion).f n).hom).range)).mpr hmem
  unfold relativeSimplexValue
  rw [hz, map_zero]

universe w

/-- Postcomposition on finite singular chains also works across universes. -/
private def postSimplex {X : TopCat.{u}} {Y : TopCat.{w}} (p : C(X, Y)) {n : ℕ}
    (s : Simplex X n) : Simplex Y n :=
  (simplexEquiv Y n).symm (p.comp (simplexEquiv X n s))

private def postChains {X : TopCat.{u}} {Y : TopCat.{w}} (p : C(X, Y)) (n : ℕ) :
    Chains ℤ X n →ₗ[ℤ] Chains ℤ Y n :=
  Finsupp.lmapDomain ℤ ℤ (postSimplex p)

private theorem postChains_boundary {X : TopCat.{u}} {Y : TopCat.{w}} (p : C(X, Y))
    (n : ℕ) (c : Chains ℤ X (n+1)) :
    postChains p n (boundary ℤ ℤ X n c) = boundary ℤ ℤ Y n (postChains p (n+1) c) := by
  have h : (postChains p n).comp (boundary ℤ ℤ X n) =
      (boundary ℤ ℤ Y n).comp (postChains p (n+1)) := by
    apply Finsupp.lhom_ext
    intro s r
    change postChains p n (boundary ℤ ℤ X n (Finsupp.single s r)) =
      boundary ℤ ℤ Y n (postChains p (n+1) (Finsupp.single s r))
    have on_single (q : ℕ) (t : Simplex X q) (m : ℤ) :
        postChains p q (Finsupp.single t m) = Finsupp.single (postSimplex p t) m :=
      Finsupp.mapDomain_single
    rw [boundary_single, on_single, boundary_single, map_sum]
    simp only [map_zsmul, on_single]
    apply Finset.sum_congr rfl
    intro i _
    have hs : postSimplex p (face i s) = face i (postSimplex p s) := by
      apply (simplexEquiv Y n).injective
      simp only [postSimplex, Equiv.apply_symm_apply, simplexEquiv_face]
      rfl
    rw [hs]
  exact congrArg (fun f : Chains ℤ X (n+1) →ₗ[ℤ] Chains ℤ Y n => f c) h

private theorem unframe_nonzero (i : ι) (p : L.baseSet i) (z : ℂ) (hz : z ≠ 0) :
    unframe L i (p, z) ∈ (linePair L).subspace := by
  change (show ℂ from ((unframe L i) (p,z)).snd) ≠ 0
  change (show ℂ from
    (((lineCore L).localTriv i).toOpenPartialHomeomorph.symm ((p : M), z)).snd) ≠ 0
  rw [FiberBundleCore.localTriv_symm_apply]
  change (L.g ((lineCore L).indexAt p.val) i p.val : ℂ) * z ≠ 0
  exact mul_ne_zero (Circle.coe_ne_zero _) hz

private theorem frame_nonzero (i : ι) (x : (lineCore L).proj ⁻¹' L.baseSet i)
    (hx : x.val ∈ (linePair L).subspace) : (frame L i x).2 ≠ 0 := by
  change (show ℂ from ((lineCore L).localTriv i x.val).2) ≠ 0
  rw [FiberBundleCore.localTriv_apply]
  change (L.g i ((lineCore L).indexAt x.val.proj) x.val.proj : ℂ) *
    (show ℂ from x.val.snd) ≠ 0
  exact mul_ne_zero (Circle.coe_ne_zero _) hx

private theorem fillInFrame (S : BoundarySections L) (s : SmallSimplexOf L 2)
    (f : BaseSimplex (Total L) 2) (hf : Fills S s f)
    (i : ι) (hi : supported (L.baseSet i) s.val) :
    ∃ t : Geo0702.WindingThom.Spec.Triangle, ∀ x,
      ∃ hx : (f x).proj ∈ L.baseSet i, t.map x = (frame L i ⟨f x, hx⟩).2 := by
  have hbase (x : Δ 2) : (f x).proj ∈ L.baseSet i := by
    rw [hf.1 x]
    exact hi ⟨x, rfl⟩
  let y : C(Δ 2, (lineCore L).proj ⁻¹' L.baseSet i) :=
    ⟨fun x => ⟨f x, hbase x⟩, f.continuous.subtype_mk hbase⟩
  refine ⟨⟨TopCat.ofHom ⟨fun x => (frame L i (y x)).2,
    continuous_snd.comp ((frame L i).continuous.comp y.continuous)⟩, ?_⟩,
    fun x => ⟨(y x).property, rfl⟩⟩
  intro x hx
  obtain ⟨j, hj⟩ := hx
  obtain ⟨z, rfl⟩ := face_range j x hj
  apply frame_nonzero
  change f (faceInclusion j z) ∈ (linePair L).subspace
  rw [hf.2]
  intro h
  have hunit := (S.edge (smallFaceOf s j) z).property
  change ‖(show ℂ from (S.edge (smallFaceOf s j) z).val.snd)‖ = 1 at hunit
  simp [show (show ℂ from (S.edge (smallFaceOf s j) z).val.snd) = 0 from h] at hunit


private theorem absoluteCoordinates_injective {P : Pair.{u}} {n : ℕ} :
    Function.Injective (absoluteCoordinates (P := P) (n := n)) := by
  intro a b h
  apply (quotientCochainsEquiv ℤ ℤ P n).injective
  apply LinearMap.ext
  intro c
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [P202.CohomologyPairs.quotient_identification ℤ ℤ P n a d,
    P202.CohomologyPairs.quotient_identification ℤ ℤ P n b d]
  exact congrArg (fun f : Chains ℤ P.space n →ₗ[ℤ] ℤ => f d) h

private theorem absoluteCoordinates_coboundary {P : Pair.{u}} {n : ℕ}
    (a : (relativeCochains ℤ ℤ P).X (n : ℤ)) (c : Chains ℤ P.space (n+1)) :
    absoluteCoordinates ((relativeCochains ℤ ℤ P).d (n : ℤ) ((n+1 : ℕ) : ℤ) a) c =
      absoluteCoordinates a (boundary ℤ ℤ P.space n c) := by
  have hm := congrArg (fun f => f a)
    ((relativeToAbsolute ℤ ℤ P).comm (n : ℤ) ((n+1 : ℕ) : ℤ)).symm
  change (relativeToAbsolute ℤ ℤ P).f ((n+1 : ℕ) : ℤ)
      ((relativeCochains ℤ ℤ P).d (n : ℤ) ((n+1 : ℕ) : ℤ) a) =
    (ordinaryCochains ℤ ℤ P.space).d (n : ℤ) ((n+1 : ℕ) : ℤ)
      ((relativeToAbsolute ℤ ℤ P).f (n : ℤ) a) at hm
  unfold absoluteCoordinates
  rw [hm]
  simpa only [absoluteCoordinates, LinearEquiv.symm_apply_apply] using
    P202.CohomologyPairs.natural_coboundary ℤ ℤ P.space n (absoluteCoordinates a) c

/-- A pullback of a relative cocycle across a continuous map of pairs with
possibly different universes. -/
private theorem pullback_coordinates {P : Pair.{u}} {Q : Pair.{w}}
    (p : C(P.space, Q.space)) (hp : Set.MapsTo p P.subspace Q.subspace)
    (a : (relativeCochains ℤ ℤ Q).X 2) (ha : (relativeCochains ℤ ℤ Q).d 2 3 a = 0) :
    ∃ b : (relativeCochains ℤ ℤ P).X 2,
      (relativeCochains ℤ ℤ P).d 2 3 b = 0 ∧
      absoluteCoordinates b = (absoluteCoordinates a).comp (postChains p 2) := by
  let α := (absoluteCoordinates a).comp (postChains p 2)
  have hz : (((chainMap ℤ ℤ P.inclusion).f 2).hom).range ≤ α.ker := by
    rintro c ⟨d, rfl⟩
    have he : α.comp (((chainMap ℤ ℤ P.inclusion).f 2).hom) = 0 := by
      apply Finsupp.lhom_ext
      intro s r
      change α ((chainMap ℤ ℤ P.inclusion).f 2 (Finsupp.single s r)) = 0
      rw [chainMap_single]
      change absoluteCoordinates a (postChains p 2 (Finsupp.single _ r)) = 0
      rw [show postChains p 2 (Finsupp.single ((TopCat.toSSet.map P.inclusion).app _ s) r) =
        Finsupp.single (postSimplex p ((TopCat.toSSet.map P.inclusion).app _ s)) r from
          Finsupp.mapDomain_single, ← Finsupp.smul_single_one, map_smul]
      apply smul_eq_zero_of_right
      apply absoluteCoordinates_vanish
      intro x
      exact hp (simplexEquiv P.sub 2 s x).property
    exact congrArg (fun f : Chains ℤ P.sub 2 →ₗ[ℤ] ℤ => f d) he
  let β := Submodule.liftQ _ α hz
  let b := (quotientCochainsEquiv ℤ ℤ P 2).symm β
  have hb : absoluteCoordinates b = α := by
    apply LinearMap.ext
    intro c
    exact (P202.CohomologyPairs.quotient_identification ℤ ℤ P 2 b c).symm.trans
      (congrArg (fun f : quotientCochains ℤ ℤ P 2 => f (Submodule.Quotient.mk c))
        ((quotientCochainsEquiv ℤ ℤ P 2).apply_symm_apply β))
  refine ⟨b, ?_, hb⟩
  apply absoluteCoordinates_injective (P := P) (n := 3)
  apply LinearMap.ext
  intro c
  change absoluteCoordinates ((relativeCochains ℤ ℤ P).d 2 3 b) c = _
  change absoluteCoordinates ((relativeCochains ℤ ℤ P).d ((2 : ℕ) : ℤ)
    (((2 : ℕ)+1 : ℕ) : ℤ) b) c = _
  rw [absoluteCoordinates_coboundary (n := 2)]
  rw [hb]
  change absoluteCoordinates a (postChains p 2 (boundary ℤ ℤ P.space 2 c)) = _
  rw [postChains_boundary, absoluteCoordinates_cycle a ha]
  unfold absoluteCoordinates
  rw [map_zero, map_zero, LinearMap.zero_apply]


open P202Specs.UniversalCoefficientsCohomology
open Geo0702.WindingThom.Spec (complexPair Triangle relativeClass relativeChain)

private def representedClass (P : Pair.{u}) (b : (relativeCochains ℤ ℤ P).X 2)
    (hb : (relativeCochains ℤ ℤ P).d 2 3 b = 0) : Relative ℤ P 2 :=
  cycleClass ℤ (relativeCochains ℤ ℤ P) 2 ⟨b, by
    change (relativeCochains ℤ ℤ P).d 2 ((ComplexShape.up ℤ).next 2) b = 0
    rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 2 3 by simp)]
    exact hb⟩

private theorem relativeClass_evaluation (P : Pair.{0}) (t : simplexPair 2 ⟶ P)
    (b : (relativeCochains ℤ ℤ P).X 2) (hb : (relativeCochains ℤ ℤ P).d 2 3 b = 0)
    (hz : (ordinary ℤ ℤ (simplexPair 2)).d 2 1 relativeChain = 0) :
    relativeEval ℤ P 2 (representedClass P b hb)
      ((relativeHomologyFunctor ℤ ℤ 2).map t
        (classOf ℤ _ 2 relativeChain hz)) =
    relativeSimplexValue P 2 b ((simplexEquiv P.space 2).symm t.map.hom) := by
  let K := ordinaryFunctor ℤ ℤ
  let F := relativeMap K t
  let z : Algebraic.cycles (ordinary ℤ ℤ (simplexPair 2)) 2 := ⟨relativeChain, by
    change (ordinary ℤ ℤ (simplexPair 2)).d 2 ((ComplexShape.down ℤ).next 2) relativeChain = 0
    rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel 2 1 by decide)]
    exact hz⟩
  have hzClass : classOf ℤ _ 2 relativeChain hz =
      cycleClass ℤ _ 2 z := by
    rw [P202.UniversalCoefficientsCohomology.cycleClass_eq]
    let D := ordinary ℤ ℤ (simplexPair 2)
    change D.homologyπ 2 (D.cyclesMk relativeChain 1 ((ComplexShape.down ℤ).next_eq' (by decide)) hz) =
      D.homologyπ 2 ((D.sc 2).moduleCatCyclesIso.inv z)
    apply congrArg (fun a => D.homologyπ 2 a)
    apply (ModuleCat.mono_iff_injective ((ordinary ℤ ℤ (simplexPair 2)).iCycles 2)).mp
      inferInstance
    exact (D.i_cyclesMk relativeChain 1 _ hz).trans
      (congrArg (fun f => f z) (D.sc 2).moduleCatCyclesIso_inv_iCycles).symm
  change relativeEval ℤ P 2 (representedClass P b hb)
    (homologyMap F 2 (classOf ℤ (ordinary ℤ ℤ (simplexPair 2)) 2 relativeChain hz)) = _
  rw [hzClass]
  change relativeEval ℤ P 2 (representedClass P b hb)
    (homologyMap F 2 (cycleClass ℤ _ 2 z)) = _
  rw [P202.UniversalCoefficientsCohomology.cycleClass_map]
  let A := ordinary ℤ ℤ P
  let B := dualChain ℤ ℤ A
  let β : Algebraic.cycles B 2 := ⟨b, by
    change B.d 2 ((ComplexShape.up ℤ).next 2) b = 0
    rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 2 3 by simp)]
    exact hb⟩
  let z' : Algebraic.cycles A 2 := Algebraic.cyclesMap F 2 z
  have hr : relativeEval ℤ P 2 (representedClass P b hb) (cycleClass ℤ A 2 z') =
      (show A.X 2 →ₗ[ℤ] ℤ from b) (F.f 2 relativeChain) :=
    P202.UniversalCoefficients.evaluation_formula ℤ ℤ A 2 β z'
  change relativeEval ℤ P 2 (representedClass P b hb) (cycleClass ℤ A 2 z') = _
  rw [hr]
  change (show (ordinary ℤ ℤ P).X 2 →ₗ[ℤ] ℤ from b) (F.f 2 relativeChain) = _
  let c := Finsupp.single ((simplexEquiv P.space 2).symm t.map.hom) (1 : ℤ)
  have hp : F.f 2 relativeChain = (projection K P).f 2
      ((ordinaryNonnegativeIso ℤ ℤ P.space 2).inv c) := by
    change F.f 2 ((projection K (simplexPair 2)).f 2 (affineChainZ ℤ ℤ 2 1)) = _
    have hn := congrArg (fun f => f (affineChainZ ℤ ℤ 2 1))
      (congrArg (fun f => f.f 2) (projection_map K t))
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hn
    rw [hn]
    congr 1
    apply (ordinaryNonnegativeIso ℤ ℤ P.space 2).toLinearEquiv.injective
    have h := extendMap_f (chainMap ℤ ℤ t.map) (degreeEmbedding 0)
      (i := 2) (i' := (2 : ℤ)) (by rfl)
    change (K.map t.map).f 2 = _ at h
    rw [h]
    change (ordinaryNonnegativeIso ℤ ℤ P.space 2).hom
      ((ordinaryNonnegativeIso ℤ ℤ P.space 2).inv
        ((chainMap ℤ ℤ t.map).f 2
          ((ordinaryNonnegativeIso ℤ ℤ (simplexPair 2).space 2).hom (affineChainZ ℤ ℤ 2 1)))) =
      (ordinaryNonnegativeIso ℤ ℤ P.space 2).hom ((ordinaryNonnegativeIso ℤ ℤ P.space 2).inv c)
    simp only [Iso.inv_hom_id_apply, affineChainZ]
    change (chainMap ℤ ℤ t.map).f 2
      ((ordinaryNonnegativeIso ℤ ℤ (simplex 2) 2).hom
        ((ordinaryNonnegativeIso ℤ ℤ (simplex 2) 2).inv (affineChain ℤ 2 1))) = c
    rw [Iso.inv_hom_id_apply]
    unfold affineChain
    rw [chainMap_single]
    rfl
  rw [hp]
  rw [← absoluteCoordinates_value]
  rfl


/-- A simplex in a prism, given by its time and base vertex lists. -/
private def prismSimplex {Y : Type u} [TopologicalSpace Y] {n m : ℕ}
    (H : C(Δ 1 × Δ n, Y)) (a : Fin (m+1) → Fin 2) (b : Fin (m+1) → Fin (n+1)) :
    Simplex (TopCat.of Y) m :=
  (simplexEquiv _ m).symm (H.comp ⟨fun x => (x.map a, x.map b),
    (StdSimplex.continuous_map ℝ a).prodMk (StdSimplex.continuous_map ℝ b)⟩)

private theorem prismSimplex_face {Y : Type u} [TopologicalSpace Y] {n m : ℕ}
    (H : C(Δ 1 × Δ n, Y)) (a : Fin (m+2) → Fin 2) (b : Fin (m+2) → Fin (n+1))
    (j : Fin (m+2)) :
    face j (prismSimplex H a b : Simplex (TopCat.of Y) (m+1)) =
      prismSimplex H (a ∘ j.succAbove) (b ∘ j.succAbove) := by
  apply (simplexEquiv _ m).injective
  rw [simplexEquiv_face]
  ext x
  have hx : faceInclusion j x = x.map j.succAbove := StdSimplex.ext (faceInclusion_weights j x)
  change H (((faceInclusion j x).map a), ((faceInclusion j x).map b)) =
    H (x.map (a ∘ j.succAbove), x.map (b ∘ j.succAbove))
  rw [hx, StdSimplex.map_comp, StdSimplex.map_comp]

private def faceHomotopy {Y : Type u} [TopologicalSpace Y] (H : C(Δ 1 × Δ 2, Y))
    (j : Fin 3) : C(Δ 1 × Δ 1, Y) :=
  H.comp ⟨fun x => (x.1, faceInclusion j x.2),
    continuous_fst.prodMk ((faceInclusion j).continuous.comp continuous_snd)⟩

private def endSimplex {Y : Type u} [TopologicalSpace Y]
    (H : C(Δ 1 × Δ 2, Y)) (k : Fin 2) : Simplex (TopCat.of Y) 2 :=
  (simplexEquiv _ 2).symm (H.comp ⟨fun x => (StdSimplex.single k, x),
    continuous_const.prodMk continuous_id⟩)

private theorem prismSimplex_end {Y : Type u} [TopologicalSpace Y]
    (H : C(Δ 1 × Δ 2, Y)) (k : Fin 2) :
    prismSimplex H (fun _ : Fin 3 => k) id = endSimplex H k := by
  apply (simplexEquiv _ 2).injective
  ext x
  change H (x.map (fun _ => k), x.map id) = H (StdSimplex.single k, x)
  rw [StdSimplex.map_const, StdSimplex.map_id]

private theorem prismSimplex_restrict {Y : Type u} [TopologicalSpace Y]
    (H : C(Δ 1 × Δ 2, Y)) (j : Fin 3) (a b : Fin 3 → Fin 2) :
    prismSimplex (faceHomotopy H j) a b = prismSimplex H a (j.succAbove ∘ b) := by
  apply (simplexEquiv _ 2).injective
  ext x
  have hx : faceInclusion j (x.map b) = (x.map b).map j.succAbove :=
    StdSimplex.ext (faceInclusion_weights _ _)
  change H (x.map a, faceInclusion j (x.map b)) = H (x.map a, x.map (j.succAbove ∘ b))
  rw [hx, StdSimplex.map_comp]

/-- The ordered prism pieces have signs starting at positive on the piece
with only the initial vertex at time zero. -/
private def edgePrism {Y : Type u} [TopologicalSpace Y] (H : C(Δ 1 × Δ 1, Y)) :
    Chains ℤ (TopCat.of Y) 2 :=
  Finsupp.single (prismSimplex H ![0,1,1] ![0,0,1]) 1 -
    Finsupp.single (prismSimplex H ![0,0,1] ![0,1,1]) 1

private def trianglePrism {Y : Type u} [TopologicalSpace Y] (H : C(Δ 1 × Δ 2, Y)) :
    Chains ℤ (TopCat.of Y) 3 :=
  Finsupp.single (prismSimplex H ![0,1,1,1] ![0,0,1,2]) 1 -
    Finsupp.single (prismSimplex H ![0,0,1,1] ![0,1,1,2]) 1 +
    Finsupp.single (prismSimplex H ![0,0,0,1] ![0,1,2,2]) 1

private theorem trianglePrism_boundary {Y : Type u} [TopologicalSpace Y]
    (H : C(Δ 1 × Δ 2, Y)) :
    boundary ℤ ℤ (TopCat.of Y) 2 (trianglePrism H) =
      Finsupp.single (endSimplex H 1) 1 - Finsupp.single (endSimplex H 0) 1 -
        (edgePrism (faceHomotopy H 0) - edgePrism (faceHomotopy H 1) +
          edgePrism (faceHomotopy H 2)) := by
  classical
  unfold trianglePrism edgePrism
  rw [map_add, map_sub, boundary_single, boundary_single, boundary_single]
  have sumFour (f : Fin (2+2) → Chains ℤ (TopCat.of Y) 2) :
      (∑ x, f x) = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  simp only [sumFour, prismSimplex_face, prismSimplex_restrict]
  -- Each equality of vertex lists is a pointwise equality of finite functions.
  have h₁ : (![0,1,1,1] ∘ (0 : Fin 4).succAbove : Fin 3 → Fin 2) = fun _ => 1 := by
    funext k; fin_cases k <;> decide
  have h₂ : (![0,0,0,1] ∘ (3 : Fin 4).succAbove : Fin 3 → Fin 2) = fun _ => 0 := by
    funext k; fin_cases k <;> decide
  have h₃ : (![0,0,1,2] ∘ (0 : Fin 4).succAbove : Fin 3 → Fin 3) = id := by
    funext k; fin_cases k <;> decide
  have h₄ : (![0,1,2,2] ∘ (3 : Fin 4).succAbove : Fin 3 → Fin 3) = id := by
    funext k; fin_cases k <;> decide
  rw [h₁,h₂,h₃,h₄,prismSimplex_end,prismSimplex_end]
  have time01 : (![0,1,1,1] ∘ (1 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,1,1] := by
    funext x; fin_cases x <;> decide
  have base01 : (![0,0,1,2] ∘ (1 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![0,1,2] := by
    funext x; fin_cases x <;> decide
  have time02 : (![0,1,1,1] ∘ (2 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,1,1] := by
    funext x; fin_cases x <;> decide
  have base02 : (![0,0,1,2] ∘ (2 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![0,0,2] := by
    funext x; fin_cases x <;> decide
  have time03 : (![0,1,1,1] ∘ (3 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,1,1] := by
    funext x; fin_cases x <;> decide
  have base03 : (![0,0,1,2] ∘ (3 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![0,0,1] := by
    funext x; fin_cases x <;> decide
  have time10 : (![0,0,1,1] ∘ (0 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,1,1] := by
    funext x; fin_cases x <;> decide
  have base10 : (![0,1,1,2] ∘ (0 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![1,1,2] := by
    funext x; fin_cases x <;> decide
  have time11 : (![0,0,1,1] ∘ (1 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,1,1] := by
    funext x; fin_cases x <;> decide
  have base11 : (![0,1,1,2] ∘ (1 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![0,1,2] := by
    funext x; fin_cases x <;> decide
  have time12 : (![0,0,1,1] ∘ (2 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,0,1] := by
    funext x; fin_cases x <;> decide
  have base12 : (![0,1,1,2] ∘ (2 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![0,1,2] := by
    funext x; fin_cases x <;> decide
  have time13 : (![0,0,1,1] ∘ (3 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,0,1] := by
    funext x; fin_cases x <;> decide
  have base13 : (![0,1,1,2] ∘ (3 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![0,1,1] := by
    funext x; fin_cases x <;> decide
  have time20 : (![0,0,0,1] ∘ (0 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,0,1] := by
    funext x; fin_cases x <;> decide
  have base20 : (![0,1,2,2] ∘ (0 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![1,2,2] := by
    funext x; fin_cases x <;> decide
  have time21 : (![0,0,0,1] ∘ (1 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,0,1] := by
    funext x; fin_cases x <;> decide
  have base21 : (![0,1,2,2] ∘ (1 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![0,2,2] := by
    funext x; fin_cases x <;> decide
  have time22 : (![0,0,0,1] ∘ (2 : Fin 4).succAbove : Fin 3 → Fin 2) =
      ![0,0,1] := by
    funext x; fin_cases x <;> decide
  have base22 : (![0,1,2,2] ∘ (2 : Fin 4).succAbove : Fin 3 → Fin 3) =
      ![0,1,2] := by
    funext x; fin_cases x <;> decide
  have edge00 : ((0 : Fin 3).succAbove ∘ ![0,0,1] : Fin 3 → Fin 3) =
      ![1,1,2] := by
    funext x; fin_cases x <;> decide
  have edge01 : ((0 : Fin 3).succAbove ∘ ![0,1,1] : Fin 3 → Fin 3) =
      ![1,2,2] := by
    funext x; fin_cases x <;> decide
  have edge10 : ((1 : Fin 3).succAbove ∘ ![0,0,1] : Fin 3 → Fin 3) =
      ![0,0,2] := by
    funext x; fin_cases x <;> decide
  have edge11 : ((1 : Fin 3).succAbove ∘ ![0,1,1] : Fin 3 → Fin 3) =
      ![0,2,2] := by
    funext x; fin_cases x <;> decide
  have edge20 : ((2 : Fin 3).succAbove ∘ ![0,0,1] : Fin 3 → Fin 3) =
      ![0,0,1] := by
    funext x; fin_cases x <;> decide
  have edge21 : ((2 : Fin 3).succAbove ∘ ![0,1,1] : Fin 3 → Fin 3) =
      ![0,1,1] := by
    funext x; fin_cases x <;> decide
  simp only [time01, base01, time02, base02, time03, base03, time10, base10, time11, base11, time12, base12, time13, base13, time20, base20, time21, base21, time22, base22, edge00, edge01, edge10, edge11, edge20, edge21]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    neg_one_zsmul, one_zsmul]
  norm_num
  abel


private theorem prism_evaluation {P : Pair.{u}} (a : (relativeCochains ℤ ℤ P).X 2)
    (ha : (relativeCochains ℤ ℤ P).d 2 3 a = 0)
    (H : C(Δ 1 × Δ 2, P.space)) :
    absoluteCoordinates a (Finsupp.single (endSimplex H 1) 1) =
      absoluteCoordinates a (Finsupp.single (endSimplex H 0) 1) +
        (absoluteCoordinates a (edgePrism (faceHomotopy H 0)) -
          absoluteCoordinates a (edgePrism (faceHomotopy H 1)) +
          absoluteCoordinates a (edgePrism (faceHomotopy H 2))) := by
  have h := absoluteCoordinates_cycle (n := 2) a ha (trianglePrism H)
  rw [trianglePrism_boundary, map_sub, map_sub, map_add, map_sub] at h
  linarith

private theorem edgePrism_vanish {P : Pair.{u}} (a : (relativeCochains ℤ ℤ P).X 2)
    (H : C(Δ 1 × Δ 1, P.space)) (h : ∀ x, H x ∈ P.subspace) :
    absoluteCoordinates a (edgePrism H) = 0 := by
  unfold edgePrism
  rw [map_sub, absoluteCoordinates_vanish, absoluteCoordinates_vanish, sub_self]
  all_goals
    intro x
    rw [prismSimplex, Equiv.apply_symm_apply]
    exact h _

private def scaledPoint (c : ℂ) (x : Total L) : Total L :=
  ⟨x.proj, c * (show ℂ from x.snd)⟩

private theorem scale_frame (i : ι) (x : (lineCore L).proj ⁻¹' L.baseSet i)
    (c : ℂ) :
    scaledPoint c x.val = unframe L i ((frame L i x).1, c * (frame L i x).2) := by
  let y : (lineCore L).proj ⁻¹' L.baseSet i := ⟨scaledPoint c x.val, x.property⟩
  have h : frame L i y = ((frame L i x).1, c * (frame L i x).2) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [frame_fst, frame_fst]
      rfl
    · change (L.g i ((lineCore L).indexAt x.val.proj) x.val.proj : ℂ) *
        (c * (show ℂ from x.val.snd)) = c *
        ((L.g i ((lineCore L).indexAt x.val.proj) x.val.proj : ℂ) * (show ℂ from x.val.snd))
      ring
  rw [← h, chart_frame_inv]

private theorem scaledPoint_continuous : Continuous (fun q : ℂ × Total L => scaledPoint q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨i, hi⟩ := L.covers q.2.proj
  let U : Set (ℂ × Total L) := {r | r.2.proj ∈ L.baseSet i}
  have hu : IsOpen U :=
    (L.isOpen_baseSet i).preimage ((lineCore L).continuous_proj.comp continuous_snd)
  let x : C(U, (lineCore L).proj ⁻¹' L.baseSet i) :=
    ⟨fun r => ⟨r.val.2, r.property⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk (fun r => r.property)⟩
  let z : C(U, L.baseSet i × ℂ) := ⟨fun r => frame L i (x r), (frame L i).continuous.comp x.continuous⟩
  have h₁ : Continuous (fun r : U => (z r).1) := continuous_fst.comp z.continuous
  have h₂ : Continuous (fun r : U => r.val.1 * (z r).2) :=
    (continuous_fst.comp continuous_subtype_val).mul (continuous_snd.comp z.continuous)
  have h : ContinuousOn (fun r : ℂ × Total L => scaledPoint r.1 r.2) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((unframe L i).continuous.comp (h₁.prodMk h₂)).congr
      (fun r => (scale_frame i (x r) r.val.1).symm)
  exact h.continuousAt (hu.mem_nhds hi)

private def scalingHomotopy {n : ℕ} (f : BaseSimplex (Total L) n) :
    C(Δ 1 × Δ n, Total L) :=
  ⟨fun x => scaledPoint (x.1.weights 1 : ℂ) (f x.2), scaledPoint_continuous.comp
    ((Complex.continuous_ofReal.comp ((StdSimplex.continuous_weights_apply ℝ 1).comp
      continuous_fst)).prodMk (f.continuous.comp continuous_snd))⟩

private theorem scalingHomotopy_face (S : BoundarySections L) (s : SmallSimplexOf L 2)
    (f : BaseSimplex (Total L) 2) (hf : Fills S s f) (j : Fin 3) :
    faceHomotopy (scalingHomotopy f) j =
      scalingHomotopy ⟨fun x => (S.edge (smallFaceOf s j) x).val,
        continuous_subtype_val.comp (S.edge (smallFaceOf s j)).continuous⟩ := by
  apply ContinuousMap.ext
  intro x
  change scaledPoint _ (f (faceInclusion j x.2)) =
    scaledPoint _ (S.edge (smallFaceOf s j) x.2).val
  rw [hf.2]
  rfl

private theorem scale_zero_simplex (s : SmallSimplexOf L 2)
    (f : BaseSimplex (Total L) 2) (hf : ∀ x, (f x).proj = param s x) :
    endSimplex (scalingHomotopy f) 0 = (simplexEquiv _ 2).symm (zeroSimplex s) := by
  apply (simplexEquiv _ 2).injective
  apply ContinuousMap.ext
  intro x
  change scaledPoint ((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1 : ℂ) (f x) =
    zeroSimplex s x
  simp only [StdSimplex.weights_single, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Complex.ofReal_zero]
  change (⟨(f x).proj, (0 : ℂ) * (show ℂ from (f x).snd)⟩ : Total L) = ⟨param s x, (0 : ℂ)⟩
  rw [zero_mul, hf]

private theorem scale_one_simplex (f : BaseSimplex (Total L) 2) :
    endSimplex (scalingHomotopy f) 1 = (simplexEquiv _ 2).symm f := by
  apply (simplexEquiv _ 2).injective
  apply ContinuousMap.ext
  intro x
  change scaledPoint ((StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1 : ℂ) (f x) = f x
  simp only [StdSimplex.weights_single, Finsupp.single_eq_same, Complex.ofReal_one, scaledPoint,
    one_mul]

private def smallCorrection (S : BoundarySections L) (a : Cochain L) :
    Small ℤ (AbsolutePair (TopCat.of M)) (lineCover L) 1 :=
  ⟨fun s => absoluteCoordinates a (edgePrism (scalingHomotopy
    ⟨fun x => (S.edge s x).val, continuous_subtype_val.comp (S.edge s).continuous⟩)),
    fun _s h => False.elim (h ⟨StdSimplex.single 0, rfl⟩)⟩

private theorem smallCorrection_d (S : BoundarySections L) (a : Cochain L)
    (s : SmallSimplexOf L 2) :
    (smallD ℤ (P := AbsolutePair (TopCat.of M)) (lineCover L) 1 (smallCorrection S a)).val s =
      (smallCorrection S a).val (smallFaceOf s 0) -
        (smallCorrection S a).val (smallFaceOf s 1) +
          (smallCorrection S a).val (smallFaceOf s 2) := by
  change (∑ j : Fin 3, (-1 : ℤ)^j.val * (smallCorrection S a).val (smallFaceOf s j)) = _
  rw [Fin.sum_univ_three]
  norm_num
  ring

private theorem value_eq_zero_add (S : BoundarySections L) (a : Cochain L)
    (ha : (relativeCochains ℤ ℤ (linePair L)).d 2 3 a = 0)
    (s : SmallSimplexOf L 2) (f : BaseSimplex (Total L) 2) (hf : Fills S s f) :
    value a f = value a (zeroSimplex s) +
      (smallD ℤ (P := AbsolutePair (TopCat.of M)) (lineCover L) 1 (smallCorrection S a)).val s := by
  have h := prism_evaluation a ha (scalingHomotopy f)
  rw [scale_one_simplex, scale_zero_simplex s f hf.1] at h
  rw [smallCorrection_d]
  simp only [scalingHomotopy_face S s f hf, absoluteCoordinates_value] at h
  exact h


private def contractTriangle : C(Δ 1 × Δ 2, Δ 2) :=
  ⟨fun x => convexCombPair (x.1.weights 0) (x.1.weights 1)
    (x.1.weights_nonneg 0) (x.1.weights_nonneg 1) x.1.total_fin_two x.2 (StdSimplex.single 0), by
      apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff.mpr
      apply continuous_pi
      intro j
      change Continuous (fun x : Δ 1 × Δ 2 => (convexCombPair (x.1.weights 0) (x.1.weights 1)
        (x.1.weights_nonneg 0) (x.1.weights_nonneg 1) x.1.total_fin_two
        x.2 (StdSimplex.single 0)).weights j)
      simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (((StdSimplex.continuous_weights_apply ℝ 0).comp continuous_fst).mul
          ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd)).add
        (((StdSimplex.continuous_weights_apply ℝ 1).comp continuous_fst).mul continuous_const)⟩

private theorem contractTriangle_zero (x : Δ 2) :
    contractTriangle (StdSimplex.single 0, x) = x := by
  change convexCombPair ((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 0)
    ((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1) _ _ _ x
    (StdSimplex.single 0) = x
  simp [StdSimplex.weights_single]

private theorem contractTriangle_one (x : Δ 2) :
    contractTriangle (StdSimplex.single 1, x) = StdSimplex.single 0 := by
  change convexCombPair ((StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 0)
    ((StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1) _ _ _ x
    (StdSimplex.single 0) = StdSimplex.single 0
  simp [StdSimplex.weights_single]

private theorem value_at_fibre (s : SmallSimplexOf L 2)
    (f : BaseSimplex (Total L) 2) (hf : ∀ x, (f x).proj = param s x)
    (a : Cochain L) (ha : (relativeCochains ℤ ℤ (linePair L)).d 2 3 a = 0)
    (i : ι) (hi : supported (L.baseSet i) s.val) (t : Triangle)
    (ht : ∀ x, ∃ hx : (f x).proj ∈ L.baseSet i, t.map x = (frame L i ⟨f x, hx⟩).2) :
    value a f = value a ((unframe L i).comp
      ⟨fun x => (⟨param s (StdSimplex.single 0), hi ⟨StdSimplex.single 0, rfl⟩⟩, t.map x),
        continuous_const.prodMk t.map.hom.continuous⟩) := by
  let base : C(Δ 2, L.baseSet i) :=
    ⟨fun x => ⟨param s x, hi ⟨x, rfl⟩⟩, (param s).continuous.subtype_mk (fun x => hi ⟨x, rfl⟩)⟩
  let H : C(Δ 1 × Δ 2, Total L) := (unframe L i).comp
    ((base.comp contractTriangle).prodMk (t.map.hom.comp ContinuousMap.snd))
  have h₀ : endSimplex H 0 = (simplexEquiv _ 2).symm f := by
    apply (simplexEquiv _ 2).injective
    apply ContinuousMap.ext
    intro x
    change unframe L i (base (contractTriangle (StdSimplex.single 0, x)), t.map x) = f x
    obtain ⟨hx, hh⟩ := ht x
    rw [contractTriangle_zero, hh]
    have he : (base x, (frame L i ⟨f x, hx⟩).2) = frame L i ⟨f x, hx⟩ := by
      apply Prod.ext
      · apply Subtype.ext
        rw [frame_fst]
        exact (hf x).symm
      · rfl
    rw [he, chart_frame_inv]
  have h₁ : endSimplex H 1 = (simplexEquiv _ 2).symm ((unframe L i).comp
      ⟨fun x => (base (StdSimplex.single 0), t.map x),
        continuous_const.prodMk t.map.hom.continuous⟩) := by
    apply (simplexEquiv _ 2).injective
    apply ContinuousMap.ext
    intro x
    change unframe L i (base (contractTriangle (StdSimplex.single 1, x)), t.map x) =
      unframe L i (base (StdSimplex.single 0), t.map x)
    rw [contractTriangle_one]
  have hz (j : Fin 3) : absoluteCoordinates a (edgePrism (faceHomotopy H j)) = 0 := by
    apply edgePrism_vanish
    intro x
    change unframe L i (base (contractTriangle (x.1, faceInclusion j x.2)),
      t.map (faceInclusion j x.2)) ∈ (linePair L).subspace
    apply unframe_nonzero
    exact t.mapsTo ⟨j, face_zero j x.2⟩
  have h := prism_evaluation a ha H
  rw [h₀, h₁, hz, hz, hz, sub_self, add_zero, add_zero] at h
  rw [absoluteCoordinates_value, absoluteCoordinates_value] at h
  exact h.symm

open Geo0702.FibreGenerator.Spec (EvaluatesTo InteriorWeights enclosingSimplex)
open P202Specs.Topology P202Specs.Topology.BasicFundamentalGroups

/-- Boundary winding represents the zero-section pullback on the small cochains. -/
theorem triangleWinding : triangleWinding_type.{u,v} := by
  classical
  obtain ⟨e, he, hwind⟩ := Geo0702.WindingThom.evaluation_eq_winding
  refine ⟨e, he, ?_⟩
  intro M _ ι L S a ha hnorm
  choose f hf using (fun s => extendsBoundary L S s)
  refine ⟨f, smallCorrection S a, hf, ?_⟩
  intro s i hi
  obtain ⟨t, ht⟩ := fillInFrame S s (f s) (hf s) i hi
  refine ⟨t, ht, ?_⟩
  let p : L.baseSet i := ⟨param s (StdSimplex.single 0), hi ⟨StdSimplex.single 0, rfl⟩⟩
  let inc : C(complexPair.space, (linePair L).space) :=
    (unframe L i).comp ⟨fun z => (p,z), continuous_const.prodMk continuous_id⟩
  obtain ⟨b, hb, hcoordinates⟩ := pullback_coordinates inc
    (fun z hz => unframe_nonzero i p z hz) a ha
  have hvalue (j : Triangle) :
      relativeSimplexValue complexPair 2 b ((simplexEquiv _ 2).symm j.map.hom) =
        value a (inc.comp j.map.hom) := by
    rw [← absoluteCoordinates_value, hcoordinates]
    change absoluteCoordinates a (postChains inc 2 (Finsupp.single _ 1)) = _
    rw [show postChains inc 2 (Finsupp.single ((simplexEquiv _ 2).symm j.map.hom) 1) =
      Finsupp.single ((simplexEquiv _ 2).symm (inc.comp j.map.hom)) 1 from by
        change Finsupp.mapDomain (postSimplex inc) (Finsupp.single _ 1) = _
        rw [Finsupp.mapDomain_single]
        simp only [postSimplex, Equiv.apply_symm_apply]]
    rw [absoluteCoordinates_value]
    rfl
  have hpositive (w : InteriorWeights 2) :
      EvaluatesTo ℤ Complex.basisOneI w (representedClass complexPair b hb) 1 := by
    let j := enclosingSimplex Complex.basisOneI w
    have hz : (ordinary ℤ ℤ (simplexPair 2)).d 2 1 relativeChain = 0 :=
      P202.SpheresDisks.relativeAffineChain_cycle ℤ ℤ 2 1
    refine ⟨hz, ?_⟩
    change relativeEval ℤ complexPair 2 (representedClass complexPair b hb)
      (relativeClass j hz) = 1
    exact (relativeClass_evaluation complexPair j b hb hz).trans
      ((hvalue j).trans (hnorm i p w))
  obtain ⟨hz, hw⟩ := hwind t (representedClass complexPair b hb) hpositive
  have htw := (relativeClass_evaluation complexPair t b hb hz).symm.trans hw
  have htw' := (hvalue t).symm.trans htw
  have hlocal := value_at_fibre s (f s) (hf s).1 a ha i hi t ht
  change value a (f s) = value a (inc.comp t.map.hom) at hlocal
  have hwt : (e (loopClass (Geo0702.WindingThom.Spec.normalizedLoop t))).toAdd =
      value a (f s) := htw'.symm.trans hlocal.symm
  exact ⟨hwt, hwt.trans (value_eq_zero_add S a ha s (f s) (hf s))⟩

end Geo0702.TriangleThom
