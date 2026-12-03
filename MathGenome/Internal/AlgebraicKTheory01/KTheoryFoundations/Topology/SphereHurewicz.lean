import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SphereHurewicz
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.HurewiczOne
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Topology
open scoped Simplicial

universe u v

namespace KTheoryFoundations.Topology

open P202Specs.SingularChains P202Specs.SpheresDisks
open P202.SpheresDisks (orientedBoundaryZ_cycle simplex_contractible)
open P202.SpheresDisks.SimplexGeometry (simplexBoundaryHomeomorph simplexBoundaryVertex)
open P202Specs.RelativeSingularChains (relativeHomology)

private abbrev TetrahedronBoundary := (simplexPair 3).sub

/-- The natural face map has image the closed face with the indicated weight zero. -/
private theorem boundaryFace_range {n : ℕ} (i : Fin (n + 2)) :
    Set.range (boundaryFace i) = {x | x.val.weights i = 0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact P202.SpheresDisks.SimplexGeometry.boundaryFace_zero_weight i t
  · intro hx
    let w := Finsupp.comapDomain i.succAbove x.val.weights Fin.succAbove_right_injective.injOn
    have hw : Finsupp.mapDomain i.succAbove w = x.val.weights := by
      dsimp only [w]
      refine Finsupp.mapDomain_comapDomain i.succAbove Fin.succAbove_right_injective _ ?_
      intro j hj
      rw [Fin.range_succAbove]
      intro hji
      have he : j = i := hji
      subst j
      exact (Finsupp.mem_support_iff.mp hj) hx
    let t : P202.Cellular.StandardSimplex n :=
      ⟨w, fun j => x.val.weights_nonneg (i.succAbove j), by
        have h := congrArg (fun w : Fin (n+2) →₀ ℝ => w.sum (fun _ r => r)) hw
        simpa [Finsupp.sum_mapDomain_index] using h⟩
    refine ⟨t, Subtype.ext ?_⟩
    change faceInclusion i t = x.val
    exact Convexity.StdSimplex.ext hw

private theorem boundaryFace_injective {n : ℕ} (i : Fin (n + 2)) :
    Function.Injective (boundaryFace i) := by
  intro s t h
  apply Convexity.StdSimplex.ext
  ext j
  have h' := congrArg (fun x : (simplexPair (n+1)).sub => x.val.weights (i.succAbove j)) h
  change (faceInclusion i s).weights (i.succAbove j) =
    (faceInclusion i t).weights (i.succAbove j) at h'
  simpa only [P202.SingularChains.faceInclusion_weights,
    Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective] using h'

private instance simplexBoundary_t2 (n : ℕ) : T2Space (simplexPair n).sub :=
  haveI : T2Space (P202.Cellular.StandardSimplex n) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
  inferInstanceAs (T2Space {x : P202.Cellular.StandardSimplex n // ∃ i, x.weights i = 0})

/-- Compatible continuous maps on the closed faces glue to the simplex boundary. -/
private def pasteBoundary {n : ℕ} {Y : Type v} [TopologicalSpace Y]
    (f : ∀ _i : Fin (n+2), C(P202.Cellular.StandardSimplex n, Y))
    (hf : ∀ i j s t, boundaryFace i s = boundaryFace j t → f i s = f j t) :
    C((simplexPair (n+1)).sub, Y) := by
  let D (i : Fin (n+2)) := Set.range (boundaryFace i)
  let e (i : Fin (n+2)) : P202.Cellular.StandardSimplex n ≃ₜ D i :=
    ((boundaryFace i).continuous.isClosedEmbedding (boundaryFace_injective i)).toHomeomorph
  let g (i : Fin (n+2)) : C(D i, Y) :=
    (f i).comp ⟨(e i).symm, (e i).symm.continuous⟩
  have hglue : ∀ i j x (hi : x ∈ D i) (hj : x ∈ D j), g i ⟨x, hi⟩ = g j ⟨x, hj⟩ := by
    intro i j x hi hj
    apply hf i j
    change ((e i ((e i).symm ⟨x, hi⟩) : D i) : (simplexPair (n+1)).sub) = _
    rw [(e i).apply_symm_apply]
    change x = ((e j ((e j).symm ⟨x, hj⟩) : D j) : (simplexPair (n+1)).sub)
    rw [(e j).apply_symm_apply]
  have hcover : ⋃ i, D i = univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨i, hi⟩ := x.property
    refine ⟨i, ?_⟩
    change x ∈ Set.range (boundaryFace i)
    rw [boundaryFace_range]
    exact hi
  let F := Set.liftCover D (fun i => g i) hglue hcover
  refine ⟨F, continuous_iff_isClosed.mpr fun s hs => ?_⟩
  have hEq : F ⁻¹' s = ⋃ i, Subtype.val '' (g i ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hcover x
      refine mem_iUnion.mpr ⟨i, ⟨⟨x, hi⟩, ?_, rfl⟩⟩
      change F x ∈ s at hx
      change g i ⟨x, hi⟩ ∈ s
      simpa only [F, Set.liftCover_coe (x := ⟨x, hi⟩)] using hx
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
      simpa only [mem_preimage, F, Set.liftCover_coe] using hy
  rw [hEq]
  apply isClosed_iUnion_of_finite
  intro i
  have hDi : IsClosed (D i) :=
    ((boundaryFace i).continuous.isClosedEmbedding (boundaryFace_injective i)).isClosed_range
  exact hDi.isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage (g i).continuous)

private theorem pasteBoundary_face {n : ℕ} {Y : Type v} [TopologicalSpace Y]
    (f : ∀ _i : Fin (n+2), C(P202.Cellular.StandardSimplex n, Y))
    (hf : ∀ i j s t, boundaryFace i s = boundaryFace j t → f i s = f j t)
    (i : Fin (n+2)) (t : P202.Cellular.StandardSimplex n) :
    pasteBoundary f hf (boundaryFace i t) = f i t := by
  simp only [pasteBoundary, ContinuousMap.coe_mk]
  refine (Set.liftCover_of_mem (S := fun j => Set.range (boundaryFace j)) (i := i)
    (show boundaryFace i t ∈ Set.range (boundaryFace i) from ⟨t, rfl⟩)).trans ?_
  exact congrArg (f i) (((boundaryFace i).continuous.isClosedEmbedding
    (boundaryFace_injective i)).toHomeomorph.symm_apply_apply t)

/-- The signed faces of a tetrahedron give the orientation of its boundary. -/
private theorem tetrahedron_orientation :
    ∃ e : ULift.{u} ℤ ≃ₗ[ℤ] homology ℤ (ULift.{u} ℤ) TetrahedronBoundary 2,
      e (ULift.up 1) =
        classOf ℤ (ordinaryComplex ℤ (ULift.{u} ℤ) TetrahedronBoundary) 2
          (orientedBoundaryZ ℤ (ULift.{u} ℤ) 2 (ULift.up 1))
          (orientedBoundaryZ_cycle ℤ (ULift.{u} ℤ) 2 (ULift.up 1)) := by
  have : ContractibleSpace (simplexPair 3).space := simplex_contractible 3
  have : Nonempty (simplexPair 3).space := ⟨Convexity.StdSimplex.single 0⟩
  obtain ⟨_, g, hg⟩ := P202.SpheresDisks.simplexGenerator ℤ (ULift.{u} ℤ) 3
  obtain ⟨h, hh⟩ := P202.SpheresDisks.simplexConnecting ℤ (ULift.{u} ℤ) 2
  obtain ⟨_, _, hm⟩ := hh (ULift.up 1)
  let δ := P202Specs.CellularChains.pairConnecting ℤ (ULift.{u} ℤ) (simplexPair 3) 2
  have : IsIso δ :=
    P202.Homology.CellularDegrees.ConnectingBridge.pairConnecting_isIso_of_contractible
      ℤ (ULift.{u} ℤ) (simplexPair 3) 2 (by decide)
  refine ⟨g.symm.trans (asIso δ).toLinearEquiv, ?_⟩
  change δ (g.symm (ULift.up 1)) = _
  have hgen : g.symm (ULift.up 1) =
      classOf ℤ _ 3 (relativeAffineChain ℤ (ULift.{u} ℤ) 3 (ULift.up 1)) _ :=
    g.symm_apply_eq.mpr (hg (ULift.up 1)).symm
  rw [hgen]
  dsimp only [δ]
  erw [P202Specs.CellularChains.pairConnecting_eq ℤ (ULift.{u} ℤ) (simplexPair 3) 2 h]
  exact hm


private theorem faceInclusion_comp {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
    (t : P202.Cellular.StandardSimplex n) :
    faceInclusion j.succ (faceInclusion i t) =
      faceInclusion i.castSucc (faceInclusion j t) := by
  have hmap := congrArg (SimplexCategory.toTop₀.map) (SimplexCategory.δ_comp_δ h)
  rw [Functor.map_comp, Functor.map_comp] at hmap
  exact congrArg (fun f => f t) hmap

/-- The simplicial face identities give agreement on the actual overlaps. -/
private theorem compatibleBoundary {n : ℕ} {Y : Type v} [TopologicalSpace Y]
    (f : Fin (n+3) → C(P202.Cellular.StandardSimplex (n+1), Y))
    (hf : ∀ (i j : Fin (n+2)), i ≤ j → ∀ t,
      f j.succ (faceInclusion i t) = f i.castSucc (faceInclusion j t)) :
    ∀ i j s t, boundaryFace i s = boundaryFace j t → f i s = f j t := by
  suffices hlt : ∀ (i j : Fin (n+3)), i < j → ∀ s t,
      boundaryFace i s = boundaryFace j t → f i s = f j t by
    intro i j s t h
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt i j hij s t h
    · exact congrArg (f i) (boundaryFace_injective i h)
    · exact (hlt j i hji t s h.symm).symm
  intro i j hij s t h
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (ne_of_lt hij)
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (ne_of_gt hij)
  have ai : a.castSucc = i := by
    by_cases h : a.castSucc < j
    · rwa [Fin.succAbove_of_castSucc_lt _ _ h] at ha
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)] at ha
      have h₁ : j.val ≤ a.val := le_of_not_gt h
      have h₂ : a.val + 1 = i.val := congrArg Fin.val ha
      have h₃ : i.val < j.val := hij
      omega
  have bj : b.succ = j := by
    by_cases h : b.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ h] at hb
      exact (not_lt_of_ge (le_of_lt (hb ▸ h)) hij).elim
    · rwa [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)] at hb
  have hab : a ≤ b := by
    have hv : a.castSucc < b.succ := by rw [ai, bj]; exact hij
    have hv' : a.val < b.val + 1 := hv
    exact Fin.le_iff_val_le_val.mpr (by omega)
  have hs : s.weights b = 0 := by
    have hz := P202.SpheresDisks.SimplexGeometry.boundaryFace_zero_weight j t
    rw [← h, ← hb] at hz
    change (faceInclusion i s).weights (i.succAbove b) = 0 at hz
    simpa only [P202.SingularChains.faceInclusion_weights,
      Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective] using hz
  let sb : (simplexPair (n+1)).sub := ⟨s, b, hs⟩
  obtain ⟨z, hz⟩ : sb ∈ Set.range (boundaryFace b) := by
    rw [boundaryFace_range]
    exact hs
  have hsz : s = faceInclusion b z := (congrArg Subtype.val hz).symm
  have htz : t = faceInclusion a z := by
    apply (boundaryFace_injective j)
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    change faceInclusion i s = faceInclusion j t at h'
    change faceInclusion j t = faceInclusion j (faceInclusion a z)
    rw [← h', hsz, ← ai, ← bj]
    exact (faceInclusion_comp hab z).symm
  rw [hsz, htz, ← ai, ← bj]
  exact (hf a b hab z).symm

private def moveSpherePoint {n : ℕ} (v w : P202.Cellular.Sphere n) :
    P202.Cellular.Sphere n ≃ₜ P202.Cellular.Sphere n := by
  let r := Submodule.reflection (ℝ ∙ (v.val - w.val))ᗮ
  exact r.toHomeomorph.subtype (fun x => by simp)

private theorem moveSpherePoint_apply {n : ℕ} (v w : P202.Cellular.Sphere n) :
    moveSpherePoint v w v = w := by
  apply Subtype.ext
  apply Submodule.reflection_sub
  exact ((mem_sphere_zero_iff_norm.mp v.property).trans
    (mem_sphere_zero_iff_norm.mp w.property).symm)

open SphereHurewiczSpec (twoSphere sphereBasepoint)

private def tetrahedronToSphere : TetrahedronBoundary ≃ₜ twoSphere.{u} :=
  let h := simplexBoundaryHomeomorph 2
  (h.trans (moveSpherePoint (h (simplexBoundaryVertex 2))
    sphereBasepoint.{u}.down)).trans Homeomorph.ulift.symm

@[simp] private theorem tetrahedronToSphere_vertex :
    tetrahedronToSphere.{u} (simplexBoundaryVertex 2) = sphereBasepoint.{u} := by
  apply ULift.ext
  exact moveSpherePoint_apply _ _


open scoped unitInterval
open P202.HurewiczOne
  (triangleParameter triangleParameter_face_zero triangleParameter_face_one
    triangleParameter_face_two pathSimplex_simplexPath)
open P202Specs.HurewiczOne (pathSimplex simplexPath)

private instance standardSimplex_t2 (n : ℕ) : T2Space (P202.Cellular.StandardSimplex n) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space

private def triangleMiddle (t : ℝ) : ℝ := min (2 * t) (2 * (1 - t))

private def triangleHeight (st : I × I) : ℝ :=
  (1 - (st.1 : ℝ)) * triangleMiddle st.2

private theorem triangleHeight_bounds (st : I × I) :
    0 ≤ triangleHeight st ∧ triangleHeight st ≤ 2 * (st.2 : ℝ) ∧
      triangleHeight st ≤ 2 * (1 - (st.2 : ℝ)) := by
  have ht := st.2.property
  have hs := st.1.property
  have hm : 0 ≤ triangleMiddle st.2 := le_min (by linarith [ht.1]) (by linarith [ht.2])
  have hle : triangleHeight st ≤ triangleMiddle st.2 := by
    unfold triangleHeight
    nlinarith [mul_nonneg hs.1 hm]
  exact ⟨mul_nonneg (sub_nonneg.mpr hs.2) hm,
    hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩

/-- The square parametrizes the triangle between the broken and the straight
edge paths. Its vertical slices at the two endpoints collapse to vertices. -/
private def triangleSquare (st : I × I) : P202.Cellular.StandardSimplex 2 := by
  let h := triangleHeight st
  let t : ℝ := st.2
  let w : Fin 3 → ℝ := ![1 - t - h / 2, h, t - h / 2]
  have hh := triangleHeight_bounds st
  refine ⟨Finsupp.equivFunOnFinite.symm w, ?_, ?_⟩
  · intro i
    change 0 ≤ w i
    fin_cases i
    · change 0 ≤ 1 - t - h / 2
      linarith [hh.2.2]
    · exact hh.1
    · change 0 ≤ t - h / 2
      linarith [hh.2.1]
  · rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    change (1 - t - h / 2) + h + (t - h / 2) = 1
    ring

private theorem triangleSquare_continuous : Continuous triangleSquare := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
  have h : Continuous triangleHeight := by
    unfold triangleHeight triangleMiddle
    fun_prop
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun st : I × I => 1 - (st.2 : ℝ) - triangleHeight st / 2)
    fun_prop
  · exact h
  · change Continuous (fun st : I × I => (st.2 : ℝ) - triangleHeight st / 2)
    fun_prop

@[simp] private theorem triangleParameter_square (st : I × I) :
    triangleParameter (triangleSquare st) = st.2 := by
  apply Subtype.ext
  change triangleHeight st / 2 + ((st.2 : ℝ) - triangleHeight st / 2) = st.2
  ring

private theorem triangleSquare_eq {st : I × I} {z : P202.Cellular.StandardSimplex 2}
    (ht : st.2 = triangleParameter z) (hh : triangleHeight st = z.weights 1) :
    triangleSquare st = z := by
  have ht' : (st.2 : ℝ) = z.weights 1 / 2 + z.weights 2 := congrArg Subtype.val ht
  have hz := z.total_of_fintype
  rw [Fin.sum_univ_three] at hz
  apply Convexity.StdSimplex.ext
  ext i
  fin_cases i
  · change 1 - (st.2 : ℝ) - triangleHeight st / 2 = z.weights 0
    linarith
  · exact hh
  · change (st.2 : ℝ) - triangleHeight st / 2 = z.weights 2
    linarith

private theorem triangleSquare_surjective : Function.Surjective triangleSquare := by
  intro z
  let t := triangleParameter z
  let d := triangleMiddle t
  have h0 := z.weights_nonneg 0
  have h1 := z.weights_nonneg 1
  have h2 := z.weights_nonneg 2
  have hz := z.total_of_fintype
  rw [Fin.sum_univ_three] at hz
  have ht : (t : ℝ) = z.weights 1 / 2 + z.weights 2 := rfl
  have hd : z.weights 1 ≤ d := le_min (by linarith) (by linarith)
  rcases (h1.trans hd).eq_or_lt with he | hp
  · refine ⟨(0, t), triangleSquare_eq rfl ?_⟩
    change (1 - ((0 : I) : ℝ)) * d = z.weights 1
    simpa using (show d = z.weights 1 from he.symm.trans (by linarith))
  · let s : I := ⟨1 - z.weights 1 / d,
      sub_nonneg.mpr ((div_le_one hp).mpr hd),
      sub_le_self _ (div_nonneg h1 hp.le)⟩
    refine ⟨(s, t), triangleSquare_eq rfl ?_⟩
    change (1 - (1 - z.weights 1 / d)) * d = z.weights 1
    rw [sub_sub_cancel, div_mul_cancel₀ _ hp.ne']

private theorem triangleSquare_faceOne (t : P202.Cellular.StandardSimplex 1) :
    triangleSquare (1, Convexity.StdSimplex.homeomorphI t) = faceInclusion 1 t := by
  apply triangleSquare_eq
  · exact (triangleParameter_face_one t).symm
  · rw [P202.SingularChains.faceInclusion_weights, Finsupp.mapDomain_of_notMem_range]
    · simp [triangleHeight]
    · simp

private theorem triangleSquare_faceZero (t : P202.Cellular.StandardSimplex 1) :
    triangleSquare (0, triangleParameter (faceInclusion 0 t)) = faceInclusion 0 t := by
  apply triangleSquare_eq rfl
  have ht := triangleParameter_face_zero t
  have h : (1 : ℝ) ≤ 2 * (triangleParameter (faceInclusion 0 t) : ℝ) := by
    rw [ht]
    linarith [(Convexity.StdSimplex.homeomorphI t).property.1]
  change (1 - (0 : ℝ)) * triangleMiddle _ = _
  rw [sub_zero, one_mul, triangleMiddle, min_eq_right (by linarith)]
  have hw := (faceInclusion (0 : Fin 3) t).total_of_fintype
  rw [Fin.sum_univ_three] at hw
  have hz := P202.SpheresDisks.SimplexGeometry.boundaryFace_zero_weight (0 : Fin 3) t
  change (faceInclusion (0 : Fin 3) t).weights 0 = 0 at hz
  change 2 * (1 - ((faceInclusion (0 : Fin 3) t).weights 1 / 2 +
    (faceInclusion (0 : Fin 3) t).weights 2)) = _
  linarith

private theorem triangleSquare_faceTwo (t : P202.Cellular.StandardSimplex 1) :
    triangleSquare (0, triangleParameter (faceInclusion 2 t)) = faceInclusion 2 t := by
  apply triangleSquare_eq rfl
  have ht := triangleParameter_face_two t
  have h : 2 * (triangleParameter (faceInclusion 2 t) : ℝ) ≤ 1 := by
    rw [ht]
    linarith [(Convexity.StdSimplex.homeomorphI t).property.2]
  change (1 - (0 : ℝ)) * triangleMiddle _ = _
  rw [sub_zero, one_mul, triangleMiddle, min_eq_left (by linarith)]
  have hz := P202.SpheresDisks.SimplexGeometry.boundaryFace_zero_weight (2 : Fin 3) t
  change (faceInclusion (2 : Fin 3) t).weights 2 = 0 at hz
  change 2 * ((faceInclusion (2 : Fin 3) t).weights 1 / 2 +
    (faceInclusion (2 : Fin 3) t).weights 2) = _
  linarith

private def triangleOfPathHomotopy {Y : Type v} [TopologicalSpace Y] {x y z : Y}
    {p : Path x y} {q : Path y z} {r : Path x z} (H : (p.trans q).Homotopy r) :
    {f : C(P202.Cellular.StandardSimplex 2, Y) // ∀ st, f (triangleSquare st) = H st} := by
  have hq := IsQuotientMap.of_surjective_continuous triangleSquare_surjective triangleSquare_continuous
  have hconst : ∀ a b, triangleSquare a = triangleSquare b → H a = H b := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ he
    have htt := congrArg triangleParameter he
    simp only [triangleParameter_square] at htt
    change t = t' at htt
    subst t'
    by_cases ht0 : t = 0
    · subst t
      exact (H.source s).trans (H.source s').symm
    by_cases ht1 : t = 1
    · subst t
      exact (H.target s).trans (H.target s').symm
    have hpos : 0 < triangleMiddle t := by
      have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.property.1
        (fun hh => ht0 (Subtype.ext hh.symm))
      have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2
        (fun hh => ht1 (Subtype.ext hh))
      exact lt_min (by linarith) (by linarith)
    have hs0 := congrArg (fun z : P202.Cellular.StandardSimplex 2 => z.weights 1) he
    change (1 - (s : ℝ)) * triangleMiddle t =
      (1 - (s' : ℝ)) * triangleMiddle t at hs0
    have hs : s = s' := Subtype.ext (by
      have hh := (mul_left_inj' hpos.ne').mp hs0
      linarith)
    subst s'
    rfl
  let f (z : P202.Cellular.StandardSimplex 2) : Y := H (triangleSquare_surjective z).choose
  have hf : ∀ st, f (triangleSquare st) = H st := fun st =>
    hconst _ st (triangleSquare_surjective (triangleSquare st)).choose_spec
  refine ⟨⟨f, hq.continuous_iff.mpr ?_⟩, hf⟩
  have hcomp : f ∘ triangleSquare = H := funext hf
  rw [hcomp]
  exact H.continuous


private theorem fillPathTriangle {X : TopCat.{u}} [SimplyConnectedSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (r : Path x z) :
    ∃ s : Simplex X 2, face 0 s = pathSimplex q ∧
      face 1 s = pathSimplex r ∧ face 2 s = pathSimplex p := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.trans q) r
  let F := triangleOfPathHomotopy H
  refine ⟨(simplexEquiv X 2).symm F.val, ?_, ?_, ?_⟩
  · rw [← P202.HurewiczOne.concatenationSimplex_face_zero p q]
    apply (simplexEquiv X 1).injective
    simp only [P202.SingularChains.simplexEquiv_face, Equiv.apply_symm_apply,
      P202.HurewiczOne.concatenationSimplex]
    ext t
    change F.val (faceInclusion 0 t) = (p.trans q) (triangleParameter (faceInclusion 0 t))
    rw [← triangleSquare_faceZero t, F.property, triangleParameter_square]
    exact congrArg (fun s : Path x z => s (triangleParameter (faceInclusion 0 t))) H.eval_zero
  · apply (simplexEquiv X 1).injective
    rw [P202.SingularChains.simplexEquiv_face, P202.HurewiczOne.simplexEquiv_path]
    simp only [Equiv.apply_symm_apply]
    ext t
    change F.val (faceInclusion 1 t) = r (Convexity.StdSimplex.homeomorphI t)
    rw [← triangleSquare_faceOne t, F.property]
    exact congrArg (fun s : Path x z => s (Convexity.StdSimplex.homeomorphI t)) H.eval_one
  · rw [← P202.HurewiczOne.concatenationSimplex_face_two p q]
    apply (simplexEquiv X 1).injective
    simp only [P202.SingularChains.simplexEquiv_face, Equiv.apply_symm_apply,
      P202.HurewiczOne.concatenationSimplex]
    ext t
    change F.val (faceInclusion 2 t) = (p.trans q) (triangleParameter (faceInclusion 2 t))
    rw [← triangleSquare_faceTwo t, F.property, triangleParameter_square]
    exact congrArg (fun s : Path x z => s (triangleParameter (faceInclusion 2 t))) H.eval_zero

private def coneEdge {X : TopCat.{u}} [SimplyConnectedSpace X] (x : X) (s : Simplex X 1) :
    Simplex X 2 :=
  (fillPathTriangle (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 0)))
    (simplexPath s) (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 1)))).choose

@[simp] private theorem coneEdge_faceZero {X : TopCat.{u}} [SimplyConnectedSpace X]
    (x : X) (s : Simplex X 1) : face 0 (coneEdge x s) = s :=
  (Exists.choose_spec (fillPathTriangle
    (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 0)))
    (simplexPath s) (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 1))))).1.trans
    (pathSimplex_simplexPath s)

@[simp] private theorem coneEdge_faceOne {X : TopCat.{u}} [SimplyConnectedSpace X]
    (x : X) (s : Simplex X 1) :
    face 1 (coneEdge x s) =
      pathSimplex (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 1))) :=
  (Exists.choose_spec (fillPathTriangle
    (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 0)))
    (simplexPath s) (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 1))))).2.1

@[simp] private theorem coneEdge_faceTwo {X : TopCat.{u}} [SimplyConnectedSpace X]
    (x : X) (s : Simplex X 1) :
    face 2 (coneEdge x s) =
      pathSimplex (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 0))) :=
  (Exists.choose_spec (fillPathTriangle
    (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 0)))
    (simplexPath s) (PathConnectedSpace.somePath x (simplexEquiv X 1 s (.single 1))))).2.2

private def tetrahedronFaces {X : TopCat.{u}} [SimplyConnectedSpace X] (x : X)
    (s : Simplex X 2) (i : Fin 4) : Simplex X 2 :=
  Fin.cases s (fun j => coneEdge x (face j s)) i

private theorem edgeFace_vertex {X : TopCat.{u}} (s : Simplex X 2) (i : Fin 3) (j : Fin 2) :
    simplexEquiv X 1 (face i s) (.single j) = simplexEquiv X 2 s (.single (i.succAbove j)) := by
  rw [P202.SingularChains.simplexEquiv_face, ContinuousMap.comp_apply,
    P202.SingularChains.faceInclusion_vertex]

private theorem tetrahedronFaces_compatible {X : TopCat.{u}} [SimplyConnectedSpace X]
    (x : X) (s : Simplex X 2) (i j : Fin 3) (h : i ≤ j) :
    face i (tetrahedronFaces x s j.succ) = face j (tetrahedronFaces x s i.castSucc) := by
  have cases3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide
  rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl
  all_goals try (exfalso; omega)
  all_goals try exact coneEdge_faceZero x _
  · change face 1 (coneEdge x (face 1 s)) = face 1 (coneEdge x (face 0 s))
    simp only [coneEdge_faceOne]
    erw [edgeFace_vertex (X := X) s, edgeFace_vertex (X := X) s]
    rfl
  · change face 1 (coneEdge x (face 2 s)) = face 2 (coneEdge x (face 0 s))
    simp only [coneEdge_faceOne, coneEdge_faceTwo]
    erw [edgeFace_vertex (X := X) s, edgeFace_vertex (X := X) s]
    rfl
  · change face 2 (coneEdge x (face 2 s)) = face 2 (coneEdge x (face 1 s))
    simp only [coneEdge_faceTwo]
    erw [edgeFace_vertex (X := X) s, edgeFace_vertex (X := X) s]
    rfl

private def conedTriangle {X : TopCat.{u}} [SimplyConnectedSpace X] (x : X) (s : Simplex X 2) :
    C(TetrahedronBoundary, X) :=
  pasteBoundary (fun i => simplexEquiv X 2 (tetrahedronFaces x s i))
    (compatibleBoundary _ (fun i j h t => by
      have he := congrArg (fun s => simplexEquiv X 1 s t)
        (tetrahedronFaces_compatible x s i j h)
      simpa only [P202.SingularChains.simplexEquiv_face, ContinuousMap.comp_apply] using he))

private theorem conedTriangle_face {X : TopCat.{u}} [SimplyConnectedSpace X]
    (x : X) (s : Simplex X 2) (i : Fin 4) :
    (conedTriangle x s).comp (boundaryFace i) = simplexEquiv X 2 (tetrahedronFaces x s i) := by
  ext t
  change conedTriangle x s (boundaryFace i t) = _
  unfold conedTriangle
  exact pasteBoundary_face (Y := X) _ _ i t

private theorem conedTriangle_vertex {X : TopCat.{u}} [SimplyConnectedSpace X]
    (x : X) (s : Simplex X 2) : conedTriangle x s (simplexBoundaryVertex 2) = x := by
  have h : simplexBoundaryVertex 2 = boundaryFace (1 : Fin 4) (.single 0) := by
    apply Subtype.ext
    change _ = faceInclusion (1 : Fin 4) (.single 0)
    rw [P202.SingularChains.faceInclusion_vertex]
    rfl
  rw [h]
  have hface := congrArg (fun f : C(P202.Cellular.StandardSimplex 2, X) => f (.single 0))
    (conedTriangle_face x s 1)
  change conedTriangle x s (boundaryFace 1 (.single 0)) =
    simplexEquiv X 2 (coneEdge x (face 0 s)) (.single 0) at hface
  rw [hface]
  have he := congrArg (fun t => simplexEquiv X 1 t (.single 0))
    (coneEdge_faceTwo x (face 0 s))
  rw [P202.SingularChains.simplexEquiv_face, ContinuousMap.comp_apply,
    P202.SingularChains.faceInclusion_vertex, P202.HurewiczOne.simplexEquiv_path] at he
  change simplexEquiv X 2 (coneEdge x (face 0 s)) (.single 0) =
    (PathConnectedSpace.somePath x _) (Convexity.StdSimplex.homeomorphI (.single 0)) at he
  simpa using he


private abbrev ordinaryDegree {M : Type v} [AddCommGroup M] [Module ℤ M]
    (X : TopCat.{u}) (n : ℕ) := (ordinaryNonnegativeIso ℤ M X n).toLinearEquiv

private theorem ordinaryBoundary_apply {M : Type v} [AddCommGroup M] [Module ℤ M]
    (X : TopCat.{u}) (n : ℕ) (c : Chains M X (n+1)) :
    ordinaryDegree (M := M) X n ((ordinaryComplex ℤ M X).d (n+1 : ℕ) n
      ((ordinaryDegree (M := M) X (n+1)).symm c)) = boundary ℤ M X n c := by
  exact congrArg (fun f => f c) (P202.SingularChains.ordinary_boundary ℤ M X n)

private def twoBoundary (X : TopCat.{u}) : Chains ℤ X 2 →ₗ[ℤ] Chains ℤ X 1 :=
  boundary ℤ ℤ X 1

private abbrev TwoCycles (X : TopCat.{u}) := LinearMap.ker (twoBoundary X)

private abbrev H₂ (X : TopCat.{u}) := (ordinaryComplex ℤ ℤ X).homology 2

private theorem ordinaryCycle {X : TopCat.{u}} (c : TwoCycles X) :
    (ordinaryComplex ℤ ℤ X).d 2 (2-1)
      ((ordinaryDegree (M := ℤ) X 2).symm c.val) = 0 := by
  apply (ordinaryDegree (M := ℤ) X 1).injective
  rw [map_zero]
  exact (ordinaryBoundary_apply X 1 c.val).trans c.property

/-- The linear quotient map from singular cycles onto ordinary integral homology. -/
private def twoCycleClass (X : TopCat.{u}) : TwoCycles X →ₗ[ℤ] H₂ X :=
  let K := ordinaryComplex ℤ ℤ X
  let inc := ModuleCat.ofHom ((ordinaryDegree (M := ℤ) X 2).symm.toLinearMap.comp
    (twoBoundary X).ker.subtype)
  (K.homologyπ 2).hom.comp (K.liftCycles inc 1 ((ComplexShape.down ℤ).next_eq' (by simp))
    (by
      apply ModuleCat.hom_ext
      ext c
      exact ordinaryCycle c)).hom

private theorem twoCycleClass_eq (X : TopCat.{u}) (c : TwoCycles X) :
    twoCycleClass X c = classOf ℤ (ordinaryComplex ℤ ℤ X) 2
      ((ordinaryDegree (M := ℤ) X 2).symm c.val) (ordinaryCycle c) := by
  let K := ordinaryComplex ℤ ℤ X
  let inc := ModuleCat.ofHom ((ordinaryDegree (M := ℤ) X 2).symm.toLinearMap.comp
    (twoBoundary X).ker.subtype)
  change K.homologyπ 2 (K.liftCycles inc 1 ((ComplexShape.down ℤ).next_eq' (by simp)) _ c) =
    K.homologyπ 2 (K.cyclesMk _ 1 ((ComplexShape.down ℤ).next_eq' (by simp)) _)
  congr 1
  apply (ModuleCat.mono_iff_injective (K.iCycles 2)).mp inferInstance
  have hinc : inc ≫ K.d 2 1 = 0 := by
    apply ModuleCat.hom_ext
    ext c'
    exact ordinaryCycle c'
  have he := congrArg (fun f => f c) (K.liftCycles_i inc 1
    ((ComplexShape.down ℤ).next_eq' (by simp)) hinc)
  exact he.trans (K.i_cyclesMk _ _ _ _).symm

private theorem integralClassOf_congr (K : ChainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (z z' : K.X n) (hz : K.d n (n-1) z = 0) (hz' : K.d n (n-1) z' = 0)
    (h : z = z') : classOf ℤ K n z hz = classOf ℤ K n z' hz' := by
  subst z'
  rfl

private theorem twoCycleClass_surjective (X : TopCat.{u}) :
    Function.Surjective (twoCycleClass X) := by
  intro a
  let K := ordinaryComplex ℤ ℤ X
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 2)).mp inferInstance a
  have hzcyc : K.d 2 1 (K.iCycles 2 z) = 0 := congrArg
    (fun f : K.cycles 2 ⟶ K.X 1 => f z) (K.iCycles_d 2 1)
  let w := K.iCycles 2 z
  have hw : classOf ℤ K 2 w hzcyc = a :=
    (P202.MayerVietoris.classOf_iCycles (R := ℤ) K 2 z hzcyc).trans hz
  let e := ordinaryDegree (M := ℤ) X 2
  have hc : twoBoundary X (e w) = 0 :=
    (ordinaryBoundary_apply X 1 (e w)).symm.trans (by
      change ordinaryDegree (M := ℤ) X 1 (K.d 2 1 (e.symm (e w))) = 0
      rw [e.symm_apply_apply]
      exact (congrArg (ordinaryDegree (M := ℤ) X 1) hzcyc).trans (map_zero _))
  let c : TwoCycles X := ⟨e w, hc⟩
  refine ⟨c, (twoCycleClass_eq X c).trans ?_⟩
  have hcon := integralClassOf_congr K 2
    (e.symm (e w)) w (ordinaryCycle c) hzcyc (e.symm_apply_apply w)
  exact hcon.trans hw

private def faceChain (X : TopCat.{u}) (f : C(TetrahedronBoundary, X)) : Chains ℤ X 2 :=
  ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
    Finsupp.single ((simplexEquiv X 2).symm (f.comp (boundaryFace i))) 1

-- A homeomorphism transports the tetrahedron's orientation across universes.
private theorem transport_boundaryChain {X : TopCat.{u}} (e : TetrahedronBoundary ≃ₜ X) :
    (P202.Homology.DiskBridge.ordinaryTransport ℤ ℤ e).hom.f 2
      (orientedBoundaryZ ℤ (ULift.{u} ℤ) 2 (ULift.up 1)) =
    (ordinaryDegree (M := ℤ) X 2).symm
      (faceChain X ⟨e, e.continuous⟩) := by
  simp only [orientedBoundaryZ, orientedBoundary, map_sum, map_zsmul, faceChain]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg ((-1 : ℤ) ^ i.val • ·)
  exact P202.Homology.CellularDegrees.ordinaryTransport_simplexChainZ ℤ ℤ e 2
    (boundarySimplex i) 1

set_option maxHeartbeats 2000000 in
private theorem sphere_faceChain {X : TopCat.{u}} (f : C(TetrahedronBoundary, X))
    {e : TetrahedronBoundary ≃ₜ twoSphere.{u}}
    {orientation : ULift.{u} ℤ ≃ₗ[ℤ] homology ℤ (ULift.{u} ℤ) TetrahedronBoundary 2}
    (hori : orientation (ULift.up 1) =
      classOf ℤ (ordinaryComplex ℤ (ULift.{u} ℤ) TetrahedronBoundary) 2
        (orientedBoundaryZ ℤ (ULift.{u} ℤ) 2 (ULift.up 1))
        (orientedBoundaryZ_cycle ℤ (ULift.{u} ℤ) 2 (ULift.up 1))) :
    ∃ h : boundary ℤ ℤ X 1 (faceChain X f) = 0,
      (integralHomology 2).map (TopCat.ofHom (f.comp ⟨e.symm, e.symm.continuous⟩))
        (homologyMap (P202.Homology.DiskBridge.ordinaryTransport ℤ ℤ e).hom 2
          (orientation (ULift.up 1))) =
      twoCycleClass X ⟨faceChain X f, h⟩ := by
  let g := TopCat.ofHom (f.comp (⟨e.symm, e.symm.continuous⟩ : C(twoSphere.{u}, TetrahedronBoundary)))
  let T := P202.Homology.DiskBridge.ordinaryTransport ℤ ℤ e
  let G : ordinaryComplex ℤ ℤ twoSphere ⟶ ordinaryComplex ℤ ℤ X :=
    (ordinaryFunctor ℤ ℤ).map (show twoSphere ⟶ X from g)
  let F := T.hom ≫ G
  let c := orientedBoundaryZ ℤ (ULift.{u} ℤ) 2 (ULift.up 1)
  have hc : (ordinaryComplex ℤ (ULift.{u} ℤ) TetrahedronBoundary).d 2 1 c = 0 :=
    orientedBoundaryZ_cycle ℤ (ULift.{u} ℤ) 2 (ULift.up 1)
  have hFc : F.f 2 c = (ordinaryDegree (M := ℤ) X 2).symm (faceChain X f) := by
    change ((ordinaryFunctor ℤ ℤ).map g).f 2 (T.hom.f 2 c) = _
    rw [transport_boundaryChain]
    simp only [faceChain, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg ((-1 : ℤ) ^ i.val • ·)
    change ((ordinaryFunctor ℤ ℤ).map g).f (2 : ℕ)
      (P202Specs.CellularDegrees.simplexChainZ ℤ ℤ twoSphere 2 _ 1) =
        P202Specs.CellularDegrees.simplexChainZ ℤ ℤ X 2 _ 1
    rw [P202.Homology.CellularDegrees.simplexChainZ_map]
    apply congrArg (fun s => P202Specs.CellularDegrees.simplexChainZ ℤ ℤ X 2 s 1)
    apply (simplexEquiv X 2).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    ext t
    change f (e.symm (e (boundaryFace i t))) = f (boundaryFace i t)
    rw [e.symm_apply_apply]
  have hcyc : (ordinaryComplex ℤ ℤ X).d 2 1 (F.f 2 c) = 0 := by
    have he := congrArg (fun h => h c) (F.comm 2 1)
    simpa only [ModuleCat.comp_apply, hc, map_zero] using he
  have h : boundary ℤ ℤ X 1 (faceChain X f) = 0 := by
    rw [← ordinaryBoundary_apply]
    change ordinaryDegree (M := ℤ) X 1
      ((ordinaryComplex ℤ ℤ X).d 2 1 ((ordinaryDegree (M := ℤ) X 2).symm (faceChain X f))) = 0
    rw [← hFc, hcyc, map_zero]
  refine ⟨h, ?_⟩
  rw [twoCycleClass_eq, hori]
  change (homologyMap T.hom 2 ≫ homologyMap G 2) (classOf ℤ _ 2 c hc) = _
  have hcomp : homologyMap T.hom 2 ≫ homologyMap G 2 = homologyMap F 2 :=
    (homologyMap_comp T.hom G 2).symm
  rw [hcomp]
  exact (P202.Homology.CellularDegrees.homologyMap_classOf ℤ F 2 c hc hcyc).trans
    (integralClassOf_congr (ordinaryComplex ℤ ℤ X) 2
      (F.f 2 c) _ hcyc (ordinaryCycle ⟨faceChain X f, h⟩) hFc)


private def coneEdges {X : TopCat.{u}} [SimplyConnectedSpace X] (x : X) :
    Chains ℤ X 1 →ₗ[ℤ] Chains ℤ X 2 :=
  Finsupp.lmapDomain ℤ ℤ (coneEdge x)

private theorem conedTriangle_chain {X : TopCat.{u}} [SimplyConnectedSpace X]
    (x : X) (s : Simplex X 2) :
    faceChain X (conedTriangle x s) =
      Finsupp.single s 1 - coneEdges x (boundary ℤ ℤ X 1 (Finsupp.single s 1)) := by
  have hi (i : Fin 4) : (simplexEquiv X 2).symm
      ((conedTriangle x s).comp (boundaryFace i)) = tetrahedronFaces x s i := by
    rw [conedTriangle_face (X := X), Equiv.symm_apply_apply]
  rw [P202.SingularChains.boundary_single, faceChain]
  simp_rw [hi]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, tetrahedronFaces,
    Fin.cases_zero, Fin.cases_succ, map_sum, map_zsmul, coneEdges,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, sub_eq_add_neg]

private def imageOfSphere {X : TopCat.{u}} (x : X) (c : H₂ twoSphere.{u}) :
    Set (H₂ X) :=
  {a | ∃ f : BasedMap sphereBasepoint.{u} x,
    (integralHomology 2).map (TopCat.ofHom f.map) c = a}

private theorem sphere_image_contains_cycles {X : TopCat.{u}} [SimplyConnectedSpace X]
    (x : X) (o : ULift.{u} ℤ ≃ₗ[ℤ] homology ℤ (ULift.{u} ℤ) TetrahedronBoundary 2)
    (ho : o (ULift.up 1) =
      classOf ℤ (ordinaryComplex ℤ (ULift.{u} ℤ) TetrahedronBoundary) 2
        (orientedBoundaryZ ℤ (ULift.{u} ℤ) 2 (ULift.up 1))
        (orientedBoundaryZ_cycle ℤ (ULift.{u} ℤ) 2 (ULift.up 1))) :
    let c := homologyMap (P202.Homology.DiskBridge.ordinaryTransport ℤ ℤ
      tetrahedronToSphere.{u}).hom 2 (o (ULift.up 1))
    ∀ A : AddSubgroup (H₂ X), imageOfSphere x c ⊆ A → A = ⊤ := by
  intro c A hA
  choose hc he using fun s : Simplex X 2 => sphere_faceChain (conedTriangle x s)
    (e := tetrahedronToSphere.{u}) ho
  let coned (s : Simplex X 2) : TwoCycles X := ⟨faceChain X (conedTriangle x s), hc s⟩
  have hmem (s : Simplex X 2) : twoCycleClass X (coned s) ∈ A := by
    apply hA
    refine ⟨⟨(conedTriangle x s).comp
      ⟨tetrahedronToSphere.{u}.symm, tetrahedronToSphere.{u}.symm.continuous⟩, ?_⟩, he s⟩
    change conedTriangle x s (tetrahedronToSphere.{u}.symm sphereBasepoint.{u}) = x
    rw [← tetrahedronToSphere_vertex.{u}, Homeomorph.symm_apply_apply, conedTriangle_vertex]
  let L : Chains ℤ X 2 →ₗ[ℤ] TwoCycles X :=
    Finsupp.lsum ℤ (fun s => LinearMap.toSpanSingleton ℤ _ (coned s))
  have hL : (twoBoundary X).ker.subtype.comp L =
      LinearMap.id - (coneEdges x).comp (twoBoundary X) := by
    apply Finsupp.lhom_ext
    intro s m
    have hsingle : Finsupp.single s m = m • Finsupp.single s (1 : ℤ) := by
      simp [Finsupp.smul_single]
    rw [hsingle, map_smul, map_smul]
    apply congrArg (m • ·)
    have hsingleClass : L (Finsupp.single s 1) = coned s := by
      dsimp only [L]
      rw [Finsupp.lsum_single]
      exact one_smul ℤ (coned s)
    change (L (Finsupp.single s 1)).val = (Finsupp.single s 1 : Chains ℤ X 2) -
      coneEdges x (twoBoundary X (Finsupp.single s 1))
    rw [hsingleClass]
    exact conedTriangle_chain x s
  apply top_unique
  intro a _
  obtain ⟨z, rfl⟩ := twoCycleClass_surjective X a
  have hfix : L z.val = z := by
    apply Subtype.ext
    have h := LinearMap.congr_fun hL z.val
    change (L z.val).val = z.val - coneEdges x (twoBoundary X z.val) at h
    rw [show twoBoundary X z.val = 0 from z.property, map_zero, sub_zero] at h
    exact h
  rw [← hfix]
  simp only [L, Finsupp.lsum_apply, LinearMap.toSpanSingleton_apply, Finsupp.sum, map_sum, map_zsmul]
  exact A.sum_mem (fun s _ => A.zsmul_mem (hmem s) _)

open P202Specs.RelativeSingularChains (projection relativeMap relativeHomologyFunctor)
open P202Specs.GoodPairQuotient (quotientPair quotientPairMap quotientProjection)
open P202Specs.CellularDegrees (simplexChainZ)
open P202.Homology.CellularDegrees (simplexChainZ_map ordinaryTransport_simplexChainZ homologyMap_classOf)

private abbrev Triangle := P202.Cellular.StandardSimplex 2

private def triangleChain {X : TopCat.{u}} (f : C(Triangle, X)) : Chains ℤ X 2 :=
  Finsupp.single ((simplexEquiv X 2).symm f) 1

private def triangleDifference {X : TopCat.{u}} (x : X) (f : C(Triangle, X)) :
    Chains ℤ X 2 :=
  triangleChain f - triangleChain (ContinuousMap.const _ x)

private theorem triangleDifference_cycle {X : TopCat.{u}} (x : X) (f : C(Triangle, X))
    (hf : ∀ (i : Fin 3) t, f (faceInclusion i t) = x) :
    boundary ℤ ℤ X 1 (triangleDifference x f) = 0 := by
  have hface (i : Fin 3) :
      face i ((simplexEquiv X 2).symm f) =
        face i ((simplexEquiv X 2).symm (ContinuousMap.const _ x)) := by
    apply (simplexEquiv X 1).injective
    simp only [P202.SingularChains.simplexEquiv_face, Equiv.apply_symm_apply]
    ext t
    exact hf i t
  simp only [triangleDifference, triangleChain, map_sub, P202.SingularChains.boundary_single,
    hface, sub_self]

private abbrev triangleCycle {X : TopCat.{u}} (x : X) (f : C(Triangle, X))
    (hf : ∀ (i : Fin 3) t, f (faceInclusion i t) = x) : TwoCycles X :=
  ⟨triangleDifference x f, triangleDifference_cycle x f hf⟩

set_option maxHeartbeats 2000000 in
private theorem triangleCycle_comp {X Y : TopCat.{u}} (g : X ⟶ Y)
    (x : X) (f : C(Triangle, X)) (hf : ∀ (i : Fin 3) t, f (faceInclusion i t) = x) :
    (integralHomology 2).map g (twoCycleClass X (triangleCycle x f hf)) =
      twoCycleClass Y (triangleCycle (g x) (g.hom.comp f)
        (fun i t => congrArg g (hf i t))) := by
  let F : ordinaryComplex ℤ ℤ X ⟶ ordinaryComplex ℤ ℤ Y := (ordinaryFunctor ℤ ℤ).map g
  have he : F.f 2 ((ordinaryDegree (M := ℤ) X 2).symm (triangleDifference x f)) =
      (ordinaryDegree (M := ℤ) Y 2).symm (triangleDifference (g x) (g.hom.comp f)) := by
    change F.f 2 ((ordinaryDegree (M := ℤ) X 2).symm
        (triangleChain f - triangleChain (ContinuousMap.const _ x))) = _
    simp only [triangleDifference, map_sub]
    have hei (s : C(Triangle, X)) : F.f 2 ((ordinaryDegree (M := ℤ) X 2).symm (triangleChain s)) =
        (ordinaryDegree (M := ℤ) Y 2).symm (triangleChain (g.hom.comp s)) := by
      change ((ordinaryFunctor ℤ ℤ).map g).f (2 : ℕ)
        (simplexChainZ ℤ ℤ X 2 _ 1) = simplexChainZ ℤ ℤ Y 2 _ 1
      rw [simplexChainZ_map]
      congr 1
    exact congrArg₂ (· - ·) (hei f) (hei (ContinuousMap.const _ x))
  have hz := ordinaryCycle (triangleCycle x f hf)
  have hgz := ordinaryCycle (triangleCycle (g x) (g.hom.comp f)
    (fun i t => congrArg g (hf i t)))
  have h' : (ordinaryComplex ℤ ℤ Y).d 2 (2-1) (F.f 2
      ((ordinaryDegree (M := ℤ) X 2).symm (triangleDifference x f))) = 0 :=
    (congrArg ((ordinaryComplex ℤ ℤ Y).d 2 (2-1)) he).trans hgz
  have h₁ := congrArg (homologyMap F 2) (twoCycleClass_eq X (triangleCycle x f hf))
  exact h₁.trans ((homologyMap_classOf ℤ F 2 _ hz h').trans
    ((integralClassOf_congr (ordinaryComplex ℤ ℤ Y) 2 _ _ h' hgz he).trans
       (twoCycleClass_eq Y _).symm))

private def diskBoundaryPoint : P202.Cellular.Sphere 2 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

private def diskPoint : (diskPair 2).space :=
  P202.Cellular.boundaryInclusion 2 diskBoundaryPoint

private theorem diskPoint_mem : diskPoint ∈ (diskPair 2).subspace :=
  mem_sphere_zero_iff_norm.mp diskBoundaryPoint.property

private abbrev DiskQuotient := quotientPair (diskPair 2)

private def diskQuotientPoint : DiskQuotient.space := quotientProjection (diskPair 2) diskPoint

private theorem diskQuotientPoint_mem : diskQuotientPoint ∈ DiskQuotient.subspace :=
  ⟨diskPoint, diskPoint_mem, rfl⟩

private def triangleQuotient : simplexPair 2 ⟶ DiskQuotient :=
  (P202.SpheresDisks.diskSimplexPairIso 2).inv ≫ quotientPairMap (diskPair 2)

private theorem triangleQuotient_face (i : Fin 3) (t : P202.Cellular.StandardSimplex 1) :
    triangleQuotient.map (faceInclusion i t) = diskQuotientPoint := by
  change quotientProjection (diskPair 2)
    ((P202.SpheresDisks.diskSimplexPairIso 2).inv.map (faceInclusion i t)) =
      quotientProjection (diskPair 2) diskPoint
  apply Quotient.sound
  exact Or.inr ⟨(P202.SpheresDisks.diskSimplexPairIso 2).inv.mapsTo
    (show faceInclusion i t ∈ (simplexPair 2).subspace from (boundaryFace i t).property),
    diskPoint_mem⟩

private def diskQuotientToSphere : DiskQuotient.space ≃ₜ twoSphere.{u} :=
  let e := P202.Homology.CellularDegrees.Geometry.diskQuotientSphereHomeomorph 2 diskBoundaryPoint
  (e.trans (moveSpherePoint (e diskQuotientPoint)
      sphereBasepoint.{u}.down)).trans Homeomorph.ulift.symm

@[simp] private theorem diskQuotientToSphere_point :
    diskQuotientToSphere.{u} diskQuotientPoint = sphereBasepoint.{u} :=
  ULift.ext (moveSpherePoint_apply _ _)

private def sphereTriangle : C(Triangle, twoSphere.{u}) :=
  (⟨diskQuotientToSphere, diskQuotientToSphere.continuous⟩ : C(DiskQuotient.space, twoSphere.{u})).comp
    triangleQuotient.map.hom

private theorem sphereTriangle_face (i : Fin 3) (t : P202.Cellular.StandardSimplex 1) :
    sphereTriangle.{u} (faceInclusion i t) = sphereBasepoint.{u} := by
  change diskQuotientToSphere (triangleQuotient.map (faceInclusion i t)) = _
  rw [triangleQuotient_face, diskQuotientToSphere_point]

private abbrev diskQuotientGenerator (m : ULift.{u} ℤ) :
    (ordinaryComplex ℤ (ULift.{u} ℤ) DiskQuotient.space).X 2 :=
  simplexChainZ ℤ (ULift.{u} ℤ) DiskQuotient.space 2
    ((simplexEquiv _ 2).symm triangleQuotient.map.hom) m -
  simplexChainZ ℤ (ULift.{u} ℤ) DiskQuotient.space 2
    ((simplexEquiv _ 2).symm (ContinuousMap.const _ diskQuotientPoint)) m

private theorem diskQuotientGenerator_cycle (m : ULift.{u} ℤ) :
    (ordinaryComplex ℤ (ULift.{u} ℤ) DiskQuotient.space).d 2 1 (diskQuotientGenerator m) = 0 := by
  apply (ordinaryDegree (M := ULift.{u} ℤ) DiskQuotient.space 1).injective
  rw [map_zero]
  let c := Finsupp.single ((simplexEquiv _ 2).symm triangleQuotient.map.hom) m
  let d := Finsupp.single ((simplexEquiv DiskQuotient.space 2).symm
    (ContinuousMap.const _ diskQuotientPoint)) m
  have hcd : diskQuotientGenerator m =
      (ordinaryDegree (M := ULift.{u} ℤ) DiskQuotient.space 2).symm (c - d) := by
    rw [map_sub]
    rfl
  rw [hcd]
  erw [ordinaryBoundary_apply DiskQuotient.space 1 (c - d), map_sub]
  dsimp only [c, d]
  rw [P202.SingularChains.boundary_single, P202.SingularChains.boundary_single]
  have he (i : Fin 3) :
      face i ((simplexEquiv _ 2).symm triangleQuotient.map.hom) =
        face i ((simplexEquiv _ 2).symm (ContinuousMap.const _ diskQuotientPoint)) := by
    apply (simplexEquiv DiskQuotient.space 1).injective
    simp only [P202.SingularChains.simplexEquiv_face, Equiv.apply_symm_apply]
    ext t
    exact triangleQuotient_face i t
  simp only [he, sub_self]

private theorem diskQuotientGenerator_project (m : ULift.{u} ℤ) :
    (projection (ordinaryFunctor ℤ (ULift.{u} ℤ)) DiskQuotient).f 2 (diskQuotientGenerator m) =
      (relativeMap (ordinaryFunctor ℤ (ULift.{u} ℤ)) triangleQuotient).f 2
        (relativeAffineChain ℤ (ULift.{u} ℤ) 2 m) := by
  let Q := DiskQuotient
  let K := ordinaryFunctor ℤ (ULift.{u} ℤ)
  let p := projection K Q
  let k := relativeMap K triangleQuotient
  let base := simplexChainZ ℤ (ULift.{u} ℤ) (simplexPair 2).space 2 (affineSimplex 2) m
  have himg : (K.map triangleQuotient.map).f 2 base =
      simplexChainZ ℤ (ULift.{u} ℤ) Q.space 2 ((simplexEquiv _ 2).symm triangleQuotient.map.hom) m := by
    change (K.map triangleQuotient.map).f (2 : ℕ) base = _
    rw [simplexChainZ_map]
    apply congrArg (fun s => simplexChainZ ℤ (ULift.{u} ℤ) Q.space 2 s m)
    apply (simplexEquiv Q.space 2).injective
    erw [P202.SingularChains.simplexEquiv_postcomp]
  let c := simplexChainZ ℤ (ULift.{u} ℤ) Q.sub 2
    ((simplexEquiv _ 2).symm (ContinuousMap.const _ ⟨diskQuotientPoint, diskQuotientPoint_mem⟩)) m
  have hconst : (K.map Q.inclusion).f 2 c =
      simplexChainZ ℤ (ULift.{u} ℤ) Q.space 2
        ((simplexEquiv _ 2).symm (ContinuousMap.const _ diskQuotientPoint)) m := by
    change (K.map Q.inclusion).f (2 : ℕ) c = _
    rw [simplexChainZ_map]
    apply congrArg (fun s => simplexChainZ ℤ (ULift.{u} ℤ) Q.space 2 s m)
    apply (simplexEquiv Q.space 2).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    ext
    rfl
  have hkill : p.f 2 ((K.map Q.inclusion).f 2 c) = 0 := by
    have hz : K.map Q.inclusion ≫ p = 0 := cokernel.condition _
    have hf := congrArg (fun f => f.f (2 : ℤ) c) hz
    simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply, HomologicalComplex.zero_f,
      ModuleCat.hom_zero, LinearMap.zero_apply] using hf
  change p.f 2 (_ - _) = k.f 2 ((projection K (simplexPair 2)).f 2 base)
  rw [map_sub, ← hconst, hkill, sub_zero, ← himg]
  have hcomm := congrArg (fun f => f.f (2 : ℤ) base)
    (P202Specs.RelativeSingularChains.projection_map K triangleQuotient)
  exact hcomm.symm

set_option maxHeartbeats 2400000 in
private theorem sphereTriangle_orientation :
    ∃ o : ℤ ≃ₗ[ℤ] H₂ twoSphere.{u},
      o 1 = twoCycleClass twoSphere (triangleCycle sphereBasepoint sphereTriangle sphereTriangle_face) := by
  let M := ULift.{u} ℤ
  let K := ordinaryFunctor ℤ M
  let Q := DiskQuotient
  let p := projection K Q
  let k := relativeMap K triangleQuotient
  have : Nonempty Q.sub := ⟨⟨diskQuotientPoint, diskQuotientPoint_mem⟩⟩
  have : Subsingleton Q.sub := by
    constructor
    rintro ⟨x, a, ha, rfl⟩ ⟨y, b, hb, rfl⟩
    exact Subtype.ext (Quotient.sound (Or.inr ⟨ha, hb⟩))
  have : IsIso (homologyMap p 2) :=
    P202.Homology.CellularDegrees.ConnectingBridge.singletonSubspace_projection_isIso ℤ M Q 2 (by decide)
  have : IsIso (homologyMap k 2) := by
    have h := P202.Homology.CellularDegrees.CoefficientAction.goodPairQuotient_relative
      ℤ M (P202.Homology.CellularDegrees.Geometry.diskGoodPairData 2 diskBoundaryPoint) 2
    let F := relativeHomologyFunctor ℤ M 2
    change IsIso (F.map ((P202.SpheresDisks.diskSimplexPairIso 2).inv ≫ quotientPairMap (diskPair 2)))
    rw [F.map_comp]
    have : IsIso (F.map (quotientPairMap (diskPair 2))) := h
    infer_instance
  obtain ⟨hg, g, hgen⟩ := P202.SpheresDisks.simplexGenerator ℤ M 2
  let q := diskQuotientToSphere.{u}
  let T := P202.Homology.DiskBridge.ordinaryTransport ℤ ℤ q
  let e := (asIso (homologyMap k 2)).toLinearEquiv.trans
    (asIso (homologyMap p 2)).toLinearEquiv.symm
  let E : ℤ ≃ₗ[ℤ] H₂ twoSphere.{u} :=
    ULift.moduleEquiv.symm.trans
      (g.symm.trans (e.trans ((HomologicalComplex.homologyFunctor _ _ 2).mapIso T).toLinearEquiv))
  refine ⟨E, ?_⟩
  have hgen' : g.symm (ULift.up 1) =
      classOf ℤ _ 2 (relativeAffineChain ℤ M 2 (ULift.up 1)) (hg (ULift.up 1)) :=
    g.symm_apply_eq.mpr (hgen (ULift.up 1)).symm
  let z := diskQuotientGenerator (ULift.up 1 : M)
  have hz := diskQuotientGenerator_cycle (ULift.up 1 : M)
  have he : e (g.symm (ULift.up 1)) = classOf ℤ (K.obj Q.space) 2 z hz := by
    apply (asIso (homologyMap p 2)).toLinearEquiv.injective
    change (asIso (homologyMap p 2)).toLinearEquiv
      ((asIso (homologyMap p 2)).toLinearEquiv.symm (homologyMap k 2 (g.symm (ULift.up 1)))) =
      homologyMap p 2 (classOf ℤ (K.obj Q.space) 2 z hz)
    rw [LinearEquiv.apply_symm_apply, hgen']
    have hz' : (P202Specs.RelativeSingularChains.ordinary ℤ M Q).d 2 1 (p.f 2 z) = 0 :=
      (congrArg (fun f => f z) (p.comm 2 1)).trans
        ((congrArg (p.f 1) hz).trans (map_zero _))
    have hh : k.f 2 (relativeAffineChain ℤ M 2 (ULift.up 1)) = p.f 2 z :=
      (diskQuotientGenerator_project (ULift.up 1)).symm
    have hh' : (P202Specs.RelativeSingularChains.ordinary ℤ M Q).d 2 1
        (k.f 2 (relativeAffineChain ℤ M 2 (ULift.up 1))) = 0 := (congrArg _ hh).trans hz'
    exact (homologyMap_classOf ℤ k 2 _ (hg (ULift.up 1)) hh').trans
      ((integralClassOf_congr (P202Specs.RelativeSingularChains.ordinary ℤ M Q) 2 _ _ hh' hz' hh).trans
        (homologyMap_classOf ℤ p 2 z hz hz').symm)
  change homologyMap T.hom 2 (e (g.symm (ULift.up 1))) = _
  rw [he, twoCycleClass_eq]
  let f := triangleCycle sphereBasepoint sphereTriangle sphereTriangle_face
  have hT : T.hom.f 2 z = (ordinaryDegree (M := ℤ) twoSphere 2).symm f.val := by
    change T.hom.f 2 (_ - _) = (ordinaryDegree (M := ℤ) twoSphere 2).symm (_ - _)
    rw [map_sub, map_sub]
    apply congrArg₂ (· - ·)
    · exact ordinaryTransport_simplexChainZ ℤ ℤ q 2
        ((simplexEquiv _ 2).symm triangleQuotient.map.hom) 1
    · have hw := ordinaryTransport_simplexChainZ ℤ ℤ q 2
        ((simplexEquiv _ 2).symm (ContinuousMap.const _ diskQuotientPoint)) 1
      apply hw.trans
      apply congrArg (fun s => simplexChainZ ℤ ℤ twoSphere 2 s 1)
      apply (simplexEquiv twoSphere 2).injective
      apply ContinuousMap.ext
      intro t
      simp only [P202.Homology.DiskBridge.simplexTransport, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact diskQuotientToSphere_point
  have hf := ordinaryCycle f
  have hTz : (ordinaryComplex ℤ ℤ twoSphere).d 2 (2-1) (T.hom.f 2 z) = 0 :=
    (congrArg _ hT).trans hf
  exact (homologyMap_classOf ℤ T.hom 2 z hz hTz).trans
    (integralClassOf_congr (ordinaryComplex ℤ ℤ twoSphere) 2 _ _ hTz hf hT)

private theorem simplexVertex_in_face :
    simplexBoundaryVertex 2 = boundaryFace (1 : Fin 4) (.single 0) := by
  apply Subtype.ext
  change _ = faceInclusion (1 : Fin 4) (.single 0)
  rw [P202.SingularChains.faceInclusion_vertex]
  rfl

private theorem tetrahedron_glue_triangles {X : TopCat.{u}} (x : X)
    (o : ULift.{u} ℤ ≃ₗ[ℤ] homology ℤ (ULift.{u} ℤ) TetrahedronBoundary 2)
    (ho : o (ULift.up 1) =
      classOf ℤ (ordinaryComplex ℤ (ULift.{u} ℤ) TetrahedronBoundary) 2
        (orientedBoundaryZ ℤ (ULift.{u} ℤ) 2 (ULift.up 1))
        (orientedBoundaryZ_cycle ℤ (ULift.{u} ℤ) 2 (ULift.up 1)))
    (tri : Fin 4 → C(Triangle, X))
    (ht : ∀ (i : Fin 4) (j : Fin 3) t, tri i (faceInclusion j t) = x) :
    let c := homologyMap (P202.Homology.DiskBridge.ordinaryTransport ℤ ℤ
      tetrahedronToSphere.{u}).hom 2 (o (ULift.up 1))
    (∑ i : Fin 4, (-1 : ℤ)^i.val • twoCycleClass X (triangleCycle x (tri i) (ht i)))
      ∈ imageOfSphere x c := by
  intro c
  have hcomp := compatibleBoundary tri (fun i j _ t =>
    (ht j.succ i t).trans (ht i.castSucc j t).symm)
  let T := pasteBoundary tri hcomp
  obtain ⟨hc, hT⟩ := sphere_faceChain T (e := tetrahedronToSphere.{u}) ho
  refine ⟨⟨T.comp ⟨tetrahedronToSphere.{u}.symm, tetrahedronToSphere.{u}.symm.continuous⟩, ?_⟩, ?_⟩
  · change T (tetrahedronToSphere.{u}.symm sphereBasepoint.{u}) = x
    rw [← tetrahedronToSphere_vertex.{u}, Homeomorph.symm_apply_apply, simplexVertex_in_face]
    change pasteBoundary tri hcomp (boundaryFace 1 (.single 0)) = x
    rw [pasteBoundary_face]
    have hv : Convexity.StdSimplex.single 0 =
        faceInclusion (2 : Fin 3) (.single 0) := by
      rw [P202.SingularChains.faceInclusion_vertex]
      rfl
    rw [hv]
    exact ht 1 2 (.single 0)
  · refine hT.trans ?_
    let z (i : Fin 4) : TwoCycles X :=
      (-1 : ℤ)^i.val • triangleCycle x (tri i) (ht i)
    have hsum : (⟨faceChain X T, hc⟩ : TwoCycles X) = ∑ i, z i := by
      apply Subtype.ext
      have hi (i : Fin 4) : T.comp (boundaryFace i) = tri i := by
        ext t
        exact pasteBoundary_face tri hcomp i t
      change faceChain X T = (∑ i, z i).val
      rw [← (twoBoundary X).ker.subtype_apply, map_sum]
      simp only [faceChain, hi, z, triangleCycle, triangleDifference, triangleChain,
        Fin.sum_univ_four, Submodule.subtype_apply, Submodule.coe_smul]
      norm_num
      abel
    refine (congrArg (twoCycleClass X) hsum).trans ?_
    exact (map_sum (twoCycleClass X) z Finset.univ).trans
      (Finset.sum_congr rfl fun i _ => map_zsmul (twoCycleClass X) _ _)

private theorem generators_equal_or_neg {A : Type u} [AddCommGroup A] [Module ℤ A]
    (e₁ e₂ : ℤ ≃ₗ[ℤ] A) : e₂ 1 = e₁ 1 ∨ e₂ 1 = -(e₁ 1) := by
  let g := e₂.trans e₁.symm
  have hg (n : ℤ) : g n = n * g 1 := by
    nth_rw 1 [← mul_one n]
    exact g.map_smul n 1
  have hprod : g.symm 1 * g 1 = 1 := (hg _).symm.trans (g.apply_symm_apply 1)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans hprod) with h | h
  · exact Or.inl (e₁.symm.injective (by simpa [g] using h))
  · exact Or.inr (e₁.symm.injective (by simpa [g] using h))

private theorem imageOfSphere_subgroup {X : TopCat.{u}} (x : X)
    (o : ULift.{u} ℤ ≃ₗ[ℤ] homology ℤ (ULift.{u} ℤ) TetrahedronBoundary 2)
    (ho : o (ULift.up 1) =
      classOf ℤ (ordinaryComplex ℤ (ULift.{u} ℤ) TetrahedronBoundary) 2
        (orientedBoundaryZ ℤ (ULift.{u} ℤ) 2 (ULift.up 1))
        (orientedBoundaryZ_cycle ℤ (ULift.{u} ℤ) 2 (ULift.up 1))) :
    let c := homologyMap (P202.Homology.DiskBridge.ordinaryTransport ℤ ℤ
      tetrahedronToSphere.{u}).hom 2 (o (ULift.up 1))
    ∃ A : AddSubgroup (H₂ X), (A : Set (H₂ X)) = imageOfSphere x c := by
  intro c
  let T := P202.Homology.DiskBridge.ordinaryTransport ℤ ℤ tetrahedronToSphere.{u}
  let orient : ℤ ≃ₗ[ℤ] H₂ twoSphere.{u} :=
    ULift.moduleEquiv.symm.trans (o.trans ((HomologicalComplex.homologyFunctor _ _ 2).mapIso T).toLinearEquiv)
  obtain ⟨orient', horient'⟩ := sphereTriangle_orientation.{u}
  have horient : orient 1 = c := rfl
  let C := imageOfSphere x c
  have hglue (tri : Fin 4 → C(Triangle, X))
      (ht : ∀ (i : Fin 4) (j : Fin 3) t, tri i (faceInclusion j t) = x) :
      (∑ i : Fin 4, (-1 : ℤ)^i.val • twoCycleClass X (triangleCycle x (tri i) (ht i))) ∈ C :=
    tetrahedron_glue_triangles x o ho tri ht
  let value (f : C(Triangle, X)) (hf : ∀ (i : Fin 3) t, f (faceInclusion i t) = x) :=
    twoCycleClass X (triangleCycle x f hf)
  let p : C(Triangle, X) := ContinuousMap.const _ x
  have hp : ∀ (i : Fin 3) t, p (faceInclusion i t) = x := fun _ _ => rfl
  have hz : value p hp = 0 := by
    have h : triangleCycle x p hp = 0 := Subtype.ext (sub_self _)
    exact (congrArg (twoCycleClass X) h).trans (map_zero _)
  let q (f : BasedMap sphereBasepoint.{u} x) := f.map.comp sphereTriangle
  have hq (f : BasedMap sphereBasepoint.{u} x) (i : Fin 3) (t : P202.Cellular.StandardSimplex 1) :
      q f (faceInclusion i t) = x :=
    (congrArg f.map (sphereTriangle_face i t)).trans f.point
  have hq' (f : BasedMap sphereBasepoint.{u} x) :
      value (q f) (hq f) = (integralHomology 2).map (TopCat.ofHom f.map) (orient' 1) := by
    rw [horient', triangleCycle_comp]
    have h : (TopCat.ofHom f.map) sphereBasepoint = x := f.point
    exact congrArg (twoCycleClass X) (Subtype.ext
      (congrArg (fun y => triangleDifference y (q f)) h.symm))
  have hadd (f g : C(Triangle, X))
      (hf : ∀ (i : Fin 3) t, f (faceInclusion i t) = x)
      (hg : ∀ (i : Fin 3) t, g (faceInclusion i t) = x) :
      value f hf + value g hg ∈ C ∧ -(value f hf + value g hg) ∈ C := by
    let positiveFaces : Fin 4 → C(Triangle, X) := ![f, p, g, p]
    let negativeFaces : Fin 4 → C(Triangle, X) := ![p, f, p, g]
    have positiveFaceBoundary : ∀ (i : Fin 4) (j : Fin 3) t, positiveFaces i (faceInclusion j t) = x := by
      intro i j t
      fin_cases i
      · exact hf j t
      · exact hp j t
      · exact hg j t
      · exact hp j t
    have negativeFaceBoundary : ∀ (i : Fin 4) (j : Fin 3) t, negativeFaces i (faceInclusion j t) = x := by
      intro i j t
      fin_cases i
      · exact hp j t
      · exact hf j t
      · exact hp j t
      · exact hg j t
    constructor
    · have hc := hglue positiveFaces positiveFaceBoundary
      change (∑ i : Fin 4, (-1 : ℤ)^i.val • value (positiveFaces i) (positiveFaceBoundary i)) ∈ C at hc
      simpa [Fin.sum_univ_four, positiveFaces, hz] using hc
    · have hc := hglue negativeFaces negativeFaceBoundary
      change (∑ i : Fin 4, (-1 : ℤ)^i.val • value (negativeFaces i) (negativeFaceBoundary i)) ∈ C at hc
      have he : -(value f hf + value g hg) = -value f hf + -value g hg := by abel
      rw [he]
      simpa [Fin.sum_univ_four, negativeFaces, hz] using hc
  have hzero : (0 : H₂ X) ∈ C := by simpa [hz] using (hadd p p hp hp).1
  have hor : orient' 1 = c ∨ orient' 1 = -c :=
    horient ▸ generators_equal_or_neg orient orient'
  have hsigned {a : H₂ X} (f : BasedMap sphereBasepoint.{u} x)
      (h : (integralHomology 2).map (TopCat.ofHom f.map) c = a) :
      (orient' 1 = c → value (q f) (hq f) = a) ∧
      (orient' 1 = -c → value (q f) (hq f) = -a) := by
    constructor <;> intro he <;> rw [hq', he]
    · exact h
    · rw [map_neg, h]
  refine ⟨{ carrier := C, add_mem' := ?_, zero_mem' := hzero, neg_mem' := ?_ }, rfl⟩
  · rintro a b ⟨f, hf⟩ ⟨g, hg⟩
    have hs := hadd (q f) (q g) (hq f) (hq g)
    rcases hor with h | h
    · simpa [(hsigned f hf).1 h, (hsigned g hg).1 h] using hs.1
    · have he : -(value (q f) (hq f) + value (q g) (hq g)) = a + b := by
        rw [(hsigned f hf).2 h, (hsigned g hg).2 h]
        abel
      exact he ▸ hs.2
  · rintro a ⟨f, hf⟩
    have hs := hadd (q f) p (hq f) hp
    rcases hor with h | h
    · simpa [hz, (hsigned f hf).1 h] using hs.2
    · simpa [hz, (hsigned f hf).2 h] using hs.1

/-- Every integral degree-two homology class on a simply connected CW complex
is represented by a based map from the actual two-sphere. -/
theorem sphereRepresentatives : SphereHurewiczSpec.sphereRepresentatives.{u} := by
  obtain ⟨o, ho⟩ := tetrahedron_orientation.{u}
  let T := P202.Homology.DiskBridge.ordinaryTransport ℤ ℤ tetrahedronToSphere.{u}
  let orient : ℤ ≃ₗ[ℤ] H₂ twoSphere.{u} :=
    ULift.moduleEquiv.symm.trans (o.trans ((HomologicalComplex.homologyFunctor _ _ 2).mapIso T).toLinearEquiv)
  refine ⟨orient, ?_⟩
  intro X _ _ x a
  obtain ⟨A, hA⟩ := imageOfSphere_subgroup x o ho
  have ha : A = ⊤ := sphere_image_contains_cycles x o ho A hA.symm.subset
  have h : a ∈ (A : Set (H₂ X)) := by simp [ha]
  rw [hA] at h
  exact h

end KTheoryFoundations.Topology
