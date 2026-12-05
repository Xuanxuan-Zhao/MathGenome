import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.SingularSimplexLifts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringLifting

open CategoryTheory Opposite Convexity
open scoped Simplicial unitInterval
open P202Specs.SingularChains (Simplex simplexEquiv face)
open P202Specs.Topology (Covering)

noncomputable section

namespace Top03.SingularSimplexLifts

universe u v u' v'

variable {E : TopCat.{u}} {X : TopCat.{v}} {E' : TopCat.{u'}} {X' : TopCat.{v'}}
  {n m : ℕ}

@[simp] theorem segmentPoint_zero (x y : StandardSimplex n) : segmentPoint x y 0 = x := by
  simp [segmentPoint]

@[simp] theorem segmentPoint_one (x y : StandardSimplex n) : segmentPoint x y 1 = y := by
  simp [segmentPoint]

@[simp] theorem segmentPoint_self (x : StandardSimplex n) (t : unitInterval) :
    segmentPoint x x t = x := by
  simp [segmentPoint]

@[simp] theorem edge_zero (s : Simplex X n) (i j : Fin (n + 1)) :
    edge s i j 0 = vertex s i := by
  change simplexEquiv X n s (segmentPoint (.single i) (.single j) 0) = vertex s i
  rw [segmentPoint_zero]
  rfl

@[simp] theorem edge_one (s : Simplex X n) (i j : Fin (n + 1)) :
    edge s i j 1 = vertex s j := by
  change simplexEquiv X n s (segmentPoint (.single i) (.single j) 1) = vertex s j
  rw [segmentPoint_one]
  rfl

@[simp] theorem edge_self (s : Simplex X n) (i : Fin (n + 1)) (t : unitInterval) :
    edge s i i t = vertex s i := by
  change simplexEquiv X n s (segmentPoint (.single i) (.single i) t) = vertex s i
  rw [segmentPoint_self]
  rfl

/-- The affine edge as a path with its endpoints specified. -/
def edgePath (s : Simplex X n) (i j : Fin (n + 1)) : Path (vertex s i) (vertex s j) where
  toContinuousMap := edge s i j
  source' := edge_zero s i j
  target' := edge_one s i j

theorem simplexEquiv_restrict (φ : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex X n) :
    simplexEquiv X m (restrict φ s) =
      (simplexEquiv X n s).comp (SimplexCategory.toTop₀.map φ).hom := by
  ext x
  rfl

@[simp] theorem vertex_restrict (φ : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex X n) (i : Fin (m + 1)) :
    vertex (restrict φ s) i = vertex s (φ.toOrderHom i) := by
  unfold vertex
  rw [simplexEquiv_restrict]
  change simplexEquiv X n s ((StdSimplex.single i).map φ.toOrderHom) = _
  rw [StdSimplex.map_single]

@[simp] theorem restrict_δ (i : Fin (n + 2)) (s : Simplex X (n + 1)) :
    restrict (SimplexCategory.δ i) s = face i s :=
  rfl

@[simp] theorem vertex_postcompose (b : C(X, X')) (s : Simplex X n) (i : Fin (n + 1)) :
    vertex (postcompose b s) i = b (vertex s i) := by
  simp [vertex, postcompose]

theorem postcompose_eq_sSetMap {Y : TopCat.{v}} (b : X ⟶ Y) (s : Simplex X n) :
    postcompose b.hom s = (TopCat.toSSet.map b).app (op ⦋n⦌) s := by
  apply (simplexEquiv Y n).injective
  rw [postcompose, Equiv.apply_symm_apply]
  ext x
  rfl

/-- The homotopy from the constant map at vertex zero to the identity simplex. -/
private def contraction (n : ℕ) : C(StandardSimplex n × unitInterval, StandardSimplex n) :=
  ⟨fun (x, t) => segmentPoint (StdSimplex.single 0) x t, by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
    refine continuous_pi fun i => ?_
    simp only [Function.comp_apply, segmentPoint, StdSimplex.weights_convexCombPair,
      unitInterval.coe_symm_eq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    fun_prop⟩

private theorem pathLift_eq (p : E → X) (hp : Covering p) (a : C(unitInterval, X))
    (L M : C(unitInterval, E)) (hL : ∀ t, p (L t) = a t) (hM : ∀ t, p (M t) = a t)
    (h₀ : L 0 = M 0) : L = M := by
  obtain ⟨K, -, hK⟩ := P202.Topology.pathLifting E X p hp a (L 0) (hL 0)
  exact (hK L ⟨hL, rfl⟩).trans (hK M ⟨hM, h₀.symm⟩).symm

theorem existsUniqueLift (p : E → X) (hp : Covering p) {n : ℕ} (s : Simplex X n)
    (e : E) (he : p e = vertex s 0) :
    ∃! lift : Simplex E n, IsLift p s lift ∧ vertex lift 0 = e := by
  let F := (simplexEquiv X n s).comp (contraction n)
  let h : C(StandardSimplex n, E) := ContinuousMap.const _ e
  have hh (x : StandardSimplex n) : p (h x) = F (x, 0) := by
    simpa [h, F, contraction, vertex] using he
  obtain ⟨L, ⟨hL, hL₀⟩, -⟩ :=
    P202.Topology.homotopyLifting E X (StandardSimplex n) p hp F h hh
  let endSlice : C(StandardSimplex n, StandardSimplex n × unitInterval) :=
    ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩
  let lift := (simplexEquiv E n).symm (L.comp endSlice)
  have hlift : IsLift p s lift := by
    intro x
    simpa [lift, endSlice, F, contraction] using hL (x, 1)
  have hlift₀ : vertex lift 0 = e := by
    let vertexSlice : C(unitInterval, StandardSimplex n × unitInterval) :=
      ⟨fun t => (StdSimplex.single 0, t), continuous_const.prodMk continuous_id⟩
    have hconst (t : unitInterval) : p ((L.comp vertexSlice) t) = vertex s 0 := by
      simpa [vertexSlice, F, contraction, vertex] using hL (StdSimplex.single 0, t)
    have hfixed := P202.Topology.constantLift E X p hp (vertex s 0)
      (L.comp vertexSlice) hconst 1
    simpa [vertex, lift, endSlice, vertexSlice, h] using
      hfixed.trans (hL₀ (StdSimplex.single 0))
  refine ⟨lift, ⟨hlift, hlift₀⟩, ?_⟩
  intro other ⟨hother, hother₀⟩
  apply (simplexEquiv E n).injective
  ext x
  let radialPath : C(unitInterval, StandardSimplex n) :=
    ⟨segmentPoint (StdSimplex.single 0) x, StdSimplex.continuous_convexCombPair _ _⟩
  have hstart : (simplexEquiv E n other).comp radialPath 0 =
      (simplexEquiv E n lift).comp radialPath 0 := by
    change simplexEquiv E n other (segmentPoint (.single 0) x 0) =
      simplexEquiv E n lift (segmentPoint (.single 0) x 0)
    rw [segmentPoint_zero]
    exact hother₀.trans hlift₀.symm
  have hagree := pathLift_eq p hp ((simplexEquiv X n s).comp radialPath)
    ((simplexEquiv E n other).comp radialPath) ((simplexEquiv E n lift).comp radialPath)
    (fun t => hother (radialPath t)) (fun t => hlift (radialPath t)) hstart
  have hend := DFunLike.congr_fun hagree 1
  change simplexEquiv E n other (segmentPoint (.single 0) x 1) =
    simplexEquiv E n lift (segmentPoint (.single 0) x 1) at hend
  simpa using hend

theorem initialLift_bijective (p : E → X) (hp : Covering p) {n : ℕ} (s : Simplex X n) :
    Function.Bijective (initialLift p s) := by
  constructor
  · intro a b hab
    have hv : vertex a.val 0 = vertex b.val 0 := congrArg Subtype.val hab
    obtain ⟨lift, -, huniq⟩ := existsUniqueLift p hp s (vertex b.val 0)
      (initialLift p s b).property
    exact Subtype.ext ((huniq a.val ⟨a.property, hv⟩).trans
      (huniq b.val ⟨b.property, rfl⟩).symm)
  · intro e
    obtain ⟨lift, hlift, -⟩ := existsUniqueLift p hp s e.val e.property
    exact ⟨⟨lift, hlift.1⟩, Subtype.ext hlift.2⟩

/-- The bijection between simplex lifts and points over the first vertex.
Its inverse selects the unique lift starting at the specified point. -/
def initialLiftEquiv (p : E → X) (hp : Covering p) (s : Simplex X n) :
    Lifts p s ≃ Fiber p (vertex s 0) :=
  Equiv.ofBijective (initialLift p s) (initialLift_bijective p hp s)

@[simp] theorem initialLiftEquiv_apply (p : E → X) (hp : Covering p) (s : Simplex X n)
    (lift : Lifts p s) : initialLiftEquiv p hp s lift = initialLift p s lift :=
  rfl

theorem edgeLift_endpoint (p : E → X) (hp : Covering p) {n : ℕ} (s : Simplex X n)
    (lift : Lifts p s) (j : Fin (n + 1)) (L : C(unitInterval, E))
    (hL : ∀ t, p (L t) = edge s 0 j t) (hL₀ : L 0 = vertex lift.val 0) :
    L 1 = vertex lift.val j := by
  have h := pathLift_eq p hp (edge s 0 j) L (edge lift.val 0 j) hL
    (fun t => lift.property (segmentPoint (StdSimplex.single 0) (StdSimplex.single j) t))
    (by simpa using hL₀)
  simpa using DFunLike.congr_fun h 1

theorem identityEdge_lift (p : E → X) (hp : Covering p) {n : ℕ} (s : Simplex X n)
    (e : E) (_he : p e = vertex s 0) (L : C(unitInterval, E))
    (hL : ∀ t, p (L t) = edge s 0 0 t) (hL₀ : L 0 = e) (t : unitInterval) :
    L t = e :=
  (P202.Topology.constantLift E X p hp (vertex s 0) L (by simpa using hL) t).trans hL₀

theorem restrictLift_iff (p : E → X) (hp : Covering p) {n m : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (s : Simplex X n) (lift : Lifts p s) (L : C(unitInterval, E))
    (hL : ∀ t, p (L t) = edge s 0 (φ.toOrderHom 0) t) (hL₀ : L 0 = vertex lift.val 0)
    (r : Simplex E m) :
    (IsLift p (restrict φ s) r ∧ vertex r 0 = L 1) ↔ r = restrict φ lift.val := by
  have hrestrict : IsLift p (restrict φ s) (restrict φ lift.val) := by
    intro x
    rw [simplexEquiv_restrict, simplexEquiv_restrict]
    exact lift.property ((SimplexCategory.toTop₀.map φ).hom x)
  have hvertex : vertex (restrict φ lift.val) 0 = L 1 := by
    rw [vertex_restrict]
    exact (edgeLift_endpoint p hp s lift _ L hL hL₀).symm
  refine ⟨fun hr => ?_, fun hr => hr.symm ▸ ⟨hrestrict, hvertex⟩⟩
  have he : p (L 1) = vertex (restrict φ s) 0 := by
    rw [← hvertex]
    exact hrestrict (StdSimplex.single 0)
  obtain ⟨chosen, -, huniq⟩ := existsUniqueLift p hp (restrict φ s) (L 1) he
  exact (huniq r hr).trans (huniq _ ⟨hrestrict, hvertex⟩).symm

theorem initialLift_natural (p : E → X) (p' : E' → X') (a : C(E, E')) (b : C(X, X'))
    (h : ∀ e, p' (a e) = b (p e)) {n : ℕ} (s : Simplex X n) (lift : Lifts p s) :
    initialLift p' (postcompose b s) (mapLifts p p' a b h s lift) =
      mapInitialFiber p p' a b h s (initialLift p s lift) := by
  apply Subtype.ext
  exact vertex_postcompose a lift.val 0

theorem initialLiftEquiv_symm_natural (p : E → X) (hp : Covering p)
    (p' : E' → X') (hp' : Covering p') (a : C(E, E')) (b : C(X, X'))
    (h : ∀ e, p' (a e) = b (p e)) (s : Simplex X n) (e : Fiber p (vertex s 0)) :
    mapLifts p p' a b h s ((initialLiftEquiv p hp s).symm e) =
      (initialLiftEquiv p' hp' (postcompose b s)).symm (mapInitialFiber p p' a b h s e) := by
  apply (initialLiftEquiv p' hp' (postcompose b s)).injective
  rw [Equiv.apply_symm_apply, initialLiftEquiv_apply, initialLift_natural,
    ← initialLiftEquiv_apply p hp, Equiv.apply_symm_apply]

end Top03.SingularSimplexLifts
