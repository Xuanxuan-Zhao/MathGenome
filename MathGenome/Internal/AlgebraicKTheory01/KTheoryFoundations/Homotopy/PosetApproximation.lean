import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.PosetApproximation
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Monotone.MonovaryOrder
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation

/-! Ordered simplicial models of weak realizations of abstract complexes. -/

open CategoryTheory Opposite Convexity
open P202.Cellular P202.Cellular.AbstractSimplicialComplex P202.Topology.DiskBoundaryFilling
open scoped Simplicial Topology unitInterval

universe u

noncomputable section

namespace KTheoryFoundations.Topology

open private Barycentric Positive realizationChart realizationChart_naturality
  realizationChart_continuous_iff interiorRealizationEquiv standardSimplex_boundary_range
  realizationDiskHomeomorph realizationDiskHomeomorph_positive
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

namespace PosetRealization

abbrev orderComplex := @PosetApproximationSpec.orderComplex
abbrev coordinates := @PosetApproximationSpec.coordinates

open private singularCoordinates from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.PosetApproximation

theorem coordinates_chart {P : Type u} [PartialOrder P]
    {n : SimplexCategory} (x : (nerve P).obj (op n)) (t : Barycentric n) :
    coordinates P (realizationChart (X := nerve P) x t) = t.map x.obj := by
  let Z := TopCat.of (StdSimplex ℝ P)
  let g := singularCoordinates P
  let f := (sSetTopAdj.homEquiv (nerve P) Z).symm g
  have h : (sSetTopAdj.homEquiv (nerve P) Z) f = g := Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit] at h
  have hx := congrArg (fun a : nerve P ⟶ TopCat.toSSet.obj Z =>
    (show SimplexCategory.toTop.obj n ⟶ Z from (a.app (op n) x).down) (ULift.up t)) h
  change f ((show SimplexCategory.toTop.obj n ⟶ realization.obj (nerve P) from
    ((sSetTopAdj.unit.app (nerve P)).app (op n) x).down) (ULift.up t)) = _ at hx
  rw [sSetTopAdj_unit_app_app_down] at hx
  exact hx

private theorem support_positive_map {P : Type u} {n : SimplexCategory}
    (f : Fin (n.len + 1) → P) {t : Barycentric n} (ht : Positive t) :
    ((t.map f).weights.support : Set P) = Set.range f := by
  classical
  have ht' : t.weights.support = Finset.univ :=
    Finset.eq_univ_of_forall fun i => Finsupp.mem_support_iff.mpr (ht i).ne'
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg t.nonneg, ht',
    Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- The barycentric weights determine a point of the realized nerve.
The positive normal form recovers its strictly increasing flag from its support. -/
theorem coordinates_injective (P : Type u) [PartialOrder P] :
    Function.Injective (coordinates P) := by
  classical
  intro p q heq
  obtain ⟨⟨n, x, t, ht⟩, rfl⟩ := (interiorRealizationEquiv (nerve P)).surjective p
  obtain ⟨⟨m, y, s, hs⟩, rfl⟩ := (interiorRealizationEquiv (nerve P)).surjective q
  change coordinates P (realizationChart x.val t) =
    coordinates P (realizationChart y.val s) at heq
  rw [coordinates_chart, coordinates_chart] at heq
  have hx := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x.val).mp x.property
  have hy := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono y.val).mp y.property
  have hrx := support_positive_map (n := ⦋n⦌) x.val.obj ht
  have hry := support_positive_map (n := ⦋m⦌) y.val.obj hs
  have hr : Set.range x.val.obj = Set.range y.val.obj := by rw [← hrx, heq, hry]
  have hfin : Finset.univ.image x.val.obj = Finset.univ.image y.val.obj := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hr
  have hdim : n = m := by
    have h := congrArg Finset.card hfin
    rw [Finset.card_image_of_injective _ hx.injective,
      Finset.card_image_of_injective _ hy.injective] at h
    simpa using h
  subst m
  have he : x.val = y.val :=
    CategoryTheory.nerve.ext_of_isThin (n := op ⦋n⦌)
      ((StrictMono.range_inj_of_wellFoundedLT hx hy).mp hr)
  have ht_eq : t = s := by
    rw [← he] at heq
    apply StdSimplex.ext
    ext i
    have hi := congrArg (fun p : StdSimplex ℝ P => p.weights (x.val.obj i)) heq
    simpa only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hx.injective] using hi
  change realizationChart x.val t = realizationChart y.val s
  rw [he, ht_eq]

/-- The support of a coordinate vector in the realized nerve is a chain. -/
theorem coordinates_support_chain {P : Type u} [PartialOrder P]
    (z : realization.obj (nerve P)) :
    ∀ x ∈ (coordinates P z).weights.support, ∀ y ∈ (coordinates P z).weights.support,
      x ≤ y ∨ y ≤ x := by
  obtain ⟨⟨n, k, t, ht⟩, rfl⟩ := (interiorRealizationEquiv (nerve P)).surjective z
  change ∀ x ∈ (coordinates P (realizationChart k.val t)).weights.support,
    ∀ y ∈ (coordinates P (realizationChart k.val t)).weights.support, x ≤ y ∨ y ≤ x
  rw [coordinates_chart]
  have h := support_positive_map (n := ⦋n⦌) k.val.obj ht
  intro x hx y hy
  obtain ⟨i, rfl⟩ := h ▸ (show x ∈ (↑(t.map k.val.obj).weights.support : Set P) from hx)
  obtain ⟨j, rfl⟩ := h ▸ (show y ∈ (↑(t.map k.val.obj).weights.support : Set P) from hy)
  exact (le_total i j).imp (fun h => leOfHom (k.val.map (homOfLE h)))
    (fun h => leOfHom (k.val.map (homOfLE h)))



/-- The set of vertices of a flag, with repetitions removed. -/
private def flagVertices {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (x : (nerve P).obj (op n)) : Finset P := by
  classical
  exact Finset.univ.image x.obj

private theorem mem_flagVertices {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (x : (nerve P).obj (op n)) (v : P) : v ∈ flagVertices x ↔ v ∈ Set.range x.obj := by
  classical
  simp [flagVertices]

private theorem flagVertices_nonempty {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (x : (nerve P).obj (op n)) : (flagVertices x).Nonempty :=
  ⟨x.obj 0, (mem_flagVertices _ _).mpr ⟨0, rfl⟩⟩

private theorem flagVertices_chain {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (x : (nerve P).obj (op n)) :
    ∀ v ∈ flagVertices x, ∀ w ∈ flagVertices x, v ≤ w ∨ w ≤ v := by
  intro v hv w hw
  obtain ⟨i, rfl⟩ := (mem_flagVertices x v).mp hv
  obtain ⟨j, rfl⟩ := (mem_flagVertices x w).mp hw
  exact (le_total i j).imp (fun h => leOfHom (x.map (homOfLE h)))
    (fun h => leOfHom (x.map (homOfLE h)))

private theorem support_pushforward_subset {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (x : (nerve P).obj (op n)) (t : Barycentric n) :
    (t.map x.obj).weights.support ⊆ flagVertices x := by
  classical
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg t.nonneg]
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact (mem_flagVertices x _).mpr ⟨i, rfl⟩

/-- The simplicial set of weakly increasing vertex lists contained in a face. -/
private def orderedComplex {P : Type u} [PartialOrder P] (K : AbstractSimplicialComplex P) :
    (nerve P).Subcomplex where
  obj n := {x | flagVertices (n := n.unop) x ∈ K.simplices}
  map f x hx := by
    apply K.face hx _ (flagVertices_nonempty _)
    intro v hv
    obtain ⟨j, hj⟩ := (mem_flagVertices _ _).mp hv
    exact (mem_flagVertices _ _).mpr ⟨f.unop.toOrderHom j, hj⟩

private def orderedCoordinates {P : Type u} [PartialOrder P] (K : AbstractSimplicialComplex P) :
    realization.obj (orderedComplex K) → K.Realization := fun z =>
  ⟨coordinates P (realization.map (orderedComplex K).ι z), by
    obtain ⟨n, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (orderedComplex K) z
    change (coordinates P (realization.map (orderedComplex K).ι (realizationChart x t))).weights.support
      ∈ K.simplices
    rw [realizationChart_naturality, coordinates_chart]
    exact K.face x.property (support_pushforward_subset _ _) (StdSimplex.support_weights_nonempty _)⟩

private theorem orderedCoordinates_chart {P : Type u} [PartialOrder P]
    (K : AbstractSimplicialComplex P) {n : SimplexCategory}
    (x : (orderedComplex K).obj (op n)) (t : Barycentric n) :
    (orderedCoordinates K (realizationChart (X := orderedComplex K) x t)).val =
      t.map x.val.obj := by
  change coordinates P (realization.map (orderedComplex K).ι (realizationChart x t)) = _
  rw [realizationChart_naturality, coordinates_chart]
  rfl

private theorem orderedCoordinates_continuous {P : Type u} [PartialOrder P]
    (K : AbstractSimplicialComplex P) : Continuous (orderedCoordinates K) := by
  rw [realizationChart_continuous_iff]
  intro n x
  let s : K.Simplex := ⟨flagVertices x.val, x.property⟩
  let v (i : Fin (n.len + 1)) : s.val :=
    ⟨x.val.obj i, (mem_flagVertices _ _).mpr ⟨i, rfl⟩⟩
  have h : orderedCoordinates K ∘ realizationChart x =
      K.simplexChart s ∘ StdSimplex.map v := by
    funext t
    apply Subtype.ext
    change (orderedCoordinates K (realizationChart x t)).val =
      (t.map v).map Subtype.val
    rw [orderedCoordinates_chart, StdSimplex.map_map]
  rw [h]
  exact (P202.Topology.continuous_simplexChart K s).comp (StdSimplex.continuous_map ℝ v)

private theorem orderedCoordinates_injective {P : Type u} [PartialOrder P]
    (K : AbstractSimplicialComplex P) : Function.Injective (orderedCoordinates K) :=
  fun _ _ h => (realizationSubcomplexClosedEmbedding (orderedComplex K)).injective
    (coordinates_injective P (congrArg Subtype.val h))

private theorem le_of_linearExtension_le {P : Type u} [PartialOrder P] {a b : P}
    (hab : toLinearExtension a ≤ toLinearExtension b) (hc : a ≤ b ∨ b ≤ a) : a ≤ b := by
  rcases hc with h | h
  · exact h
  · have he := le_antisymm hab (toLinearExtension.monotone h)
    exact (show a = b from he).le

/-- Enumerating the vertices of a face gives a continuous lift of its chart. -/
private theorem exists_orderedChart {P : Type u} [PartialOrder P] (K : AbstractSimplicialComplex P)
    (s : K.Simplex) (hs : ∀ v ∈ s.val, ∀ w ∈ s.val, v ≤ w ∨ w ≤ v) :
    ∃ c : C(K.GeometricSimplex s, realization.obj (orderedComplex K)),
      orderedCoordinates K ∘ c = K.simplexChart s := by
  classical
  let o : LinearOrder s.val :=
    LinearOrder.lift' (fun v : s.val => toLinearExtension v.val) Subtype.val_injective
  let d := s.val.card - 1
  have hd : Fintype.card s.val = d + 1 := by
    rw [Fintype.card_coe]
    have := (K.nonempty s.val s.property).card_pos
    dsimp [d]
    omega
  let e : @OrderIso (Fin (d + 1)) s.val inferInstance o.toLE :=
    @Fintype.orderIsoFinOfCardEq s.val o inferInstance _ hd
  let j : Fin (d + 1) ≃ s.val := RelIso.toEquiv e
  let v (i : Fin (d + 1)) : P := (j i).val
  have hv : Monotone v := fun i k hij =>
    le_of_linearExtension_le (@OrderIso.monotone _ _ _ o.toPreorder e i k hij) (hs _ (j i).property _ (j k).property)
  let x : (nerve P).obj (op ⦋d⦌) := hv.functor
  have hx : flagVertices x = s.val := by
    ext a
    rw [mem_flagVertices]
    change a ∈ Set.range v ↔ a ∈ s.val
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (j i).property, fun ha =>
      ⟨j.symm ⟨a, ha⟩, congrArg Subtype.val (j.apply_symm_apply ⟨a, ha⟩)⟩⟩
  let y : (orderedComplex K).obj (op ⦋d⦌) := ⟨x, by
    change flagVertices x ∈ K.simplices
    rw [hx]
    exact s.property⟩
  refine ⟨(realizationChart y).comp ⟨StdSimplex.map j.symm, StdSimplex.continuous_map ℝ _⟩, ?_⟩
  funext t
  apply Subtype.ext
  change (orderedCoordinates K (realizationChart y (t.map j.symm))).val = t.map Subtype.val
  rw [orderedCoordinates_chart, StdSimplex.map_map]
  congr 1
  funext a
  exact congrArg Subtype.val (j.apply_symm_apply a)

private def orderedHomeomorph {P : Type u} [PartialOrder P] (K : AbstractSimplicialComplex P)
    (hK : ∀ s : K.Simplex, ∀ v ∈ s.val, ∀ w ∈ s.val, v ≤ w ∨ w ≤ v) :
    realization.obj (orderedComplex K) ≃ₜ K.Realization := by
  classical
  let c (s : K.Simplex) := (exists_orderedChart K s (hK s)).choose
  have hc (s : K.Simplex) := (exists_orderedChart K s (hK s)).choose_spec
  have hsurj : Function.Surjective (orderedCoordinates K) := by
    intro p
    let s : K.Simplex := ⟨p.val.weights.support, p.property⟩
    obtain ⟨t, ht⟩ := (P202.Topology.mem_simplexChart_iff_support_subset K s p).mpr
      (Finset.Subset.refl _)
    exact ⟨c s t, (congrFun (hc s) t).trans ht⟩
  let e := Equiv.ofBijective (orderedCoordinates K) ⟨orderedCoordinates_injective K, hsurj⟩
  refine ⟨e, orderedCoordinates_continuous K, ?_⟩
  rw [P202.Topology.realization_continuous_iff]
  intro s
  have he : e.symm ∘ K.simplexChart s = c s := by
    funext t
    apply e.injective
    change e (e.symm (K.simplexChart s t)) = orderedCoordinates K (c s t)
    rw [e.apply_symm_apply]
    exact (congrFun (hc s) t).symm
  change Continuous (e.symm ∘ K.simplexChart s)
  rw [he]
  exact (c s).continuous


private def fullFlagsIso (P : Type u) [PartialOrder P] :
    nerve P ≅ (orderedComplex (orderComplex P) : SSet.{u}) where
  hom :=
    { app := fun n => ↾fun x => ⟨x, flagVertices_nonempty (n := n.unop) x,
        flagVertices_chain (n := n.unop) x⟩
      naturality := by intros; rfl }
  inv := (orderedComplex (orderComplex P)).ι
  hom_inv_id := by ext n x; rfl
  inv_hom_id := by ext n x; rfl

/-- The actual realization of a poset nerve is the weak realization of its order complex. -/
def orderComplexHomeomorph (P : Type u) [PartialOrder P] :
    realization.obj (nerve P) ≃ₜ (orderComplex P).Realization :=
  (TopCat.homeoOfIso (realization.mapIso (fullFlagsIso P))).trans
    (orderedHomeomorph (orderComplex P) (fun s => s.property.2))

/-- On each simplex, the comparison pushes the weights forward along the flag. -/
theorem orderComplexHomeomorph_chart {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (x : (nerve P).obj (op n)) (t : Barycentric n) :
    (orderComplexHomeomorph P (PosetApproximationSpec.chart x t)).val = t.map x.obj := by
  change (orderedCoordinates (orderComplex P)
    (realization.map (fullFlagsIso P).hom (realizationChart x t))).val = _
  rw [realizationChart_naturality, orderedCoordinates_chart]
  rfl

theorem exists_orderComplexHomeomorph : PosetApproximationSpec.exists_orderComplexHomeomorph.{u} :=
  fun P _ => ⟨orderComplexHomeomorph P, fun _ => orderComplexHomeomorph_chart⟩


private def boundaryComplex (n : ℕ) :
    AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))) where
  simplices := {s | s.Nonempty ∧ ∃ i : Fin (n + 1), ULift.up i ∉ s}
  nonempty _ h := h.1
  face hs hts ht := ⟨ht, by
    obtain ⟨i, hi⟩ := hs.2
    exact ⟨i, fun h => hi (hts h)⟩⟩

private theorem boundaryComplex_finite (n : ℕ) : (boundaryComplex.{u} n).IsFinite :=
  Set.toFinite _

private def simplexBoundary (n : ℕ) := {t : Barycentric ⦋n⦌ // ¬ Positive t}

private instance (n : ℕ) : TopologicalSpace (simplexBoundary n) :=
  inferInstanceAs (TopologicalSpace {t : Barycentric ⦋n⦌ // ¬ Positive t})

private instance (n : ℕ) : T2Space (simplexBoundary n) :=
  letI : T2Space (Barycentric ⦋n⦌) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  inferInstanceAs (T2Space {t : Barycentric ⦋n⦌ // ¬ Positive t})

private def sphereSimplexBoundary (n : ℕ) : UnitSphere n ≃ₜ simplexBoundary n := by
  let e := realizationDiskHomeomorph n
  have hs : UnitSphere n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (mem_sphere_zero_iff_norm.mp hx).le
  let j : UnitSphere n → P202.Cellular.Disk n := Set.inclusion hs
  have hj : _root_.Topology.IsEmbedding j := _root_.Topology.IsEmbedding.inclusion hs
  have hr : Set.range (e ∘ j) = {t | ¬ Positive t} := by
    ext t
    constructor
    · rintro ⟨p, rfl⟩
      change ¬ Positive (e (j p))
      rw [realizationDiskHomeomorph_positive]
      exact not_lt_of_ge (mem_sphere_zero_iff_norm.mp p.property).ge
    · intro ht
      obtain ⟨p, rfl⟩ := e.surjective t
      have h : ¬ ‖p.val‖ < 1 := fun h => ht ((realizationDiskHomeomorph_positive n p).mpr h)
      have hnorm : ‖p.val‖ = 1 := le_antisymm
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using p.property) (not_lt.mp h)
      exact ⟨⟨p.val, mem_sphere_zero_iff_norm.mpr hnorm⟩, rfl⟩
  exact (e.isEmbedding.comp hj).toHomeomorph.trans (Homeomorph.setCongr hr)

private def boundaryComplexHomeomorph (n : ℕ) :
    (boundaryComplex.{u} n).Realization ≃ₜ simplexBoundary n := by
  classical
  let K := boundaryComplex.{u} n
  let down : ULift.{u} (Fin (n + 1)) → Fin (n + 1) := ULift.down
  let up : Fin (n + 1) → ULift.{u} (Fin (n + 1)) := ULift.up
  have hdown (p : StdSimplex ℝ (ULift.{u} (Fin (n + 1)))) (i : Fin (n + 1)) :
      (p.map down).weights i = p.weights (up i) := by
    rw [StdSimplex.weights_map]
    exact Finsupp.mapDomain_apply_of_injective ULift.down_injective _ (up i)
  have hup (p : Barycentric ⦋n⦌) (i : Fin (n + 1)) :
      (p.map up).weights (up i) = p.weights i := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective ULift.up_injective]
  let c : K.Realization → simplexBoundary n := fun p => ⟨p.val.map down, by
    obtain ⟨i, hi⟩ := p.property.2
    intro h
    have hp := h i
    rw [hdown, Finsupp.notMem_support_iff.mp hi] at hp
    exact (lt_irrefl _ hp)⟩
  let e : K.Realization ≃ simplexBoundary n :=
    { toFun := c
      invFun := fun t => ⟨t.val.map up, (t.val.map up).support_weights_nonempty, by
        obtain ⟨i, hi⟩ := not_forall.mp t.property
        refine ⟨i, Finsupp.notMem_support_iff.mpr ?_⟩
        rw [hup]
        exact le_antisymm (not_lt.mp hi) (t.val.nonneg i)⟩
      left_inv := by
        intro p
        apply Subtype.ext
        change (p.val.map down).map up = p.val
        rw [StdSimplex.map_map]
        exact StdSimplex.map_id _
      right_inv := by
        intro t
        apply Subtype.ext
        change (t.val.map up).map down = t.val
        rw [StdSimplex.map_map]
        exact StdSimplex.map_id _ }
  letI : CompactSpace K.Realization := ⟨P202.Topology.finiteRealization_compact K
    (boundaryComplex_finite n)⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := e)
  change Continuous c
  exact ((StdSimplex.continuous_map ℝ down).comp
    (P202.Topology.continuous_realization_coordinates K)).subtype_mk _

private def sphereBoundaryComplex (n : ℕ) : UnitSphere n ≃ₜ (boundaryComplex.{u} n).Realization :=
  (sphereSimplexBoundary n).trans (boundaryComplexHomeomorph n).symm


/-- Order active vertices by the approximating image, breaking ties by a well-order. -/
private def vertexKey {V P : Type u} [PartialOrder P] {K : AbstractSimplicialComplex V}
    (g : SimplicialMap K (orderComplex P)) (v : V) : WithBot (LinearExtension P) := by
  classical
  exact if h : {v} ∈ K.simplices then ↑(toLinearExtension (g.vertex ⟨v, h⟩)) else ⊥

private theorem vertexKey_active {V P : Type u} [PartialOrder P]
    {K : AbstractSimplicialComplex V} (g : SimplicialMap K (orderComplex P))
    (v : K.Vertex) : vertexKey g v.val = ↑(toLinearExtension (g.vertex v)) := by
  simp [vertexKey, v.property]

private def flagVertex {V : Type u} [PartialOrder V] {K : AbstractSimplicialComplex V}
    {n : SimplexCategory} (x : (orderedComplex K).obj (op n)) (i : Fin (n.len + 1)) :
    K.Vertex :=
  ⟨x.val.obj i, vertex_mem_of_mem x.property ((mem_flagVertices _ _).mpr ⟨i, rfl⟩)⟩

private theorem flagVertex_mem {V : Type u} [PartialOrder V] {K : AbstractSimplicialComplex V}
    {n : SimplexCategory} (x : (orderedComplex K).obj (op n)) (i : Fin (n.len + 1)) :
    flagVertex x i ∈ K.simplexVertices ⟨flagVertices x.val, x.property⟩ := by
  classical
  apply Finset.mem_map.mpr
  refine ⟨⟨x.val.obj i, (mem_flagVertices _ _).mpr ⟨i, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩

private def orderedSimplicialMap {V P : Type u} [LinearOrder V] [PartialOrder P]
    {K : AbstractSimplicialComplex V} (g : SimplicialMap K (orderComplex P))
    (hg : Monotone (vertexKey g)) : (orderedComplex K : SSet.{u}) ⟶ nerve P where
  app n := ↾fun (x : (orderedComplex K).obj n) =>
    (show Monotone (fun i : Fin (n.unop.len + 1) => g.vertex (flagVertex (n := n.unop) x i)) from by
      classical
      intro i j hij
      have hh := hg (leOfHom (x.val.map (homOfLE hij)))
      change vertexKey g (flagVertex (n := n.unop) x i).val ≤
        vertexKey g (flagVertex (n := n.unop) x j).val at hh
      rw [vertexKey_active, vertexKey_active] at hh
      apply le_of_linearExtension_le (WithBot.coe_le_coe.mp hh)
      have hs := (g.map_simplex ⟨flagVertices x.val, x.property⟩).2
      exact hs _ (Finset.mem_image_of_mem _ (flagVertex_mem (n := n.unop) x i))
        _ (Finset.mem_image_of_mem _ (flagVertex_mem (n := n.unop) x j))).functor
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply CategoryTheory.nerve.ext_of_isThin (n := n)
    funext i
    rfl

private theorem orderedSimplicialMap_realization {V P : Type u} [LinearOrder V] [PartialOrder P]
    {K : AbstractSimplicialComplex V} (g : SimplicialMap K (orderComplex P))
    (hg : Monotone (vertexKey g)) (z : realization.obj (orderedComplex K)) :
    orderComplexHomeomorph P (realization.map (orderedSimplicialMap g hg) z) =
      g.realization (orderedCoordinates K z) := by
  classical
  obtain ⟨n, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (orderedComplex K) z
  change orderComplexHomeomorph P
    (realization.map (orderedSimplicialMap g hg) (realizationChart x t)) = _
  rw [realizationChart_naturality]
  apply Subtype.ext
  change (orderComplexHomeomorph P (PosetApproximationSpec.chart
    ((orderedSimplicialMap g hg).app (op n) x) t)).val =
      (K.activeCoordinates (orderedCoordinates K (realizationChart x t))).map g.vertex
  rw [orderComplexHomeomorph_chart]
  let s : K.Simplex := ⟨flagVertices x.val, x.property⟩
  let v (i : Fin (n.len + 1)) : s.val :=
    ⟨x.val.obj i, (mem_flagVertices _ _).mpr ⟨i, rfl⟩⟩
  have h : orderedCoordinates K (realizationChart x t) = K.simplexChart s (t.map v) := by
    apply Subtype.ext
    change (orderedCoordinates K (realizationChart x t)).val = (t.map v).map Subtype.val
    rw [orderedCoordinates_chart, StdSimplex.map_map]
  rw [h, P202.Topology.activeCoordinates_simplexChart, StdSimplex.map_map, StdSimplex.map_map]
  rfl

/-- A sphere map into the realization of any poset nerve admits a simplicial
approximation after choosing a simplicial model of the sphere. -/
theorem sphere_simplicial_approximation :
    PosetApproximationSpec.sphere_simplicial_approximation.{u} := by
  intro P _ n b
  let K := boundaryComplex.{u} (n + 2)
  let D := sphereBoundaryComplex.{u} (n + 2)
  let E := orderComplexHomeomorph P
  let f : C(K.Realization, (orderComplex P).Realization) :=
    ⟨fun x => E (b (D.symm x)), E.continuous.comp (b.continuous.comp D.symm.continuous)⟩
  obtain ⟨N, hN⟩ := P202.Topology.finiteSourceSimplicialApproximation K (orderComplex P)
    (boundaryComplex_finite (n + 2)) f
  obtain ⟨g, h, H, _, h₀, h₁⟩ := hN N le_rfl
  let J := K.Subdivision N
  obtain ⟨o, hkey, _⟩ := (monovary_iff_exists_monotone (f := vertexKey g)
    (g := fun _ => (0 : ℕ))).mp (fun _ _ hh => (lt_irrefl _ hh).elim)
  let := o
  let Q := orderedHomeomorph J (fun _ v _ w _ => le_total v w)
  let a := orderedSimplicialMap g hkey
  let e := D.trans (h.symm.trans Q.symm)
  refine ⟨orderedComplex J, e, a, ⟨{
    toFun := fun p => E.symm (H (h.symm (D p.2), p.1))
    continuous_toFun := E.symm.continuous.comp (H.continuous.comp
      ((h.symm.continuous.comp (D.continuous.comp continuous_snd)).prodMk continuous_fst))
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    rw [h₀]
    change E.symm (E (b (D.symm (h (h.symm (D x)))))) = b x
    rw [h.apply_symm_apply, D.symm_apply_apply, E.symm_apply_apply]
  · intro x
    rw [h₁]
    change E.symm (g.realization (h.symm (D x))) = realization.map a (e x)
    apply E.injective
    rw [E.apply_symm_apply]
    change _ = orderComplexHomeomorph P (realization.map (orderedSimplicialMap g hkey)
      (Q.symm (h.symm (D x))))
    rw [orderedSimplicialMap_realization]
    exact congrArg g.realization (Q.apply_symm_apply _).symm

end PosetRealization

/-- The actual simplicial boundary of a standard simplex realizes to
the Euclidean sphere in the corresponding disk dimension. -/
def realizedBoundaryHomeomorph (n : ℕ) :
    UnitSphere n ≃ₜ realization.obj (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) := by
  let A : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let ι := SimplexCategory.toTopHomeo ⦋n⦌ ∘ realization.map A.ι
  have hι : _root_.Topology.IsEmbedding ι :=
    (SimplexCategory.toTopHomeo ⦋n⦌).isEmbedding.comp
      (realizationSubcomplexClosedEmbedding A).isEmbedding
  have hr : Set.range ι = {t | ¬ Positive t} := standardSimplex_boundary_range n
  exact (PosetRealization.sphereSimplexBoundary n).trans
    ((Homeomorph.setCongr hr.symm).trans hι.toHomeomorph.symm)

theorem exists_realizedBoundaryHomeomorph :
    PosetApproximationSpec.exists_realizedBoundaryHomeomorph.{u} :=
  fun n => ⟨realizedBoundaryHomeomorph n⟩

end KTheoryFoundations.Topology
