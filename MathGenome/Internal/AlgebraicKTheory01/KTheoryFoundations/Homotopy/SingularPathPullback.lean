import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.AnodyneBaseChange
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanHomotopyPullback
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.PathPullbackProjection
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Topology.Homotopy.Contractible
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.SingularPathPullback

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Opposite
open scoped Simplicial unitInterval

universe u v

namespace KTheoryFoundations.Homotopy.SingularPathPullback

open TopologyModelSpec (HomotopyFiber IsWeakEquivalence fiberProjection vertex piZeroMap)

abbrev endingPaths := @SingularPathPullbackSpec.endingPaths
abbrev endingPathsStart := @SingularPathPullbackSpec.endingPathsStart
abbrev endingPathsMap := @SingularPathPullbackSpec.endingPathsMap
abbrev singularPathPullback := @SingularPathPullbackSpec.singularPathPullback
abbrev comparison := @SingularPathPullbackSpec.comparison
abbrev map := @SingularPathPullbackSpec.map
abbrev vertexMap := @SingularPathPullbackSpec.vertexMap

open SingularPathPullbackSpec (adjointMap pointProjection pathProjection realizedPath constPath)

theorem comparison_naturality : SingularPathPullbackSpec.comparisonNaturality.{u} := by
  intro A A' Z Z' f g a z h b
  have h₁ : map a z h b ≫ pointProjection g (z b) = pointProjection f b ≫ a :=
    pullback.lift_fst _ _ _
  have h₂ : map a z h b ≫ pathProjection g (z b) =
      pathProjection f b ≫ TopCat.toSSet.map (endingPathsMap z b) :=
    pullback.lift_snd _ _ _
  have hp : SSet.toTop.map (map a z h b) ≫ SSet.toTop.map (pointProjection g (z b)) =
      SSet.toTop.map (pointProjection f b) ≫ SSet.toTop.map a := by
    rw [← Functor.map_comp, ← Functor.map_comp, h₁]
  have hγ : SSet.toTop.map (map a z h b) ≫ realizedPath g (z b) =
      realizedPath f b ≫ endingPathsMap z b := by
    have hn := sSetTopAdj.counit.naturality (endingPathsMap z b)
    change SSet.toTop.map (TopCat.toSSet.map (endingPathsMap z b)) ≫
      sSetTopAdj.counit.app (endingPaths (z b)) =
      sSetTopAdj.counit.app (endingPaths b) ≫ endingPathsMap z b at hn
    rw [realizedPath, ← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc, hn,
      realizedPath, Category.assoc]
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact Prod.ext (ConcreteCategory.congr_hom hp x)
    (congrArg Subtype.val (ConcreteCategory.congr_hom hγ x))

theorem comparison_vertex : SingularPathPullbackSpec.comparisonVertex.{u} := by
  intro A Z f b v h
  have h₁ : vertexMap f b v h ≫ pointProjection f b = SSet.yonedaEquiv.symm v :=
    pullback.lift_fst _ _ _
  have h₂ : vertexMap f b v h ≫ pathProjection f b =
      SSet.const (TopCat.toSSetObj₀Equiv.symm (constPath b)) :=
    pullback.lift_snd _ _ _
  have hp : SSet.toTop.map (vertexMap f b v h) ≫ SSet.toTop.map (pointProjection f b) =
      SSet.toTop.map (SSet.yonedaEquiv.symm v) := by
    rw [← Functor.map_comp, h₁]
  have hγ : SSet.toTop.map (vertexMap f b v h) ≫ realizedPath f b =
      TopCat.const (constPath b) := by
    let c : |(Δ[0] : SSet.{u})| ⟶ endingPaths b := TopCat.const (constPath b)
    have ha : SSet.const (TopCat.toSSetObj₀Equiv.symm (constPath b)) = adjointMap c :=
      (sSetTopAdj_homEquiv_stdSimplex_zero c).symm
    rw [realizedPath, ← Functor.map_comp_assoc, h₂, ha, ← sSetTopAdj.homEquiv_counit]
    exact (sSetTopAdj.homEquiv _ _).symm_apply_apply _
  apply Subtype.ext
  exact Prod.ext (ConcreteCategory.congr_hom hp default)
    (congrArg Subtype.val (ConcreteCategory.congr_hom hγ default))

/-- The path coordinate of the topological homotopy fiber, with its endpoint retained. -/
def fiberToEndingPaths {X Z : TopCat.{u}} (f : X ⟶ Z) (b : Z) :
    TopCat.of (HomotopyFiber f.hom b) ⟶ endingPaths b :=
  TopCat.ofHom ⟨fun p ↦ ⟨p.val.2, p.property.2⟩,
    (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩

/-- The homotopy fiber is the strict pullback of starting-point evaluation. -/
theorem endingPaths_isPullback {X Z : TopCat.{u}} (f : X ⟶ Z) (b : Z) :
    IsPullback (TopCat.ofHom (fiberProjection f.hom b)) (fiberToEndingPaths f b)
      f (endingPathsStart b) := by
  have comm : TopCat.ofHom (fiberProjection f.hom b) ≫ f =
      fiberToEndingPaths f b ≫ endingPathsStart b := by
    ext p
    exact p.property.1.symm
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ comm)
  refine PullbackCone.IsLimit.mk _ (fun c ↦ ?_) ?_ ?_ ?_
  · exact TopCat.ofHom
      ⟨fun x ↦ ⟨(c.fst x, (c.snd x).val),
          (ConcreteCategory.congr_hom c.condition x).symm, (c.snd x).property⟩,
        (c.fst.hom.continuous.prodMk
          (continuous_subtype_val.comp c.snd.hom.continuous)).subtype_mk _⟩
  · intro c
    ext x
    rfl
  · intro c
    ext x
    rfl
  · intro c g h₁ h₂
    ext x
    exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom h₁ x)
      (congrArg Subtype.val (ConcreteCategory.congr_hom h₂ x)))

/-- The adjoint comparison is the base change of the realization–singular unit. -/
theorem adjointComparison_isPullback {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z) :
    IsPullback (pointProjection f b) (adjointMap (TopCat.ofHom (comparison f b)))
      (sSetTopAdj.unit.app A) (TopCat.toSSet.map (TopCat.ofHom (fiberProjection f.hom b))) := by
  have hF := TopCat.toSSet.map_isPullback (endingPaths_isPullback f b)
  have h₁ : adjointMap (TopCat.ofHom (comparison f b)) ≫
      TopCat.toSSet.map (TopCat.ofHom (fiberProjection f.hom b)) =
      pointProjection f b ≫ sSetTopAdj.unit.app A := by
    rw [← sSetTopAdj.homEquiv_naturality_right]
    have hpr : TopCat.ofHom (comparison f b) ≫ TopCat.ofHom (fiberProjection f.hom b) =
        SSet.toTop.map (pointProjection f b) := by ext x; rfl
    rw [hpr, ← Category.comp_id (SSet.toTop.map (pointProjection f b)),
      sSetTopAdj.homEquiv_naturality_left, sSetTopAdj.homEquiv_id]
  have h₂ : adjointMap (TopCat.ofHom (comparison f b)) ≫
      TopCat.toSSet.map (fiberToEndingPaths f b) = pathProjection f b := by
    rw [← sSetTopAdj.homEquiv_naturality_right]
    apply (sSetTopAdj.homEquiv _ _).eq_symm_apply.mp
    rw [sSetTopAdj.homEquiv_counit]
    ext x
    rfl
  have h₃ : sSetTopAdj.unit.app A ≫ TopCat.toSSet.map f = adjointMap f :=
    (sSetTopAdj.homEquiv_unit _ _ _).symm
  refine IsPullback.of_bot ?_ h₁.symm hF
  simpa only [h₂, h₃] using IsPullback.of_hasPullback
    (adjointMap f) (TopCat.toSSet.map (endingPathsStart b))


open private adjoint_counit from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.SingularPathPullback

@[simp] theorem counit_vertex (Z : TopCat.{u}) (z : Z) :
    sSetTopAdj.counit.app Z (vertex (TopCat.toSSetObj₀Equiv.symm z)) = z :=
  (KanHomotopyPullback.singularRealization_vertex Z _).trans (Equiv.apply_symm_apply _ _)

/-- Evaluation induces a bijection on path components for every topological space. -/
theorem counit_piZero_bijective (Z : TopCat.{u}) :
    Function.Bijective (piZeroMap (sSetTopAdj.counit.app Z).hom) :=
  KanHomotopyPullback.singularRealization_piZero Z

open P202Specs.Topology (UnitCube CubeBoundary)

/-- A cube that is constant on its boundary has an exact lift with boundary
the vertex determined by that constant. -/
theorem counit_lift_basedCube (Z : TopCat.{u}) (z : Z) (n : ℕ)
    (g : C(UnitCube n, Z)) (hg : ∀ t ∈ CubeBoundary n, g t = z) :
    ∃ w : C(UnitCube n, |TopCat.toSSet.obj Z|),
      (∀ t ∈ CubeBoundary n, w t = vertex (TopCat.toSSetObj₀Equiv.symm z)) ∧
      (sSetTopAdj.counit.app Z).hom.comp w = g := by
  obtain ⟨w, hw⟩ := KanHomotopyPullback.lift_based_cube Z z n ⟨g, hg⟩
  exact ⟨w.val, w.property, ContinuousMap.ext hw⟩

/-- Evaluation is surjective on the positive homotopy groups based at singular vertices. -/
theorem counit_piSucc_surjective_at_vertex (Z : TopCat.{u}) (z : Z) (n : ℕ) :
    Function.Surjective (TopologyModelSpec.piSuccMap n
      (⟨(sSetTopAdj.counit.app Z).hom, counit_vertex Z z⟩ :
        TopologyModelSpec.BasedMap (vertex (TopCat.toSSetObj₀Equiv.symm z)) z)) :=
  KanHomotopyPullback.singularRealization_piSucc_surjective Z z n

/-- Shrink a path toward its fixed endpoint. -/
theorem endingPaths_contractible {Y : TopCat.{u}} (b : Y) :
    ContractibleSpace (endingPaths b) := by
  let shrink (t s : I) : I := unitInterval.symm (unitInterval.symm t * unitInterval.symm s)
  have hc : Continuous (Function.uncurry shrink) := by
    apply unitInterval.continuous_symm.comp
    apply continuous_induced_rng.mpr
    change Continuous (fun p : I × I ↦
      (unitInterval.symm p.1 : ℝ) * (unitInterval.symm p.2 : ℝ))
    fun_prop
  let reparam (t : I) : C(I, I) := ⟨shrink t, hc.comp (continuous_const.prodMk continuous_id)⟩
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨⟨ContinuousMap.const I b, rfl⟩, ⟨{
    toFun := fun p ↦ ⟨p.2.val.comp (reparam p.1), by
      change p.2.val (shrink p.1 1) = b
      simpa [shrink] using p.2.property⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  · intro p
    apply Subtype.ext
    exact ContinuousMap.ext fun s ↦ by simp [reparam, shrink]
  · intro p
    apply Subtype.ext
    exact ContinuousMap.ext fun s ↦ by
      change p.val (shrink 1 s) = b
      simpa [shrink] using p.property

/-- Moving the initial points of a family of paths leaves their terminal
points fixed. The added segment has length zero at time zero. -/
private theorem paths_liftStart {Z : Type v} {Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y]
    (a : C(Z, C(I, Y))) (H : C(I × Z, Y))
    (ha : ∀ z, a z 0 = H (0, z)) :
    ∃ K : C(I × Z, C(I, Y)), (∀ z, K (0, z) = a z) ∧
      (∀ s z, K (s, z) 0 = H (s, z)) ∧ (∀ s z, K (s, z) 1 = a z 1) := by
  let r : C((I × Z) × I, ℝ) :=
    ⟨fun p ↦ (1 + (p.1.1 : ℝ)) * (p.2 : ℝ) - (p.1.1 : ℝ), by fun_prop⟩
  let clamp := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hc : Continuous clamp := continuous_projIcc
  have hc₀ : clamp 0 = 0 := Set.projIcc_left zero_le_one
  have hc₁ : clamp 1 = 1 := Set.projIcc_right zero_le_one
  have hcv (s : I) : clamp s.val = s := Set.projIcc_val zero_le_one s
  let U : C((I × Z) × I, Y) :=
    ⟨fun p ↦ H (clamp (-r p), p.1.2),
      H.continuous.comp ((hc.comp r.continuous.neg).prodMk (continuous_snd.comp continuous_fst))⟩
  let V : C((I × Z) × I, Y) :=
    ⟨fun p ↦ a p.1.2 (clamp (r p)),
      ContinuousEval.continuous_eval.comp
        ((a.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          (hc.comp r.continuous))⟩
  let J : C((I × Z) × I, Y) :=
    ⟨fun p ↦ if r p ≤ 0 then U p else V p, by
      apply continuous_if_le r.continuous continuous_const U.continuous.continuousOn
        V.continuous.continuousOn
      intro p hp
      change r p = 0 at hp
      change H (clamp (-r p), p.1.2) = a p.1.2 (clamp (r p))
      rw [hp, neg_zero, hc₀]
      exact (ha p.1.2).symm⟩
  have jend (p : I × Z) : J (p, 1) = a p.2 1 := by
    have hr : r (p, 1) = 1 := by change (1 + (p.1 : ℝ)) * 1 - p.1 = 1; ring
    change (if r (p, 1) ≤ 0 then U (p, 1) else V (p, 1)) = a p.2 1
    rw [ite_eq_right (by rw [hr]; norm_num)]
    change a p.2 (clamp (r (p, 1))) = a p.2 1
    rw [hr, hc₁]
  refine ⟨J.curry, ?_, ?_, fun s z ↦ jend (s, z)⟩
  · intro z
    apply ContinuousMap.ext
    intro t
    have hr : r ((0, z), t) = t.val := by change (1 + 0) * t.val - 0 = t.val; ring
    change (if r ((0, z), t) ≤ 0 then U ((0, z), t) else V ((0, z), t)) = a z t
    split_ifs with ht
    · rw [hr] at ht
      have htz := le_antisymm ht (unitInterval.nonneg t)
      have ht' : t = 0 := Subtype.ext htz
      subst t
      change H (clamp (-r ((0, z), 0)), z) = a z 0
      rw [hr]
      change H (clamp (- (0 : ℝ)), z) = a z 0
      rw [neg_zero, hc₀]
      exact (ha z).symm
    · change a z (clamp (r ((0, z), t))) = a z t
      rw [hr, hcv]
  · intro s z
    have hr : r ((s, z), 0) = -s.val := by change (1 + s.val) * 0 - s.val = -s.val; ring
    change (if r ((s, z), 0) ≤ 0 then U ((s, z), 0) else V ((s, z), 0)) = H (s, z)
    rw [ite_eq_left (by rw [hr]; exact neg_nonpos.mpr (unitInterval.nonneg s))]
    change H (clamp (-r ((s, z), 0)), z) = H (s, z)
    rw [hr, neg_neg, hcv]

/-- Evaluation on paths ending at a fixed point has the homotopy lifting
property. -/
theorem endingPaths_liftHomotopy {Z : Type v} [TopologicalSpace Z] {Y : TopCat.{u}}
    (b : Y) (a : C(Z, endingPaths b)) (H : C(I × Z, Y))
    (ha : ∀ z, endingPathsStart b (a z) = H (0, z)) :
    ∃ K : C(I × Z, endingPaths b),
      (∀ z, K (0, z) = a z) ∧ ∀ s z, endingPathsStart b (K (s, z)) = H (s, z) := by
  let paths : C(Z, C(I, Y)) := ⟨fun z ↦ (a z).val, continuous_subtype_val.comp a.continuous⟩
  obtain ⟨K, hK₀, hK₁, hK₂⟩ := paths_liftStart paths H ha
  refine ⟨⟨fun p ↦ ⟨K p, (hK₂ p.1 p.2).trans (a p.2).property⟩,
    K.continuous.subtype_mk _⟩, fun z ↦ Subtype.ext (hK₀ z), hK₁⟩

/-- Realizing the adjoint comparison and evaluating its singular simplices
recovers the specified comparison map. -/
theorem comparison_factor {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z) :
    SSet.toTop.map (adjointMap (TopCat.ofHom (comparison f b))) ≫
      sSetTopAdj.counit.app (TopCat.of (HomotopyFiber f.hom b)) =
      TopCat.ofHom (comparison f b) :=
  adjoint_counit _

/-- A weak equivalence for the counit gives one for the realization of the unit. -/
theorem realizedUnit_weakEquivalence (h : SingularPathPullbackSpec.singularCounitWeakEquivalence.{u})
    (A : SSet.{u}) : IsWeakEquivalence (SSet.toTop.map (sSetTopAdj.unit.app A)).hom := by
  let ε := (sSetTopAdj.counit.app |A|).hom
  let η := (SSet.toTop.map (sSetTopAdj.unit.app A)).hom
  have hεη : ε.comp η = ContinuousMap.id |A| := by
    have htri := adjoint_counit (𝟙 |A|)
    change SSet.toTop.map (sSetTopAdj.homEquiv A |A| (𝟙 |A|)) ≫ _ = _ at htri
    rw [sSetTopAdj.homEquiv_id] at htri
    exact congrArg TopCat.Hom.hom htri
  apply (Topology.whiteheadCompatibility η).mpr
  apply P202.Topology.weakHomotopyEquivalence_of_comp η ε
  · exact (Topology.whiteheadCompatibility ε).mp (h |A|)
  · rw [hεη]
    exact P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl _)

/-- The remaining base-change step concerns the realized adjoint
comparison, with the counit used only on the topological homotopy fiber. -/
theorem comparison_weakEquivalence_of_realized_adjoint
    (h : SingularPathPullbackSpec.singularCounitWeakEquivalence.{u})
    {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z)
    (hp : IsWeakEquivalence (SSet.toTop.map (adjointMap (TopCat.ofHom (comparison f b)))).hom) :
    IsWeakEquivalence (comparison f b) := by
  let ε := (sSetTopAdj.counit.app (TopCat.of (HomotopyFiber f.hom b))).hom
  let p := (SSet.toTop.map (adjointMap (TopCat.ofHom (comparison f b)))).hom
  have hc : ε.comp p = comparison f b := congrArg TopCat.Hom.hom (comparison_factor f b)
  rw [← hc]
  apply (Topology.whiteheadCompatibility (ε.comp p)).mpr
  exact P202.Topology.weakHomotopyEquivalence_comp p ε
    ((Topology.whiteheadCompatibility p).mp hp)
    ((Topology.whiteheadCompatibility ε).mp (h _))


open Convexity

open private realizationChart realizationChart_naturality realizationChart_map
  exists_support_face support_eq_range_of_positive from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem horn_range (n : ℕ) (i : Fin (n + 1)) :
    Set.range (SimplexCategory.toTopHomeo.{u} ⦋n⦌ ∘ SSet.toTop.map (Λ[n, i]).ι) =
      {t | ∃ j, j ≠ i ∧ (t : StdSimplex ℝ (Fin (n + 1))).weights j = 0} := by
  classical
  let a₀ : (Δ[n] : SSet.{u}) _⦋n⦌ := SSet.stdSimplex.objMk (m := op ⦋n⦌) .id
  have ha₀ (t : StdSimplex ℝ (Fin (n + 1))) :
      realizationChart a₀ t = (SimplexCategory.toTopHomeo ⦋n⦌).symm t := by
    change SSet.toTop.map (SSet.yonedaEquiv.symm a₀)
      ((SSet.toTopSimplex.inv.app ⦋n⦌) (ULift.up t)) = _
    have he : SSet.yonedaEquiv.symm a₀ = 𝟙 Δ[n] := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact SSet.stdSimplex.objEquiv.injective
        (SSet.stdSimplex.objEquiv_yonedaEquiv_id.{u} n).symm
    rw [he, CategoryTheory.Functor.map_id SSet.toTop (Δ[n] : SSet.{u})]
    rfl
  have hrep {m : SimplexCategory} (a : (Δ[n] : SSet.{u}).obj (op m)) :
      (Δ[n] : SSet.{u}).map (SSet.stdSimplex.objEquiv a).op a₀ = a := by
    let b := SSet.stdSimplex.objEquiv a
    apply SSet.stdSimplex.objEquiv.injective
    change b ≫ 𝟙 _ = b
    exact Category.comp_id _
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨m⟩, a, ⟨s⟩, rfl⟩ := Topology.exists_simplexMap_eq (Λ[n, i] : SSet.{u}) x
    change ∃ j, j ≠ i ∧ (SimplexCategory.toTopHomeo ⦋n⦌
      (SSet.toTop.map (Λ[n, i]).ι (realizationChart a s))).weights j = 0
    rw [realizationChart_naturality]
    change ∃ j, j ≠ i ∧ (SimplexCategory.toTopHomeo ⦋n⦌ (realizationChart a.val s)).weights j = 0
    rw [← hrep a.val, realizationChart_map, ha₀, Homeomorph.apply_symm_apply]
    obtain ⟨j, hji, hj⟩ := (SSet.mem_horn_iff_notMem_range a.val i).mp a.property
    exact ⟨j, hji, Finsupp.mapDomain_of_notMem_range s.weights j hj⟩
  · rintro ⟨j, hji, hj⟩
    obtain ⟨⟨m⟩, a, ma, s, hs, rfl⟩ := exists_support_face t
    have ha : (Δ[n] : SSet.{u}).map a.op a₀ ∈ (Λ[n, i]).obj _ := by
      apply (SSet.mem_horn_iff_notMem_range _ i).mpr
      refine ⟨j, hji, ?_⟩
      have hj' : j ∉ (↑((s.map a).weights.support) : Set _) :=
        Finsupp.notMem_support_iff.mpr hj
      rwa [support_eq_range_of_positive a hs] at hj'
    refine ⟨realizationChart (X := (Λ[n, i] : SSet.{u})) ⟨_, ha⟩ s, ?_⟩
    change SimplexCategory.toTopHomeo ⦋n⦌
      (SSet.toTop.map (Λ[n, i]).ι (realizationChart (X := (Λ[n, i] : SSet.{u})) ⟨_, ha⟩ s)) = _
    rw [realizationChart_naturality]
    change SimplexCategory.toTopHomeo ⦋n⦌ (realizationChart ((Δ[n] : SSet.{u}).map a.op a₀) s) = _
    rw [realizationChart_map, ha₀, Homeomorph.apply_symm_apply]

private abbrev HornBody (n : ℕ) := StdSimplex ℝ (Fin (n + 2))

private theorem weight_sum {n : ℕ} (t : HornBody n) :
    ∑ j, t.weights j = 1 := by
  simpa only [Finsupp.sum_fintype t.weights (fun _ x ↦ x) (fun _ ↦ rfl)] using t.total

private def hornDepth {n : ℕ} (i : Fin (n + 2)) (t : HornBody n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ t.weights (i.succAbove j))

private theorem hornDepth_nonneg {n : ℕ} (i : Fin (n + 2)) (t : HornBody n) :
    0 ≤ hornDepth i t :=
  Finset.le_inf' Finset.univ_nonempty _ (fun _j _ ↦ t.nonneg _)

private theorem hornDepth_le_weight {n : ℕ} (i : Fin (n + 2)) (t : HornBody n)
    {j : Fin (n + 2)} (h : j ≠ i) : hornDepth i t ≤ t.weights j := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
  exact Finset.inf'_le (fun k : Fin (n + 1) ↦ t.weights (i.succAbove k)) (Finset.mem_univ k)

private theorem hornDepth_le_one {n : ℕ} (i : Fin (n + 2)) (t : HornBody n) :
    hornDepth i t ≤ 1 := by
  calc
    _ ≤ t.weights (i.succAbove 0) := hornDepth_le_weight i t (Fin.succAbove_ne _ _)
    _ ≤ ∑ j, t.weights j := Finset.single_le_sum (fun j _ ↦ t.nonneg j) (Finset.mem_univ _)
    _ = 1 := weight_sum t

private theorem hornDepth_eq_zero_iff {n : ℕ} (i : Fin (n + 2)) (t : HornBody n) :
    hornDepth i t = 0 ↔ ∃ j, j ≠ i ∧ t.weights j = 0 := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin (n + 1) ↦ t.weights (i.succAbove j))
    exact ⟨i.succAbove j, Fin.succAbove_ne _ _, hj.symm.trans h⟩
  · rintro ⟨j, hji, hj⟩
    exact le_antisymm ((hornDepth_le_weight i t hji).trans_eq hj) (hornDepth_nonneg i t)

private theorem hornDepth_continuous {n : ℕ} (i : Fin (n + 2)) :
    Continuous (hornDepth i) :=
  Continuous.finset_inf'_apply _ (fun _j _ ↦ StdSimplex.continuous_weights_apply _ _)

private def hornRetractionWeights {n : ℕ} (i : Fin (n + 2)) (p : I × HornBody n)
    (j : Fin (n + 2)) : ℝ :=
  let d := max 0 (hornDepth i p.2 - (p.1 : ℝ))
  if j = i then p.2.weights j + (n + 1 : ℝ) * d else p.2.weights j - d

private def hornRetraction {n : ℕ} (i : Fin (n + 2)) :
    C(I × HornBody n, HornBody n) := by
  let w := hornRetractionWeights i
  have hweights (p : I × HornBody n) :
      (∀ j, 0 ≤ w p j) ∧ ∑ j, w p j = 1 := by
    let d := max 0 (hornDepth i p.2 - (p.1 : ℝ))
    have hd₀ : 0 ≤ d := le_max_left _ _
    have hd₁ : d ≤ hornDepth i p.2 :=
      max_le (hornDepth_nonneg i _) (sub_le_self _ (unitInterval.nonneg _))
    constructor
    · intro j
      by_cases h : j = i
      · simpa only [w, hornRetractionWeights, ite_eq_left h] using
          add_nonneg (p.2.nonneg j) (mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hd₀)
      · simpa only [w, hornRetractionWeights, ite_eq_right h] using
          sub_nonneg.mpr (hd₁.trans (hornDepth_le_weight i p.2 h))
    · have hji (j : Fin (n + 1)) : w p (i.succAbove j) = p.2.weights (i.succAbove j) - d := by
        simp only [w, hornRetractionWeights, ite_eq_right (Fin.succAbove_ne _ _), d]
      rw [Fin.sum_univ_succAbove (w p) i]
      have hii : w p i = p.2.weights i + (n + 1 : ℝ) * d := by
        simp [w, hornRetractionWeights, d]
      simp only [hii, hji, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      change p.2.weights i + (n + 1 : ℝ) * d +
        ((∑ j : Fin (n + 1), p.2.weights (i.succAbove j)) - (n + 1 : ℝ) * d) = 1
      calc
        _ = p.2.weights i + ∑ j : Fin (n + 1), p.2.weights (i.succAbove j) := by ring
        _ = 1 := (Fin.sum_univ_succAbove _ i).symm.trans (weight_sum p.2)
  refine ⟨fun p ↦ ⟨Finsupp.equivFunOnFinite.symm (w p), (hweights p).1, ?_⟩, ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact (hweights p).2
  · apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff.mpr
    apply continuous_pi
    intro j
    change Continuous (fun p ↦ w p j)
    have h : Continuous (fun p : I × HornBody n ↦ max 0 (hornDepth i p.2 - (p.1 : ℝ))) :=
      continuous_const.max ((hornDepth_continuous i).comp continuous_snd |>.sub
        (continuous_subtype_val.comp continuous_fst))
    have hj := (StdSimplex.continuous_weights_apply ℝ j).comp
      (continuous_snd : Continuous (Prod.snd : I × HornBody n → HornBody n))
    by_cases he : j = i
    · simp only [w, hornRetractionWeights, ite_eq_left he]
      exact Continuous.add (f := fun p : I × HornBody n ↦ p.2.weights j) hj
        (continuous_const.mul h)
    · simp only [w, hornRetractionWeights, ite_eq_right he]
      exact Continuous.sub (f := fun p : I × HornBody n ↦ p.2.weights j) hj h

private theorem hornRetraction_zero {n : ℕ} (i : Fin (n + 2)) (t : HornBody n) :
    ∃ j, j ≠ i ∧ (hornRetraction i (0, t)).weights j = 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (n + 1) ↦ t.weights (i.succAbove j))
  refine ⟨i.succAbove j, Fin.succAbove_ne _ _, ?_⟩
  change hornRetractionWeights i (0, t) (i.succAbove j) = 0
  rw [hornRetractionWeights, ite_eq_right (Fin.succAbove_ne _ _)]
  change t.weights (i.succAbove j) - max 0 (hornDepth i t - 0) = 0
  rw [sub_zero, max_eq_right (hornDepth_nonneg i t)]
  exact sub_eq_zero.mpr hj.symm

private theorem hornRetraction_at_depth {n : ℕ} (i : Fin (n + 2)) (t : HornBody n) :
    hornRetraction i (⟨hornDepth i t, hornDepth_nonneg i t, hornDepth_le_one i t⟩, t) = t := by
  ext j
  change hornRetractionWeights i (_, t) j = _
  simp only [hornRetractionWeights, sub_self, max_self]
  split_ifs <;> simp


private theorem hornDepth_horn {n : ℕ} (i : Fin (n + 2))
    (x : |(Λ[n + 1, i] : SSet.{u})|) :
    hornDepth i (SimplexCategory.toTopHomeo ⦋n + 1⦌ (SSet.toTop.map (Λ[n + 1, i]).ι x)) = 0 := by
  apply (hornDepth_eq_zero_iff i _).mpr
  change (SimplexCategory.toTopHomeo ⦋n + 1⦌ (SSet.toTop.map (Λ[n + 1, i]).ι x)) ∈
    {t | ∃ j, j ≠ i ∧ (t : HornBody n).weights j = 0}
  rw [← horn_range]
  exact ⟨x, rfl⟩

private theorem exists_hornRetraction {n : ℕ} (i : Fin (n + 2)) :
    ∃ r : C(HornBody n, |(Λ[n + 1, i] : SSet.{u})|),
      (∀ x, SimplexCategory.toTopHomeo ⦋n + 1⦌ (SSet.toTop.map (Λ[n + 1, i]).ι (r x)) =
        hornRetraction i (0, x)) ∧
      ∀ x, r (SimplexCategory.toTopHomeo ⦋n + 1⦌ (SSet.toTop.map (Λ[n + 1, i]).ι x)) = x := by
  let e : |(Δ[n + 1] : SSet.{u})| ≃ₜ HornBody n := SimplexCategory.toTopHomeo ⦋n + 1⦌
  let φ : |(Λ[n + 1, i] : SSet.{u})| → HornBody n := e ∘ SSet.toTop.map (Λ[n + 1, i]).ι
  have hφ : IsEmbedding φ :=
    e.isEmbedding.comp (Topology.realizationSubcomplexClosedEmbedding (Λ[n + 1, i])).isEmbedding
  let h := hφ.toHomeomorph
  have H₀ (x : HornBody n) : hornRetraction i (0, x) ∈ Set.range φ := by
    change hornRetraction i (0, x) ∈
      Set.range (SimplexCategory.toTopHomeo.{u} ⦋n + 1⦌ ∘ SSet.toTop.map (Λ[n + 1, i]).ι)
    rw [horn_range]
    exact hornRetraction_zero i x
  let r : C(HornBody n, |(Λ[n + 1, i] : SSet.{u})|) :=
    (h.symm : C(Set.range φ, |(Λ[n + 1, i] : SSet.{u})|)).comp
      ⟨fun x ↦ ⟨hornRetraction i (0, x), H₀ x⟩,
        (hornRetraction i).continuous.comp (continuous_const.prodMk continuous_id) |>.subtype_mk _⟩
  have hr (x : HornBody n) : φ (r x) = hornRetraction i (0, x) :=
    congrArg Subtype.val (h.apply_symm_apply _)
  refine ⟨r, hr, fun x ↦ hφ.injective ?_⟩
  change φ (r (φ x)) = φ x
  rw [hr]
  have ht : (⟨hornDepth i (φ x), hornDepth_nonneg i (φ x), hornDepth_le_one i (φ x)⟩ : I) = 0 :=
    Subtype.ext (hornDepth_horn i x)
  rw [← ht]
  exact hornRetraction_at_depth i (φ x)

open scoped SSet.modelCategoryQuillen in
/-- The singular simplicial set of any space fills horns by the geometric horn retraction. -/
theorem singular_kanComplex (Z : TopCat.{u}) : SSet.KanComplex (TopCat.toSSet.obj Z) :=
  KanHomotopyPullback.singular_kanComplex Z

/-- The geometric horn inclusion retracts from a cylinder-end inclusion.
The depth coordinate vanishes on the horn, so homotopy lifting gives
an exact extension across the simplex. -/
private theorem endingPaths_liftRealizedHorn {Z : TopCat.{u}} (b : Z)
    (n : ℕ) (i : Fin (n + 2)) :
    HasLiftingProperty (SSet.toTop.map (Λ[n + 1, i]).ι) (endingPathsStart b) := by
  let D := |(Δ[n + 1] : SSet.{u})|
  let U := |(Λ[n + 1, i] : SSet.{u})|
  let e : D ≃ₜ HornBody n := SimplexCategory.toTopHomeo ⦋n + 1⦌
  let j : U ⟶ D := SSet.toTop.map (Λ[n + 1, i]).ι
  let φ : U → HornBody n := e ∘ j
  let d : C(HornBody n, I) :=
    ⟨fun x ↦ ⟨hornDepth i x, hornDepth_nonneg i x, hornDepth_le_one i x⟩,
      (hornDepth_continuous i).subtype_mk _⟩
  have hd (y : U) : d (φ y) = 0 := Subtype.ext (hornDepth_horn i y)
  obtain ⟨r, hr, hrd⟩ := exists_hornRetraction.{u} i
  constructor
  intro a f sq
  let H : C(I × HornBody n, Z) :=
    f.hom.comp ((e.symm : C(HornBody n, D)).comp (hornRetraction i))
  obtain ⟨K, hK₀, hK⟩ := endingPaths_liftHomotopy b (a.hom.comp r) H (by
    intro x
    have hs := ConcreteCategory.congr_hom sq.w (r x)
    change endingPathsStart b (a (r x)) = f (j (r x)) at hs
    change endingPathsStart b (a (r x)) = f (e.symm (hornRetraction i (0, x)))
    rw [hs, ← hr x]
    exact congrArg f (e.symm_apply_apply (j (r x))).symm)
  let L : D ⟶ endingPaths b := TopCat.ofHom
    (K.comp ((d.prodMk (ContinuousMap.id (HornBody n))).comp (e : C(D, HornBody n))))
  refine CommSq.HasLift.mk' { l := L, fac_left := ?_, fac_right := ?_ }
  · apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro y
    change K (d (φ y), φ y) = a y
    rw [hd, hK₀]
    exact congrArg a (hrd y)
  · apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change endingPathsStart b (K (d (e x), e x)) = f x
    rw [hK]
    change f (e.symm (hornRetraction i (d (e x), e x))) = f x
    exact (congrArg (fun t : HornBody n ↦ f (e.symm t))
      (hornRetraction_at_depth i (e x))).trans (congrArg f (e.symm_apply_apply x))

open scoped SSet.modelCategoryQuillen in
/-- The singular map of starting-point evaluation is a Kan fibration. -/
theorem endingPathsStart_singularFibration {Z : TopCat.{u}} (b : Z) :
    HomotopicalAlgebra.Fibration (TopCat.toSSet.map (endingPathsStart b)) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ l hl
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hl
  obtain ⟨n, ⟨i⟩⟩ := hl
  exact (sSetTopAdj.hasLiftingProperty_iff _ _).mp (endingPaths_liftRealizedHorn b n i)

open scoped SSet.modelCategoryQuillen in
/-- Pulling back the singular endpoint fibration along the adjoint of the
given map gives the map on the right of the adjoint comparison square. -/
theorem homotopyFiber_singularFibration {X Z : TopCat.{u}} (f : X ⟶ Z) (b : Z) :
    HomotopicalAlgebra.Fibration
      (TopCat.toSSet.map (TopCat.ofHom (fiberProjection f.hom b))) := by
  let h := TopCat.toSSet.map_isPullback (endingPaths_isPullback f b)
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact (SSet.modelCategoryQuillen.J.rlp).of_isPullback h.flip
    ((SSet.modelCategoryQuillen.fibration_iff _).mp (endingPathsStart_singularFibration b))

section SingularHomotopies

open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

/-- Forgetting the topology on singular simplices still respects continuous
homotopies, using the affine singular interval as parameter. -/
theorem realizedSingularMap_homotopy {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : f.hom.Homotopic g.hom) :
    (SSet.toTop.map (TopCat.toSSet.map f)).hom.Homotopic
      (SSet.toTop.map (TopCat.toSSet.map g)).hom := by
  obtain ⟨H⟩ := H
  let h : X ⊗ TopCat.I ⟶ Y := TopCat.ofHom
    ⟨fun p ↦ H (TopCat.I.homeomorph p.2, p.1),
      H.continuous.comp ((TopCat.I.homeomorph.continuous.comp continuous_snd).prodMk
        continuous_fst)⟩
  have h₀ : TopCat.ι₀ ≫ h = f := by
    ext x : 1
    exact H.map_zero_left x
  have h₁ : TopCat.ι₁ ≫ h = g := by
    ext x : 1
    exact H.map_one_left x
  let K : TopCat.toSSet.obj X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y :=
    TopCat.toSSet.obj X ◁ SSet.stdSimplex.toSSetObjI ≫
      Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map h
  apply Topology.simplicialCylinderHomotopy K
  · dsimp only [K]
    rw [SSet.stdSimplex.ι₀_whiskerLeft_toSSetObjI_μ_assoc, ← TopCat.toSSet.map_comp, h₀]
  · dsimp only [K]
    rw [SSet.stdSimplex.ι₁_whiskerLeft_toSSetObjI_μ_assoc, ← TopCat.toSSet.map_comp, h₁]

open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- The realization of the singular complex of a contractible space is
contractible, independently of the general counit comparison. -/
theorem realizedSingular_contractible (X : TopCat.{u}) [ContractibleSpace X] :
    ContractibleSpace |TopCat.toSSet.obj X| := by
  obtain ⟨x, H⟩ := id_nullhomotopic X
  have h : ((𝟙 X : X ⟶ X).hom).Homotopic (TopCat.const (X := X) x).hom := H
  have hr := realizedSingularMap_homotopy h
  rw [TopCat.toSSet.map_id, SSet.toTop.map_id, TopCat.toSSet_map_const] at hr
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨vertex (TopCat.toSSetObj₀Equiv.symm x), ?_⟩
  have hc : (SSet.toTop.map (SSet.const (X := TopCat.toSSet.obj X)
      (TopCat.toSSetObj₀Equiv.symm x))).hom = ContinuousMap.const _
      (vertex (TopCat.toSSetObj₀Equiv.symm x)) := ContinuousMap.ext (realizationMap_const _)
  rw [hc] at hr
  exact hr

/-- The counit comparison for contractible target spaces. -/
theorem counit_weakEquivalence_of_contractible (X : TopCat.{u}) [ContractibleSpace X] :
    IsWeakEquivalence (sSetTopAdj.counit.app X).hom :=
  KanHomotopyPullback.singularRealizationWeakEquivalence X

end SingularHomotopies


section DiskExtension

open P202Specs.Topology (cubeMap)
open P202.Topology.DiskCylinder (cubeSucc cubeSucc_boundary)
open TopologyModelSpec (BasedMap piSuccMap)
open private prismBoundaryMap from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeCubeLifting

/-- Evaluation is surjective on each positive homotopy group at every
basepoint, by moving to a singular vertex along a realized simplex. -/
theorem counit_piSucc_surjective (Z : TopCat.{u}) (n : ℕ) (x : |TopCat.toSSet.obj Z|) :
    Function.Surjective (piSuccMap n
      (⟨(sSetTopAdj.counit.app Z).hom, rfl⟩ :
        BasedMap x ((sSetTopAdj.counit.app Z) x))) :=
  KanHomotopyPullback.singularRealization_piSucc_surjective_at Z x n

/-- Injectivity on the positive homotopy groups completes the counit comparison. -/
theorem counit_weakEquivalence_of_piSucc_injective
    (hinj : ∀ (Z : TopCat.{u}) (n : ℕ) (x : |TopCat.toSSet.obj Z|),
      Function.Injective (piSuccMap n
        (⟨(sSetTopAdj.counit.app Z).hom, rfl⟩ : BasedMap x ((sSetTopAdj.counit.app Z) x)))) :
    SingularPathPullbackSpec.singularCounitWeakEquivalence.{u} := by
  intro Z
  exact ⟨counit_piZero_bijective Z, fun n x ↦ ⟨hinj Z n x, counit_piSucc_surjective Z n x⟩⟩

/-- Positive-dimensional injectivity follows if a boundary that bounds
after applying the counit also bounds before applying it. -/
theorem counit_weakEquivalence_of_diskExtension (Z : TopCat.{u})
    (hext : ∀ m (u : C(↥(CubeBoundary m), |TopCat.toSSet.obj Z|))
      (v : C(UnitCube m, Z)), (∀ z : CubeBoundary m, sSetTopAdj.counit.app Z (u z) = v z) →
      ∃ w : C(UnitCube m, |TopCat.toSSet.obj Z|), ∀ z : CubeBoundary m, w z = u z) :
    IsWeakEquivalence (sSetTopAdj.counit.app Z).hom := by
  refine ⟨counit_piZero_bijective Z, fun n x ↦ ⟨?_, counit_piSucc_surjective Z n x⟩⟩
  let ε := (sSetTopAdj.counit.app Z).hom
  let εx : BasedMap x (ε x) := ⟨ε, rfl⟩
  intro a b hab
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  obtain ⟨H⟩ : GenLoop.Homotopic (cubeMap εx a) (cubeMap εx b) := Quotient.exact hab
  let d := n + 1
  let e := cubeSucc d
  obtain ⟨u, hu₀, hu₁⟩ := prismBoundaryMap a.val b.val
    (fun z hz ↦ (a.property z hz).trans (b.property z hz).symm)
  let v : C(UnitCube (d + 1), Z) :=
    H.toContinuousMap.comp (ContinuousMap.prodSwap.comp (e : C(UnitCube (d + 1), UnitCube d × I)))
  obtain ⟨w, hw⟩ := hext (d + 1) u v (by
    intro z
    change ε (u z) = H ((e z).2, (e z).1)
    rcases (cubeSucc_boundary d z).mp z.property with h | h | h
    · rw [hu₀ z (Or.inl h)]
      exact (H.eq_fst _ h).symm
    · rw [hu₀ z (Or.inr h), h]
      exact (H.apply_zero _).symm
    · rw [hu₁ z h, h]
      exact (H.apply_one _).symm)
  have hm (z : UnitCube d) (t : I) (h : z ∈ CubeBoundary d ∨ t = 0 ∨ t = 1) :
      e.symm (z, t) ∈ CubeBoundary (d + 1) := by
    apply (cubeSucc_boundary d _).mpr
    change (e (e.symm (z, t))).1 ∈ CubeBoundary d ∨
      (e (e.symm (z, t))).2 = 0 ∨ (e (e.symm (z, t))).2 = 1
    rw [e.apply_symm_apply]
    exact h
  apply Quotient.sound
  refine ⟨{ toFun := fun p ↦ w (e.symm (p.2, p.1))
            continuous_toFun := w.continuous.comp (e.symm.continuous.comp continuous_swap)
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro z
    let k : CubeBoundary (d + 1) := ⟨e.symm (z, 0), hm z 0 (Or.inr (Or.inl rfl))⟩
    exact (hw k).trans (hu₀ k (Or.inr rfl))
  · intro z
    let k : CubeBoundary (d + 1) := ⟨e.symm (z, 1), hm z 1 (Or.inr (Or.inr rfl))⟩
    exact (hw k).trans (hu₁ k rfl)
  · intro t z hz
    let k : CubeBoundary (d + 1) := ⟨e.symm (z, t), hm z t (Or.inl hz)⟩
    exact (hw k).trans (hu₀ k (Or.inl hz))

end DiskExtension


/-- When the boundary map is homotopic to a realized simplicial map, an
extension of its evaluation over a realized simplicial pair gives an
extension before evaluation. -/
theorem counit_extends_of_simplicial_boundary {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    {Z : TopCat.{u}} {g : C(|A|, |TopCat.toSSet.obj Z|)}
    (a : A ⟶ TopCat.toSSet.obj Z) (H : g.Homotopic (SSet.toTop.map a).hom)
    (v : |B| ⟶ Z) (hv : (sSetTopAdj.counit.app Z).hom.comp g =
      v.hom.comp (SSet.toTop.map i).hom) :
    ∃ w : C(|B|, |TopCat.toSSet.obj Z|), w.comp (SSet.toTop.map i).hom = g := by
  let ε := (sSetTopAdj.counit.app Z).hom
  let j := (SSet.toTop.map i).hom
  obtain ⟨H⟩ := H
  let H' : (v.hom.comp j).Homotopy (ε.comp (SSet.toTop.map a).hom) :=
    ((ContinuousMap.Homotopy.refl ε).comp H).cast hv rfl
  obtain ⟨v', K, hK⟩ := Topology.realizationMonoHomotopyExtension i Z v.hom _ H'
  let f := TopCat.ofHom v'
  have hf : SSet.toTop.map i ≫ f = SSet.toTop.map a ≫ sSetTopAdj.counit.app Z := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (K.apply_one (j x)).symm.trans ((hK 1 x).trans (H'.apply_one x))
  have ha : i ≫ adjointMap f = a := by
    apply (sSetTopAdj.homEquiv _ _).symm.injective
    rw [sSetTopAdj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
      sSetTopAdj.homEquiv_counit]
    exact hf
  let w := (SSet.toTop.map (adjointMap f)).hom
  have hw : w.comp j = (SSet.toTop.map a).hom := by
    change (SSet.toTop.map i ≫ SSet.toTop.map (adjointMap f)).hom = _
    rw [← Functor.map_comp, ha]
  obtain ⟨w', L, hL⟩ := Topology.realizationMonoHomotopyExtension i
    |TopCat.toSSet.obj Z| w g (H.symm.cast hw.symm rfl)
  refine ⟨w', ContinuousMap.ext (fun x ↦ ?_)⟩
  exact (L.apply_one (j x)).symm.trans ((hL 1 x).trans (H.symm.apply_one x))

open scoped SSet.modelCategoryQuillen in
/-- Right properness for realized weak equivalences gives exactly the
base-change comparison used by the singular path model. -/
theorem comparison_of_rightProper
    (hc : SingularPathPullbackSpec.singularCounitWeakEquivalence.{u})
    (hp : ∀ {P A F B : SSet.{u}} {j : P ⟶ A} {k : P ⟶ F}
      {i : A ⟶ B} {p : F ⟶ B}, IsPullback j k i p →
      HomotopicalAlgebra.Fibration p →
      IsWeakEquivalence (SSet.toTop.map i).hom →
      IsWeakEquivalence (SSet.toTop.map k).hom) :
    SingularPathPullbackSpec.comparisonWeakEquivalence.{u} := by
  intro A Z f b
  apply comparison_weakEquivalence_of_realized_adjoint hc f b
  exact hp (adjointComparison_isPullback f b) (homotopyFiber_singularFibration f b)
    (realizedUnit_weakEquivalence hc A)


/-- Over the one-point simplicial set, the adjoint comparison is already a
simplicial isomorphism. Realization followed by the counit gives the original
comparison by `comparison_factor`. -/
theorem adjointComparison_point_isIso {Z : TopCat.{u}}
    (f : |(Δ[0] : SSet.{u})| ⟶ Z) (b : Z) :
    IsIso (adjointMap (TopCat.ofHom (comparison f b))) := by
  let A : SSet.{u} := Δ[0]
  have htop : IsTerminal |A| := by
    let : ∀ X : TopCat.{u}, Unique (X ⟶ |A|) := fun X ↦
      ⟨⟨TopCat.const (default : |(Δ[0] : SSet.{u})|)⟩, fun h ↦ by
        ext x : 1
        exact Subsingleton.elim (h x) default⟩
    exact IsTerminal.ofUnique _
  have hSing : IsTerminal (TopCat.toSSet.obj |A|) :=
    htop.isTerminalObj TopCat.toSSet |A|
  have : IsIso (sSetTopAdj.unit.app A) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ hSing _
  exact (adjointComparison_isPullback f b).isIso_snd_of_isIso


section KanPullbackComparison

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

open private weak_comp weak_cancel_left weakTop_comp weakTop_iso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

/-- The constant-path comparison followed by the path pullback projection
is the realized second projection of the strict pullback. -/
private theorem realizedPullback_snd_weakEquivalence
    {M F B : SSet.{u}} [SSet.KanComplex M] [SSet.KanComplex F] [SSet.KanComplex B]
    (q : M ⟶ B) (p : F ⟶ B) [Fibration p]
    (hq : IsWeakEquivalence (SSet.toTop.map q).hom) :
    IsWeakEquivalence (SSet.toTop.map (pullback.snd q p)).hom := by
  let a := SSet.toTop.map q
  let g := SSet.toTop.map p
  let T := TopCat.of (KanHomotopyPullback.PathHomotopyPullback a.hom g.hom)
  let e : T ≅ PathPullbackSpec.subspace a g :=
    TopCat.isoOfHomeo ((Homeomorph.prodAssoc |M| |F| C(I, |B|)).subtype fun _ ↦ Iff.rfl)
  let c : |pullback q p| ⟶ T := TopCat.ofHom (KanHomotopyPullback.kanPullbackComparison q p)
  let r := PathPullbackProjection.ordinarySecondProjection a g
  have h : (c ≫ e.hom) ≫ r = SSet.toTop.map (pullback.snd q p) :=
    TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)
  rw [← h]
  exact weakTop_comp
    (weakTop_comp (KanHomotopyPullback.kanPullbackWeakEquivalence q p) (weakTop_iso e))
    (PathPullbackProjection.ordinarySecondProjection_weakEquivalence a g hq)

private theorem pullback_weakEquivalence_of_kanPullback
    {P A F B : SSet.{u}} [SSet.KanComplex B] {j : P ⟶ A} {k : P ⟶ F}
    {i : A ⟶ B} {p : F ⟶ B} [Fibration p] (Q : IsPullback j k i p)
    (hi : IsWeakEquivalence (SSet.toTop.map i).hom) :
    IsWeakEquivalence (SSet.toTop.map k).hom := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let fact := MorphismProperty.factorizationData J.rlp.llp J.rlp i
  let a := fact.i
  let q := fact.p
  let : Fibration q := (SSet.modelCategoryQuillen.fibration_iff _).mpr fact.hp
  let : SSet.KanComplex F := isFibrant_of_fibration p
  let : SSet.KanComplex fact.Z := isFibrant_of_fibration q
  have ha : SSet.anodyneExtensions a := fact.hi
  have haWeak : IsWeakEquivalence (SSet.toTop.map a).hom :=
    AnodyneBaseChange.pullback_weakEquivalence ha (IsPullback.of_id_fst (f := a))
  have hqWeak : IsWeakEquivalence (SSet.toTop.map q).hom :=
    weak_cancel_left haWeak (show IsWeakEquivalence (SSet.toTop.map (a ≫ q)).hom from fact.fac.symm ▸ hi)
  have hSnd := realizedPullback_snd_weakEquivalence q p hqWeak
  have Q' := IsPullback.of_hasPullback q p
  let : Fibration (pullback.fst q p) := (SSet.modelCategoryQuillen.fibration_iff _).mpr
    (J.rlp.of_isPullback Q'.flip ((SSet.modelCategoryQuillen.fibration_iff _).mp inferInstance))
  let l : P ⟶ pullback q p := pullback.lift (j ≫ a) k (by rw [Category.assoc, fact.fac, Q.w])
  have hl₁ : l ≫ pullback.fst q p = j ≫ a := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd q p = k := pullback.lift_snd _ _ _
  have Q'' : IsPullback j l a (pullback.fst q p) := by
    apply IsPullback.of_bot _ hl₁.symm Q'
    rw [hl₂, fact.fac]
    exact Q
  have hlWeak := AnodyneBaseChange.pullback_weakEquivalence ha Q''
  rw [← hl₂]
  exact weak_comp hlWeak hSnd

/-- The realization–singular counit is a weak homotopy equivalence for every space. -/
theorem singularCounit_weakEquivalence : SingularPathPullbackSpec.singularCounitWeakEquivalence.{u} :=
  KanHomotopyPullback.singularRealizationWeakEquivalence

/-- The canonical comparison to the compact-open path fiber is a weak homotopy equivalence. -/
theorem comparison_weakEquivalence : SingularPathPullbackSpec.comparisonWeakEquivalence.{u} := by
  intro A Z f b
  let : SSet.KanComplex ((SSet.toTop ⋙ TopCat.toSSet).obj A) := singular_kanComplex |A|
  let : Fibration (TopCat.toSSet.map (TopCat.ofHom (fiberProjection f.hom b))) :=
    homotopyFiber_singularFibration f b
  apply comparison_weakEquivalence_of_realized_adjoint singularCounit_weakEquivalence f b
  exact pullback_weakEquivalence_of_kanPullback (adjointComparison_isPullback f b)
    (realizedUnit_weakEquivalence singularCounit_weakEquivalence A)

end KanPullbackComparison

end KTheoryFoundations.Homotopy.SingularPathPullback
