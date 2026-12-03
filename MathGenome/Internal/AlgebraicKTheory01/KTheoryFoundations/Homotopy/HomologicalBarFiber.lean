import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.HomologicalBarFiber
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.DiagonalHomologyFibration
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologyFibrationContractibleBase
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains

/-! Fiber transport in the bar of a coherent left action. -/

noncomputable section

open CategoryTheory Limits Opposite Convexity
open scoped Simplicial unitInterval MonoidalCategory Topology

universe u

namespace KTheoryFoundations.HomologicalBarFiber

open HomologicalBarFiberSpec
open ReducedBarSpec
open TopologyModelSpec (HomotopyFiber fiberProjection fiberMap integralHomology)
open DerivedBarSegalComparisonSpec (kRealization)

variable {X : ReducedSimplicialBar.{u}} (L : BarModuleDiagram X .left)

open CategoryTheory.CartesianMonoidalCategory MonoidalCategory
open TopologyModelSpec (IsWeakEquivalence)
open KTheoryFoundations.Topology (whiteheadCompatibility)
open P202.Topology (homeomorph_weakHomotopyEquivalence weakHomotopyEquivalence_of_comp)
open private moduleChart_weakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison

/-- The chart given by the augmentation and last vertex is a realized
weak equivalence over the actual base row. -/
theorem realizedModuleChart_weakEquivalence (hX : IsSegal X) (hL : L.IsSegal)
    (k : SimplexCategory) :
    IsWeakEquivalence (DerivedBarSegalComparisonSpec.moduleChart
      (L.augmentation.app (op k)) (L.vertex (Fin.last k.len))).hom := by
  cases k with
  | mk n =>
    apply moduleChart_weakEquivalence
    let i : L.rows.obj (op ⦋n⦌) ⟶ X.rows.obj (op ⦋n⦌) ⊗ L.space := L.chart ⦋n⦌
    let j := segalMap X n ▷ L.space
    have hj : IsWeakEquivalence (SSet.toTop.map j).hom := by
      change IsWeakEquivalence
        (SSet.toTop.map (segalMap X n ⊗ₘ 𝟙 L.space)).hom
      apply Topology.realizationWeakEquivalenceOfProduct _ _ (hX n)
      have e := SSet.toTop.{u}.map_id L.space
      exact e ▸ (whiteheadCompatibility _).2
        (homeomorph_weakHomotopyEquivalence (Homeomorph.refl (SSet.toTop.obj L.space)))
    have hij : IsWeakEquivalence (SSet.toTop.map (i ≫ j)).hom := hL n
    rw [Functor.map_comp] at hij
    exact (whiteheadCompatibility _).2 (weakHomotopyEquivalence_of_comp
      (SSet.toTop.map i).hom (SSet.toTop.map j).hom
      ((whiteheadCompatibility _).1 hj) ((whiteheadCompatibility _).1 hij))

open P202Specs.Topology (UnitCube CubeBoundary)
open P202.Topology.DiskCylinder (cubeSucc)
open Topology.RelativeCubeLifting (weakEquivalence_iff_hasRelativeCubeLifting)
open private cube_homotopy_extension paste_prism prismPoint prismPoint_boundary
  prism_boundary_cases cubeSucc_prismPoint
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback

/-- Extend the first coordinate and its family of paths while the second
coordinate is lifted up to homotopy. The final endpoint may vary throughout
the cube. -/
theorem extendFiberPaths {A B T : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T]
    (f : C(A, B)) (g : C(A, T)) (h : IsWeakEquivalence (f.prodMk g))
    (n : ℕ) (a : C(↥(CubeBoundary n), A)) (paths : C(↥(CubeBoundary n), C(I, B)))
    (b : C(UnitCube n, B)) (v : C(UnitCube n, T))
    (h₀ : ∀ x : CubeBoundary n, paths x 0 = f (a x))
    (h₁ : ∀ x : CubeBoundary n, paths x 1 = b x)
    (hv : ∀ x : CubeBoundary n, g (a x) = v x) :
    ∃ (w : C(UnitCube n, A)) (γ : C(UnitCube n, C(I, B))),
      (∀ x : CubeBoundary n, w x = a x ∧ γ x = paths x) ∧
      (∀ x, γ x 0 = f (w x) ∧ γ x 1 = b x) ∧
      Nonempty (v.HomotopyRel (g.comp w) (CubeBoundary n)) := by
  let reversePaths : C(↥(CubeBoundary n) × I, B) :=
    paths.uncurry.comp ((ContinuousMap.id _).prodMap
      ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
  obtain ⟨D, hD₀, hD⟩ := cube_homotopy_extension n b reversePaths (by
    intro x
    change paths x (unitInterval.symm 0) = b x
    rw [unitInterval.symm_zero]
    exact h₁ x)
  let d : C(UnitCube n, B) := D.comp ⟨fun x ↦ (x, 1), continuous_id.prodMk continuous_const⟩
  have hdb (x : CubeBoundary n) : d x = f (a x) := by
    change D (x, 1) = _
    rw [hD]
    change paths x (unitInterval.symm 1) = f (a x)
    rw [unitInterval.symm_one]
    exact h₀ x
  obtain ⟨w, hw, ⟨H⟩⟩ := (weakEquivalence_iff_hasRelativeCubeLifting _).1 h
    n a (d.prodMk v) (fun x ↦ Prod.ext (hdb x).symm (hv x))
  let Hbase : C(UnitCube n × I, B) :=
    ⟨fun p ↦ (H (p.2, p.1)).1, continuous_fst.comp (H.continuous.comp continuous_swap)⟩
  let side : C((↥(CubeBoundary n) × I) × I, B) :=
    paths.uncurry.comp ⟨Prod.fst, continuous_fst⟩
  obtain ⟨bd, hb₀, hb₁, hbs⟩ := paste_prism Hbase (b.comp ⟨Prod.fst, continuous_fst⟩) side (by
    intro x t
    change paths x 0 = (H (t, x)).1
    rw [H.eq_fst t x.property]
    exact (h₀ x).trans (hdb x).symm) (by
    intro x t
    exact h₁ x)
  let original : C(UnitCube (n + 1), B) :=
    (D.comp ((ContinuousMap.id _).prodMap
      ⟨unitInterval.symm, unitInterval.continuous_symm⟩)).comp ⟨cubeSucc n, (cubeSucc n).continuous⟩
  obtain ⟨K, _, hK⟩ := cube_homotopy_extension (n + 1) original bd (by
    intro p
    rcases prism_boundary_cases p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, t, rfl⟩
    · rw [hb₀]
      change (H (0, x)).1 = D ((cubeSucc n (prismPoint x 0)).1,
        unitInterval.symm (cubeSucc n (prismPoint x 0)).2)
      rw [H.apply_zero, cubeSucc_prismPoint, unitInterval.symm_zero]
      rfl
    · rw [hb₁]
      change b x = D ((cubeSucc n (prismPoint x 1)).1,
        unitInterval.symm (cubeSucc n (prismPoint x 1)).2)
      rw [cubeSucc_prismPoint, unitInterval.symm_one, hD₀]
    · rw [hbs]
      change paths x t =
        D ((cubeSucc n (prismPoint x.val t)).1, unitInterval.symm (cubeSucc n (prismPoint x.val t)).2)
      rw [cubeSucc_prismPoint, hD]
      change paths x t = paths x (unitInterval.symm (unitInterval.symm t))
      rw [unitInterval.symm_symm])
  let γ : C(UnitCube n, C(I, B)) :=
    (K.comp ⟨fun p ↦ (prismPoint p.1 p.2, 1),
      ((cubeSucc n).symm.continuous.prodMk continuous_const)⟩).curry
  have hγ₀ (x : UnitCube n) : γ x 0 = f (w x) := by
    change K (prismPoint x 0, 1) = _
    rw [hK ⟨_, prismPoint_boundary (Or.inr (Or.inl rfl))⟩, hb₀]
    change (H (1, x)).1 = _
    rw [H.apply_one]
    rfl
  have hγ₁ (x : UnitCube n) : γ x 1 = b x := by
    change K (prismPoint x 1, 1) = b x
    rw [hK ⟨_, prismPoint_boundary (Or.inr (Or.inr rfl))⟩, hb₁]
    rfl
  refine ⟨w, γ, ?_, fun x ↦ ⟨hγ₀ x, hγ₁ x⟩, ⟨?_⟩⟩
  · intro x
    refine ⟨hw x, ContinuousMap.ext fun t ↦ ?_⟩
    change K (prismPoint x.val t, 1) = paths x t
    rw [hK ⟨_, prismPoint_boundary (Or.inl x.property)⟩, hbs]
    rfl
  · exact {
      toHomotopy := {
        toFun := fun p ↦ (H p).2
        continuous_toFun := continuous_snd.comp H.continuous
        map_zero_left := fun x ↦ congrArg Prod.snd (H.apply_zero x)
        map_one_left := fun x ↦ congrArg Prod.snd (H.apply_one x) }
      prop' := fun t x hx ↦ congrArg Prod.snd (H.eq_fst t hx) }

/-- A product comparison on total spaces gives a weak equivalence from
each homotopy fiber to the second factor. -/
theorem fiberProjection_weakEquivalence {A B T : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T]
    (f : C(A, B)) (g : C(A, T)) (b : B) (h : IsWeakEquivalence (f.prodMk g)) :
    IsWeakEquivalence (g.comp (fiberProjection f b)) := by
  apply (weakEquivalence_iff_hasRelativeCubeLifting _).2
  intro n boundary v hv
  let path : C(HomotopyFiber f b, C(I, B)) :=
    ⟨fun p ↦ p.val.2, continuous_snd.comp continuous_subtype_val⟩
  obtain ⟨w, γ, hbd, hends, H⟩ := extendFiberPaths f g h n
    ((fiberProjection f b).comp boundary) (path.comp boundary) (ContinuousMap.const _ b) v
    (fun x ↦ (boundary x).property.1) (fun x ↦ (boundary x).property.2) hv
  let z : C(UnitCube n, HomotopyFiber f b) :=
    ⟨fun x ↦ ⟨(w x, γ x), hends x |>.1, hends x |>.2⟩,
      (w.continuous.prodMk γ.continuous).subtype_mk _⟩
  exact ⟨z, fun x ↦ Subtype.ext (Prod.ext (hbd x).1 (hbd x).2), H⟩

section WeakEquivalenceHomology

variable {A B : TopCat.{u}} (f : A ⟶ B)

private def MappingPaths : TopCat.{u} :=
  TopCat.of {p : A × C(I, B) // p.2 0 = f p.1}

private def mappingPathsTarget : MappingPaths f ⟶ B :=
  TopCat.ofHom ⟨fun p ↦ p.val.2 1,
    (continuous_eval_const 1).comp (continuous_snd.comp continuous_subtype_val)⟩

private def mappingPathsSource : A ⟶ MappingPaths f :=
  TopCat.ofHom ⟨fun a ↦ ⟨(a, ContinuousMap.const I (f a)), rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.hom.continuous)).subtype_mk _⟩

private lemma mappingPaths_factor : mappingPathsSource f ≫ mappingPathsTarget f = f := by
  ext x
  rfl

private theorem mappingPathsTarget_cubeLift (h : IsWeakEquivalence f.hom) (n : ℕ)
    (a : C(↥(CubeBoundary n), MappingPaths f)) (b : C(UnitCube n, B))
    (hab : ∀ x : CubeBoundary n, mappingPathsTarget f (a x) = b x) :
    ∃ z : C(UnitCube n, MappingPaths f),
      (∀ x : CubeBoundary n, z x = a x) ∧
      (∀ x : UnitCube n, mappingPathsTarget f (z x) = b x) := by
  let g : C(A, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit
  let e := (Homeomorph.prodPUnit B).symm
  have hfg : IsWeakEquivalence (f.hom.prodMk g) :=
    (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_comp
      f.hom (e : C(B, B × PUnit.{u + 1}))
      ((whiteheadCompatibility _).1 h) (homeomorph_weakHomotopyEquivalence e))
  let first : C(MappingPaths f, A) := ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩
  let path : C(MappingPaths f, C(I, B)) := ⟨fun p ↦ p.val.2, continuous_snd.comp continuous_subtype_val⟩
  obtain ⟨w, γ, hbd, he, _⟩ := extendFiberPaths f.hom g hfg n (first.comp a) (path.comp a)
    b (ContinuousMap.const _ PUnit.unit) (fun x ↦ (a x).property) hab (fun _ ↦ rfl)
  let z : C(UnitCube n, MappingPaths f) :=
    ⟨fun x ↦ ⟨(w x, γ x), (he x).1⟩, (w.continuous.prodMk γ.continuous).subtype_mk _⟩
  exact ⟨z, fun x ↦ Subtype.ext (Prod.ext (hbd x).1 (hbd x).2), fun x ↦ (he x).2⟩

open KTheoryFoundations.Topology (realizationSubcomplexClosedEmbedding)
open P202.Topology.DiskCylinder (cube cube_boundary)
open private Positive standardSimplex_boundary_range realizationDiskHomeomorph
  realizationDiskHomeomorph_positive
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def simplexCube (n : ℕ) : SSet.toTop.obj (Δ[n] : SSet.{u}) ≃ₜ UnitCube n :=
  (SimplexCategory.toTopHomeo ⦋n⦌).trans ((realizationDiskHomeomorph n).symm.trans (cube n))

private abbrev simplexBoundaryInclusion (n : ℕ) :=
  SSet.toTop.{u}.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι

private theorem simplexCube_mem_boundary (n : ℕ) (x : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    simplexCube n x ∈ CubeBoundary n ↔
      ¬ Positive (SimplexCategory.toTopHomeo ⦋n⦌ x) := by
  let d := (realizationDiskHomeomorph n).symm (SimplexCategory.toTopHomeo ⦋n⦌ x)
  change cube n d ∈ CubeBoundary n ↔ _
  rw [cube_boundary]
  have h := realizationDiskHomeomorph_positive n d
  rw [(realizationDiskHomeomorph n).apply_symm_apply] at h
  rw [h]
  have hd : ‖d.val‖ ≤ 1 := by
    have hm : d.val ∈ Metric.closedBall 0 1 := d.property
    simpa only [Metric.mem_closedBall, dist_zero_right] using hm
  exact ⟨fun e ↦ by rw [e]; exact lt_irrefl _, fun h' ↦ le_antisymm hd (le_of_not_gt h')⟩

private theorem simplexBoundaryCube_range (n : ℕ) :
    Set.range (simplexCube n ∘ simplexBoundaryInclusion.{u} n) = CubeBoundary n := by
  ext x
  let p := (simplexCube n).symm x
  have he : simplexCube n p = x := (simplexCube n).apply_symm_apply x
  rw [← he, simplexCube_mem_boundary]
  have hr := standardSimplex_boundary_range.{u} n
  constructor
  · rintro ⟨q, hq⟩
    have hp : simplexBoundaryInclusion.{u} n q = p := (simplexCube n).injective hq
    have hm : SimplexCategory.toTopHomeo ⦋n⦌ p ∈
        Set.range (SimplexCategory.toTopHomeo ⦋n⦌ ∘ simplexBoundaryInclusion.{u} n) :=
      ⟨q, congrArg (SimplexCategory.toTopHomeo ⦋n⦌) hp⟩
    rw [hr] at hm
    exact hm
  · intro hp
    have hm : SimplexCategory.toTopHomeo ⦋n⦌ p ∈
        Set.range (SimplexCategory.toTopHomeo ⦋n⦌ ∘ simplexBoundaryInclusion.{u} n) := by
      rw [hr]
      exact hp
    obtain ⟨q, hq⟩ := hm
    exact ⟨q, congrArg (simplexCube n) ((SimplexCategory.toTopHomeo ⦋n⦌).injective hq)⟩

private def simplexBoundaryCube (n : ℕ) :
    SSet.toTop.obj (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) ≃ₜ ↥(CubeBoundary n) := by
  have he := (simplexCube n).isEmbedding.comp
    (realizationSubcomplexClosedEmbedding (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)).isEmbedding
  exact he.toHomeomorph.trans (Homeomorph.setCongr (simplexBoundaryCube_range n))

private theorem mappingPathsTarget_simplexLift (h : IsWeakEquivalence f.hom) (n : ℕ) :
    HasLiftingProperty (simplexBoundaryInclusion.{u} n) (mappingPathsTarget f) := by
  constructor
  intro a b sq
  let e := simplexCube.{u} n
  let e₀ := simplexBoundaryCube.{u} n
  let a' := a.hom.comp (e₀.symm : C(↥(CubeBoundary n), SSet.toTop.obj _))
  let b' := b.hom.comp (e.symm : C(UnitCube n, SSet.toTop.obj (Δ[n] : SSet.{u})))
  have coord (x : SSet.toTop.obj (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)) :
      (e₀ x).val = e (simplexBoundaryInclusion.{u} n x) := rfl
  obtain ⟨z, hz₀, hz₁⟩ := mappingPathsTarget_cubeLift f h n a' b' (by
    intro x
    have hx : e.symm x.val = simplexBoundaryInclusion.{u} n (e₀.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply, ← coord, e₀.apply_symm_apply]
    change mappingPathsTarget f (a (e₀.symm x)) = b (e.symm x.val)
    rw [hx]
    exact (congrArg (fun q ↦ q (e₀.symm x)) sq.w))
  refine ⟨⟨TopCat.ofHom (z.comp (e : C(SSet.toTop.obj (Δ[n] : SSet.{u}), UnitCube n))), ?_, ?_⟩⟩
  · ext x
    change z (e (simplexBoundaryInclusion.{u} n x)) = a x
    rw [← coord, hz₀]
    change a (e₀.symm (e₀ x)) = a x
    rw [e₀.symm_apply_apply]
  · ext x
    change mappingPathsTarget f (z (e x)) = b x
    rw [hz₁]
    change b (e.symm (e x)) = b x
    rw [e.symm_apply_apply]

private theorem singularMappingPathsTarget_rlp (h : IsWeakEquivalence f.hom) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (TopCat.toSSet.map (mappingPathsTarget f)) := by
  rw [SSet.rlp_monomorphisms]
  intro _ _ i hi
  cases hi with
  | mk n =>
    exact (sSetTopAdj.hasLiftingProperty_iff _ _).1 (mappingPathsTarget_simplexLift f h n)

private def mappingPathsRetract : MappingPaths f ⟶ A :=
  TopCat.ofHom ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩

private def mappingPathsDeformation :
    TopCat.Homotopy (𝟙 (MappingPaths f)) (mappingPathsRetract f ≫ mappingPathsSource f) := by
  let shrink (t : I) : C(I, I) := ⟨fun s ↦ unitInterval.symm t * s, continuous_const.mul continuous_id⟩
  exact {
    toFun q := ⟨(q.2.val.1, q.2.val.2.comp (shrink q.1)), by
      change q.2.val.2 (unitInterval.symm q.1 * 0) = f q.2.val.1
      simpa using q.2.property⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).mul continuous_snd))
    map_zero_left := by
      intro p
      exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s ↦ by
        change p.val.2 (unitInterval.symm 0 * s) = p.val.2 s
        simp))
    map_one_left := by
      intro p
      exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s ↦ by
        change p.val.2 (unitInterval.symm 1 * s) = f p.val.1
        simpa using p.property)) }

private def mappingPathsRetract_source :
    TopCat.Homotopy (mappingPathsSource f ≫ mappingPathsRetract f) (𝟙 A) := by
  have e : mappingPathsSource f ≫ mappingPathsRetract f = 𝟙 A := by ext x; rfl
  rw [e]
  exact ContinuousMap.Homotopy.refl _

private theorem mappingPathsSource_homologyIso (n : ℤ) :
    IsIso ((integralHomology n).map (mappingPathsSource f)) :=
  (P202.PrismHomotopy.homologyIso ℤ ℤ _ _ (mappingPathsRetract_source f)
    (mappingPathsDeformation f).symm n).1

open private weakEquivalence_of_homotopyInverse
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private theorem mappingPathsSource_weakEquivalence :
    IsWeakEquivalence (mappingPathsSource f).hom :=
  weakEquivalence_of_homotopyInverse _ ⟨(mappingPathsRetract f).hom,
    ⟨mappingPathsRetract_source f⟩, ⟨(mappingPathsDeformation f).symm⟩⟩

open P202Specs.SingularChains (finsuppFunctor degreeEmbedding)
open private simplicialHomotopyInverse_of_lifts from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

private abbrev ordinarySimplicialChains : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  (SimplicialObject.whiskering _ _).obj (finsuppFunctor ℤ ℤ) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _ ⋙ (degreeEmbedding 0).extendFunctor _

private theorem homologyIso_of_simplicial_lifts {S T : SSet.{u}} (p : S ⟶ T)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (n : ℤ) :
    IsIso ((ordinarySimplicialChains ⋙ HomologicalComplex.homologyFunctor _ _ n).map p) := by
  obtain ⟨s, hs, ⟨H⟩⟩ := simplicialHomotopyInverse_of_lifts p hp
  let F := ordinarySimplicialChains ⋙ HomologicalComplex.homologyFunctor _ _ n
  have hh : F.map (𝟙 S) = F.map (p ≫ s) :=
    ((H.toSimplicialObjectHomotopy.whiskerRight (finsuppFunctor ℤ ℤ)).toChainHomotopy.extend
      (degreeEmbedding 0)).homologyMap_eq n
  exact ⟨⟨F.map s, (F.map_comp p s).symm.trans (hh.symm.trans (F.map_id S)),
    (F.map_comp s p).symm.trans ((congrArg F.map hs).trans (F.map_id T))⟩⟩

/-- Ordinary integral singular homology inverts weak homotopy equivalences. -/
theorem weakEquivalence_homologyIso (h : IsWeakEquivalence f.hom) (n : ℤ) :
    IsIso ((integralHomology n).map f) := by
  have : IsIso ((integralHomology n).map (mappingPathsSource f)) :=
    mappingPathsSource_homologyIso f n
  have : IsIso ((integralHomology n).map (mappingPathsTarget f)) :=
    homologyIso_of_simplicial_lifts _ (singularMappingPathsTarget_rlp f h) n
  rw [← mappingPaths_factor f, Functor.map_comp]
  infer_instance

end WeakEquivalenceHomology

/-- The homotopy fiber of a row augmentation over a point of its base row. -/
abbrev rowFiber {k : SimplexCategoryᵒᵖ} (b : (realizedRows X).space.obj k) : TopCat.{u} :=
  TopCat.of (HomotopyFiber (L.realizedAugmentation.app k).hom b)

/-- The actual map induced on row fibers by a simplicial operator. -/
def restrictFiber {k l : SimplexCategoryᵒᵖ} (f : k ⟶ l)
    (b : (realizedRows X).space.obj k) :
    rowFiber L b ⟶ rowFiber L ((realizedRows X).space.map f b) :=
  TopCat.ofHom (fiberMap (L.realizedRows.map f).hom ((realizedRows X).space.map f).hom
    (congrArg TopCat.Hom.hom (L.realizedAugmentation.naturality f).symm) b)

/-- Evaluate a row fiber at a vertex of the horizontal simplex. -/
def fiberVertex {k : SimplexCategory} (b : (realizedRows X).space.obj (op k))
    (i : Fin (k.len + 1)) : rowFiber L b ⟶ moduleSpace L :=
  TopCat.ofHom (fiberProjection (L.realizedAugmentation.app (op k)).hom b) ≫
    kRealization.map (L.vertex i)

open private coarsen from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
open private continuous_kification_of_small_compact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback

private theorem coarsen_weakEquivalence (Y : TopCat.{u}) :
    IsWeakEquivalence (⟨id, coarsen Y⟩ : C(TopologyModelSpec.kification Y, Y)) := by
  apply (weakEquivalence_iff_hasRelativeCubeLifting _).2
  intro n boundary v hv
  let w : C(UnitCube n, TopologyModelSpec.kification Y) :=
    ⟨v, continuous_kification_of_small_compact v⟩
  refine ⟨w, fun x ↦ (hv x).symm, ?_⟩
  exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩

section FiberWeakEquivalence

open private weakHomotopyEquivalence_of_precomp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private def pointMap {B : TopCat.{u}} (b : B) : TopCat.of PUnit.{u + 1} ⟶ B :=
  TopCat.ofHom (ContinuousMap.const _ b)

private def fiberSubspaceHomeomorph {A B : TopCat.{u}} (f : A ⟶ B) (b : B) :
    PathPullbackSpec.subspace f (pointMap b) ≃ₜ HomotopyFiber f.hom b where
  toFun p := ⟨(p.val.1, p.val.2.2), p.property⟩
  invFun p := ⟨(p.val.1, PUnit.unit, p.val.2), p.property⟩
  left_inv := by rintro ⟨⟨_, ⟨⟨⟩, _⟩⟩, _⟩; rfl
  right_inv := by intro p; rfl
  continuous_toFun := ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).comp
    continuous_subtype_val).subtype_mk _

private def fiberCoarsen {A B : TopCat.{u}} (f : A ⟶ B) (b : B) :
    C(PathPullbackSpec.space f (pointMap b), HomotopyFiber f.hom b) := by
  let raw := PathPullbackSpec.subspace f (pointMap b)
  let e : C(PathPullbackSpec.space f (pointMap b), raw) := ⟨id, coarsen raw⟩
  let q : C(raw, HomotopyFiber f.hom b) := fiberSubspaceHomeomorph f b
  exact q.comp e

private theorem fiberCoarsen_weakEquivalence {A B : TopCat.{u}} (f : A ⟶ B) (b : B) :
    IsWeakEquivalence (fiberCoarsen f b) :=
  (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_comp _ _
    ((whiteheadCompatibility _).1 (coarsen_weakEquivalence (PathPullbackSpec.subspace f (pointMap b))))
    (homeomorph_weakHomotopyEquivalence (fiberSubspaceHomeomorph f b)))

/-- A strictly commuting square with weak equivalences on source and target
induces a weak equivalence on the actual path fibers. -/
theorem fiberMap_weakEquivalence {A B A' B' : TopCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (c : B ⟶ B') (h : f ≫ c = a ≫ f') (b : B)
    (ha : IsWeakEquivalence a.hom) (hc : IsWeakEquivalence c.hom) :
    IsWeakEquivalence (fiberMap a.hom c.hom (congrArg TopCat.Hom.hom h) b) := by
  let P : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let j : P ⟶ P := 𝟙 _
  have hpoint : pointMap b ≫ c = j ≫ pointMap (c b) := by ext x; rfl
  let e := PathPullbackSpec.map a j c h hpoint
  have he : IsWeakEquivalence e.hom := by
    apply (weakEquivalence_iff_hasRelativeCubeLifting _).2
    apply Topology.PathPullback.map_hasRelativeCubeLifting
    · exact (weakEquivalence_iff_hasRelativeCubeLifting _).1 ha
    · exact (weakEquivalence_iff_hasRelativeCubeLifting _).1
        ((whiteheadCompatibility _).2 (homeomorph_weakHomotopyEquivalence (Homeomorph.refl P)))
    · exact (weakEquivalence_iff_hasRelativeCubeLifting _).1 hc
  let m := fiberMap a.hom c.hom (congrArg TopCat.Hom.hom h) b
  have eq : m.comp (fiberCoarsen f b) = (fiberCoarsen f' (c b)).comp e.hom := by
    ext p : 1
    rfl
  apply (whiteheadCompatibility _).2
  apply weakHomotopyEquivalence_of_precomp (fiberCoarsen f b) m
    ((whiteheadCompatibility _).1 (fiberCoarsen_weakEquivalence f b))
  rw [eq]
  exact P202.Topology.weakHomotopyEquivalence_comp _ _
    ((whiteheadCompatibility _).1 he)
    ((whiteheadCompatibility _).1 (fiberCoarsen_weakEquivalence f' (c b)))

end FiberWeakEquivalence

/-- For every bar row, its last vertex identifies the homotopy fiber of the
augmentation with the module space up to weak homotopy equivalence. -/
theorem lastFiberVertex_weakEquivalence (hX : IsSegal X) (hL : L.IsSegal)
    (k : SimplexCategory) (b : (realizedRows X).space.obj (op k)) :
    IsWeakEquivalence (fiberVertex L b (Fin.last k.len)).hom := by
  let A := L.realizedRows.obj (op k)
  let B := (realizedRows X).space.obj (op k)
  let T := moduleSpace L
  let f := L.realizedAugmentation.app (op k)
  let g := kRealization.map (L.vertex (Fin.last k.len))
  let c := DerivedBarSegalComparisonSpec.moduleChart (L.augmentation.app (op k))
    (L.vertex (Fin.last k.len))
  let q : C(TopologyModelSpec.compactlyGeneratedProduct B T, B × T) :=
    ⟨id, coarsen (TopCat.of (B × T))⟩
  have h : IsWeakEquivalence (q.comp c.hom) :=
    (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_comp c.hom q
      ((whiteheadCompatibility _).1 (realizedModuleChart_weakEquivalence L hX hL k))
      ((whiteheadCompatibility _).1 (coarsen_weakEquivalence (TopCat.of (B × T)))))
  exact fiberProjection_weakEquivalence f.hom g.hom b h

@[reassoc]
theorem restrictFiber_vertex {k l : SimplexCategory} (f : l ⟶ k)
    (b : (realizedRows X).space.obj (op k)) (i : Fin (l.len + 1)) :
    restrictFiber L f.op b ≫ fiberVertex L ((realizedRows X).space.map f.op b) i =
      fiberVertex L b (f.toOrderHom i) := by
  have he : L.realizedRows.map f.op ≫ kRealization.map (L.vertex i) =
      kRealization.map (L.vertex (f.toOrderHom i)) := by
    change kRealization.map (L.rows.map f.op) ≫
      kRealization.map (L.rows.map (SimplexCategory.const ⦋0⦌ l i).op) = _
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  ext p
  exact congrArg (fun g : L.realizedRows.obj (op k) ⟶ moduleSpace L ↦ g p.val.1) he

/-- Once the last-vertex comparisons are homology isomorphisms, the
translation hypothesis identifies the homology of every row fiber
with that of the module, through each vertex. -/
theorem fiberVertex_homologyIso
    (hlast : ∀ (k : SimplexCategory) (b : (realizedRows X).space.obj (op k)) (q : ℤ),
      IsIso ((integralHomology q).map (fiberVertex L b (Fin.last k.len))))
    (htrans : TranslationsInduceHomologyIsos L)
    {k : SimplexCategory} (b : (realizedRows X).space.obj (op k))
    (i : Fin (k.len + 1)) (q : ℤ) :
    IsIso ((integralHomology q).map (fiberVertex L b i)) := by
  let edge : ⦋1⦌ ⟶ k := SimplexCategory.mkOfLe i (Fin.last k.len) (Fin.le_last i)
  let m := (realizedRows X).space.map edge.op b
  let H := integralHomology.{u} q
  have hi : restrictFiber L edge.op b ≫ translationInput L m =
      fiberVertex L b (Fin.last k.len) :=
    restrictFiber_vertex L edge b (1 : Fin 2)
  have ho : restrictFiber L edge.op b ≫ translationOutput L m = fiberVertex L b i :=
    restrictFiber_vertex L edge b (0 : Fin 2)
  have : IsIso (H.map (translationInput L m)) := hlast ⦋1⦌ m q
  have : IsIso (H.map (restrictFiber L edge.op b) ≫ H.map (translationInput L m)) := by
    rw [← Functor.map_comp, hi]
    exact hlast k b q
  have : IsIso (H.map (restrictFiber L edge.op b)) :=
    IsIso.of_isIso_comp_right _ (H.map (translationInput L m))
  have : IsIso (H.map (translationOutput L m)) := htrans m q
  change IsIso (H.map (fiberVertex L b i))
  rw [← ho, Functor.map_comp]
  infer_instance

/-- Every simplicial operator induces an isomorphism on the homology of
row fibers, given the last-vertex comparisons and the translation condition. -/
theorem restrictFiber_homologyIso
    (hlast : ∀ (k : SimplexCategory) (b : (realizedRows X).space.obj (op k)) (q : ℤ),
      IsIso ((integralHomology q).map (fiberVertex L b (Fin.last k.len))))
    (htrans : TranslationsInduceHomologyIsos L)
    {k l : SimplexCategory} (f : l ⟶ k) (b : (realizedRows X).space.obj (op k)) (q : ℤ) :
    IsIso ((integralHomology q).map (restrictFiber L f.op b)) := by
  let H := integralHomology.{u} q
  let t := fiberVertex L ((realizedRows X).space.map f.op b) (Fin.last l.len)
  have : IsIso (H.map t) := hlast l _ q
  have : IsIso (H.map (restrictFiber L f.op b) ≫ H.map t) := by
    rw [← Functor.map_comp]
    exact (congrArg (fun e ↦ IsIso (H.map e)) (restrictFiber_vertex L f b (Fin.last l.len))).mpr
      (fiberVertex_homologyIso L hlast htrans b _ q)
  exact IsIso.of_isIso_comp_right _ (H.map t)

/-- All row transports in the coherent bar induce integral homology
isomorphisms under the translation hypothesis. -/
theorem rowTransport_homologyIso
    (hX : IsSegal X) (hL : L.IsSegal) (htrans : TranslationsInduceHomologyIsos L)
    {k l : SimplexCategory} (f : l ⟶ k) (b : (realizedRows X).space.obj (op k)) (q : ℤ) :
    IsIso ((integralHomology q).map (restrictFiber L f.op b)) :=
  restrictFiber_homologyIso L
    (fun k b n ↦ weakEquivalence_homologyIso _ (lastFiberVertex_weakEquivalence L hX hL k b) n)
    htrans f b q

/-- The actual maps of integral singular chains on row fibers become
invertible after localization at quasi-isomorphisms. -/
theorem rowTransport_quasiIso
    (hX : IsSegal X) (hL : L.IsSegal) (htrans : TranslationsInduceHomologyIsos L)
    {k l : SimplexCategory} (f : l ⟶ k) (b : (realizedRows X).space.obj (op k)) :
    QuasiIso (TopologyModelSpec.integralChains.map (restrictFiber L f.op b)) := by
  constructor
  intro q
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).2
    (rowTransport_homologyIso L hX hL htrans f b q)

/-- The reduced base row in degree zero is a point, so every path in that
row is constant and the row fiber is the module space. -/
def zeroRowFiberIso (b : (realizedRows X).space.obj (op ⦋0⦌)) :
    rowFiber L b ≅ moduleSpace L := by
  let B := (realizedRows X).space.obj (op ⦋0⦌)
  let f := L.realizedAugmentation.app (op ⦋0⦌)
  have hb (y : B) : y = b :=
    ((realizedRows X).eq_zero y).trans ((realizedRows X).eq_zero b).symm
  exact TopCat.isoOfHomeo {
    toFun := fun p ↦ p.val.1
    invFun := fun t ↦ ⟨(t, ContinuousMap.const I b), (hb (f t)).symm, rfl⟩
    left_inv := by
      intro p
      exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ (hb (p.val.2 t)).symm))
    right_inv := fun _ ↦ rfl
    continuous_toFun := (fiberProjection f.hom b).continuous
    continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }

theorem zeroRowFiberIso_hom (b : (realizedRows X).space.obj (op ⦋0⦌)) :
    (zeroRowFiberIso L b).hom = fiberVertex L b 0 := by
  have hv : L.vertex (n := ⦋0⦌) 0 = 𝟙 L.space := by
    simp [BarModuleDiagram.vertex]
  ext p
  change p.val.1 = kRealization.map (L.vertex (n := ⦋0⦌) 0) p.val.1
  have he := (congrArg kRealization.map hv).trans (kRealization.map_id L.space)
  exact (congrArg (fun g : kRealization.obj L.space ⟶ kRealization.obj L.space ↦
    g p.val.1) he).symm

open HomotopyColimitSpec (realizationInclusion realizationIntegrand realizationIntegrandMap
  realizeSimplicialSpace realizeDegrees simplicialHomotopyColimitComparison
  homotopyColimit homotopyColimitInclusion simplexFirstVertex)
open private compactTest from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
open private realizationIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison

/-- The product with a compact Hausdorff parameter already has the
compactly generated topology. -/
private def kProductCompactIso (A K : TopCat.{u}) [CompactlyGeneratedSpace A]
    [CompactSpace K] [T2Space K] : kProd A K ≅ TopCat.of (A × K) := by
  let B := TopCat.of (A × K)
  refine TopCat.isoOfHomeo {
    toEquiv := Equiv.refl B
    continuous_toFun := coarsen B
    continuous_invFun := ?_ }
  let F : A → C(K, TopologyModelSpec.kification B) := fun a ↦
    ⟨fun t ↦ (a, t), compactTest B (CompHaus.of K)
      ⟨fun t ↦ (a, t), continuous_const.prodMk continuous_id⟩⟩
  have hc : Continuous F := by
    apply continuous_from_uCompactlyGeneratedSpace F
    intro J p
    apply ContinuousMap.continuous_of_continuous_uncurry
    let S := CompHaus.of (J × K)
    exact compactTest B S ⟨fun q : J × K ↦ (p q.1, q.2),
      p.continuous.prodMap continuous_id⟩
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F, hc⟩

private def barIntegrandIso (D : SimplicialObject SSet.{u}) :
    realizationDiagram (D ⋙ kRealization) ≅ realizationIntegrand (D ⋙ SSet.toTop) :=
  NatIso.ofComponents (fun n ↦ NatIso.ofComponents (fun m ↦ by
    let A := SSet.toTop.obj (D.obj n)
    let K := SimplexCategory.toTop.{u}.obj m
    letI : CompactSpace K := by
      change CompactSpace (ULift.{u} (StdSimplex ℝ (Fin (m.len + 1))))
      infer_instance
    letI : T2Space K := by
      let : T2Space (StdSimplex ℝ (Fin (m.len + 1))) :=
        (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
      change T2Space (ULift.{u} (StdSimplex ℝ (Fin (m.len + 1))))
      infer_instance
    change kProd (kRealization.obj (D.obj n)) K ≅ TopCat.of (A × K)
    letI : CompactlyGeneratedSpace A := Topology.compactlyGeneratedRealization (D.obj n)
    exact
      { hom := kProdMap (realizationIso (D.obj n)).hom (𝟙 _) ≫ (kProductCompactIso A K).hom
        inv := (kProductCompactIso A K).inv ≫ kProdMap (realizationIso (D.obj n)).inv (𝟙 _)
        hom_inv_id := by apply TopCat.hom_ext; exact ContinuousMap.ext (fun p ↦ rfl)
        inv_hom_id := by apply TopCat.hom_ext; exact ContinuousMap.ext (fun p ↦ rfl) }) (by
    intro m m' f
    ext p
    rfl)) (by
    intro n n' f
    ext m p : 2
    rfl)

/-- The bar coend and the ordinary coend of the same row realizations
agree by the identity on each simplex chart. -/
def barOrdinaryRealizationIso :
    (SimplicialObject.whiskering _ _).obj kRealization ⋙ barRealizationFunctor.{u} ≅
      realizeDegrees.{u} ⋙ realizeSimplicialSpace :=
  NatIso.ofComponents (fun D ↦ (coendFunctor _ _).mapIso (barIntegrandIso D)) (by
    intro D E f
    change coend.map (realizationDiagramMap (Functor.whiskerRight f kRealization)) ≫
          coend.map (barIntegrandIso E).hom =
      coend.map (barIntegrandIso D).hom ≫
        coend.map (realizationIntegrandMap (Functor.whiskerRight f SSet.toTop))
    rw [coend.map_comp, coend.map_comp]
    congr 1)

theorem barOrdinaryRealizationIso_chart (D : SimplicialObject SSet.{u})
    (k : SimplexCategory) (x : (D ⋙ kRealization).obj (op k)) (t : simplex.obj k) :
    barOrdinaryRealizationIso.hom.app D (characteristic (D ⋙ kRealization) k (x, t)) =
      realizationInclusion (D ⋙ SSet.toTop) k (x, t) := by
  have e := coend.ι_map (barIntegrandIso D).hom k
  exact (congrArg (fun g ↦ g (x, t)) e).trans (by rfl)

/-- The homotopy-colimit map to the actual bar coend. -/
def hocolimToBarRealization (D : SimplicialObject SSet.{u}) :
    homotopyColimit.{u,0,0}.obj (D ⋙ SSet.toTop) ⟶ realize (D ⋙ kRealization) :=
  simplicialHomotopyColimitComparison (D ⋙ SSet.toTop) ≫ barOrdinaryRealizationIso.inv.app D

theorem hocolimToBarRealization_weakEquivalence (D : SimplicialObject SSet.{u}) :
    IsWeakEquivalence (hocolimToBarRealization D).hom :=
  (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_comp _ _
    ((whiteheadCompatibility _).1 (Topology.simplicialComparison_weakEquivalence D))
    (homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso (barOrdinaryRealizationIso.app D).symm)))

theorem hocolimToBarRealization_stage (D : SimplicialObject SSet.{u})
    (n : SimplexCategory) (x : (D ⋙ SSet.toTop).obj (op n)) :
    hocolimToBarRealization D (homotopyColimitInclusion.{u,0,0} (D ⋙ SSet.toTop) (op n) x) =
      characteristic (D ⋙ kRealization) n (x, simplexFirstVertex n) := by
  let e := TopCat.homeoOfIso (barOrdinaryRealizationIso.app D)
  apply e.injective
  calc
    _ = simplicialHomotopyColimitComparison (D ⋙ SSet.toTop)
        (homotopyColimitInclusion.{u,0,0} (D ⋙ SSet.toTop) (op n) x) :=
      e.apply_symm_apply _
    _ = realizationInclusion (D ⋙ SSet.toTop) n (x, simplexFirstVertex n) :=
      Topology.simplicialComparison_onStages _ _ _
    _ = _ := (barOrdinaryRealizationIso_chart D n x (simplexFirstVertex n)).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem hocolimToBarRealization_naturality {D E : SimplicialObject SSet.{u}} (f : D ⟶ E) :
    hocolimToBarRealization D ≫ realizeMap (Functor.whiskerRight f kRealization) =
      homotopyColimit.{u,0,0}.map (Functor.whiskerRight f SSet.toTop) ≫ hocolimToBarRealization E := by
  let α := Functor.whiskerRight f SSet.toTop
  have h := barOrdinaryRealizationIso.{u}.inv.naturality f
  change realizeSimplicialSpace.map α ≫ barOrdinaryRealizationIso.inv.app E =
    barOrdinaryRealizationIso.inv.app D ≫ realizeMap (Functor.whiskerRight f kRealization) at h
  unfold hocolimToBarRealization
  rw [Category.assoc, ← h, ← Category.assoc, Topology.simplicialComparison_naturality α,
    Category.assoc]

private abbrev hocolimBarProjection :
    homotopyColimit.{u,0,0}.obj (L.rows ⋙ SSet.toTop) ⟶
      homotopyColimit.{u,0,0}.obj (X.rows ⋙ SSet.toTop) :=
  homotopyColimit.{u,0,0}.map (Functor.whiskerRight L.augmentation SSet.toTop)

private abbrev hocolimBarBasepoint (X : ReducedSimplicialBar.{u}) :
    homotopyColimit.{u,0,0}.obj (X.rows ⋙ SSet.toTop) :=
  homotopyColimitInclusion.{u,0,0} (X.rows ⋙ SSet.toTop) (op ⦋0⦌) (realizedRows X).zero

theorem hocolimBarBasepoint_image :
    hocolimToBarRealization X.rows (hocolimBarBasepoint X) = basepoint (realizedRows X) :=
  hocolimToBarRealization_stage X.rows ⦋0⦌ (realizedRows X).zero

/-- The path fiber of the strict homotopy-colimit projection at the degree-zero
point of its base. -/
abbrev hocolimBarFiber : TopCat.{u} :=
  TopCat.of (HomotopyFiber (hocolimBarProjection L).hom (hocolimBarBasepoint X))

private def changeFiberEndpoint {D E : TopCat.{u}} (f : D ⟶ E) {y z : E} (h : y = z) :
    HomotopyFiber f.hom y ≃ₜ HomotopyFiber f.hom z :=
  h ▸ Homeomorph.refl _

private theorem changeFiberEndpoint_coordinates {D E : TopCat.{u}} (f : D ⟶ E) {y z : E}
    (h : y = z) (p : HomotopyFiber f.hom y) :
    (changeFiberEndpoint f h p).val = p.val := by
  subst z
  rfl

/-- Compare the strict homotopy-colimit fiber with the fiber of the actual
realized bar projection over its distinguished vertex. -/
def hocolimBarFiberComparison : hocolimBarFiber L ⟶ barFiber L :=
  TopCat.ofHom (fiberMap (hocolimToBarRealization L.rows).hom
    (hocolimToBarRealization X.rows).hom
    (congrArg TopCat.Hom.hom (hocolimToBarRealization_naturality L.augmentation).symm)
    (hocolimBarBasepoint X)) ≫
    (TopCat.isoOfHomeo (changeFiberEndpoint (leftBarProjection L)
      (hocolimBarBasepoint_image (X := X)))).hom

theorem hocolimBarFiberComparison_weakEquivalence :
    IsWeakEquivalence (hocolimBarFiberComparison L).hom := by
  let b : realize (realizedRows X).space :=
    hocolimToBarRealization X.rows (hocolimBarBasepoint X)
  let D := TopCat.of (HomotopyFiber (leftBarProjection L).hom b)
  let e : D ≃ₜ barFiber L :=
    changeFiberEndpoint (leftBarProjection L) (hocolimBarBasepoint_image (X := X))
  let q := (TopCat.isoOfHomeo e).hom
  let m : C(hocolimBarFiber L, D) :=
    fiberMap (hocolimToBarRealization L.rows).hom (hocolimToBarRealization X.rows).hom
      (congrArg TopCat.Hom.hom (hocolimToBarRealization_naturality L.augmentation).symm)
      (hocolimBarBasepoint X)
  have h₁ : IsWeakEquivalence m :=
    fiberMap_weakEquivalence (hocolimToBarRealization L.rows)
      (hocolimToBarRealization X.rows) (hocolimToBarRealization_naturality L.augmentation).symm
      (hocolimBarBasepoint X) (hocolimToBarRealization_weakEquivalence L.rows)
      (hocolimToBarRealization_weakEquivalence X.rows)
  exact (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_comp m q.hom
    ((whiteheadCompatibility _).1 h₁) (homeomorph_weakHomotopyEquivalence e))

private def moduleHocolimInclusion : moduleSpace L ⟶ homotopyColimit.{u,0,0}.obj
    (L.rows ⋙ SSet.toTop) :=
  (realizationIso L.space).hom ≫ homotopyColimitInclusion.{u,0,0}
    (L.rows ⋙ SSet.toTop) (op ⦋0⦌)

private theorem moduleHocolimInclusion_projects (t : moduleSpace L) :
    hocolimBarProjection L (moduleHocolimInclusion L t) = hocolimBarBasepoint X := by
  let α := Functor.whiskerRight L.augmentation SSet.toTop
  have h := HomotopyColimitSpec.homotopyColimitInclusion_naturality.{u,0,0} α (op ⦋0⦌)
  exact (congrArg (fun g ↦ g ((realizationIso L.space).hom t)) h).trans
    (congrArg (homotopyColimitInclusion.{u,0,0} (X.rows ⋙ SSet.toTop) (op ⦋0⦌))
      ((realizedRows X).eq_zero (L.realizedAugmentation.app (op ⦋0⦌) t)))

/-- The degree-zero module map into the strict homotopy-colimit fiber. -/
def moduleToHocolimFiber : moduleSpace L ⟶ hocolimBarFiber L :=
  @TopCat.ofHom _ _ (moduleSpace L).str (hocolimBarFiber L).str
    ⟨fun t ↦ ⟨(moduleHocolimInclusion L t, ContinuousMap.const I (hocolimBarBasepoint X)),
        (moduleHocolimInclusion_projects L t).symm, rfl⟩,
      ((moduleHocolimInclusion L).hom.continuous.prodMk continuous_const).subtype_mk _⟩

/-- The map through the strict homotopy colimit gives the specified comparison
to the actual bar fiber. -/
theorem moduleToHocolimFiber_comparison :
    moduleToHocolimFiber L ≫ hocolimBarFiberComparison L = fiberComparison L := by
  ext t
  apply Subtype.ext
  let p := (moduleToHocolimFiber L) t
  let m := fiberMap (hocolimToBarRealization L.rows).hom
    (hocolimToBarRealization X.rows).hom
    (congrArg TopCat.Hom.hom (hocolimToBarRealization_naturality L.augmentation).symm)
    (hocolimBarBasepoint X)
  change (changeFiberEndpoint (leftBarProjection L) (hocolimBarBasepoint_image (X := X))
    (m p)).val = _
  refine (changeFiberEndpoint_coordinates (leftBarProjection L)
    (hocolimBarBasepoint_image (X := X)) (m p)).trans ?_
  refine Prod.ext ?_ (ContinuousMap.ext fun _ ↦ hocolimBarBasepoint_image (X := X))
  exact hocolimToBarRealization_stage L.rows ⦋0⦌ ((realizationIso L.space).hom t)

/-- The strict homotopy-colimit formulation suffices for the integral
homology comparison on the actual realized fiber. -/
theorem fiberComparison_homologyIso_iff (n : ℤ) :
    IsIso ((integralHomology n).map (fiberComparison L)) ↔
      IsIso ((integralHomology n).map (moduleToHocolimFiber L)) := by
  have : IsIso ((integralHomology n).map (hocolimBarFiberComparison L)) :=
    weakEquivalence_homologyIso _ (hocolimBarFiberComparison_weakEquivalence L) n
  rw [← moduleToHocolimFiber_comparison, Functor.map_comp, isIso_comp_right_iff]

open private paths_liftStart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback

private def reversePath {Y : Type u} [TopologicalSpace Y] : C(C(I, Y), C(I, Y)) :=
  ⟨fun α ↦ α.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
    ContinuousMap.continuous_precomp _⟩

@[simp]
private theorem reversePath_apply {Y : Type u} [TopologicalSpace Y] (γ : C(I, Y)) (s : I) :
    reversePath γ s = γ (unitInterval.symm s) := rfl

/-- The mapping-path projection lifts homotopies for arbitrary parameter spaces. -/
private theorem mappingPathsTarget_liftHomotopy {A B Z : TopCat.{u}} (f : A ⟶ B)
    (a : C(Z, MappingPaths f)) (H : C(I × Z, B))
    (ha : ∀ z, mappingPathsTarget f (a z) = H (0, z)) :
    ∃ K : C(I × Z, MappingPaths f),
      (∀ z, K (0, z) = a z) ∧ ∀ s z, mappingPathsTarget f (K (s, z)) = H (s, z) := by
  let γ : C(Z, C(I, B)) := ⟨fun z ↦ (a z).val.2,
    (continuous_snd.comp continuous_subtype_val).comp a.continuous⟩
  let x : C(I × Z, A) := ⟨fun p ↦ (a p.2).val.1,
    (continuous_fst.comp continuous_subtype_val).comp (a.continuous.comp continuous_snd)⟩
  obtain ⟨K, hK₀, hK₁, hK₂⟩ := paths_liftStart (reversePath.comp γ) H (by
    intro z
    change reversePath (γ z) 0 = H (0, z)
    rw [reversePath_apply, unitInterval.symm_zero]
    exact ha z)
  let δ := reversePath.comp K
  have hδ (p : I × Z) : δ p 0 = f (x p) := by
    change reversePath (K p) 0 = _
    rw [reversePath_apply, unitInterval.symm_zero, hK₂ p.1 p.2]
    change reversePath ((a p.2).val.2) 1 = _
    rw [reversePath_apply, unitInterval.symm_one]
    exact (a p.2).property
  refine ⟨⟨fun p ↦ ⟨(x p, δ p), hδ p⟩, (x.continuous.prodMk δ.continuous).subtype_mk _⟩,
    ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change (x (0, z), δ (0, z)) = (a z).val
    apply Prod.ext
    · rfl
    ext t
    change reversePath (K (0, z)) t = _
    rw [hK₀ z]
    change reversePath (reversePath (γ z)) t = _
    simp [γ]
  · intro t z
    change reversePath (K (t, z)) 1 = _
    rw [reversePath_apply, unitInterval.symm_one, hK₁]

open private exists_realizationCylinderIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private def simplicialCylinderEnd (last : Bool) (D : SSet.{u}) : D ⟶ D ⊗ Δ[1] :=
  if last then SSet.ι₁ else SSet.ι₀

@[reassoc]
private theorem simplicialCylinderEnd_comp (last : Bool) {D E : SSet.{u}} (f : D ⟶ E) :
    simplicialCylinderEnd last D ≫ (f ▷ Δ[1]) = f ≫ simplicialCylinderEnd last E := by
  cases last <;> simp [simplicialCylinderEnd]

@[reassoc]
private theorem simplicialCylinderEnd_fst (last : Bool) (D : SSet.{u}) :
    simplicialCylinderEnd last D ≫ fst D Δ[1] = 𝟙 D := by
  cases last <;> simp [simplicialCylinderEnd]

/-- Singular simplices in a mapping-path projection lift a simplicial
homotopy starting at either endpoint. -/
private theorem singularMappingPaths_liftCylinder {A B : TopCat.{u}} (f : A ⟶ B)
    {D : SSet.{u}} (a : D ⟶ TopCat.toSSet.obj (MappingPaths f))
    (H : D ⊗ Δ[1] ⟶ TopCat.toSSet.obj B) (last : Bool)
    (ha : simplicialCylinderEnd last D ≫ H = a ≫ TopCat.toSSet.map (mappingPathsTarget f)) :
    ∃ K : D ⊗ Δ[1] ⟶ TopCat.toSSet.obj (MappingPaths f),
      simplicialCylinderEnd last D ≫ K = a ∧ K ≫ TopCat.toSSet.map (mappingPathsTarget f) = H := by
  let F := SSet.toTop.{u}
  let eH := (sSetTopAdj.homEquiv _ _).symm H
  let ea := (sSetTopAdj.homEquiv _ _).symm a
  obtain ⟨e, he₀, he₁, _⟩ := exists_realizationCylinderIso D
  let τ : C(I, I) := if last then ⟨unitInterval.symm, unitInterval.continuous_symm⟩ else
    ContinuousMap.id I
  have hτ (t : I) : τ (τ t) = t := by
    cases last <;> simp [τ, ContinuousMap.coe_mk, unitInterval.symm_symm]
  let rep : C(I × F.obj D, F.obj D × I) :=
    ⟨fun p ↦ (p.2, τ p.1), continuous_snd.prodMk (τ.continuous.comp continuous_fst)⟩
  let repBack : C(F.obj D × I, I × F.obj D) :=
    ⟨fun p ↦ (τ p.2, p.1), (τ.continuous.comp continuous_snd).prodMk continuous_fst⟩
  let T : C(I × F.obj D, B) := (e.inv ≫ eH).hom.comp rep
  have he : F.map (simplicialCylinderEnd last D) ≫ e.hom =
      Topology.topologicalCylinderEnd (F.obj D) (τ 0) := by
    cases last
    · simpa [simplicialCylinderEnd, τ] using he₀
    · simpa [simplicialCylinderEnd, τ] using he₁
  have htop : F.map (simplicialCylinderEnd last D) ≫ eH = ea ≫ mappingPathsTarget f := by
    have h := congrArg (sSetTopAdj.homEquiv D B).symm ha
    rw [Adjunction.homEquiv_naturality_right_symm,
      Adjunction.homEquiv_naturality_left_symm] at h
    exact h
  have hchart (z : F.obj D) : e.inv (z, τ 0) = F.map (simplicialCylinderEnd last D) z := by
    have h : Topology.topologicalCylinderEnd (F.obj D) (τ 0) ≫ e.inv =
        F.map (simplicialCylinderEnd last D) := by
      rw [← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact congrArg (fun q ↦ q z) h
  obtain ⟨U, hU, hproj⟩ := mappingPathsTarget_liftHomotopy f ea.hom T (by
    intro z
    change mappingPathsTarget f (ea z) = eH (e.inv (z, τ 0))
    rw [hchart]
    exact (congrArg (fun q ↦ q z) htop).symm)
  let V : F.obj (D ⊗ Δ[1]) ⟶ MappingPaths f :=
    TopCat.ofHom (U.comp (repBack.comp e.hom.hom))
  have hv₁ : F.map (simplicialCylinderEnd last D) ≫ V = ea := by
    ext z : 1
    change U (repBack (e.hom (F.map (simplicialCylinderEnd last D) z))) = ea z
    have h := congrArg (fun q ↦ q z) he
    change e.hom (F.map (simplicialCylinderEnd last D) z) = (z, τ 0) at h
    rw [h]
    change U (τ (τ 0), z) = _
    rw [hτ, hU]
  have hv : V ≫ mappingPathsTarget f = eH := by
    ext z : 1
    change mappingPathsTarget f (U (τ (e.hom z).2, (e.hom z).1)) = eH z
    rw [hproj]
    change eH (e.inv ((e.hom z).1, τ (τ (e.hom z).2))) = eH z
    rw [hτ, Prod.eta, Iso.hom_inv_id_apply]
  let K := sSetTopAdj.homEquiv _ _ V
  refine ⟨K, ?_, ?_⟩
  · apply (sSetTopAdj.homEquiv D (MappingPaths f)).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm]
    simpa only [K, Equiv.symm_apply_apply] using hv₁
  · apply (sSetTopAdj.homEquiv (D ⊗ Δ[1]) B).symm.injective
    rw [Adjunction.homEquiv_naturality_right_symm]
    simpa only [K, Equiv.symm_apply_apply] using hv

section SimplicialPullbacks

open P202Specs.SingularChains (finsuppFunctor degreeEmbedding)
open private changeBase from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev simplicialIntegralHomology (q : ℤ) : SSet.{u} ⥤ ModuleCat.{u} ℤ :=
  ordinarySimplicialChains ⋙ HomologicalComplex.homologyFunctor _ _ q

private theorem simplicialIntegralHomology_homotopy {D E : SSet.{u}} {f g : D ⟶ E}
    (h : SSet.Homotopy f g) (q : ℤ) :
    (simplicialIntegralHomology q).map f = (simplicialIntegralHomology q).map g :=
  ((h.toSimplicialObjectHomotopy.whiskerRight (finsuppFunctor ℤ ℤ)).toChainHomotopy.extend
    (degreeEmbedding 0)).homologyMap_eq q

private def simplicialHomotopy {D E : SSet.{u}} {f g : D ⟶ E}
    (h : D ⊗ Δ[1] ⟶ E) (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g) :
    SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

/-- Pullback in a singular mapping-path projection preserves a simplicial
deformation retraction of the domain of a base map. -/
private theorem singularMappingPaths_pullback_homologyIso
    {A B : TopCat.{u}} (f : A ⟶ B) {C D : SSet.{u}} (g : D ⟶ TopCat.toSSet.obj B)
    (v : C ⟶ D) (r : D ⟶ C) (vr : v ≫ r = 𝟙 C)
    (H : D ⊗ Δ[1] ⟶ D) (last : Bool)
    (hstart : simplicialCylinderEnd last D ≫ H = 𝟙 D)
    (hfinish : simplicialCylinderEnd (!last) D ≫ H = r ≫ v)
    (hrel : (v ▷ Δ[1]) ≫ H = fst C Δ[1] ≫ v) (q : ℤ) :
    let p := TopCat.toSSet.map (mappingPathsTarget f)
    let i := changeBase p v (a := v ≫ g) (b := g) rfl
    IsIso ((simplicialIntegralHomology q).map i) := by
  dsimp only
  let p := TopCat.toSSet.map (mappingPathsTarget f)
  let W := pullback p g
  let W₀ := pullback p (v ≫ g)
  let i : W₀ ⟶ W := changeBase p v rfl
  let b : W ⟶ D := pullback.snd p g
  let b₀ : W₀ ⟶ C := pullback.snd p (v ≫ g)
  have ib : i ≫ b = b₀ ≫ v := by simp [i, b, b₀, changeBase]
  let F : W ⊗ Δ[1] ⟶ D := (b ▷ Δ[1]) ≫ H
  have F₀ : simplicialCylinderEnd (!last) _ ≫ F = b ≫ r ≫ v := by
    simp only [F, simplicialCylinderEnd_comp_assoc, hfinish]
  have F₁ : simplicialCylinderEnd last _ ≫ F = b := by
    simp only [F, simplicialCylinderEnd_comp_assoc, hstart, Category.comp_id]
  obtain ⟨K, K₁, hK⟩ := singularMappingPaths_liftCylinder f (pullback.fst p g) (F ≫ g) last
    (by rw [← Category.assoc, F₁, pullback.condition])
  let s : W ⟶ W₀ := pullback.lift (simplicialCylinderEnd (!last) _ ≫ K) (b ≫ r) (by
    rw [Category.assoc, hK, ← Category.assoc, F₀]
    simp only [Category.assoc])
  let N : W ⊗ Δ[1] ⟶ W := pullback.lift K F hK
  have N₀ : simplicialCylinderEnd (!last) _ ≫ N = s ≫ i := by
    apply pullback.hom_ext
    · simp [N, s, i, changeBase]
    · simpa [N, s, i, changeBase, b] using F₀
  have N₁ : simplicialCylinderEnd last _ ≫ N = 𝟙 _ := by
    apply pullback.hom_ext
    · simpa [N] using K₁
    · simpa [N, b] using F₁
  let G : W₀ ⊗ Δ[1] ⟶ C := fst W₀ Δ[1] ≫ b₀
  have hG : (i ▷ Δ[1]) ≫ F = G ≫ v := by
    change (i ▷ Δ[1]) ≫ (b ▷ Δ[1]) ≫ H = (fst W₀ Δ[1] ≫ b₀) ≫ v
    rw [← Category.assoc, ← comp_whiskerRight, ib, comp_whiskerRight,
      Category.assoc, hrel, ← Category.assoc, whiskerRight_fst, Category.assoc]
  let N' : W₀ ⊗ Δ[1] ⟶ W₀ := pullback.lift ((i ▷ Δ[1]) ≫ K) G (by
    rw [Category.assoc, hK, ← Category.assoc, hG, Category.assoc])
  have N'₀ : simplicialCylinderEnd (!last) _ ≫ N' = i ≫ s := by
    apply pullback.hom_ext
    · simp only [N', s, Category.assoc, pullback.lift_fst]
      rw [simplicialCylinderEnd_comp_assoc]
    · change (simplicialCylinderEnd (!last) _ ≫ N') ≫ pullback.snd p (v ≫ g) =
        (i ≫ s) ≫ pullback.snd p (v ≫ g)
      simp only [N', s, Category.assoc, pullback.lift_snd]
      change simplicialCylinderEnd (!last) _ ≫ fst W₀ Δ[1] ≫ b₀ = i ≫ b ≫ r
      rw [← Category.assoc, simplicialCylinderEnd_fst, Category.id_comp, ← Category.assoc,
        ib, Category.assoc, vr, Category.comp_id]
  have N'₁ : simplicialCylinderEnd last _ ≫ N' = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [N', Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [simplicialCylinderEnd_comp_assoc, K₁]
      simp [i, changeBase]
    · simp [N', G, b₀, simplicialCylinderEnd_fst_assoc]
  let Iq := simplicialIntegralHomology.{u} q
  have endpoint_eq {U V : SSet.{u}} (M : U ⊗ Δ[1] ⟶ V) (b : Bool) :
      Iq.map (simplicialCylinderEnd (!b) U ≫ M) =
        Iq.map (simplicialCylinderEnd b U ≫ M) := by
    cases b
    · exact (simplicialIntegralHomology_homotopy (simplicialHomotopy M rfl rfl) q).symm
    · exact simplicialIntegralHomology_homotopy (simplicialHomotopy M rfl rfl) q
  have hleft : Iq.map (i ≫ s) = Iq.map (𝟙 W₀) := by
    rw [← N'₀, ← N'₁]
    exact endpoint_eq N' last
  have hright : Iq.map (s ≫ i) = Iq.map (𝟙 W) := by
    rw [← N₀, ← N₁]
    exact endpoint_eq N last
  refine ⟨⟨Iq.map s, ?_, ?_⟩⟩
  · change Iq.map i ≫ Iq.map s = 𝟙 (Iq.obj W₀)
    rw [← Iq.map_comp, hleft, Iq.map_id]
  · change Iq.map s ≫ Iq.map i = 𝟙 (Iq.obj W)
    rw [← Iq.map_comp, hright, Iq.map_id]

private theorem changeBase_comp {A S C D E : SSet.{u}} (p : A ⟶ S)
    {a : C ⟶ S} {b : D ⟶ S} {c : E ⟶ S}
    (f : C ⟶ D) (g : D ⟶ E) (hf : f ≫ b = a) (hg : g ≫ c = b) :
    changeBase p f hf ≫ changeBase p g hg =
      changeBase p (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  apply pullback.hom_ext <;> simp [changeBase]

private theorem changeBase_homologyIso_congr {A S C D : SSet.{u}} (p : A ⟶ S)
    {a : C ⟶ S} {b : D ⟶ S} (f : C ⟶ D) (h : f ≫ b = a) (q : ℤ)
    (hi : IsIso ((simplicialIntegralHomology q).map
      (changeBase p f (a := f ≫ b) (b := b) rfl))) :
    IsIso ((simplicialIntegralHomology q).map (changeBase p f h)) := by
  subst a
  exact hi

open private simplexContractionCylinder simplexContractionCylinder_zero simplexContractionCylinder_one
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology

private def simplexVertex (n : ℕ) (i : Fin (n + 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

private theorem singularMappingPaths_pullback_firstVertex {A B : TopCat.{u}} (f : A ⟶ B)
    (n : ℕ) (g : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj B) (q : ℤ) :
    IsIso ((simplicialIntegralHomology q).map
      (changeBase (TopCat.toSSet.map (mappingPathsTarget f)) (simplexVertex n 0)
        (a := simplexVertex n 0 ≫ g) (b := g) rfl)) := by
  let r : (Δ[n] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let v := simplexVertex.{u} n 0
  have hv : v ≫ r = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  apply singularMappingPaths_pullback_homologyIso f g v r hv (simplexContractionCylinder n) true
  · exact simplexContractionCylinder_one n
  · exact (simplexContractionCylinder_zero n).trans (SSet.comp_const r _).symm
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.objEquiv.injective
    ext j
    change (if x.2 j = 0 then (0 : Fin (n + 1)) else 0).val = (0 : Fin (n + 1)).val
    simp

private def intervalMaximum : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app k := by
    obtain ⟨⟨k⟩⟩ := k
    refine ↾fun s ↦ SSet.stdSimplex.objMk ⟨fun i ↦ max (s.1 i) (s.2 i), ?_⟩
    intro a b hab
    exact max_le_max ((SSet.stdSimplex.objEquiv s.1).toOrderHom.monotone hab)
      ((SSet.stdSimplex.objEquiv s.2).toOrderHom.monotone hab)
  naturality := by rintro ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ f; rfl

private theorem singularMappingPaths_pullback_intervalLastVertex {A B : TopCat.{u}} (f : A ⟶ B)
    (g : (Δ[1] : SSet.{u}) ⟶ TopCat.toSSet.obj B) (q : ℤ) :
    IsIso ((simplicialIntegralHomology q).map
      (changeBase (TopCat.toSSet.map (mappingPathsTarget f)) (simplexVertex 1 1)
        (a := simplexVertex 1 1 ≫ g) (b := g) rfl)) := by
  let r : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let v := simplexVertex.{u} 1 1
  have hv : v ≫ r = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  apply singularMappingPaths_pullback_homologyIso f g v r hv intervalMaximum false
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.objEquiv.injective
    ext j
    change (max (x j) (0 : Fin 2)).val = (x j).val
    rw [max_eq_left (Fin.zero_le _)]
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.objEquiv.injective
    ext j
    change (max (x j) (1 : Fin 2)).val = (1 : Fin 2).val
    exact congrArg Fin.val (max_eq_right (Fin.le_last (x j)))
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.objEquiv.injective
    ext j
    change (max (1 : Fin 2) (x.2 j)).val = (1 : Fin 2).val
    exact congrArg Fin.val (max_eq_left (Fin.le_last (x.2 j)))

/-- The inclusion of the fiber over any vertex into a strict simplex
preimage in the singular mapping-path model induces a homology isomorphism. -/
private theorem singularMappingPaths_pullback_vertex {A B : TopCat.{u}} (f : A ⟶ B)
    (n : ℕ) (g : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj B) (i : Fin (n + 1)) (q : ℤ) :
    IsIso ((simplicialIntegralHomology q).map
      (changeBase (TopCat.toSSet.map (mappingPathsTarget f)) (simplexVertex n i)
        (a := simplexVertex n i ≫ g) (b := g) rfl)) := by
  let p := TopCat.toSSet.map (mappingPathsTarget f)
  let e : (Δ[1] : SSet.{u}) ⟶ Δ[n] := SSet.stdSimplex.map (SimplexCategory.mkOfLe 0 i (Fin.zero_le i))
  have he₀ : simplexVertex 1 0 ≫ e = simplexVertex n 0 := by
    rw [simplexVertex, SSet.const_comp]
    rfl
  have he₁ : simplexVertex 1 1 ≫ e = simplexVertex n i := by
    rw [simplexVertex, SSet.const_comp]
    rfl
  let j : pullback p (e ≫ g) ⟶ pullback p g := changeBase p e rfl
  let F := simplicialIntegralHomology.{u} q
  let j₀ : pullback p (simplexVertex n 0 ≫ g) ⟶ pullback p (e ≫ g) :=
    changeBase p (simplexVertex 1 0) (by rw [← Category.assoc, he₀])
  let j₁ : pullback p (simplexVertex n i ≫ g) ⟶ pullback p (e ≫ g) :=
    changeBase p (simplexVertex 1 1) (by rw [← Category.assoc, he₁])
  have hj₀ : IsIso (F.map j₀) :=
    changeBase_homologyIso_congr p _ _ q
      (singularMappingPaths_pullback_firstVertex f 1 (e ≫ g) q)
  have hj₁ : IsIso (F.map j₁) :=
    changeBase_homologyIso_congr p _ _ q
      (singularMappingPaths_pullback_intervalLastVertex f (e ≫ g) q)
  have hcomp₀ : j₀ ≫ j = changeBase p (simplexVertex n 0)
      (a := simplexVertex n 0 ≫ g) (b := g) rfl := by
    rw [changeBase_comp]
    congr 1
  have hcomp₁ : j₁ ≫ j = changeBase p (simplexVertex n i)
      (a := simplexVertex n i ≫ g) (b := g) rfl := by
    rw [changeBase_comp]
    congr 1
  have h₀ : IsIso (F.map j₀ ≫ F.map j) := by
    rw [← Functor.map_comp, hcomp₀]
    exact singularMappingPaths_pullback_firstVertex f n g q
  have : IsIso (F.map j) := IsIso.of_isIso_comp_left (F.map j₀) _
  rw [← hcomp₁, Functor.map_comp]
  infer_instance

/-- A simplicial operator induces an integral homology isomorphism between
the corresponding simplex preimages of a singular mapping-path projection. -/
theorem singularMappingPaths_pullback_simplex {A B : TopCat.{u}} (f : A ⟶ B)
    {m n : ℕ} (g : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj B)
    (k : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (q : ℤ) :
    IsIso ((simplicialIntegralHomology q).map
      (changeBase (TopCat.toSSet.map (mappingPathsTarget f)) k (a := k ≫ g) (b := g) rfl)) := by
  let p := TopCat.toSSet.map (mappingPathsTarget f)
  let F := simplicialIntegralHomology.{u} q
  let v := simplexVertex.{u} m 0
  let i : Fin (n + 1) :=
    SSet.stdSimplex.obj₀Equiv (k.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))
  have hi : v ≫ k = simplexVertex n i := by
    change SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ k = _
    rw [SSet.const_comp]
    exact congrArg SSet.const (SSet.stdSimplex.obj₀Equiv.symm_apply_apply _).symm
  let a : pullback p (simplexVertex n i ≫ g) ⟶ pullback p (k ≫ g) :=
    changeBase p v (by rw [← Category.assoc, hi])
  let b : pullback p (k ≫ g) ⟶ pullback p g := changeBase p k rfl
  have : IsIso (F.map a) := changeBase_homologyIso_congr p _ _ q
    (singularMappingPaths_pullback_firstVertex f m (k ≫ g) q)
  have hc : a ≫ b = changeBase p (simplexVertex n i) (a := simplexVertex n i ≫ g)
      (b := g) rfl := by
    rw [changeBase_comp]
    congr 1
  have : IsIso (F.map a ≫ F.map b) := by
    rw [← Functor.map_comp, hc]
    exact singularMappingPaths_pullback_vertex f n g i q
  exact IsIso.of_isIso_comp_left (F.map a) (F.map b)

end SimplicialPullbacks

section MappingPathRows

private def mappingPathsMap {A B A' B' : TopCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f') :
    MappingPaths f ⟶ MappingPaths f' :=
  TopCat.ofHom ⟨fun x ↦ ⟨(a x.val.1, b.hom.comp x.val.2),
    (congrArg b x.property).trans (congrArg (fun k ↦ k x.val.1) h)⟩,
    ((a.hom.continuous.comp continuous_fst).prodMk
      (b.hom.continuous_postcomp.comp continuous_snd)).comp continuous_subtype_val
        |>.subtype_mk _⟩

@[reassoc]
private theorem mappingPathsMap_target {A B A' B' : TopCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f') :
    mappingPathsMap a b h ≫ mappingPathsTarget f' = mappingPathsTarget f ≫ b := by
  ext x : 1
  rfl

private def fiberIntoMappingPaths {A B : TopCat.{u}} (f : A ⟶ B) (b : B) :
    TopCat.of (HomotopyFiber f.hom b) ⟶ MappingPaths f :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩

private def fiberToPoint {A B : TopCat.{u}} (f : A ⟶ B) (b : B) :
    TopCat.of (HomotopyFiber f.hom b) ⟶ TopCat.of PUnit.{u + 1} :=
  TopCat.isTerminalPUnit.from _

/-- The strict point fiber in the mapping-path model is the original
two-endpoint path fiber. -/
private theorem fiberIntoMappingPaths_isPullback {A B : TopCat.{u}} (f : A ⟶ B) (b : B) :
    IsPullback (fiberIntoMappingPaths f b) (fiberToPoint f b)
      (mappingPathsTarget f) (pointMap b) := by
  have hw : fiberIntoMappingPaths f b ≫ mappingPathsTarget f = fiberToPoint f b ≫ pointMap b := by
    ext x : 1
    exact x.property.2
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw)
  refine PullbackCone.IsLimit.mk _ (fun c ↦ ?_) ?_ ?_ ?_
  · exact TopCat.ofHom ⟨fun x ↦ ⟨(c.fst x).val, (c.fst x).property,
      congrArg (fun g ↦ g x) c.condition⟩,
      (continuous_subtype_val.comp c.fst.hom.continuous).subtype_mk _⟩
  · intro c
    ext x : 1
    rfl
  · intro c
    exact TopCat.isTerminalPUnit.hom_ext _ _
  · intro c g h _
    ext x : 1
    exact Subtype.ext (congrArg (fun k ↦ (k x).val) h)

private def singularPointIso : (Δ[0] : SSet.{u}) ≅ TopCat.toSSet.obj (TopCat.of PUnit.{u + 1}) :=
  SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
    (IsTerminal.isTerminalObj TopCat.toSSet _ TopCat.isTerminalPUnit)

private def singularPoint {B : TopCat.{u}} (b : B) : (Δ[0] : SSet.{u}) ⟶ TopCat.toSSet.obj B :=
  singularPointIso.hom ≫ TopCat.toSSet.map (pointMap b)

private theorem singularPoint_naturality {A B : TopCat.{u}} (a : A ⟶ B) (x : A) :
    singularPoint x ≫ TopCat.toSSet.map a = singularPoint (a x) := by
  rw [singularPoint, Category.assoc, ← Functor.map_comp]
  rfl

private def singularMappingPathsFiberIso {A B : TopCat.{u}} (f : A ⟶ B) (b : B) :
    TopCat.toSSet.obj (TopCat.of (HomotopyFiber f.hom b)) ≅
      pullback (TopCat.toSSet.map (mappingPathsTarget f)) (singularPoint b) := by
  let S := TopCat.toSSet.{u}
  let Q := (fiberIntoMappingPaths_isPullback f b).map S
  let p := S.map (mappingPathsTarget f)
  let i := S.map (fiberIntoMappingPaths f b)
  let j := S.map (fiberToPoint f b) ≫ singularPointIso.inv
  have w : i ≫ p = j ≫ singularPoint b := by
    simpa [j, singularPoint, Category.assoc] using Q.w
  have liftCondition (c : PullbackCone p (singularPoint b)) :
      c.fst ≫ S.map (mappingPathsTarget f) = (c.snd ≫ singularPointIso.hom) ≫ S.map (pointMap b) := by
    rw [Category.assoc]
    exact c.condition
  let lift (c : PullbackCone p (singularPoint b)) :=
    Q.lift c.fst (c.snd ≫ singularPointIso.hom) (liftCondition c)
  let P : IsPullback i j p (singularPoint b) := by
    apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ w)
    refine PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_
    · intro c
      exact Q.lift_fst _ _ _
    · intro c
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro c l hl _
      apply Q.hom_ext
      · exact hl.trans (Q.lift_fst ..).symm
      · exact (IsTerminal.isTerminalObj S _ TopCat.isTerminalPUnit).hom_ext _ _
  exact P.isoIsPullback _ _ (IsPullback.of_hasPullback p (singularPoint b))

@[reassoc]
private theorem singularMappingPathsFiberIso_fst {A B : TopCat.{u}} (f : A ⟶ B) (b : B) :
    (singularMappingPathsFiberIso f b).hom ≫ pullback.fst _ _ =
      TopCat.toSSet.map (fiberIntoMappingPaths f b) := by
  unfold singularMappingPathsFiberIso
  rw [IsPullback.isoIsPullback_hom_fst]

private def mappingPathsRows {E B : SimplicialObject TopCat.{u}} (p : E ⟶ B) :
    SimplicialObject TopCat.{u} where
  obj n := MappingPaths (p.app n)
  map j := mappingPathsMap (E.map j) (B.map j) (p.naturality j).symm
  map_id n := by
    ext x : 1
    apply Subtype.ext
    change (E.map (𝟙 n) x.val.1, (B.map (𝟙 n)).hom.comp x.val.2) = x.val
    rw [E.map_id, B.map_id]
    rfl
  map_comp j k := by
    ext x : 1
    apply Subtype.ext
    change (E.map (j ≫ k) x.val.1, (B.map (j ≫ k)).hom.comp x.val.2) =
      ((E.map j ≫ E.map k) x.val.1, (B.map j ≫ B.map k).hom.comp x.val.2)
    rw [E.map_comp, B.map_comp]

/-- A functorial mapping-path replacement of the bar augmentation before
forming the diagonal simplicial set. -/
private def mappingPathsRowsTarget {E B : SimplicialObject TopCat.{u}} (p : E ⟶ B) :
    mappingPathsRows p ⟶ B where
  app n := mappingPathsTarget (p.app n)
  naturality _ _ j := mappingPathsMap_target _ _ (p.naturality j).symm

private def mappingPathsRowsSource {E B : SimplicialObject TopCat.{u}} (p : E ⟶ B) :
    E ⟶ mappingPathsRows p where
  app n := mappingPathsSource (p.app n)
  naturality i j k := by
    ext x : 1
    apply Subtype.ext
    change (E.map k x, ContinuousMap.const I (p.app j (E.map k x))) =
      (E.map k x, (B.map k).hom.comp (ContinuousMap.const I (p.app i x)))
    refine Prod.ext rfl ?_
    apply ContinuousMap.ext
    intro t
    exact congrArg (fun h ↦ h x) (p.naturality k)

private theorem mappingPathsRows_factor {E B : SimplicialObject TopCat.{u}} (p : E ⟶ B) :
    mappingPathsRowsSource p ≫ mappingPathsRowsTarget p = p := by
  apply NatTrans.ext
  funext n
  exact mappingPaths_factor (p.app n)

private theorem singularPoint_surjective {B : TopCat.{u}} (s : (Δ[0] : SSet.{u}) ⟶ TopCat.toSSet.obj B) :
    ∃ b : B, singularPoint b = s := by
  let Dom := SSet.toTop.obj (Δ[0] : SSet.{u})
  let e := SimplexCategory.toTopHomeo.{u} ⦋0⦌
  let z : Dom := e.symm (StdSimplex.single 0)
  let f := (sSetTopAdj.homEquiv _ _).symm s
  refine ⟨f z, ?_⟩
  apply (sSetTopAdj.homEquiv (Δ[0] : SSet.{u}) B).symm.injective
  rw [singularPoint, Adjunction.homEquiv_naturality_right_symm]
  ext x : 1
  change f z = f x
  congr 1
  apply e.injective
  exact Subsingleton.elim _ _

private def singularMappingPathsChangeRow {A B A' B' : TopCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f')
    {D : SSet.{u}} {s : D ⟶ TopCat.toSSet.obj B} {s' : D ⟶ TopCat.toSSet.obj B'}
    (hs : s ≫ TopCat.toSSet.map b = s') :
    pullback (TopCat.toSSet.map (mappingPathsTarget f)) s ⟶
      pullback (TopCat.toSSet.map (mappingPathsTarget f')) s' :=
  pullback.map _ _ _ _ (TopCat.toSSet.map (mappingPathsMap a b h)) (𝟙 _) (TopCat.toSSet.map b)
    (by rw [← Functor.map_comp, ← Functor.map_comp, mappingPathsMap_target])
    (by simpa using hs)

private theorem singularMappingPathsFiberIso_naturality
    {A B A' B' : TopCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f') (x : B) :
    (singularMappingPathsFiberIso f x).hom ≫
        singularMappingPathsChangeRow a b h (singularPoint_naturality b x) =
      TopCat.toSSet.map (TopCat.ofHom (fiberMap a.hom b.hom (congrArg TopCat.Hom.hom h) x)) ≫
        (singularMappingPathsFiberIso f' (b x)).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, singularMappingPathsChangeRow, pullback.lift_fst,
      singularMappingPathsFiberIso_fst_assoc, singularMappingPathsFiberIso_fst, ← Functor.map_comp]
    congr 1
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

open private changeBase from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

/-- If a commuting square induces homology isomorphisms on path fibers,
it does so on the strict simplex preimages of the singular mapping-path
models, using the same base simplex before and after the square. -/
private theorem singularMappingPathsChangeRow_homologyIso
    {A B A' B' : TopCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f') (q : ℤ)
    (hf : ∀ x : B, IsIso ((integralHomology q).map
      (TopCat.ofHom (fiberMap a.hom b.hom (congrArg TopCat.Hom.hom h) x))))
    {n : ℕ} (g : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj B) :
    IsIso ((simplicialIntegralHomology q).map
      (singularMappingPathsChangeRow a b h (s := g) (s' := g ≫ TopCat.toSSet.map b) rfl)) := by
  let S := TopCat.toSSet.{u}
  let H := simplicialIntegralHomology.{u} q
  let p := S.map (mappingPathsTarget f)
  let p' := S.map (mappingPathsTarget f')
  let v := simplexVertex.{u} n 0
  obtain ⟨x, hx⟩ := singularPoint_surjective (v ≫ g)
  let i := changeBase p v (a := singularPoint x) (b := g) hx.symm
  let g' := g ≫ S.map b
  have hx' : v ≫ g' = singularPoint (b x) := by
    rw [← singularPoint_naturality, hx]
    exact (Category.assoc ..).symm
  let i' := changeBase p' v (a := singularPoint (b x)) (b := g') hx'
  let c := singularMappingPathsChangeRow a b h (singularPoint_naturality b x)
  let d := singularMappingPathsChangeRow a b h (s := g) (s' := g') rfl
  have : IsIso (H.map i) := changeBase_homologyIso_congr p v hx.symm q
    (singularMappingPaths_pullback_firstVertex f n g q)
  have : IsIso (H.map i') := changeBase_homologyIso_congr p' v hx' q
    (singularMappingPaths_pullback_firstVertex f' n g' q)
  have hc : IsIso (H.map c) := by
    let e := (singularMappingPathsFiberIso f x).hom
    let e' := (singularMappingPathsFiberIso f' (b x)).hom
    let m := TopCat.ofHom (fiberMap a.hom b.hom (congrArg TopCat.Hom.hom h) x)
    have : IsIso (H.map e) := inferInstanceAs (IsIso (H.map (singularMappingPathsFiberIso f x).hom))
    have : IsIso (H.map e') := inferInstanceAs
      (IsIso (H.map (singularMappingPathsFiberIso f' (b x)).hom))
    have : IsIso (H.map (S.map m)) := hf x
    have : IsIso (H.map e ≫ H.map c) := by
      rw [← Functor.map_comp]
      rw [show e ≫ c = S.map m ≫ e' from singularMappingPathsFiberIso_naturality a b h x,
        Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_left (H.map e) _
  have w : i ≫ d = c ≫ i' := by
    apply pullback.hom_ext <;>
      simp [i, d, c, i', p, p', S, changeBase, singularMappingPathsChangeRow]
  have : IsIso (H.map i ≫ H.map d) := by
    rw [← Functor.map_comp, w, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (H.map i) (H.map d)

/-- Horizontal operators of the singular mapping-path bar preserve the
homology of strict preimages of vertical simplices. -/
theorem rowSimplexTransport_homologyIso
    (hX : IsSegal X) (hL : L.IsSegal) (htrans : TranslationsInduceHomologyIsos L)
    {k l : SimplexCategory} (θ : l ⟶ k) {n : ℕ}
    (g : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj ((realizedRows X).space.obj (op k))) (q : ℤ) :
    IsIso ((simplicialIntegralHomology q).map
      (singularMappingPathsChangeRow (L.realizedRows.map θ.op)
        ((realizedRows X).space.map θ.op) (L.realizedAugmentation.naturality θ.op).symm
        (s := g) (s' := g ≫ TopCat.toSSet.map ((realizedRows X).space.map θ.op)) rfl)) :=
  singularMappingPathsChangeRow_homologyIso _ _ _ q
    (fun x ↦ rowTransport_homologyIso L hX hL htrans θ x q) g

end MappingPathRows

open private weakTop_iso weakTop_comp weakTop_cancel_right
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

section DiagonalBar

set_option backward.isDefEq.respectTransparency false

open TopologyModelSpec (BisimplicialSet bisimplicialDiagonal bisimplicialRealization
  normalizedIntegralChains normalizedIntegralHomology)
open DiagonalHomologyFibrationSpec (SimplexPreimageHomology simplexTransport)
open private changeBase from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open HomologyFibrationContractibleBaseSpec (HasHomologyTransport)
open KTheoryFoundations.Homotopy.SingularPathPullback (singularCounit_weakEquivalence)


private def simplicialHomologyNormalization (q : ℕ) :
    normalizedIntegralHomology.{u} q ≅ simplicialIntegralHomology (q : ℤ) := by
  let A := (SimplicialObject.whiskering (Type u) (ModuleCat.{u} ℤ)).obj
    (P202Specs.SingularChains.finsuppFunctor ℤ ℤ)
  let C := A ⋙ AlgebraicTopology.alternatingFaceMapComplex _
  let ι : normalizedIntegralChains.{u} ⟶ C :=
    Functor.whiskerLeft A (AlgebraicTopology.inclusionOfMooreComplex _)
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) q
  let e : normalizedIntegralHomology q ≅ C ⋙ H :=
    NatIso.ofComponents (fun S ↦ by
      letI : QuasiIso (ι.app S) :=
        AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.quasiIso_hom
      exact isoOfQuasiIsoAt (ι.app S) q)
      (fun f ↦ (Functor.whiskerRight ι H).naturality f)
  let e' : simplicialIntegralHomology (q : ℤ) ≅ C ⋙ H :=
    NatIso.ofComponents (fun S ↦ (C.obj S).extendHomologyIso
      (P202Specs.SingularChains.degreeEmbedding 0) (j := q) (j' := (q : ℤ)) (by simp [P202Specs.SingularChains.degreeEmbedding]))
      (fun f ↦ HomologicalComplex.extendHomologyIso_hom_naturality (C.map f)
        (P202Specs.SingularChains.degreeEmbedding 0) (j := q) (j' := (q : ℤ)) (by simp [P202Specs.SingularChains.degreeEmbedding]))
  exact e ≪≫ e'.symm

private def integralRealizationHomologyIso (q : ℕ) :
    SSet.toTop ⋙ integralHomology.{u} (q : ℤ) ≅ normalizedIntegralHomology q := by
  let N := normalizedIntegralHomology.{u} q
  let i : N ≅ SSet.toTop ⋙ TopCat.toSSet ⋙ N :=
    NatIso.ofComponents (fun S ↦ by
      letI := SimplicialHomology.quasiIso_unit_integral S
      exact isoOfQuasiIsoAt (normalizedIntegralChains.map (sSetTopAdj.unit.app S)) q)
      (fun f ↦ (Functor.whiskerRight sSetTopAdj.unit N).naturality f)
  exact Functor.isoWhiskerLeft SSet.toTop (Topology.normalizedSingularHomologyIso q) ≪≫ i.symm

private abbrev diagonalRows : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  Functor.uncurry ⋙ bisimplicialDiagonal

private abbrev singularBarRows :=
  (mappingPathsRows L.realizedAugmentation) ⋙ TopCat.toSSet

private abbrev singularBaseRows :=
  (realizedRows X).space ⋙ TopCat.toSSet

private abbrev singularBarAugmentation : singularBarRows L ⟶ singularBaseRows (X := X) :=
  Functor.whiskerRight (mappingPathsRowsTarget L.realizedAugmentation) TopCat.toSSet

private abbrev uncurriedRows : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  Functor.uncurry ⋙ TopologyBisimplicialSpec.rows

private abbrev rowOfUncurryIso (D : SimplicialObject SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    D.obj k ≅ (uncurriedRows.obj D).obj k :=
  (Functor.currying.unitIso.app D).app k

private theorem rowOfUncurryIso_over {D E : SimplicialObject SSet.{u}} (f : D ⟶ E)
    (k : SimplexCategoryᵒᵖ) :
    f.app k ≫ (rowOfUncurryIso E k).hom =
      (rowOfUncurryIso D k).hom ≫ (uncurriedRows.map f).app k :=
  congrArg (fun a ↦ a.app k) (Functor.currying.unitIso.hom.naturality f)

@[reassoc]
private theorem rowOfUncurryIso_natural (D : SimplicialObject SSet.{u})
    {k l : SimplexCategoryᵒᵖ} (a : k ⟶ l) :
    D.map a ≫ (rowOfUncurryIso D l).hom =
      (rowOfUncurryIso D k).hom ≫ (uncurriedRows.obj D).map a :=
  (Functor.currying.unitIso.hom.app D).naturality a

private def rowPreimageIso {D E : SimplicialObject SSet.{u}} (f : D ⟶ E)
    (k : SimplexCategoryᵒᵖ) {S : SSet.{u}} {s : S ⟶ E.obj k}
    {t : S ⟶ (uncurriedRows.obj E).obj k} (h : s ≫ (rowOfUncurryIso E k).hom = t) :
    pullback (f.app k) s ≅ pullback ((uncurriedRows.map f).app k) t :=
  asIso (pullback.map _ _ _ _ (rowOfUncurryIso D k).hom (𝟙 S) (rowOfUncurryIso E k).hom
    (rowOfUncurryIso_over f k) (by simpa only [Category.id_comp] using h))

@[reassoc]
private theorem rowPreimageIso_fst {D E : SimplicialObject SSet.{u}} (f : D ⟶ E)
    (k : SimplexCategoryᵒᵖ) {S : SSet.{u}} {s : S ⟶ E.obj k}
    {t : S ⟶ (uncurriedRows.obj E).obj k} (h : s ≫ (rowOfUncurryIso E k).hom = t) :
    (rowPreimageIso f k h).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (rowOfUncurryIso D k).hom := by
  simp [rowPreimageIso]

@[reassoc]
private theorem rowPreimageIso_snd {D E : SimplicialObject SSet.{u}} (f : D ⟶ E)
    (k : SimplexCategoryᵒᵖ) {S : SSet.{u}} {s : S ⟶ E.obj k}
    {t : S ⟶ (uncurriedRows.obj E).obj k} (h : s ≫ (rowOfUncurryIso E k).hom = t) :
    (rowPreimageIso f k h).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [rowPreimageIso]

private theorem homologyIso_of_iso_square
    {A A' B B' : SSet.{u}} (i : A ≅ A') (j : B ≅ B')
    {f : A ⟶ B} {g : A' ⟶ B'} (w : i.hom ≫ g = f ≫ j.hom) (q : ℕ)
    (h : IsIso ((normalizedIntegralHomology q).map f)) :
    IsIso ((normalizedIntegralHomology q).map g) := by
  let F := normalizedIntegralHomology.{u} q
  have hw : IsIso (F.map i.hom ≫ F.map g) := by
    rw [← Functor.map_comp, w, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map i.hom) (F.map g)

private lemma singularBarAugmentation_rows :
    ∀ k, SimplexPreimageHomology ((uncurriedRows.map (singularBarAugmentation L)).app k) := by
  intro k m n t a q
  let p := singularBarAugmentation L
  let e := rowOfUncurryIso (singularBaseRows (X := X)) k
  let s := t ≫ e.inv
  have h : s ≫ e.hom = t := by simp [s]
  let i := rowPreimageIso p k (s := a ≫ s) (t := a ≫ t) (by rw [Category.assoc, h])
  let j := rowPreimageIso p k h
  let f := simplexTransport (p.app k) s a
  let g := simplexTransport ((uncurriedRows.map p).app k) t a
  have w : i.hom ≫ g = f ≫ j.hom := by
    apply pullback.hom_ext
    · simp only [i, j, f, g, simplexTransport, rowPreimageIso, asIso_hom, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
    · simp only [i, j, f, g, simplexTransport, rowPreimageIso, asIso_hom, Category.assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]
  apply homologyIso_of_iso_square i j w q
  apply (NatIso.isIso_map_iff (simplicialHomologyNormalization q) _).mpr
  change IsIso ((simplicialIntegralHomology (q : ℤ)).map
    (changeBase (TopCat.toSSet.map (mappingPathsTarget (L.realizedAugmentation.app k)))
      a (a := a ≫ s) (b := s) rfl))
  exact singularMappingPaths_pullback_simplex (L.realizedAugmentation.app k) s a q

private lemma singularBarAugmentation_transport
    (hX : IsSegal X) (hL : L.IsSegal) (htrans : TranslationsInduceHomologyIsos L)
    {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (n : ℕ)
    (t : (Δ[n] : SSet.{u}) ⟶ (uncurriedRows.obj (singularBaseRows (X := X))).obj k) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map
      (DiagonalHomologyFibrationSpec.rowTransport
        (Functor.uncurry.map (singularBarAugmentation L)) θ t)) := by
  let p := singularBarAugmentation L
  let E := singularBaseRows (X := X)
  let s := t ≫ (rowOfUncurryIso E k).inv
  have h : s ≫ (rowOfUncurryIso E k).hom = t := by
    rw [show s = t ≫ (rowOfUncurryIso E k).inv from rfl, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  let i := rowPreimageIso p k h
  let s' := s ≫ E.map θ
  let t' := t ≫ (uncurriedRows.obj E).map θ
  have h' : s' ≫ (rowOfUncurryIso E l).hom = t' := by
    rw [show s' = s ≫ E.map θ from rfl, Category.assoc, rowOfUncurryIso_natural,
      ← Category.assoc, h]
  let j := rowPreimageIso p l h'
  let f := singularMappingPathsChangeRow (L.realizedRows.map θ)
    ((realizedRows X).space.map θ) (L.realizedAugmentation.naturality θ).symm
    (s := s) (s' := s') rfl
  let g := DiagonalHomologyFibrationSpec.rowTransport (Functor.uncurry.map p) θ t
  have w : i.hom ≫ g = f ≫ j.hom := by
    let p₀ := p.app k
    let p₁ := p.app l
    let r₀ := (uncurriedRows.map p).app k
    let r₁ := (uncurriedRows.map p).app l
    apply pullback.hom_ext
    · change (i.hom ≫ g) ≫ pullback.fst r₁ t' = (f ≫ j.hom) ≫ pullback.fst r₁ t'
      have hg : g ≫ pullback.fst r₁ t' =
          pullback.fst r₀ t ≫ (uncurriedRows.obj (singularBarRows L)).map θ :=
        pullback.lift_fst _ _ _
      have hf : f ≫ pullback.fst p₁ s' = pullback.fst p₀ s ≫ (singularBarRows L).map θ :=
        pullback.lift_fst _ _ _
      have hi : i.hom ≫ pullback.fst r₀ t =
          pullback.fst p₀ s ≫ (rowOfUncurryIso (singularBarRows L) k).hom :=
        rowPreimageIso_fst p k h
      have hj : j.hom ≫ pullback.fst r₁ t' =
          pullback.fst p₁ s' ≫ (rowOfUncurryIso (singularBarRows L) l).hom :=
        rowPreimageIso_fst p l h'
      rw [Category.assoc i.hom, Category.assoc f, hg, hj, ← Category.assoc i.hom, hi,
        ← Category.assoc f, hf]
      simp only [Category.assoc]
      exact congrArg (fun a ↦ pullback.fst p₀ s ≫ a)
        (rowOfUncurryIso_natural (singularBarRows L) θ).symm
    · change (i.hom ≫ g) ≫ pullback.snd r₁ t' = (f ≫ j.hom) ≫ pullback.snd r₁ t'
      have hg : g ≫ pullback.snd r₁ t' = pullback.snd r₀ t := by
        exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      have hf : f ≫ pullback.snd p₁ s' = pullback.snd p₀ s := by
        exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      have hi : i.hom ≫ pullback.snd r₀ t = pullback.snd p₀ s := rowPreimageIso_snd p k h
      have hj : j.hom ≫ pullback.snd r₁ t' = pullback.snd p₁ s' := rowPreimageIso_snd p l h'
      simp only [Category.assoc, hg, hj, hf, hi]
  apply homologyIso_of_iso_square i j w q
  apply (NatIso.isIso_map_iff (simplicialHomologyNormalization q) _).mpr
  exact rowSimplexTransport_homologyIso L hX hL htrans θ.unop s q

private lemma singularBarAugmentation_diagonal_transport
    (hX : IsSegal X) (hL : L.IsSegal) (htrans : TranslationsInduceHomologyIsos L) :
    HasHomologyTransport (diagonalRows.map (singularBarAugmentation L)) := by
  have h := DiagonalHomologyFibration.diagonalHomologyFibration
    (Functor.uncurry.map (singularBarAugmentation L))
    (singularBarAugmentation_rows L)
    (fun θ n t q ↦ singularBarAugmentation_transport L hX hL htrans θ n t q)
  rintro ⟨m⟩ ⟨n⟩ a t q
  exact h m n t (SSet.stdSimplex.map a) q

/-- Compare the rows of simplicial sets with the singular sets of a map
from their realized rows. -/
private def adjointRows {D : SimplicialObject SSet.{u}} {E : SimplicialObject TopCat.{u}}
    (f : D ⋙ kRealization ⟶ E) : D ⟶ E ⋙ TopCat.toSSet where
  app n := sSetTopAdj.homEquiv _ _ ((realizationIso (D.obj n)).inv ≫ f.app n)
  naturality i j a := by
    apply sSetTopAdj.homEquiv_naturality_left_square
    rw [← Category.assoc, show SSet.toTop.map (D.map a) ≫ (realizationIso (D.obj j)).inv =
        (realizationIso (D.obj i)).inv ≫ kRealization.map (D.map a) from by ext x; rfl,
      Category.assoc, show kRealization.map (D.map a) ≫ f.app j = f.app i ≫ E.map a
        from f.naturality a, Category.assoc]

private theorem adjointRows_app_weakEquivalence {D : SimplicialObject SSet.{u}}
    {E : SimplicialObject TopCat.{u}} (f : D ⋙ kRealization ⟶ E) (n : SimplexCategoryᵒᵖ)
    (hf : IsWeakEquivalence (f.app n).hom) :
    IsWeakEquivalence (SSet.toTop.map ((adjointRows f).app n)).hom := by
  apply weakTop_cancel_right (singularCounit_weakEquivalence (E.obj n))
  have h : SSet.toTop.map ((adjointRows f).app n) ≫ sSetTopAdj.counit.app (E.obj n) =
      (realizationIso (D.obj n)).inv ≫ f.app n :=
    (sSetTopAdj.homEquiv_counit _ _ _).symm.trans
      ((sSetTopAdj.homEquiv _ _).symm_apply_apply _)
  rw [h]
  exact weakTop_comp (weakTop_iso (realizationIso (D.obj n)).symm) hf

private theorem adjointRows_weakEquivalence {D : SimplicialObject SSet.{u}}
    {E : SimplicialObject TopCat.{u}} (f : D ⋙ kRealization ⟶ E)
    (hf : ∀ n, IsWeakEquivalence (f.app n).hom) :
    IsWeakEquivalence (SSet.toTop.map (diagonalRows.map (adjointRows f))).hom := by
  apply Topology.bisimplicialWeakEquivalence (Functor.uncurry.map (adjointRows f))
  left
  intro n
  let g := adjointRows f
  change IsWeakEquivalence (SSet.toTop.map ((uncurriedRows.map g).app n)).hom
  have e : (uncurriedRows.map g).app n =
      (rowOfUncurryIso D n).inv ≫ g.app n ≫ (rowOfUncurryIso (E ⋙ TopCat.toSSet) n).hom := by
    rw [rowOfUncurryIso_over g n, Iso.inv_hom_id_assoc]
  rw [e, Functor.map_comp, Functor.map_comp]
  exact weakTop_comp (weakTop_iso (SSet.toTop.mapIso (rowOfUncurryIso D n).symm))
    (weakTop_comp (adjointRows_app_weakEquivalence f n (hf n))
      (weakTop_iso (SSet.toTop.mapIso (rowOfUncurryIso (E ⋙ TopCat.toSSet) n))))

private abbrev barRowsToSingular := adjointRows (mappingPathsRowsSource L.realizedAugmentation)

private abbrev baseRowsToSingular :=
  adjointRows (𝟙 (realizedRows X).space : X.rows ⋙ kRealization ⟶ (realizedRows X).space)

private theorem rowsToSingular_over :
    L.augmentation ≫ baseRowsToSingular (X := X) =
      barRowsToSingular L ≫ singularBarAugmentation L := by
  apply NatTrans.ext
  funext n
  exact sSetTopAdj.homEquiv_naturality_left_square (L.augmentation.app n)
    ((realizationIso (X.rows.obj n)).inv ≫ 𝟙 ((realizedRows X).space.obj n))
    ((realizationIso (L.rows.obj n)).inv ≫ mappingPathsSource (L.realizedAugmentation.app n))
    (mappingPathsTarget (L.realizedAugmentation.app n)) (by ext x : 1; rfl)

open TopologyModelSpec (simplexMap)
open private diagonalChart simplexMap_naturality_apply
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private def rowZeroInclusion (D : SimplicialObject SSet.{u}) :
    D.obj (op ⦋0⦌) ⟶ diagonalRows.obj D :=
  CartesianMonoidalCategory.lift (rowOfUncurryIso D (op ⦋0⦌)).hom
    (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    diagonalChart (Functor.uncurry.obj D) 0

private lemma rowZeroInclusion_app (D : SimplicialObject SSet.{u})
    (n : SimplexCategory) (x : (D.obj (op ⦋0⦌)).obj (op n)) :
    (rowZeroInclusion D).app (op n) x =
      (D.map (SimplexCategory.const n ⦋0⦌ 0).op).app (op n) x := by
  let t : (Δ[0] : SSet.{u}).obj (op n) :=
    (SSet.stdSimplex.isTerminalObj₀.from (D.obj (op ⦋0⦌))).app (op n) x
  have ht : SSet.stdSimplex.objEquiv t = SimplexCategory.const n ⦋0⦌ 0 := by
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  change (((D.map (SSet.stdSimplex.objEquiv t).op).app (op n)) ≫
    (D.obj (op n)).map (𝟙 (op n))) x = _
  rw [ht, (D.obj (op n)).map_id, Category.comp_id]

private lemma rowZeroInclusion_naturality {D E : SimplicialObject SSet.{u}} (f : D ⟶ E) :
    rowZeroInclusion D ≫ diagonalRows.map f = f.app (op ⦋0⦌) ≫ rowZeroInclusion E := by
  ext n x
  obtain ⟨n, rfl⟩ := Opposite.op_surjective n
  change (f.app (op n)).app (op n) ((rowZeroInclusion D).app (op n) x) =
    (rowZeroInclusion E).app (op n) ((f.app (op ⦋0⦌)).app (op n) x)
  rw [rowZeroInclusion_app, rowZeroInclusion_app]
  exact CategoryTheory.congr_fun
    (congrArg (fun (g : D.obj (op ⦋0⦌) ⟶ E.obj (op n)) ↦ g.app (op n))
      (f.naturality (SimplexCategory.const n ⦋0⦌ 0).op)) x

/-- The diagonal model of the bar coend, with compatible simplex charts. -/
private def barDiagonalIso :
    (SimplicialObject.whiskering _ _).obj kRealization ⋙ barRealizationFunctor.{u} ≅
      diagonalRows ⋙ SSet.toTop :=
  barOrdinaryRealizationIso ≪≫ Classical.choose Topology.iteratedRealization_modelComparison.{u} ≪≫
    (Functor.isoWhiskerLeft Functor.uncurry
      (Classical.choose Topology.diagonalIteratedComparison.{u})).symm

private lemma barDiagonalIso_inv_chart (D : SimplicialObject SSet.{u}) (n : SimplexCategory)
    (x : (D.obj (op n)).obj (op n)) (t : simplex.obj n) :
    barDiagonalIso.inv.app D (simplexMap (X := diagonalRows.obj D) x t) =
      characteristic (D ⋙ kRealization) n
        ((realizationIso (D.obj (op n))).inv (simplexMap x t), t) := by
  let e₂ := Classical.choose Topology.iteratedRealization_modelComparison.{u}
  let e₃ := Classical.choose Topology.diagonalIteratedComparison.{u}
  let e := barOrdinaryRealizationIso ≪≫ e₂
  have h₂ := Classical.choose_spec Topology.iteratedRealization_modelComparison.{u} D n n x t t
  have h₃ := Classical.choose_spec Topology.diagonalIteratedComparison.{u}
    (Functor.uncurry.obj D) n x t
  apply (TopCat.homeoOfIso (e.app D)).injective
  change e.hom.app D (e.inv.app D (e₃.hom.app (Functor.uncurry.obj D) (simplexMap (X := diagonalRows.obj D) x t))) =
    e₂.hom.app D (barOrdinaryRealizationIso.hom.app D (characteristic (D ⋙ kRealization) n
      ((realizationIso (D.obj (op n))).inv (simplexMap x t), t)))
  rw [← TopCat.comp_app, show e.inv.app D ≫ e.hom.app D = 𝟙 _ from (e.app D).inv_hom_id,
    TopCat.id_app, barOrdinaryRealizationIso_chart]
  exact h₃.trans h₂.symm

private lemma barDiagonalIso_inv_rowZero (D : SimplicialObject SSet.{u})
    (y : SSet.toTop.obj (D.obj (op ⦋0⦌))) :
    barDiagonalIso.inv.app D (SSet.toTop.map (rowZeroInclusion D) y) =
      characteristic (D ⋙ kRealization) ⦋0⦌
        ((realizationIso (D.obj (op ⦋0⦌))).inv y, ULift.up (StdSimplex.single 0)) := by
  obtain ⟨n, x, t, rfl⟩ := Topology.exists_simplexMap_eq (D.obj (op ⦋0⦌)) y
  rw [simplexMap_naturality_apply, rowZeroInclusion_app, barDiagonalIso_inv_chart]
  let a := SimplexCategory.const n ⦋0⦌ 0
  let x₀ := (realizationIso (D.obj (op ⦋0⦌))).inv (simplexMap x t)
  have hx : (D ⋙ kRealization).map a.op x₀ =
      (realizationIso (D.obj (op n))).inv (simplexMap ((D.map a.op).app (op n) x) t) := by
    rw [← simplexMap_naturality_apply]
    rfl
  rw [← hx, characteristic_relation (D ⋙ kRealization) a x₀ t,
    Subsingleton.elim (simplex.map a t) (ULift.up (StdSimplex.single 0))]

private abbrev replacementProjection :=
  SSet.toTop.map (diagonalRows.map (singularBarAugmentation L))

private abbrev barToReplacement : leftBarRealization L ⟶
    SSet.toTop.obj (diagonalRows.obj (singularBarRows L)) :=
  barDiagonalIso.hom.app L.rows ≫ SSet.toTop.map (diagonalRows.map (barRowsToSingular L))

private abbrev baseToReplacement : realize (realizedRows X).space ⟶
    SSet.toTop.obj (diagonalRows.obj (singularBaseRows (X := X))) :=
  barDiagonalIso.hom.app X.rows ≫ SSet.toTop.map (diagonalRows.map (baseRowsToSingular (X := X)))

private lemma barToReplacement_over :
    leftBarProjection L ≫ baseToReplacement (X := X) =
      barToReplacement L ≫ replacementProjection L := by
  have h := barDiagonalIso.hom.naturality L.augmentation
  change leftBarProjection L ≫ barDiagonalIso.hom.app X.rows =
    barDiagonalIso.hom.app L.rows ≫ SSet.toTop.map (diagonalRows.map L.augmentation) at h
  dsimp only [barToReplacement, baseToReplacement, replacementProjection]
  rw [← Category.assoc (leftBarProjection L), h]
  simp only [Category.assoc, ← Functor.map_comp, rowsToSingular_over]

private theorem barToReplacement_weakEquivalence :
    IsWeakEquivalence (barToReplacement L).hom :=
  weakTop_comp (weakTop_iso (barDiagonalIso.app L.rows))
    (adjointRows_weakEquivalence (mappingPathsRowsSource L.realizedAugmentation)
      (fun n ↦ mappingPathsSource_weakEquivalence (L.realizedAugmentation.app n)))

private theorem baseToReplacement_weakEquivalence :
    IsWeakEquivalence (baseToReplacement (X := X)).hom :=
  weakTop_comp (weakTop_iso (barDiagonalIso.app X.rows))
    (adjointRows_weakEquivalence (𝟙 (realizedRows X).space)
      (fun n ↦ weakTop_iso (Iso.refl ((realizedRows X).space.obj n))))

private abbrev originalBaseVertex (X : ReducedSimplicialBar.{u}) :
    (Δ[0] : SSet.{u}) ⟶ diagonalRows.obj X.rows :=
  (zeroRowIso X).inv ≫ rowZeroInclusion X.rows

private abbrev replacementBaseVertex (X : ReducedSimplicialBar.{u}) :
    (Δ[0] : SSet.{u}) ⟶ diagonalRows.obj (singularBaseRows (X := X)) :=
  originalBaseVertex X ≫ diagonalRows.map (baseRowsToSingular (X := X))

private lemma baseToReplacement_basepoint :
    baseToReplacement (X := X) (basepoint (realizedRows X)) =
      SSet.toTop.map (replacementBaseVertex X) default := by
  have h : barDiagonalIso.inv.app X.rows (SSet.toTop.map (originalBaseVertex X) default) =
      basepoint (realizedRows X) := by
    rw [show originalBaseVertex X = (zeroRowIso X).inv ≫ rowZeroInclusion X.rows from rfl,
      Functor.map_comp, TopCat.comp_app, barDiagonalIso_inv_rowZero]
    unfold basepoint
    exact congrArg (fun x ↦ characteristic (realizedRows X).space ⦋0⦌
      (x, ULift.up (StdSimplex.single 0))) ((realizedRows X).eq_zero _)
  rw [show replacementBaseVertex X = originalBaseVertex X ≫
      diagonalRows.map (baseRowsToSingular (X := X)) from rfl, Functor.map_comp, TopCat.comp_app]
  change SSet.toTop.map _ (barDiagonalIso.hom.app X.rows (basepoint (realizedRows X))) = _
  rw [← h, ← TopCat.comp_app (barDiagonalIso.inv.app X.rows),
    show barDiagonalIso.inv.app X.rows ≫ barDiagonalIso.hom.app X.rows = 𝟙 _ from
      (barDiagonalIso.app X.rows).inv_hom_id]
  rfl

end DiagonalBar

section SimplicialPathFiber

set_option backward.isDefEq.respectTransparency false

open TopologyModelSpec (normalizedIntegralHomology)
open HomologyFibrationContractibleBaseSpec (HasHomologyTransport IsWeaklyContractible)
open SingularPathPullbackSpec (adjointMap singularPathPullback pointProjection pathProjection
  vertexMap constPath realizedPath)
open private homotopyEquivalence_isWeakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private def identityFiberHomeomorph {Z : TopCat.{u}} (b : Z) :
    HomotopyFiber (𝟙 Z : Z ⟶ Z).hom b ≃ₜ SingularPathPullbackSpec.endingPaths b where
  toFun := Homotopy.SingularPathPullback.fiberToEndingPaths (𝟙 Z) b
  invFun p := ⟨(p.val 0, p.val), rfl, p.property⟩
  left_inv p := Subtype.ext (Prod.ext p.property.1 rfl)
  right_inv _ := rfl
  continuous_toFun :=
    (Homotopy.SingularPathPullback.fiberToEndingPaths (𝟙 Z) b).hom.continuous
  continuous_invFun := (((continuous_eval_const 0).comp continuous_subtype_val).prodMk
    continuous_subtype_val).subtype_mk _

private theorem simplicialPathBase_weaklyContractible {B : SSet.{u}}
    (b : SSet.toTop.obj B) :
    IsWeaklyContractible (singularPathPullback (𝟙 (SSet.toTop.obj B)) b) := by
  let Z := SSet.toTop.obj B
  let C := TopCat.of (HomotopyFiber (𝟙 Z : Z ⟶ Z).hom b)
  let : ContractibleSpace (SingularPathPullbackSpec.endingPaths b) :=
    Homotopy.SingularPathPullback.endingPaths_contractible b
  let : ContractibleSpace C := (identityFiberHomeomorph b).contractibleSpace
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit C
  let j : Unit ≃ₜ PUnit.{u + 1} := Homeomorph.homeomorphOfUnique _ _
  let g : C ⟶ TopCat.of PUnit.{u + 1} := TopCat.ofHom (e.trans j.toHomotopyEquiv).toFun
  let c : SSet.toTop.obj (singularPathPullback (𝟙 Z) b) ⟶ C :=
    TopCat.ofHom (SingularPathPullbackSpec.comparison (𝟙 Z) b)
  change IsWeakEquivalence (ContinuousMap.const _ _)
  have w : (ContinuousMap.const (SSet.toTop.obj (singularPathPullback (𝟙 Z) b)) PUnit.unit :
    C(SSet.toTop.obj (singularPathPullback (𝟙 Z) b), PUnit.{u + 1})) = (c ≫ g).hom := by
    ext x
  rw [w]
  exact weakTop_comp (Homotopy.SingularPathPullback.comparison_weakEquivalence (𝟙 Z) b)
    (homotopyEquivalence_isWeakEquivalence (e.trans j.toHomotopyEquiv))

private abbrev realizationOfVertex {B : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ B) :
    SSet.toTop.obj B :=
  SSet.toTop.map v default

private def endingPathVertex {B : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ B) :
    (Δ[0] : SSet.{u}) ⟶ singularPathPullback (𝟙 (SSet.toTop.obj B)) (realizationOfVertex v) :=
  vertexMap (𝟙 _) (realizationOfVertex v) (SSet.yonedaEquiv v) (by
    change SSet.toTop.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv v)) default = _
    rw [Equiv.symm_apply_apply])

@[reassoc]
private theorem endingPathVertex_fst {B : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ B) :
    endingPathVertex v ≫ pointProjection (𝟙 _) (realizationOfVertex v) = v := by
  simp [endingPathVertex, vertexMap]

@[reassoc]
private theorem endingPathVertex_snd {B : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ B) :
    endingPathVertex v ≫ pathProjection (𝟙 _) (realizationOfVertex v) =
      SSet.const (TopCat.toSSetObj₀Equiv.symm (constPath (realizationOfVertex v))) := by
  simp [endingPathVertex, vertexMap]

private lemma adjointRealization {A B : SSet.{u}} (p : A ⟶ B) :
    adjointMap (SSet.toTop.map p) = p ≫ adjointMap (𝟙 (SSet.toTop.obj B)) := by
  simpa only [Category.comp_id] using
    (sSetTopAdj.homEquiv_naturality_left p (𝟙 (SSet.toTop.obj B)))

private def pathPullbackIso {A B : SSet.{u}} (p : A ⟶ B) (b : SSet.toTop.obj B) :
    pullback p (pointProjection (𝟙 (SSet.toTop.obj B)) b) ≅
      singularPathPullback (SSet.toTop.map p) b :=
  pullbackRightPullbackFstIso _ _ p ≪≫ pullback.congrHom (adjointRealization p).symm rfl

@[reassoc]
private theorem pathPullbackIso_fst {A B : SSet.{u}} (p : A ⟶ B) (b : SSet.toTop.obj B) :
    (pathPullbackIso p b).hom ≫ pointProjection (SSet.toTop.map p) b = pullback.fst _ _ := by
  simp [pathPullbackIso, pointProjection]

@[reassoc]
private theorem pathPullbackIso_snd {A B : SSet.{u}} (p : A ⟶ B) (b : SSet.toTop.obj B) :
    (pathPullbackIso p b).hom ≫ pathProjection (SSet.toTop.map p) b =
      pullback.snd _ _ ≫ pathProjection (𝟙 (SSet.toTop.obj B)) b := by
  simp [pathPullbackIso, pathProjection]

private def endingPathVertexPullbackIso {A B : SSet.{u}} (p : A ⟶ B)
    (v : (Δ[0] : SSet.{u}) ⟶ B) :
    pullback p v ≅ pullback
      (pullback.snd p (pointProjection (𝟙 _) (realizationOfVertex v))) (endingPathVertex v) :=
  pullback.congrHom rfl (endingPathVertex_fst v).symm ≪≫
    (pullbackLeftPullbackSndIso p (pointProjection (𝟙 _) (realizationOfVertex v))
      (endingPathVertex v)).symm

/-- Include the strict vertex fiber into the simplicial path pullback,
using the constant path at that vertex. -/
private def vertexToPathPullback {A B : SSet.{u}} (p : A ⟶ B)
    (v : (Δ[0] : SSet.{u}) ⟶ B) :
    pullback p v ⟶ singularPathPullback (SSet.toTop.map p) (realizationOfVertex v) :=
  (endingPathVertexPullbackIso p v).hom ≫ pullback.fst _ _ ≫
    (pathPullbackIso p (realizationOfVertex v)).hom

@[reassoc]
private theorem vertexToPathPullback_fst {A B : SSet.{u}} (p : A ⟶ B)
    (v : (Δ[0] : SSet.{u}) ⟶ B) :
    vertexToPathPullback p v ≫ pointProjection (SSet.toTop.map p) (realizationOfVertex v) =
      pullback.fst _ _ := by
  simp [vertexToPathPullback, pathPullbackIso_fst, endingPathVertexPullbackIso, Category.assoc]

@[reassoc]
private theorem vertexToPathPullback_snd {A B : SSet.{u}} (p : A ⟶ B)
    (v : (Δ[0] : SSet.{u}) ⟶ B) :
    vertexToPathPullback p v ≫ pathProjection (SSet.toTop.map p) (realizationOfVertex v) =
      pullback.snd _ _ ≫
        SSet.const (TopCat.toSSetObj₀Equiv.symm (constPath (realizationOfVertex v))) := by
  simp [vertexToPathPullback, pathPullbackIso_snd, endingPathVertexPullbackIso, Category.assoc,
    endingPathVertex_snd]

private theorem vertexToPathPullback_homologyIso {A B : SSet.{u}} {p : A ⟶ B}
    (hp : HasHomologyTransport p) (v : (Δ[0] : SSet.{u}) ⟶ B) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map (vertexToPathPullback p v)) := by
  let π := pointProjection (𝟙 (SSet.toTop.obj B)) (realizationOfVertex v)
  have hTransport : HasHomologyTransport (pullback.snd p π) :=
    HomologyFibrationContractibleBase.homologyTransportBaseChange p π hp
  have h := HomologyFibrationContractibleBase.vertexPreimageHomology (pullback.snd p π)
    hTransport (simplicialPathBase_weaklyContractible (realizationOfVertex v)) (endingPathVertex v) q
  change IsIso ((normalizedIntegralHomology q).map
    ((endingPathVertexPullbackIso p v).hom ≫ pullback.fst _ _ ≫ (pathPullbackIso p _).hom))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The counit sends the singular zero-simplex of a point back to that point. -/
private theorem realizedSingularPoint {T : TopCat.{u}} (x : T) :
    SSet.toTop.map (SSet.const (TopCat.toSSetObj₀Equiv.symm x)) ≫ sSetTopAdj.counit.app T =
      (TopCat.const (X := SSet.toTop.obj (Δ[0] : SSet.{u})) x) := by
  let c : SSet.toTop.obj (Δ[0] : SSet.{u}) ⟶ T := TopCat.const x
  change _ = c
  rw [← show sSetTopAdj.homEquiv _ _ c = SSet.const (TopCat.toSSetObj₀Equiv.symm x) from
    sSetTopAdj_homEquiv_stdSimplex_zero c]
  exact (sSetTopAdj.homEquiv_counit _ _ _).symm.trans
    ((sSetTopAdj.homEquiv _ _).symm_apply_apply c)

private theorem vertexToPathPullback_coordinates {A B : SSet.{u}} (p : A ⟶ B)
    (v : (Δ[0] : SSet.{u}) ⟶ B) (x : SSet.toTop.obj (pullback p v)) :
    (SingularPathPullbackSpec.comparison (SSet.toTop.map p) (realizationOfVertex v)
      (SSet.toTop.map (vertexToPathPullback p v) x)).val =
      (SSet.toTop.map (pullback.fst p v) x, ContinuousMap.const I (realizationOfVertex v)) := by
  let f := SSet.toTop.map p
  let b := realizationOfVertex v
  let j := vertexToPathPullback p v
  apply Prod.ext
  · change SSet.toTop.map (pointProjection f b) (SSet.toTop.map j x) =
      SSet.toTop.map (pullback.fst p v) x
    rw [← TopCat.comp_app, ← Functor.map_comp, vertexToPathPullback_fst]
  · change (realizedPath f b (SSet.toTop.map j x)).val = _
    have h : SSet.toTop.map j ≫ realizedPath f b =
        SSet.toTop.map (pullback.snd p v) ≫ TopCat.const (constPath b) := by
      rw [realizedPath, ← Functor.map_comp_assoc, vertexToPathPullback_snd, Functor.map_comp,
        Category.assoc, realizedSingularPoint]
    exact congrArg Subtype.val (ConcreteCategory.congr_hom h x)

end SimplicialPathFiber

section BarFiberComparison

set_option backward.isDefEq.respectTransparency false

open TopologyModelSpec (normalizedIntegralHomology)
open SingularPathPullbackSpec (singularPathPullback)
open private verticalSimplex fixedRowPreimage fixedRowToDiagonal fixedRowToDiagonal_fst
  fixedRowToDiagonal_homologyEquivalence homologyEquivalence_iff
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.DiagonalHomologyFibration

private def baseRowZeroTerminal (X : ReducedSimplicialBar.{u}) :
    IsTerminal ((uncurriedRows.obj (singularBaseRows (X := X))).obj (op ⦋0⦌)) := by
  let Z := (realizedRows X).space.obj (op ⦋0⦌)
  letI (T : TopCat.{u}) : Unique (T ⟶ Z) :=
    ⟨⟨TopCat.const (realizedRows X).zero⟩, fun f ↦ by
      ext x : 1
      exact (realizedRows X).eq_zero (f x)⟩
  exact ((IsTerminal.ofUnique Z).isTerminalObj TopCat.toSSet Z).ofIso
    (rowOfUncurryIso (singularBaseRows (X := X)) (op ⦋0⦌))

private abbrev replacementAugmentation :=
  diagonalRows.map (singularBarAugmentation L)

private def moduleToFixedRowFiber :
    L.space ⟶ fixedRowPreimage (Functor.uncurry.map (singularBarAugmentation L))
      (replacementBaseVertex X) :=
  pullback.lift ((barRowsToSingular L).app (op ⦋0⦌) ≫
    (rowOfUncurryIso (singularBarRows L) (op ⦋0⦌)).hom)
    (SSet.stdSimplex.isTerminalObj₀.from _) ((baseRowZeroTerminal X).hom_ext _ _)

private def moduleToVertexFiber : L.space ⟶
    pullback (replacementAugmentation L) (replacementBaseVertex X) :=
  moduleToFixedRowFiber L ≫ fixedRowToDiagonal
    (Functor.uncurry.map (singularBarAugmentation L)) (replacementBaseVertex X)

private theorem moduleToVertexFiber_fst :
    moduleToVertexFiber L ≫ pullback.fst (replacementAugmentation L) (replacementBaseVertex X) =
      rowZeroInclusion L.rows ≫ diagonalRows.map (barRowsToSingular L) := by
  rw [rowZeroInclusion_naturality]
  simp only [moduleToVertexFiber, diagonalRows, Functor.comp_map,
    Category.assoc, fixedRowToDiagonal_fst, rowZeroInclusion]
  rw [← Category.assoc (moduleToFixedRowFiber L),
    ← Category.assoc ((barRowsToSingular L).app (op ⦋0⦌)),
    CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift]
  congr 2
  · exact pullback.lift_fst _ _ _
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem moduleToFixedRowFiber_homologyIso (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map (moduleToFixedRowFiber L)) := by
  let p := (uncurriedRows.map (singularBarAugmentation L)).app (op ⦋0⦌)
  let v := verticalSimplex (replacementBaseVertex X)
  let a := (barRowsToSingular L).app (op ⦋0⦌)
  let F := normalizedIntegralHomology.{u} q
  have : IsIso v := isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ (baseRowZeroTerminal X) _
  have : IsIso (F.map a) := (NatIso.isIso_map_iff (integralRealizationHomologyIso q) a).mp
    (weakEquivalence_homologyIso _
      (adjointRows_app_weakEquivalence (mappingPathsRowsSource L.realizedAugmentation) (op ⦋0⦌)
        (mappingPathsSource_weakEquivalence (L.realizedAugmentation.app (op ⦋0⦌)))) q)
  have h : IsIso (F.map (moduleToFixedRowFiber L) ≫ F.map (pullback.fst p v)) := by
    rw [← Functor.map_comp, show moduleToFixedRowFiber L ≫ pullback.fst p v =
      a ≫ (rowOfUncurryIso (singularBarRows L) (op ⦋0⦌)).hom from pullback.lift_fst _ _ _,
      Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.map (pullback.fst p v))

private theorem moduleToVertexFiber_homologyIso
    (hX : IsSegal X) (hL : L.IsSegal) (htrans : TranslationsInduceHomologyIsos L) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map (moduleToVertexFiber L)) := by
  let f := Functor.uncurry.map (singularBarAugmentation L)
  let v := replacementBaseVertex X
  have he := fixedRowToDiagonal_homologyEquivalence f
    (fun θ n t ↦ (homologyEquivalence_iff _).mpr
      (singularBarAugmentation_transport L hX hL htrans θ n t)) v
  have : IsIso ((normalizedIntegralHomology q).map (fixedRowToDiagonal f v)) :=
    (homologyEquivalence_iff _).mp he q
  have := moduleToFixedRowFiber_homologyIso L q
  change IsIso ((normalizedIntegralHomology q).map (moduleToFixedRowFiber L ≫ fixedRowToDiagonal f v))
  rw [Functor.map_comp]
  infer_instance

private abbrev replacementFiber : TopCat.{u} :=
  TopCat.of (HomotopyFiber (replacementProjection L).hom
    (realizationOfVertex (replacementBaseVertex X)))

private def barFiberToReplacement : barFiber L ⟶ replacementFiber L :=
  TopCat.ofHom (fiberMap (barToReplacement L).hom (baseToReplacement (X := X)).hom
    (congrArg TopCat.Hom.hom (barToReplacement_over L)) (basepoint (realizedRows X))) ≫
    (TopCat.isoOfHomeo (changeFiberEndpoint (replacementProjection L)
      (baseToReplacement_basepoint (X := X)))).hom

set_option maxHeartbeats 600000 in
private theorem barFiberToReplacement_weakEquivalence :
    IsWeakEquivalence (barFiberToReplacement L).hom := by
  let a := barToReplacement L
  let b := baseToReplacement (X := X)
  let p := replacementProjection L
  let z := basepoint (realizedRows X)
  let F := TopCat.of (HomotopyFiber p.hom (b z))
  let g : barFiber L ⟶ F := TopCat.ofHom (fiberMap a.hom b.hom
    (congrArg TopCat.Hom.hom (barToReplacement_over L)) z)
  let e : F ≅ replacementFiber L := TopCat.isoOfHomeo
    (changeFiberEndpoint p (baseToReplacement_basepoint (X := X)))
  have hg : IsWeakEquivalence g.hom := fiberMap_weakEquivalence a b
    (barToReplacement_over L) z (barToReplacement_weakEquivalence L)
    (baseToReplacement_weakEquivalence (X := X))
  exact weakTop_comp hg (weakTop_iso e)

private def moduleToSimplicialPathFiber : L.space ⟶
    singularPathPullback (replacementProjection L) (realizationOfVertex (replacementBaseVertex X)) :=
  moduleToVertexFiber L ≫ vertexToPathPullback (replacementAugmentation L) (replacementBaseVertex X)

private theorem moduleToSimplicialPathFiber_homologyIso
    (hX : IsSegal X) (hL : L.IsSegal) (htrans : TranslationsInduceHomologyIsos L) (q : ℕ) :
    IsIso ((normalizedIntegralHomology q).map (moduleToSimplicialPathFiber L)) := by
  have := moduleToVertexFiber_homologyIso L hX hL htrans q
  have := vertexToPathPullback_homologyIso (singularBarAugmentation_diagonal_transport L hX hL htrans)
    (replacementBaseVertex X) q
  rw [moduleToSimplicialPathFiber, Functor.map_comp]
  infer_instance

/-- The simplicial path comparison and the bar comparison agree in both
coordinates on the degree-zero module. -/
private theorem moduleToSimplicialPathFiber_comparison :
    (realizationIso L.space).inv ≫ fiberComparison L ≫ barFiberToReplacement L =
      SSet.toTop.map (moduleToSimplicialPathFiber L) ≫ TopCat.ofHom
        (SingularPathPullbackSpec.comparison (replacementProjection L)
          (realizationOfVertex (replacementBaseVertex X))) := by
  ext y : 1
  apply Subtype.ext
  let p := replacementAugmentation L
  let v := replacementBaseVertex X
  let a := SSet.toTop.map (diagonalRows.map (barRowsToSingular L))
  let b := basepoint (realizedRows X)
  let j := SSet.toTop.map (moduleToVertexFiber L)
  let m := fiberMap (barToReplacement L).hom (baseToReplacement (X := X)).hom
    (congrArg TopCat.Hom.hom (barToReplacement_over L)) b
  calc
    _ = (m (fiberComparison L ((realizationIso L.space).inv y))).val :=
      changeFiberEndpoint_coordinates (replacementProjection L)
        (baseToReplacement_basepoint (X := X)) _
    _ = (SSet.toTop.map (pullback.fst p v) (j y), ContinuousMap.const I (realizationOfVertex v)) := by
      apply Prod.ext
      · change a (barDiagonalIso.hom.app L.rows
          (characteristic L.realizedRows ⦋0⦌
            ((realizationIso L.space).inv y, ULift.up (StdSimplex.single 0)))) = _
        rw [← barDiagonalIso_inv_rowZero L.rows]
        rw [← TopCat.comp_app (barDiagonalIso.inv.app L.rows),
          show barDiagonalIso.inv.app L.rows ≫ barDiagonalIso.hom.app L.rows = 𝟙 _ from
            (barDiagonalIso.app L.rows).inv_hom_id, TopCat.id_app]
        rw [← TopCat.comp_app, ← Functor.map_comp, ← moduleToVertexFiber_fst L,
          Functor.map_comp, TopCat.comp_app]
      · apply ContinuousMap.ext
        intro t
        exact baseToReplacement_basepoint (X := X)
    _ = _ := by
      change _ = (SingularPathPullbackSpec.comparison (SSet.toTop.map p) (realizationOfVertex v)
        (SSet.toTop.map (moduleToVertexFiber L ≫ vertexToPathPullback p v) y)).val
      rw [Functor.map_comp, TopCat.comp_app]
      exact (vertexToPathPullback_coordinates p v (j y)).symm

private theorem fiberComparison_nonnegative
    (hX : IsSegal X) (hL : L.IsSegal) (htrans : TranslationsInduceHomologyIsos L) (q : ℕ) :
    IsIso ((integralHomology (q : ℤ)).map (fiberComparison L)) := by
  let H := integralHomology.{u} (q : ℤ)
  let a := (realizationIso L.space).inv
  let f := fiberComparison L
  let b := barFiberToReplacement L
  let j := moduleToSimplicialPathFiber L
  let c : SSet.toTop.obj (singularPathPullback (replacementProjection L)
      (realizationOfVertex (replacementBaseVertex X))) ⟶ replacementFiber L :=
    TopCat.ofHom (SingularPathPullbackSpec.comparison (replacementProjection L)
      (realizationOfVertex (replacementBaseVertex X)))
  have : IsIso (H.map (SSet.toTop.map j)) :=
    (NatIso.isIso_map_iff (integralRealizationHomologyIso q) j).mpr
      (moduleToSimplicialPathFiber_homologyIso L hX hL htrans q)
  have : IsIso (H.map c) := weakEquivalence_homologyIso _
    (Homotopy.SingularPathPullback.comparison_weakEquivalence _ _) q
  have : IsIso (H.map b) := weakEquivalence_homologyIso _ (barFiberToReplacement_weakEquivalence L) q
  have : IsIso (H.map a ≫ H.map f ≫ H.map b) := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      show a ≫ f ≫ b = SSet.toTop.map j ≫ c from moduleToSimplicialPathFiber_comparison L,
      Functor.map_comp]
    infer_instance
  have : IsIso (H.map f ≫ H.map b) := IsIso.of_isIso_comp_left (H.map a) _
  exact IsIso.of_isIso_comp_right (H.map f) (H.map b)

end BarFiberComparison

/-- The comparison in negative degrees, where ordinary singular homology
vanishes. -/
theorem fiberComparison_negative (q : ℤ) (hq : q < 0) :
    IsIso ((integralHomology q).map (fiberComparison L)) := by
  exact (P202.SingularChains.ordinary_negative_homology ℤ ℤ (moduleSpace L) q hq).isIso
    (P202.SingularChains.ordinary_negative_homology ℤ ℤ (barFiber L) q hq) _

/-- Integral homology of the actual based path fiber of the bar projection
is induced by the degree-zero module inclusion. -/
theorem homologicalBarFiber : HomologicalBarFiberSpec.homologicalBarFiber.{u} := by
  intro X L hX hL htrans n
  cases n with
  | ofNat q => exact fiberComparison_nonnegative L hX hL htrans q
  | negSucc q => exact fiberComparison_negative L _ (Int.negSucc_lt_zero q)

end KTheoryFoundations.HomologicalBarFiber
