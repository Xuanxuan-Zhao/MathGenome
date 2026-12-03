import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FatProjection
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.NondegenerateFaces
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.PosetApproximation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FaceSubdivision
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.SingularCounitInjectivity
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling

/-! Injectivity of the realization–singular counit on positive homotopy groups. -/

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Opposite Convexity
open scoped Simplicial Topology unitInterval

universe u v

noncomputable section

namespace KTheoryFoundations.Topology

open TopologyModelSpec

private def cylinderCoordinates (X : SSet.{u}) :
    C(realization.obj (X ⊗ Δ[1]), I × realization.obj X) :=
  ⟨fun p => ((SSet.stdSimplex.toTopObjIsoI.hom
      (realization.map (snd X Δ[1]) p)).down, realization.map (fst X Δ[1]) p),
    (continuous_uliftDown.comp
      (SSet.stdSimplex.toTopObjIsoI.hom.hom.continuous.comp
        (realization.map (snd X Δ[1])).hom.continuous)).prodMk
      (realization.map (fst X Δ[1])).hom.continuous⟩

open private productInverse productInverseCurried productInverse_endpoint
  productInverse_projection productProjection intervalVertex_zero intervalVertex_one
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def realizeCylinder (X : SSet.{u}) :
    C(I × realization.obj X, realization.obj (X ⊗ Δ[1])) := by
  let : LocallyCompactSpace (realization.obj (Δ[1] : SSet.{u})) :=
    (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).locallyCompactSpace_iff.mpr inferInstance
  have hc : Continuous (productInverse (X := X) (Y := Δ[1])) :=
    ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried X Δ[1])
  exact ⟨fun p => productInverse (p.2, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up p.1)),
    hc.comp (continuous_snd.prodMk
      (SSet.stdSimplex.toTopObjIsoI.inv.hom.continuous.comp
        (continuous_uliftUp.comp continuous_fst)))⟩

private theorem cylinderCoordinates_injective (X : SSet.{u}) :
    Function.Injective (cylinderCoordinates X) := by
  intro a b h
  apply (productInverse_projection X Δ[1]).injective
  apply Prod.ext
  · exact congrArg Prod.snd h
  · apply (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).injective
    exact ULift.ext (congrArg Prod.fst h)

private theorem cylinderCoordinates_realizeCylinder (X : SSet.{u}) (p : I × realization.obj X) :
    cylinderCoordinates X (realizeCylinder X p) = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨e, he⟩ := realizationProduct X Δ[1]
  let j : realization.obj X × realization.obj (Δ[1] : SSet.{u}) :=
    (y, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up x))
  have hj : productProjection X Δ[1] (productInverse j) = j := by
    obtain ⟨z, hz⟩ := (TopCat.homeoOfIso e).surjective j
    change e.hom z = j at hz
    rw [he] at hz
    change productProjection X Δ[1] z = j at hz
    rw [← hz, productInverse_projection]
  apply Prod.ext
  · change (SSet.stdSimplex.toTopObjIsoI.hom
      (realization.map (snd X Δ[1]) (productInverse j))).down = x
    rw [show realization.map (snd X Δ[1]) (productInverse j) = j.2 from
      congrArg Prod.snd hj]
    change (SSet.stdSimplex.toTopObjIsoI.hom
      (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up x))).down = x
    rw [← TopCat.comp_app, Iso.inv_hom_id]
    rfl
  · exact congrArg Prod.fst hj

private theorem realizeCylinder_zero (X : SSet.{u}) (z : realization.obj X) :
    realizeCylinder X (0, z) = realization.map SSet.ι₀ z := by
  change productInverse (z, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0)) = _
  rw [← intervalVertex_zero, productInverse_endpoint]
  rfl

private theorem realizeCylinder_one (X : SSet.{u}) (z : realization.obj X) :
    realizeCylinder X (1, z) = realization.map SSet.ι₁ z := by
  change productInverse (z, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1)) = _
  rw [← intervalVertex_one, productInverse_endpoint]
  rfl

private theorem cylinderCoordinates_natural {A X : SSet.{u}} (i : A ⟶ X)
    (p : realization.obj (A ⊗ Δ[1])) :
    cylinderCoordinates X (realization.map (i ▷ Δ[1]) p) =
      ( (cylinderCoordinates A p).1, realization.map i (cylinderCoordinates A p).2 ) := by
  apply Prod.ext
  · change (SSet.stdSimplex.toTopObjIsoI.hom (realization.map (snd X Δ[1])
        (realization.map (i ▷ Δ[1]) p))).down = _
    have hs : realization.map (snd X Δ[1]) (realization.map (i ▷ Δ[1]) p) =
        realization.map (snd A Δ[1]) p := by
      rw [← TopCat.comp_app, ← Functor.map_comp, whiskerRight_snd]
    rw [hs]
    rfl
  · change realization.map (fst X Δ[1]) (realization.map (i ▷ Δ[1]) p) =
      realization.map i (realization.map (fst A Δ[1]) p)
    rw [← TopCat.comp_app, ← Functor.map_comp, whiskerRight_fst,
      Functor.map_comp, TopCat.comp_app]

private theorem realizeCylinder_natural {A X : SSet.{u}} (i : A ⟶ X)
    (p : I × realization.obj A) :
    realization.map (i ▷ Δ[1]) (realizeCylinder A p) =
      realizeCylinder X (p.1, realization.map i p.2) := by
  apply cylinderCoordinates_injective
  rw [cylinderCoordinates_natural, cylinderCoordinates_realizeCylinder,
    cylinderCoordinates_realizeCylinder]

/-- A homotopy between evaluations of simplicial maps into the singular set
lifts to a homotopy of the realized maps. If it is stationary on the
realization of a simplicial map, its lift is stationary there as well. -/
theorem lift_singularRealization_homotopy {X : SSet.{u}} {Y : TopCat.{u}}
    {a b : X ⟶ TopCat.toSSet.obj Y}
    (H : (singularEvaluation a).hom.Homotopy (singularEvaluation b).hom) :
    ∃ K : (realization.map a).hom.Homotopy (realization.map b).hom,
      (∀ t p, sSetTopAdj.counit.app Y (K (t, p)) = H (t, p)) ∧
      ∀ {A : SSet.{u}} (i : A ⟶ X),
        (∀ t p, H (t, realization.map i p) = singularEvaluation a (realization.map i p)) →
        ∀ t p, K (t, realization.map i p) = realization.map a (realization.map i p) := by
  let h : realization.obj (X ⊗ Δ[1]) ⟶ Y :=
    TopCat.ofHom (H.toContinuousMap.comp (cylinderCoordinates X))
  let k : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y := sSetTopAdj.homEquiv _ _ h
  have hk : singularEvaluation k = h :=
    (sSetTopAdj.homEquiv_counit _ _ k).symm.trans
      ((sSetTopAdj.homEquiv _ _).symm_apply_apply h)
  have ev_inj {D : SSet.{u}} :
      Function.Injective (singularEvaluation (X := D) (Y := Y)) := by
    intro f g hfg
    apply (sSetTopAdj.homEquiv D Y).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact hfg
  have k₀ : SSet.ι₀ ≫ k = a := by
    apply ev_inj
    ext p : 1
    change (realization.map (SSet.ι₀ ≫ k) ≫ sSetTopAdj.counit.app Y) p = _
    rw [Functor.map_comp, Category.assoc, TopCat.comp_app]
    change singularEvaluation k (realization.map SSet.ι₀ p) = _
    rw [hk, ← realizeCylinder_zero, show h (realizeCylinder X (0, p)) = H (0, p) by
      change H (cylinderCoordinates X (realizeCylinder X (0, p))) = _
      rw [cylinderCoordinates_realizeCylinder]]
    exact H.apply_zero p
  have k₁ : SSet.ι₁ ≫ k = b := by
    apply ev_inj
    ext p : 1
    change (realization.map (SSet.ι₁ ≫ k) ≫ sSetTopAdj.counit.app Y) p = _
    rw [Functor.map_comp, Category.assoc, TopCat.comp_app]
    change singularEvaluation k (realization.map SSet.ι₁ p) = _
    rw [hk, ← realizeCylinder_one, show h (realizeCylinder X (1, p)) = H (1, p) by
      change H (cylinderCoordinates X (realizeCylinder X (1, p))) = _
      rw [cylinderCoordinates_realizeCylinder]]
    exact H.apply_one p
  let K : (realization.map a).hom.Homotopy (realization.map b).hom :=
    { toContinuousMap := (realization.map k).hom.comp (realizeCylinder X)
      map_zero_left := fun p => by
        change realization.map k (realizeCylinder X (0, p)) = _
        rw [realizeCylinder_zero, ← TopCat.comp_app, ← Functor.map_comp, k₀]
      map_one_left := fun p => by
        change realization.map k (realizeCylinder X (1, p)) = _
        rw [realizeCylinder_one, ← TopCat.comp_app, ← Functor.map_comp, k₁] }
  refine ⟨K, ?_, ?_⟩
  · intro t p
    change singularEvaluation k (realizeCylinder X (t, p)) = H (t, p)
    rw [hk]
    change H (cylinderCoordinates X (realizeCylinder X (t, p))) = _
    rw [cylinderCoordinates_realizeCylinder]
  · intro A i hH t p
    have k_rel : (i ▷ Δ[1]) ≫ k = fst A Δ[1] ≫ i ≫ a := by
      apply ev_inj
      ext z : 1
      change (realization.map ((i ▷ Δ[1]) ≫ k) ≫ sSetTopAdj.counit.app Y) z =
        (realization.map (fst A Δ[1] ≫ i ≫ a) ≫ sSetTopAdj.counit.app Y) z
      simp only [Functor.map_comp, Category.assoc, TopCat.comp_app]
      change singularEvaluation k (realization.map (i ▷ Δ[1]) z) =
        singularEvaluation a (realization.map i (realization.map (fst A Δ[1]) z))
      rw [hk]
      change H (cylinderCoordinates X (realization.map (i ▷ Δ[1]) z)) = _
      rw [cylinderCoordinates_natural]
      exact hH _ _
    change realization.map k (realizeCylinder X (t, realization.map i p)) = _
    rw [← realizeCylinder_natural i (t, p), ← TopCat.comp_app, ← Functor.map_comp, k_rel]
    simp only [Functor.map_comp, TopCat.comp_app]
    have hp := congrArg Prod.snd (cylinderCoordinates_realizeCylinder A (t, p))
    change realization.map (fst A Δ[1]) (realizeCylinder A (t, p)) = p at hp
    rw [hp]

open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem singularEvaluation_const (X : SSet.{u}) (Y : TopCat.{u}) (y : Y) :
    singularEvaluation (SSet.const (X := X) (TopCat.toSSetObj₀Equiv.symm y)) =
      TopCat.const y := by
  have h := sSetTopAdj.homEquiv_counit X Y
    (SSet.const (X := X) (TopCat.toSSetObj₀Equiv.symm y))
  change realization.map (SSet.const (X := X) (TopCat.toSSetObj₀Equiv.symm y)) ≫
    sSetTopAdj.counit.app Y = TopCat.const y
  rw [← h]
  refine (sSetTopAdj.homEquiv X Y).symm_apply_eq.mpr ?_
  rw [Adjunction.homEquiv_unit, TopCat.toSSet_map_const, SSet.comp_const]

/-- A realized simplicial map to the singular complex is freely nullhomotopic
if its evaluation is freely nullhomotopic. -/
theorem nullhomotopic_realization_of_singularEvaluation
    {X : SSet.{u}} {Y : TopCat.{u}} (a : X ⟶ TopCat.toSSet.obj Y)
    (ha : (singularEvaluation a).hom.Nullhomotopic) :
    (realization.map a).hom.Nullhomotopic := by
  obtain ⟨y, hy⟩ := ha
  let b : X ⟶ TopCat.toSSet.obj Y := SSet.const (TopCat.toSSetObj₀Equiv.symm y)
  have hb : singularEvaluation b = TopCat.const y := singularEvaluation_const X Y y
  have ha : (singularEvaluation a).hom.Homotopic (singularEvaluation b).hom := by
    rw [hb]
    exact hy
  obtain ⟨H⟩ := ha
  obtain ⟨K, _⟩ := lift_singularRealization_homotopy H
  have hconst : (realization.map b).hom =
      ContinuousMap.const _ (vertex (TopCat.toSSetObj₀Equiv.symm y)) :=
    ContinuousMap.ext (realizationMap_const _)
  refine ⟨vertex (TopCat.toSSetObj₀Equiv.symm y), ?_⟩
  rw [← hconst]
  exact ⟨K⟩

open P202Specs.Topology P202.Topology.DiskBoundaryFilling

private theorem cubeClass_eq_one_of_sphere_null {X : Type u} [TopologicalSpace X]
    {n : ℕ} (q : CubeSpherePresentation n) {x : X} (a : CubeMap (n + 1) x)
    (b : C(UnitSphere (n + 2), X)) (ha : ∀ z, a z = b (q.map z))
    (hb : b.Nullhomotopic) : cubeClass a = 1 := by
  obtain ⟨y, ⟨H⟩⟩ := hb
  have hp : b q.pole = x := by
    let z : UnitCube (n + 1) := fun _ => 0
    have hz : z ∈ CubeBoundary (n + 1) := ⟨0, Or.inl rfl⟩
    have h := ha z
    rw [q.boundary z hz] at h
    exact h.symm.trans (GenLoop.boundary a z hz)
  let d : Path x y :=
    { toFun := fun t => H (t, q.pole)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (H.apply_zero q.pole).trans hp
      target' := H.apply_one q.pole }
  exact cubeClass_eq_one_of_moving d a
    { toFun := fun p => H (p.1, q.map p.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        (q.map.continuous.comp continuous_snd))
      map_zero_left := fun z => (H.apply_zero _).trans (ha z).symm
      map_one_left := fun z => H.apply_one (q.map z)
      boundary := fun t z hz => by
        change H (t, q.map z) = H (t, q.pole)
        rw [q.boundary z hz] }

/-- Free nullhomotopy reflection on sphere maps implies injectivity of the
actual pointed map in every positive degree and at every basepoint. -/
theorem piSucc_injective_of_sphere_null_reflection
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hreflect : ∀ (n : ℕ) (b : C(UnitSphere (n + 2), X)),
      (f.comp b).Nullhomotopic → b.Nullhomotopic)
    (x : X) (n : ℕ) :
    Function.Injective (piSuccMap n (⟨f, rfl⟩ : BasedMap x (f x))) := by
  apply (injective_iff_map_eq_one _).mpr
  intro c hc
  obtain ⟨a, rfl⟩ := Quotient.exists_rep c
  let q := cubeSpherePresentation n
  have hq : _root_.Topology.IsQuotientMap q.map :=
    .of_surjective_continuous q.surjective q.map.continuous
  have hfact : Function.FactorsThrough a.val q.map := by
    intro z w he
    rcases q.fibers z w he with rfl | ⟨hz, hw⟩
    · rfl
    · exact (GenLoop.boundary a z hz).trans (GenLoop.boundary a w hw).symm
  let b : C(UnitSphere (n + 2), X) := hq.lift a.val hfact
  have hb (z : UnitCube (n + 1)) : b (q.map z) = a z :=
    DFunLike.congr_fun (hq.lift_comp a.val hfact) z
  let a' := cubeMap (⟨f, rfl⟩ : BasedMap x (f x)) a
  have h' : (Quotient.mk _ a' : PiSucc n (f x)) = Quotient.mk _ GenLoop.const := hc
  have hnull : GenLoop.Homotopic a' GenLoop.const := Quotient.exact h'
  have hbase (z : UnitCube (n + 1)) : a' z = (f.comp b) (q.map z) :=
    congrArg f (hb z).symm
  have hx : (f.comp b) q.pole = f x := by
    let z : UnitCube (n + 1) := fun _ => 0
    have hz : z ∈ CubeBoundary (n + 1) := ⟨0, Or.inl rfl⟩
    have h := hbase z
    rw [q.boundary z hz] at h
    exact h.symm.trans (GenLoop.boundary a' z hz)
  have hout : (f.comp b).Nullhomotopic := by
    have reflect (g : C(UnitSphere (n + 2), Y)) {y : Y} (hy : g q.pole = y)
        (c : CubeMap (n + 1) y) (hc : ∀ z, c z = g (q.map z))
        (h : GenLoop.Homotopic c GenLoop.const) : g.Nullhomotopic := by
      subst y
      exact sphere_null_of_cube_null q g c hc h.some
    exact reflect _ hx a' hbase hnull
  have he := cubeClass_eq_one_of_sphere_null q a b (fun z => (hb z).symm)
    (hreflect n b hout)
  exact congrArg MulOpposite.unop he

/-- A sufficient approximation statement for counit injectivity. A sphere map
may be compared freely to a realized simplicial map after identifying its
domain with a simplicial realization. -/
theorem singularRealization_piSucc_injective_of_sphere_approximation
    (approximate : ∀ (Y : TopCat.{u}) (n : ℕ)
      (b : C(UnitSphere (n + 2), realization.obj (TopCat.toSSet.obj Y))),
      ∃ (S : SSet.{u}) (e : UnitSphere (n + 2) ≃ₜ realization.obj S)
        (a : S ⟶ TopCat.toSSet.obj Y),
        b.Homotopic ((realization.map a).hom.comp ⟨e, e.continuous⟩)) :
    SingularCounitInjectivitySpec.singularRealization_piSucc_injective_at.{u} := by
  intro Y x n
  apply piSucc_injective_of_sphere_null_reflection
  intro m b hb
  obtain ⟨S, e, a, ⟨H⟩⟩ := approximate Y m b
  let f := (sSetTopAdj.counit.app Y).hom
  let c : C(UnitSphere (m + 2), realization.obj S) := ⟨e, e.continuous⟩
  let d : C(realization.obj S, UnitSphere (m + 2)) := ⟨e.symm, e.symm.continuous⟩
  have hcd : c.comp d = ContinuousMap.id _ :=
    ContinuousMap.ext e.apply_symm_apply
  obtain ⟨y, ⟨K⟩⟩ := hb
  have G := ((ContinuousMap.Homotopy.refl f).comp H).symm.trans K
  have ha : (singularEvaluation a).hom.Nullhomotopic := by
    refine ⟨y, ⟨?_⟩⟩
    have h := G.compContinuousMap d
    change ((f.comp ((realization.map a).hom.comp c)).comp d).Homotopy _ at h
    rw [← ContinuousMap.comp_assoc, ContinuousMap.comp_assoc _ c d, hcd,
      ContinuousMap.comp_id] at h
    exact h
  obtain ⟨z, ⟨L⟩⟩ := nullhomotopic_realization_of_singularEvaluation a ha
  exact ⟨z, ⟨H.trans (L.compContinuousMap c)⟩⟩

open private mem_realizationSubcomplex_iff from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- A map from a compact space factors continuously through a finite
simplicial subcomplex of its target realization. -/
theorem realization_map_factors_finite_subcomplex {P : Type v}
    [TopologicalSpace P] [CompactSpace P] {X : SSet.{u}}
    (b : C(P, realization.obj X)) :
    ∃ (A : X.Subcomplex) (_ : SSet.Finite A) (b₀ : C(P, realization.obj (A : SSet.{u}))),
      (realization.map A.ι).hom.comp b₀ = b := by
  classical
  let : P202.Cellular.CWStructure (realization.obj X) := realizationCWStructure X
  obtain ⟨B, hB, hsub⟩ :=
    P202.Topology.compactContainedInFiniteSubcomplex (Set.range b)
      (isCompact_range b.continuous)
  let J := {p : Σ n, P202.Cellular.Cell (realization.obj X) n // p.2 ∈ B.cells p.1}
  have : Finite J := hB
  let F (j : J) : X.Subcomplex :=
    SSet.Subcomplex.ofSimplex (j.val.2 : X.nonDegenerate j.val.1).val
  let A : X.Subcomplex := ⨆ j, F j
  have hA : SSet.Finite A := (SSet.finite_iSup_iff F).mpr fun _ => inferInstance
  have hb (p : P) : ∃ a : realization.obj (A : SSet.{u}), realization.map A.ι a = b p := by
    have hp : b p ∈ B.carrier := hsub (Set.mem_range_self p)
    obtain ⟨n, ⟨a, ha⟩, hp⟩ := Set.mem_iUnion₂.mp hp
    let j : J := ⟨⟨n, a⟩, ha⟩
    exact (mem_realizationSubcomplex_iff A _).mpr
      ⟨n, a, (le_iSup F j) _ (SSet.Subcomplex.mem_ofSimplex_obj _), hp⟩
  let b₀ : P → realization.obj (A : SSet.{u}) := fun p => (hb p).choose
  have hcomm : (realization.map A.ι) ∘ b₀ = b := funext fun p => (hb p).choose_spec
  have hcont : Continuous b₀ := (realizationSubcomplexClosedEmbedding A).isEmbedding.continuous_iff.mpr
    (hcomm.symm ▸ b.continuous)
  exact ⟨A, hA, ⟨b₀, hcont⟩, ContinuousMap.ext fun p => (hb p).choose_spec⟩

/-- For the counit it suffices to approximate sphere maps into finite
simplicial sets by realizations of simplicial maps. -/
theorem singularRealization_piSucc_injective_of_finite_sphere_approximation
    (approximate : ∀ (X : SSet.{u}) [X.Finite] (n : ℕ)
      (b : C(UnitSphere (n + 2), realization.obj X)),
      ∃ (S : SSet.{u}) (e : UnitSphere (n + 2) ≃ₜ realization.obj S) (a : S ⟶ X),
        b.Homotopic ((realization.map a).hom.comp ⟨e, e.continuous⟩)) :
    SingularCounitInjectivitySpec.singularRealization_piSucc_injective_at.{u} := by
  apply singularRealization_piSucc_injective_of_sphere_approximation
  intro Y n b
  obtain ⟨A, hA, b₀, hb⟩ := realization_map_factors_finite_subcomplex b
  let : SSet.Finite A := hA
  obtain ⟨S, e, a, ⟨H⟩⟩ := approximate (A : SSet.{u}) n b₀
  refine ⟨S, e, a ≫ A.ι, ⟨?_⟩⟩
  have h := (ContinuousMap.Homotopy.refl (realization.map A.ι).hom).comp H
  rw [hb, ← ContinuousMap.comp_assoc] at h
  rw [Functor.map_comp]
  exact h

/-- Realization of the singular complex preserves contractibility. -/
theorem contractibleSpace_singularRealization (Y : TopCat.{u}) [ContractibleSpace Y] :
    ContractibleSpace (realization.obj (TopCat.toSSet.obj Y)) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  let a := 𝟙 (TopCat.toSSet.obj Y)
  have ha : (singularEvaluation a).hom.Nullhomotopic := by
    obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic Y
    exact ⟨y, ⟨H.compContinuousMap (singularEvaluation a).hom⟩⟩
  have h := nullhomotopic_realization_of_singularEvaluation a ha
  rw [show realization.map a = 𝟙 _ from realization.map_id _] at h
  exact h

/-- The carrier given by the realization of the singular complex of a
standard topological simplex is contractible. -/
theorem contractibleSpace_singularSimplex (n : SimplexCategory) :
    ContractibleSpace (realization.obj (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj n))) := by
  classical
  let D := StdSimplex ℝ (Fin (n.len + 1))
  let z : D := StdSimplex.single 0
  let : ContractibleSpace D := (contractible_iff_id_nullhomotopic _).mpr <| by
    let F (p : I × D) : D := convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 z
    have hF : Continuous F := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
      have he (p : I × D) : (F p).weights =
          (1 - (p.1 : ℝ)) • p.2.weights + (p.1 : ℝ) • z.weights :=
        StdSimplex.weights_convexCombPair p.2 z _ _ _ _ _
      unfold Function.comp
      apply continuous_pi
      intro j
      simp only [he, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    exact ⟨z, ⟨⟨⟨F, hF⟩, by intro p; simp [F], by intro p; simp [F]⟩⟩⟩
  let : ContractibleSpace (SimplexCategory.toTop.{u}.obj n) :=
    (Homeomorph.ulift : ULift.{u} D ≃ₜ D).contractibleSpace
  exact contractibleSpace_singularRealization _

/-- The fat projection and two face subdivisions reduce finite-target sphere
approximation to simplicial approximation in a poset nerve. -/
private theorem finite_sphere_simplicial_approximation (X : SSet.{u}) [X.Finite] (n : ℕ)
    (b : C(UnitSphere (n + 2), realization.obj X)) :
    ∃ (S : SSet.{u}) (e : UnitSphere (n + 2) ≃ₜ realization.obj S) (a : S ⟶ X),
      b.Homotopic ((realization.map a).hom.comp ⟨e, e.continuous⟩) := by
  let Z := FatRealization.completion X
  let p : Z ⟶ X := FatRealization.projection X
  obtain ⟨bFat, hFat⟩ := FatRealization.sphere_homotopy_lift X n b
  have hZ : FaceSubdivisionSpec.HasNondegenerateFaces Z := by
    intro m k f _ a ha
    exact FatRealization.restrict_nondegenerate (m := m.len) (n := k.len) f ⟨a, ha⟩
  obtain ⟨l₀, e₀, he₀⟩ := FaceSubdivision.exists_lastVertex_homeomorph Z hZ
  let N := nerve (NondegenerateFace Z)
  have hRank := nondegenerateFace_dimension_isRank Z
  have hN : FaceSubdivisionSpec.HasNondegenerateFaces N :=
    nerve_restriction_nonDegenerate hRank
  obtain ⟨l₁, e₁, he₁⟩ := FaceSubdivision.exists_lastVertex_homeomorph N hN
  obtain ⟨P, order, hj⟩ := nerve_nondegenerateFace_iso_poset_nerve hRank
  let _ : PartialOrder P := order
  obtain ⟨j⟩ := hj
  let E := (TopCat.homeoOfIso (realization.mapIso j)).trans (e₁.trans e₀)
  let s : C(UnitSphere (n + 2), realization.obj (nerve P)) :=
    (⟨E.symm, E.symm.continuous⟩ : C(realization.obj Z, realization.obj (nerve P))).comp bFat
  obtain ⟨S, e, a, ha⟩ := PosetRealization.sphere_simplicial_approximation P n s
  have hStart : (⟨e₀, e₀.continuous⟩ : C(realization.obj N, realization.obj Z)).comp
      ((⟨e₁, e₁.continuous⟩ : C(realization.obj (nerve (NondegenerateFace N)),
        realization.obj N)).comp ((realization.map j.hom).hom.comp s)) = bFat :=
    ContinuousMap.ext fun t => E.apply_symm_apply (bFat t)
  have h := (ContinuousMap.Homotopic.refl (realization.map p).hom).comp
    (he₀.comp (he₁.comp ((ContinuousMap.Homotopic.refl (realization.map j.hom).hom).comp ha)))
  rw [hStart] at h
  refine ⟨S, e, a ≫ j.hom ≫ l₁ ≫ l₀ ≫ p, hFat.trans ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact h

/-- The actual pointed realization–singular counit induces an injection on
positive homotopy groups at every point of the singular realization. -/
theorem singularRealization_piSucc_injective_at :
    SingularCounitInjectivitySpec.singularRealization_piSucc_injective_at.{u} :=
  singularRealization_piSucc_injective_of_finite_sphere_approximation
    finite_sphere_simplicial_approximation

end KTheoryFoundations.Topology
