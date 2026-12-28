import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.OrdinaryHomologyAxioms
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SmallChainEquivalence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ExcisionMayerVietoris
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.ChainLES P202Specs.RelativeFundamentalClass.Triple
open JointTopology.Homology
namespace JointTopology.Singular
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem longOfExact {R : Type u} [CommRing R] {c : ComplexShape ℤ}
    (S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c))
    (h : DegreewiseShortExact S) : LongSequence S :=
  ⟨h, (P202.ChainLES.exactness S h).1, (P202.ChainLES.exactness S h).2,
    P202.ChainLES.module_lift S h, fun φ k => P202.ChainLES.naturality φ h k⟩

set_option maxHeartbeats 800000 in
private theorem tripleDual : JointTopology.Homology.tripleCohomology_type.{u,v,w} := by
  intro R _ M _ _ X _ A B h
  apply longOfExact
  intro q
  let S := (tripleSequence (ordinaryFunctor R R) h).map
    (HomologicalComplex.eval _ _ q)
  have hs : S.ShortExact :=
    P202.RelativeFundamentalClass.Triple.triple_degreewiseShortExact (ordinaryFunctor R R) h q
  have : Module.Free R S.X₃ :=
    P202.CohomologyExcisionMV.relative_ordinary_free R
      (P202Specs.RelativeFundamentalClass.boundaryPair X B) q
  have : Projective S.X₃ := ModuleCat.projective_of_free (Module.Free.chooseBasis R _)
  let σ := hs.splittingOfProjective
  exact P202.CohomologyPairs.dual_shortExact R M S hs ⟨σ.r, σ.f_r⟩

theorem ordinary_les_conditional : JointTopology.Homology.ordinary_les_type.{u,v,w} :=
  by
    intro R _ A _ _
    exact P202.RelativeSingularChains.ordinary_les R A

theorem reduced_les_conditional : JointTopology.Homology.reduced_les_type.{u,v,w} :=
  by
    intro R _ A _ _
    exact P202.RelativeSingularChains.reduced_les R A

theorem ordinary_endpoint_conditional : JointTopology.Homology.ordinary_endpoint_type.{u,v,w} :=
  by
    intro R _ A _ _
    exact P202.RelativeSingularChains.ordinary_endpoint R A

theorem homology_conditional : JointTopology.Homology.homology_type.{u,v,w} :=
  P202.PrismHomotopy.homology.{u,v,w}

theorem relativeHomology_conditional : JointTopology.Homology.relativeHomology_type.{u,v,w} :=
  P202.PrismHomotopy.relativeHomology.{u,v,w}

theorem relative_conditional : JointTopology.Homology.relative_type.{u,v,w} :=
  P202.PrismHomotopy.relative.{u,v,w}

theorem long_exact_conditional : JointTopology.Homology.long_exact_type.{u,v,w} :=
  by
    intro R _ A _ _
    exact P202.CohomologyPairs.long_exact R A

theorem homotopy_invariant_conditional : JointTopology.Homology.homotopy_invariant_type.{u,v,w} :=
  by
    intro R _ A _ _
    exact P202.CohomologyPairs.homotopy_invariant R A

theorem isomorphism_conditional : JointTopology.Homology.isomorphism_type.{u,v} :=
  P202.Excision.isomorphism.{u,v}

theorem naturality_conditional : JointTopology.Homology.naturality_type.{u,v} :=
  P202.Excision.naturality.{u,v}

theorem absoluteEquivalence_conditional : JointTopology.Homology.absoluteEquivalence_type.{u,v,w} :=
  P202.SmallChainEquivalence.absoluteEquivalence.{u,v,w}

theorem relativeEquivalence_conditional : JointTopology.Homology.relativeEquivalence_type.{u,v,w} :=
  P202.SmallChainEquivalence.relativeEquivalence.{u,v,w}

theorem mayerVietoris_conditional : JointTopology.Homology.mayerVietoris_type.{u,v,w} :=
  P202.MayerVietoris.mayerVietoris.{u,v,w}

theorem excision_conditional : JointTopology.Homology.excision_type.{u,v,w} :=
  P202.CohomologyExcisionMV.excision.{u,v,w}

theorem excision_naturality_conditional : JointTopology.Homology.excision_naturality_type.{u,v,w} :=
  P202.CohomologyExcisionMV.excision_naturality.{u,v,w}

theorem mayer_vietoris_conditional : JointTopology.Homology.mayer_vietoris_type.{u,v,w} :=
  P202.CohomologyExcisionMV.mayer_vietoris.{u,v,w}

theorem sphereHomology_conditional : JointTopology.Homology.sphereHomology_type.{u,v} :=
  P202.SpheresDisks.sphereHomology.{u,v}

theorem diskHomology_conditional : JointTopology.Homology.diskHomology_type.{u,v} :=
  P202.SpheresDisks.diskHomology.{u,v}

theorem chainAdditivity_conditional : JointTopology.Homology.chainAdditivity_type.{u,v,w} :=
  P202.OrdinaryHomologyAxioms.chainAdditivity.{u,v,w}

theorem ordinaryChainAdditivity_conditional : JointTopology.Homology.ordinaryChainAdditivity_type.{u,v,w} :=
  P202.OrdinaryHomologyAxioms.ordinaryChainAdditivity.{u,v,w}

theorem homologyAdditivity_conditional : JointTopology.Homology.homologyAdditivity_type.{u,v,w} :=
  P202.OrdinaryHomologyAxioms.homologyAdditivity.{u,v,w}

theorem diskContractible_conditional : JointTopology.Homology.diskContractible_type :=
  P202.SpheresDisks.disk_contractible

theorem ordinaryExcision_conditional : JointTopology.Homology.ordinaryExcision_type.{u,v} :=
  by
    intro R _ D
    exact P202.CohomologyExcisionMV.excision_chain_quasiIso R D

theorem tripleHomology_conditional : JointTopology.Homology.tripleHomology_type.{u,v,w} :=
  by
    intro R _ M _ _ X _ A B h
    exact ⟨longOfExact _ (P202.RelativeFundamentalClass.Triple.triple_degreewiseShortExact (ordinaryFunctor R M) h),
      longOfExact _ (P202.RelativeFundamentalClass.Triple.triple_degreewiseShortExact (reducedFunctor R M) h)⟩

theorem tripleCohomology_conditional : JointTopology.Homology.tripleCohomology_type.{u,v,w} :=
  tripleDual


open P202Specs.UniversalCoefficientsCohomology
open P202.UniversalCoefficientsCohomology
set_option maxHeartbeats 800000

private lemma sameClass {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (q : ℤ) (a b : Algebraic.cycles K q) :
    P202Specs.UniversalCoefficientsCohomology.cycleClass R K q a =
    P202Specs.UniversalCoefficientsCohomology.cycleClass R K q b ↔
    ∃ x, K.d ((ComplexShape.up ℤ).prev q) q x = a.val - b.val := by
  unfold P202Specs.UniversalCoefficientsCohomology.cycleClass
  rw [EquivLike.apply_eq_iff_eq]
  exact Submodule.Quotient.eq _

/-- A degreewise product of cochain complexes computes products in cohomology.
Glue primitives to detect zero and glue cocycles to realize any family. -/
private lemma productClasses {R : Type u} [CommRing R] {I : Type w}
    (C : CochainComplex (ModuleCat.{v} R) ℤ) (D : I → CochainComplex (ModuleCat.{v} R) ℤ)
    (f : ∀ i, C ⟶ D i)
    (hf : ∀ q, Function.Bijective (fun x : C.X q => fun i => (f i).f q x))
    (q : ℤ) :
    Function.Bijective (fun x : C.homology q => fun i => homologyMap (f i) q x) := by
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := cycleClass_surjective R C q x
    obtain ⟨b,rfl⟩ := cycleClass_surjective R C q y
    have he (i : I) := congrFun e i
    simp only [cycleClass_map, sameClass] at he
    choose z hz using he
    obtain ⟨c,hc⟩ := (hf _).2 z
    apply (sameClass C q a b).mpr
    refine ⟨c, (hf q).1 ?_⟩
    funext i
    have hc' := congrFun hc i
    dsimp only at hc'
    dsimp only
    rw [← ModuleCat.comp_apply, ← (f i).comm, ModuleCat.comp_apply, hc',
      map_sub]
    exact hz i
  · intro y
    choose a ha using fun i => cycleClass_surjective R (D i) q (y i)
    obtain ⟨b,hb⟩ := (hf q).2 (fun i => (a i).val)
    have h : C.d q ((ComplexShape.up ℤ).next q) b = 0 := by
      apply (hf _).1
      funext i
      have hb' := congrFun hb i
      dsimp only at hb'
      dsimp only
      rw [← ModuleCat.comp_apply, ← (f i).comm, ModuleCat.comp_apply, hb',
        map_zero]
      exact (a i).property
    refine ⟨P202Specs.UniversalCoefficientsCohomology.cycleClass R C q ⟨b,h⟩, ?_⟩
    funext i
    dsimp only
    rw [cycleClass_map, ← ha i]
    congr 1
    exact Subtype.ext (congrFun hb i)

open P202.OrdinaryHomologyAxioms

private lemma restrictCochain (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (a : (ordinaryCochains R M Y).X (n : ℤ)) (c : Chains R X n) :
    ordinaryCochainsEquiv R M X n (((ordinaryCochainFunctor R M).map f.op).f (n : ℤ) a) c =
    ordinaryCochainsEquiv R M Y n a (((chainMap R R f).f n).hom c) := by
  change (ordinaryComplex R R Y).X (n : ℤ) →ₗ[R] M at a
  exact congrArg a (congrArg (fun ff => ff c) (P202.CupProduct.ordinary_chainMap_degree R f n))

private lemma productCochains (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] {I : Type w} (X : I → TopCat.{w}) (q : ℤ) :
    Function.Bijective (fun a : (ordinaryCochains R M (TopCat.of (Σ i, X i))).X q =>
      fun i => ((ordinaryCochainFunctor R M).map (TopCat.sigmaι X i).op).f q a) := by
  by_cases h : 0 ≤ q
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
    let Y := TopCat.of (Σ i, X i)
    constructor
    · intro a b hab
      apply (ordinaryCochainsEquiv R M Y n).injective
      apply Finsupp.lhom_ext
      intro s m
      obtain ⟨⟨i,t⟩,rfl⟩ := (simplexSigmaEquiv X n).symm.surjective s
      have e := congrArg (fun z => ordinaryCochainsEquiv R M (X i) n z (Finsupp.single t m))
        (congrFun hab i)
      dsimp only at e
      rw [restrictCochain, restrictCochain, P202.SingularChains.chainMap_single,
        ← simplexSigmaEquiv_symm X] at e
      exact e
    · intro a
      let g : Chains R Y n →ₗ[R] M :=
        (Finsupp.lsum R (fun s : Σ i, Simplex (X i) n =>
          (ordinaryCochainsEquiv R M (X s.1) n (a s.1)).comp (Finsupp.lsingle s.2))).comp
            (Finsupp.lmapDomain R R (simplexSigmaEquiv X n))
      refine ⟨(ordinaryCochainsEquiv R M Y n).symm g, ?_⟩
      funext i
      apply (ordinaryCochainsEquiv R M (X i) n).injective
      apply Finsupp.lhom_ext
      intro t m
      dsimp only
      rw [restrictCochain, P202.SingularChains.chainMap_single, ← simplexSigmaEquiv_symm X,
        LinearEquiv.apply_symm_apply]
      change (Finsupp.lsum R _) (Finsupp.mapDomain (simplexSigmaEquiv X n)
        (Finsupp.single ((simplexSigmaEquiv X n).symm ⟨i,t⟩) m)) = _
      rw [Finsupp.mapDomain_single, Equiv.apply_symm_apply, Finsupp.lsum_single]
      rfl
  · have hs (Y : TopCat.{w}) := ModuleCat.subsingleton_of_isZero
      (((P202.CohomologyPairs.negative R M).1 Y q (by omega)).1)
    exact ⟨fun a b _ => (hs _).elim a b, fun a => ⟨0, funext fun i => (hs (X i)).elim _ _⟩⟩

theorem cohomologyProduct_conditional : JointTopology.Homology.cohomologyProduct_type.{u,v,w} := by
  intro R _ M _ _ I X q
  exact productClasses (ordinaryCochains R M (TopCat.of (Σ i, X i)))
    (fun i => ordinaryCochains R M (X i))
    (fun i => (ordinaryCochainFunctor R M).map (TopCat.sigmaι X i).op)
    (productCochains R M X) q

end JointTopology.Singular

universe v8_closure_5a66fbcc783de775_u0 v8_closure_5a66fbcc783de775_u1 v8_closure_5a66fbcc783de775_u2
theorem _root_.«JointTopology».«Singular».«absoluteEquivalence» : _root_.«JointTopology».«Homology».«absoluteEquivalence_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«absoluteEquivalence_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«chainAdditivity» : _root_.«JointTopology».«Homology».«chainAdditivity_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«chainAdditivity_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«cohomologyProduct» : _root_.«JointTopology».«Homology».«cohomologyProduct_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«cohomologyProduct_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«diskContractible» : _root_.«JointTopology».«Homology».«diskContractible_type» :=
  @_root_.«JointTopology».«Singular».«diskContractible_conditional»
theorem _root_.«JointTopology».«Singular».«diskHomology» : _root_.«JointTopology».«Homology».«diskHomology_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1} :=
  @_root_.«JointTopology».«Singular».«diskHomology_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1}
theorem _root_.«JointTopology».«Singular».«excision» : _root_.«JointTopology».«Homology».«excision_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«excision_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«excision_naturality» : _root_.«JointTopology».«Homology».«excision_naturality_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«excision_naturality_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«homology» : _root_.«JointTopology».«Homology».«homology_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«homology_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«homologyAdditivity» : _root_.«JointTopology».«Homology».«homologyAdditivity_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«homologyAdditivity_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«homotopy_invariant» : _root_.«JointTopology».«Homology».«homotopy_invariant_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«homotopy_invariant_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«isomorphism» : _root_.«JointTopology».«Homology».«isomorphism_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1} :=
  @_root_.«JointTopology».«Singular».«isomorphism_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1}
theorem _root_.«JointTopology».«Singular».«long_exact» : _root_.«JointTopology».«Homology».«long_exact_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«long_exact_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«mayerVietoris» : _root_.«JointTopology».«Homology».«mayerVietoris_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«mayerVietoris_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«mayer_vietoris» : _root_.«JointTopology».«Homology».«mayer_vietoris_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«mayer_vietoris_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«naturality» : _root_.«JointTopology».«Homology».«naturality_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1} :=
  @_root_.«JointTopology».«Singular».«naturality_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1}
theorem _root_.«JointTopology».«Singular».«ordinaryChainAdditivity» : _root_.«JointTopology».«Homology».«ordinaryChainAdditivity_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«ordinaryChainAdditivity_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«ordinaryExcision» : _root_.«JointTopology».«Homology».«ordinaryExcision_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1} :=
  @_root_.«JointTopology».«Singular».«ordinaryExcision_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1}
theorem _root_.«JointTopology».«Singular».«ordinary_endpoint» : _root_.«JointTopology».«Homology».«ordinary_endpoint_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«ordinary_endpoint_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«ordinary_les» : _root_.«JointTopology».«Homology».«ordinary_les_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«ordinary_les_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«reduced_les» : _root_.«JointTopology».«Homology».«reduced_les_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«reduced_les_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«relative» : _root_.«JointTopology».«Homology».«relative_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«relative_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«relativeEquivalence» : _root_.«JointTopology».«Homology».«relativeEquivalence_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«relativeEquivalence_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«relativeHomology» : _root_.«JointTopology».«Homology».«relativeHomology_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«relativeHomology_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«sphereHomology» : _root_.«JointTopology».«Homology».«sphereHomology_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1} :=
  @_root_.«JointTopology».«Singular».«sphereHomology_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1}
theorem _root_.«JointTopology».«Singular».«tripleCohomology» : _root_.«JointTopology».«Homology».«tripleCohomology_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«tripleCohomology_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
theorem _root_.«JointTopology».«Singular».«tripleHomology» : _root_.«JointTopology».«Homology».«tripleHomology_type».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2} :=
  @_root_.«JointTopology».«Singular».«tripleHomology_conditional».{v8_closure_5a66fbcc783de775_u0, v8_closure_5a66fbcc783de775_u1, v8_closure_5a66fbcc783de775_u2}
