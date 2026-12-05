import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.InfiniteRankExample
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.CohomologyCrossProduct
noncomputable section

open CategoryTheory Limits
open scoped TensorProduct BigOperators Simplicial
open P202Specs.SingularChains P202Specs.CohomologyPairs P202Specs.RelativeSingularChains
open P202Specs.CupProduct P202Specs.RelativeCupProduct P202Specs.AlexanderWhitney
open P202.CupProduct
open Top03Specs.InfiniteRankExample

namespace Top03.Products

universe u v

private def pointSimplexEquiv (D : TopCat.{v}) : D ≃ Simplex D 0 where
  toFun := pointSimplex
  invFun s := simplexEquiv D 0 s (Convexity.StdSimplex.single 0)
  left_inv x := by simp [pointSimplex]
  right_inv s := by
    apply (simplexEquiv D 0).injective
    change simplexEquiv D 0 ((simplexEquiv D 0).symm (ContinuousMap.const _
      (simplexEquiv D 0 s (Convexity.StdSimplex.single 0)))) = _
    rw [Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro x
    change simplexEquiv D 0 s (Convexity.StdSimplex.single 0) = simplexEquiv D 0 s x
    rw [Subsingleton.elim (Convexity.StdSimplex.single 0) x]

private theorem discreteBoundaryZero (k : Type u) [Field k] (D : TopCat.{v})
    [DiscreteTopology D] : boundary k k D 0 = 0 := by
  apply Finsupp.lhom_ext
  intro s r
  have hfaces : face 0 s = face 1 s := by
    apply (simplexEquiv D 0).injective
    rw [P202.SingularChains.simplexEquiv_face, P202.SingularChains.simplexEquiv_face]
    ext x
    exact PreconnectedSpace.constant inferInstance (simplexEquiv D 1 s).continuous
  change boundary k k D 0 (Finsupp.single s r) = 0
  refine (P202.SingularChains.boundary_single k k D 0 s r).trans ?_
  rw [Fin.sum_univ_two, hfaces]
  simp
  rfl

/-- Evaluation of ordinary zero-dimensional cohomology on a discrete space. -/
theorem discreteDegreeZero_conditional : discreteDegreeZero_type.{u,v} := by
  intro k _ D _
  let proj := classMap k D 0
  have hinj : Function.Injective proj := by
    apply (injective_iff_map_eq_zero proj).2
    intro a ha
    exact (homologyπ_eq_zero_iff_zero k D a).mp ha
  let classEquiv := LinearEquiv.ofBijective proj ⟨hinj, classMap_surjective k D 0⟩
  let value := cocycleValueLinear k D 0
  have hsurj : Function.Surjective value := by
    intro a
    have ha : delta k D 0 a = 0 := by
      apply LinearMap.ext
      intro c
      change a (boundary k k D 0 c) = 0
      have hc : boundary k k D 0 c = 0 :=
        LinearMap.congr_fun (discreteBoundaryZero k D) c
      exact (congrArg (fun z : Chains k D 0 => a z) hc).trans a.map_zero
    exact ⟨cycleOfCochain k D 0 a ha, cocycleValue_cycleOfCochain k D 0 a ha⟩
  let valueEquiv := LinearEquiv.ofBijective value ⟨cocycleValue_injective k D 0, hsurj⟩
  let evaluate : Cochain k D 0 ≃ₗ[k] (D → k) :=
    (Finsupp.llift k k k (Simplex D 0)).symm.trans
      (LinearEquiv.funCongrLeft k k (pointSimplexEquiv D))
  refine ⟨classEquiv.symm.trans (valueEquiv.trans evaluate), ?_⟩
  intro a x
  change evaluate (value (classEquiv.symm (classEquiv a))) x = _
  rw [LinearEquiv.symm_apply_apply]
  change (Finsupp.llift k k k (Simplex D 0)).symm (value a) (pointSimplex x) = _
  exact Finsupp.llift_symm_apply k k k (Simplex D 0) (value a) (pointSimplex x)


set_option backward.isDefEq.respectTransparency false in
private theorem forget_bijective_of_empty (k : Type u) [Field k] (P : Pair.{v})
    (hP : P.subspace = ∅) (n : ℕ) : Function.Bijective (forget k P n) := by
  have : IsEmpty P.sub :=
    ⟨fun x => Set.notMem_empty x.val ((le_of_eq hP) x.property)⟩
  have h : inclusion (ordinaryFunctor k k) P = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (P202.SingularDegreeZero.emptyOrdinaryX k k P.sub i).eq_of_src _ _
  have hproj : IsIso (projection (ordinaryFunctor k k) P) := cokernel.π_of_zero h
  let φ := projection (ordinaryFunctor k k) P
  have : IsIso φ := hproj
  let e := (dualComplexFunctor k k (ComplexShape.down ℤ)).mapIso (asIso φ).op
  have : IsIso (relativeToAbsolute k k P) := e.isIso_hom
  exact (ConcreteCategory.isIso_iff_bijective
    (HomologicalComplex.homologyMap (relativeToAbsolute k k P) (n : ℤ))).mp inferInstance

private theorem pullback_point (k : Type u) [Field k] {X Y : TopCat.{v}} (f : X ⟶ Y)
    (a : Cochain k Y 0) (x : X) :
    pullback k f 0 a (Finsupp.single (pointSimplex x) 1) =
      a (Finsupp.single (pointSimplex (f x)) 1) := by
  have hf : postSimplex f 0 (pointSimplex x) = pointSimplex (f x) := rfl
  change a (Finsupp.mapDomain (postSimplex f 0) (Finsupp.single (pointSimplex x) 1)) = _
  rw [Finsupp.mapDomain_single, hf]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryCross_point (k : Type u) [Field k] {X Y : TopCat.{v}}
    {eX : H k X 0 ≃ₗ[k] (X → k)} {eY : H k Y 0 ≃ₗ[k] (Y → k)}
    {eXY : H k (productSpace X Y) 0 ≃ₗ[k] (X × Y → k)}
    (hX : IsPointEvaluation k X eX) (hY : IsPointEvaluation k Y eY)
    (hXY : IsPointEvaluation k (productSpace X Y) eXY)
    (ring : CohomologyRing k (productSpace X Y))
    (a : H k X 0) (b : H k Y 0) (x : X) (y : Y) :
    eXY (ring.product 0 0 (hPullback k (firstProjection X Y) 0 a)
      (hPullback k (secondProjection X Y) 0 b)) (x,y) = eX a x * eY b y := by
  obtain ⟨a, rfl⟩ := classMap_surjective k X 0 a
  obtain ⟨b, rfl⟩ := classMap_surjective k Y 0 b
  let a' := HomologicalComplex.cyclesMap
    ((ordinaryCochainFunctor k k).map (firstProjection X Y).op) (↑(0 : ℕ) : ℤ) a
  let b' := HomologicalComplex.cyclesMap
    ((ordinaryCochainFunctor k k).map (secondProjection X Y).op) (↑(0 : ℕ) : ℤ) b
  have ha := hPullback_homologyπ k (firstProjection X Y) 0 a
  have hb := hPullback_homologyπ k (secondProjection X Y) 0 b
  obtain ⟨c, hc, hclass⟩ := ring.represents 0 0 a' b'
  change eXY (ring.product 0 0
    (hPullback k (firstProjection X Y) 0 ((ordinaryCochains k k X).homologyπ ((0 : ℕ) : ℤ) a))
    (hPullback k (secondProjection X Y) 0 ((ordinaryCochains k k Y).homologyπ ((0 : ℕ) : ℤ) b))) (x,y) =
      eX ((ordinaryCochains k k X).homologyπ ((0 : ℕ) : ℤ) a) x *
        eY ((ordinaryCochains k k Y).homologyπ ((0 : ℕ) : ℤ) b) y
  rw [ha, hb]
  change eXY (ring.product 0 0
    ((ordinaryCochains k k (productSpace X Y)).homologyπ ((0 : ℕ) : ℤ) a')
    ((ordinaryCochains k k (productSpace X Y)).homologyπ ((0 : ℕ) : ℤ) b')) (x,y) = _
  have hprod : ring.product 0 0
      ((ordinaryCochains k k (productSpace X Y)).homologyπ ((0 : ℕ) : ℤ) a')
      ((ordinaryCochains k k (productSpace X Y)).homologyπ ((0 : ℕ) : ℤ) b') =
        (ordinaryCochains k k (productSpace X Y)).homologyπ 0 c := hclass
  have hc₀ : cocycleValue k (productSpace X Y) 0 c =
      cup k (productSpace X Y) 0 0 (cocycleValue k (productSpace X Y) 0 a')
        (cocycleValue k (productSpace X Y) 0 b') := hc
  rw [hprod]
  calc
    _ = cocycleValue k (productSpace X Y) 0 c (Finsupp.single (pointSimplex (x,y)) 1) :=
      hXY c (x,y)
    _ = _ := by
      rw [hc₀, cup_single, one_mul, P202.AlexanderWhitney.interval_self]
      rw [show eX ((ordinaryCochains k k X).homologyπ ((0 : ℕ) : ℤ) a) x = _ from hX a x,
        show eY ((ordinaryCochains k k Y).homologyπ ((0 : ℕ) : ℤ) b) y = _ from hY b y]
      simp only [a', b', cocycleValue_pullback, pullback_point]
      rfl

/-- The diagonal function gives the missing degree-zero cohomology class. -/
theorem infiniteRankExample_conditional
    (absolute : Top03Specs.CohomologyCrossProduct.absolute_type.{u,0}) :
    infiniteRankExample_type.{u} := by
  classical
  intro k _
  have : DiscreteTopology natPair.space := inferInstanceAs (DiscreteTopology ℕ)
  have : DiscreteTopology natProduct.space := inferInstanceAs (DiscreteTopology (ℕ × ℕ))
  obtain ⟨e, he⟩ := discreteDegreeZero_conditional k natPair.space
  obtain ⟨e₂, he₂⟩ := discreteDegreeZero_conditional k natProduct.space
  change H k natPair.space 0 ≃ₗ[k] (ℕ → k) at e
  change H k natProduct.space 0 ≃ₗ[k] (ℕ × ℕ → k) at e₂
  obtain ⟨ordinaryRing⟩ := P202.CupProduct.cohomologyRing.{u,0} k
  let ring := ordinaryRing.ring natProduct.space
  let F : _ →ₗ[k] (ℕ × ℕ → k) := e₂.toLinearMap ∘ₗ forget k natProduct.unionPair 0 ∘ₗ crossProduct k
  have htmul (a b : HR k natPair 0) (i j : ℕ) :
      F (a ⊗ₜ[k] b) (i,j) = e (forget k natPair 0 a) i * e (forget k natPair 0 b) j := by
    change e₂ (forget k natProduct.unionPair (0+0) (crossProduct k (a ⊗ₜ[k] b))) (i,j) = _
    have h := absolute k natPair natPair isOpen_empty isOpen_empty 0 0 a b ring
    change forget k natProduct.unionPair (0+0) (crossProduct k (a ⊗ₜ[k] b)) = _ at h
    rw [h]
    exact ordinaryCross_point k he he he₂ ring _ _ i j
  have hsum (m : ℕ) (a b : Fin m → HR k natPair 0) (i j : ℕ) :
      F (∑ l, a l ⊗ₜ[k] b l) (i,j) =
        ∑ l, e (forget k natPair 0 (a l)) i * e (forget k natPair 0 (b l)) j := by
    rw [map_sum]
    simp only [Finset.sum_apply, htmul]
  have hrow (m : ℕ) (a b : Fin m → HR k natPair 0) (i : ℕ) :
      (fun j => F (∑ l, a l ⊗ₜ[k] b l) (i,j)) ∈
        Submodule.span k (Set.range fun l => e (forget k natPair 0 (b l))) := by
    have h : (fun j => F (∑ l, a l ⊗ₜ[k] b l) (i,j)) =
        ∑ l, (e (forget k natPair 0 (a l)) i) • e (forget k natPair 0 (b l)) := by
      funext j
      rw [hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hind : LinearIndependent k (fun i (j : ℕ) => diagonal k (i,j)) := by
    apply linearIndependent_iff'.2
    intro s g hg i hi
    have h := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, diagonal] at h
    simpa [Finset.sum_ite_eq', hi, eq_comm] using h
  have hPair := forget_bijective_of_empty k natPair rfl 0
  have hUnion := forget_bijective_of_empty k natProduct.unionPair (by
    change Prod.fst ⁻¹' (∅ : Set ℕ) ∪ Prod.snd ⁻¹' (∅ : Set ℕ) = _
    simp
    rfl) 0
  obtain ⟨c, hc⟩ := hUnion.2 (e₂.symm (diagonal k))
  have hdiag : e₂ (forget k natProduct.unionPair 0 c) = diagonal k := by
    rw [hc, LinearEquiv.apply_symm_apply]
  have hout : c ∉ Set.range (crossProduct k) := by
    rintro ⟨t, ht⟩
    obtain ⟨m, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
    let B := fun l : Fin m => e (forget k natPair 0 (b l))
    have hspan : Set.range (fun i (j : ℕ) => diagonal k (i,j)) ⊆
        Submodule.span k (Set.range B) := by
      rintro _ ⟨i, rfl⟩
      have h := hrow m a b i
      change (fun j => e₂ (forget k natProduct.unionPair 0
        (crossProduct k (∑ l, a l ⊗ₜ[k] b l))) (i,j)) ∈ _ at h
      rw [ht, hdiag] at h
      exact h
    have : Finite ℕ := hind.finite_of_le_span_finite _ (Set.range B) hspan
    exact not_finite ℕ
  exact ⟨e, e₂, he, he₂, hPair, hUnion, fun m a b => ⟨hsum m a b, hrow m a b⟩,
    hind, ⟨c, hdiag, hout⟩, fun h => hout (h c)⟩

end Top03.Products

universe v8_closure_e426d1491d6302e4_u0 v8_closure_e426d1491d6302e4_u1
theorem _root_.«Top03».«Products».«discreteDegreeZero» : _root_.«Top03Specs».«InfiniteRankExample».«discreteDegreeZero_type».{v8_closure_e426d1491d6302e4_u0, v8_closure_e426d1491d6302e4_u1} :=
  @_root_.«Top03».«Products».«discreteDegreeZero_conditional».{v8_closure_e426d1491d6302e4_u0, v8_closure_e426d1491d6302e4_u1}
theorem _root_.«Top03».«Products».«infiniteRankExample» : _root_.«Top03Specs».«InfiniteRankExample».«infiniteRankExample_type».{v8_closure_e426d1491d6302e4_u0} :=
  @_root_.«Top03».«Products».«infiniteRankExample_conditional».{v8_closure_e426d1491d6302e4_u0} (@_root_.«Top03».«Products».«cohomologyCrossProduct_absolute».{v8_closure_e426d1491d6302e4_u0, 0})
