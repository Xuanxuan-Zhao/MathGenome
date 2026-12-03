import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.PontryaginHomologyProducts
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial TensorProduct DirectSum Topology

universe u

namespace KTheoryFoundations.PontryaginHomology

open ReducedBarSpec PontryaginHomologySpec
open P202Specs.SingularChains (complex chainMap Simplex Chains)
open P202Specs.EilenbergZilber (ordinaryHomologyIso)
open P202Specs.AlexanderWhitney (productSpace productMap)
open HomologicalComplex
open TopologyModelSpec (kification)

set_option backward.isDefEq.respectTransparency false

/-- Every singular simplex is a compact Hausdorff test map, so forgetting
the compactly generated topology is an isomorphism on singular sets. -/
theorem kifyForget_singularIso (X : TopCat.{u}) :
    IsIso (TopCat.toSSet.map (kifyForget.app X)) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro n
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  constructor
  · intro a b h
    apply ((TopologyModelSpec.kification X).toSSetObjEquiv n).injective
    ext t
    exact congrArg (fun c ↦ X.toSSetObjEquiv n c t) h
  · intro a
    let T := Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))
    let : T2Space T := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    let K : CompHaus.{u} := CompHaus.of (ULift.{u} T)
    let g : C(K, X) := ⟨fun t ↦ X.toSSetObjEquiv n a t.down,
      (X.toSSetObjEquiv n a).continuous.comp continuous_uliftDown⟩
    let b : C(T, TopologyModelSpec.kification X) :=
      ⟨X.toSSetObjEquiv n a, (continuous_test g).comp continuous_uliftUp⟩
    refine ⟨((TopologyModelSpec.kification X).toSSetObjEquiv n).symm b, ?_⟩
    apply (X.toSSetObjEquiv n).injective
    ext t
    change ((TopologyModelSpec.kification X).toSSetObjEquiv n
      (((TopologyModelSpec.kification X).toSSetObjEquiv n).symm b)) t =
      X.toSSetObjEquiv n a t
    rw [Equiv.apply_symm_apply]
    rfl

theorem kifyForget_homologyIso (X : TopCat.{u}) (n : ℤ) :
    IsIso ((TopologyModelSpec.integralHomology n).map (kifyForget.app X)) := by
  have := kifyForget_singularIso X
  dsimp [TopologyModelSpec.integralHomology, P202Specs.SingularChains.homologyFunctor,
    P202Specs.SingularChains.ordinaryFunctor, P202Specs.SingularChains.chainFunctor]
  infer_instance

private def binaryPowerIso (A : TopCat.{u}) :
    DerivedBarSegalComparisonSpec.topologicalPower A 2 ≅
      TopologyModelSpec.kification (productSpace A A) :=
  kifyFunctor.mapIso (TopCat.isoOfHomeo (Homeomorph.piFinTwo (fun _ : Fin 2 ↦ A)))

/-- The first leg of the binary span is invertible on the actual singular
homology groups, including for the ordinary product used by the shuffle. -/
theorem productInputHomologyIso : PontryaginHomologySpec.productInputHomologyIso.{u} := by
  intro X hX n
  let A := monoidSpace X
  let E := binaryPowerIso A
  let g := segalMap X 2
  let f := SSet.toTop.map g
  obtain ⟨s, ⟨hs⟩, ⟨hf⟩⟩ :=
    KTheoryFoundations.Topology.realizationWhitehead f.hom (hX 2)
  have h₀ : IsIso (Hmap f n) :=
    (P202.PrismHomotopy.homologyIso ℤ ℤ f (TopCat.ofHom s) hs hf (n : ℤ)).1
  have hnat : kifyFunctor.map f ≫ kifyForget.app _ = kifyForget.app _ ≫ f := by
    simpa only [Functor.id_map] using kifyForget.naturality f
  have h₁ : IsIso (Hmap (kifyFunctor.map f) n) := by
    have hX := kifyForget_homologyIso (SSet.toTop.obj (X.rows.obj (op ⦋2⦌))) (n : ℤ)
    have hY := kifyForget_homologyIso (SSet.toTop.obj (segalTarget X 2)) (n : ℤ)
    have hh : IsIso (Hmap (kifyFunctor.map f ≫ kifyForget.app _) n) := by
      rw [hnat]
      change IsIso ((TopologyModelSpec.integralHomology (n : ℤ)).map (_ ≫ f))
      rw [Functor.map_comp]
      infer_instance
    change IsIso ((TopologyModelSpec.integralHomology (n : ℤ)).map _) at hh
    rw [Functor.map_comp] at hh
    exact IsIso.of_isIso_comp_right (Hmap (kifyFunctor.map f) n) (Hmap (kifyForget.app _) n)
  have h₂ := KTheoryFoundations.Topology.realizedBarPowerComparison_isIso X 2
  have h₃ := kifyForget_homologyIso (productSpace A A) (n : ℤ)
  have he : productInput X = kifyFunctor.map f ≫ realizedBarPowerComparison X 2 ≫
      E.hom ≫ kifyForget.app (productSpace A A) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    let K := DerivedBarSegalComparisonSpec.kRealization
    let π (i : Fin 2) := DerivedBarSegalComparisonSpec.powerProjection (X.rows.obj (op ⦋1⦌)) i
    change (K.map (X.rows.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op) x,
      K.map (X.rows.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op) x) =
      (K.map (π 0) (K.map g x), K.map (π 1) (K.map g x))
    have hpr (i : Fin 2) : g ≫ π i = X.rows.map (SimplexCategory.mkOfSucc i).op := rfl
    have h (i : Fin 2) :=
      congrArg (fun a : K.obj (X.rows.obj (op ⦋2⦌)) ⟶ K.obj (X.rows.obj (op ⦋1⦌)) ↦ a x)
        ((K.map_comp g (π i)).symm.trans (K.congr_map (hpr i)))
    exact Prod.ext (h 0).symm (h 1).symm
  rw [he]
  change IsIso ((TopologyModelSpec.integralHomology (n : ℤ)).map (_ ≫ _ ≫ _ ≫ _))
  simp only [Functor.map_comp]
  infer_instance

private theorem ordinaryIso_map {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (a : H X n) :
    (ordinaryHomologyIso ℤ Y n).hom (Hmap f n a) =
      homologyMap (chainMap ℤ ℤ f) n ((ordinaryHomologyIso ℤ X n).hom a) :=
  congrArg (fun h ↦ h a) (P202.EilenbergZilber.ordinaryHomologyIso_natural ℤ f n)

private theorem ordinaryIso_apply_inv (X : TopCat.{u}) (n : ℕ) (a : (complex ℤ ℤ X).homology n) :
    (ordinaryHomologyIso ℤ X n).hom ((ordinaryHomologyIso ℤ X n).inv a) = a :=
  (ordinaryHomologyIso ℤ X n).toLinearEquiv.apply_symm_apply a

/-- Naturality of the integral external product in the ordinary
integer-indexed homology model. -/
theorem cross_naturality {X X' Y Y' : TopCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y') (p q : ℕ)
    (a : H X p) (b : H Y q) :
    Hmap (productMap f g) (p + q) (cross p q a b) =
      cross p q (Hmap f p a) (Hmap g q b) := by
  apply (ordinaryHomologyIso ℤ (productSpace X' Y') (p + q)).toLinearEquiv.injective
  change (ordinaryHomologyIso ℤ (productSpace X' Y') (p + q)).hom _ =
    (ordinaryHomologyIso ℤ (productSpace X' Y') (p + q)).hom _
  rw [ordinaryIso_map]
  simp only [cross, ordinaryIso_apply_inv, ordinaryIso_map]
  have h := (P202.EilenbergZilber.externalProductData ℤ).naturality f g p q
  exact DFunLike.congr_fun h
    ((ordinaryHomologyIso ℤ X p).hom a ⊗ₜ[ℤ] (ordinaryHomologyIso ℤ Y q).hom b)

private def pointSimplex (X : TopCat.{u}) (x : X) : Simplex X 0 :=
  (X.toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ x)

private def pointCycles (X : TopCat.{u}) (x : X) : (complex ℤ ℤ X).cycles 0 :=
  let C := complex ℤ ℤ X
  (C.iCyclesIso 0 0 ChainComplex.next_nat_zero (C.shape 0 0 (by simp))).inv
    (Finsupp.single (pointSimplex X x) 1)

private theorem pointCycles_i (X : TopCat.{u}) (x : X) :
    (complex ℤ ℤ X).iCycles 0 (pointCycles X x) = Finsupp.single (pointSimplex X x) 1 := by
  let C := complex ℤ ℤ X
  let e := C.iCyclesIso 0 0 ChainComplex.next_nat_zero (C.shape 0 0 (by simp))
  exact e.toLinearEquiv.apply_symm_apply _

/-- The singular degree-zero class of a point is carried to the class of
its image by the actual homology map. -/
theorem pointClass_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    Hmap f 0 (pointClass X x) = pointClass Y (f x) := by
  let φ := chainMap ℤ ℤ f
  have hs : (TopCat.toSSet.map f).app (op ⦋0⦌) (pointSimplex X x) = pointSimplex Y (f x) := by
    apply (Y.toSSetObjEquiv (op ⦋0⦌)).injective
    ext t
    rfl
  have hz : cyclesMap φ 0 (pointCycles X x) = pointCycles Y (f x) := by
    let C := complex ℤ ℤ Y
    let e := C.iCyclesIso 0 0 ChainComplex.next_nat_zero (C.shape 0 0 (by simp))
    apply e.toLinearEquiv.injective
    change C.iCycles 0 (cyclesMap φ 0 (pointCycles X x)) = C.iCycles 0 (pointCycles Y (f x))
    have h := congrArg (fun g ↦ g (pointCycles X x)) (cyclesMap_i φ 0)
    change C.iCycles 0 (cyclesMap φ 0 (pointCycles X x)) =
      φ.f 0 ((complex ℤ ℤ X).iCycles 0 (pointCycles X x)) at h
    rw [h, pointCycles_i, pointCycles_i]
    change Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map f).app (op ⦋0⦌))
      (Finsupp.single (pointSimplex X x) 1) = _
    simp [hs]
  apply (ordinaryHomologyIso ℤ Y 0).toLinearEquiv.injective
  change (ordinaryHomologyIso ℤ Y 0).hom (Hmap f 0 (pointClass X x)) =
    (ordinaryHomologyIso ℤ Y 0).hom (pointClass Y (f x))
  rw [ordinaryIso_map]
  have hX : pointClass X x = (ordinaryHomologyIso ℤ X 0).inv
      ((complex ℤ ℤ X).homologyπ 0 (pointCycles X x)) := rfl
  have hY : pointClass Y (f x) = (ordinaryHomologyIso ℤ Y 0).inv
      ((complex ℤ ℤ Y).homologyπ 0 (pointCycles Y (f x))) := rfl
  rw [hX, hY, ordinaryIso_apply_inv, ordinaryIso_apply_inv]
  exact (congrArg (fun g ↦ g (pointCycles X x)) (homologyπ_naturality φ 0)).trans
    (congrArg ((complex ℤ ℤ Y).homologyπ 0) hz)

/-- Crossing with a degree-zero point on the right is the inclusion
of the corresponding slice, in every degree. -/
theorem cross_pointRight {X Y : TopCat.{u}} (n : ℕ) (a : H X n) (y : Y) :
    cross n 0 a (pointClass Y y) =
      Hmap (TopCat.ofHom ⟨fun x ↦ (x, y), continuous_id.prodMk continuous_const⟩ :
        X ⟶ productSpace X Y) n a := by
  let f := P202.ShuffleBoundary.insertRight (X := X) (pointSimplex Y y)
  change cross n 0 a (pointClass Y y) = Hmap f n a
  let C := complex ℤ ℤ X
  let D := complex ℤ ℤ (productSpace X Y)
  let G := P202.EilenbergZilber.externalProductData.{0,u} ℤ
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance
    ((ordinaryHomologyIso ℤ X n).hom a)
  obtain ⟨w, hw, hG⟩ := G.represents X Y n 0 z (pointCycles Y y)
  change D.iCycles n w =
    P202Specs.ShuffleModel.shuffleComponent ℤ X Y n 0
      (C.iCycles n z ⊗ₜ[ℤ] (complex ℤ ℤ Y).iCycles 0 (pointCycles Y y)) at hw
  change G.map X Y n 0 (C.homologyπ n z ⊗ₜ[ℤ]
    (complex ℤ ℤ Y).homologyπ 0 (pointCycles Y y)) = D.homologyπ n w at hG
  have he : D.iCycles n w = (chainMap ℤ ℤ f).f n (C.iCycles n z) := by
    rw [hw, pointCycles_i]
    exact DFunLike.congr_fun
      (P202.ShuffleBoundary.component_zero_right_map ℤ (pointSimplex Y y) n) (C.iCycles n z)
  have hw' : w = cyclesMap (chainMap ℤ ℤ f) n z :=
    ((ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance) <|
      he.trans (congrArg (fun p ↦ p z) (cyclesMap_i (chainMap ℤ ℤ f) n)).symm
  apply (ordinaryHomologyIso ℤ (productSpace X Y) n).toLinearEquiv.injective
  change (ordinaryHomologyIso ℤ (productSpace X Y) n).hom (cross n 0 a (pointClass Y y)) =
    (ordinaryHomologyIso ℤ (productSpace X Y) n).hom (Hmap f n a)
  rw [ordinaryIso_map, ← hz]
  change (ordinaryHomologyIso ℤ (productSpace X Y) n).hom
    ((ordinaryHomologyIso ℤ (productSpace X Y) n).inv
      (G.map X Y n 0
        ((ordinaryHomologyIso ℤ X n).hom a ⊗ₜ[ℤ]
          (ordinaryHomologyIso ℤ Y 0).hom (pointClass Y y)))) = _
  rw [ordinaryIso_apply_inv, ← hz]
  have hf : (ordinaryHomologyIso ℤ Y 0).hom (pointClass Y y) =
      (complex ℤ ℤ Y).homologyπ 0 (pointCycles Y y) :=
    ordinaryIso_apply_inv Y 0 _
  rw [hf, hG, hw']
  exact (congrArg (fun p ↦ p z) (homologyπ_naturality (chainMap ℤ ℤ f) n)).symm

/-- The product of two point classes is the class of the pair. -/
theorem cross_pointClasses {X Y : TopCat.{u}} (x : X) (y : Y) :
    cross 0 0 (pointClass X x) (pointClass Y y) = pointClass (productSpace X Y) (x, y) := by
  rw [cross_pointRight, pointClass_naturality]
  rfl

private abbrev SChains (X : TopCat.{u}) := complex ℤ ℤ X

private def classOfCycle {X : TopCat.{u}} {n : ℕ}
    (z : (SChains X).cycles n) : H X n :=
  (ordinaryHomologyIso ℤ X n).inv ((SChains X).homologyπ n z)

private theorem classOfCycle_surjective (X : TopCat.{u}) (n : ℕ) :
    Function.Surjective (classOfCycle (X := X) (n := n)) := by
  intro a
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((SChains X).homologyπ n)).mp
    inferInstance ((ordinaryHomologyIso ℤ X n).hom a)
  refine ⟨z, ?_⟩
  change (ordinaryHomologyIso ℤ X n).inv ((SChains X).homologyπ n z) = a
  rw [hz]
  exact (ordinaryHomologyIso ℤ X n).toLinearEquiv.symm_apply_apply a

private theorem classOfCycle_map {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (z : (SChains X).cycles n) :
    Hmap f n (classOfCycle z) = classOfCycle (cyclesMap (chainMap ℤ ℤ f) n z) := by
  apply (ordinaryHomologyIso ℤ Y n).toLinearEquiv.injective
  change (ordinaryHomologyIso ℤ Y n).hom (Hmap f n (classOfCycle z)) =
    (ordinaryHomologyIso ℤ Y n).hom ((ordinaryHomologyIso ℤ Y n).inv _)
  rw [ordinaryIso_map, ordinaryIso_apply_inv]
  unfold classOfCycle
  rw [ordinaryIso_apply_inv]
  exact congrArg (fun g ↦ g z) (homologyπ_naturality (chainMap ℤ ℤ f) n)

open P202Specs.ShuffleModel (castChains shuffleComponent)

private def regradeCycle {X : TopCat.{u}} {n m : ℕ} (h : n = m)
    (z : (SChains X).cycles n) : (SChains X).cycles m :=
  h ▸ z

private theorem regradeCycle_i {X : TopCat.{u}} {n m : ℕ} (h : n = m)
    (z : (SChains X).cycles n) :
    (SChains X).iCycles m (regradeCycle h z) = castChains ℤ h ((SChains X).iCycles n z) := by
  subst m
  rfl

private theorem regrade_classOfCycle {X : TopCat.{u}} {n m : ℕ} (h : n = m)
    (z : (SChains X).cycles n) :
    regrade h (classOfCycle z) = classOfCycle (regradeCycle h z) := by
  subst m
  rfl

private theorem cycle_i_map {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (z : (SChains X).cycles n) :
    (SChains Y).iCycles n (cyclesMap (chainMap ℤ ℤ f) n z) =
      (chainMap ℤ ℤ f).f n ((SChains X).iCycles n z) :=
  congrArg (fun g ↦ g z) (cyclesMap_i (chainMap ℤ ℤ f) n)

private theorem cross_cycles {X Y : TopCat.{u}} {p q : ℕ}
    (a : (SChains X).cycles p) (b : (SChains Y).cycles q) :
    ∃ c : (SChains (productSpace X Y)).cycles (p + q),
      (SChains (productSpace X Y)).iCycles (p + q) c =
        shuffleComponent ℤ X Y p q ((SChains X).iCycles p a ⊗ₜ[ℤ] (SChains Y).iCycles q b) ∧
      cross p q (classOfCycle a) (classOfCycle b) = classOfCycle c := by
  obtain ⟨c, hc, he⟩ := (P202.EilenbergZilber.externalProductData ℤ).represents X Y p q a b
  refine ⟨c, hc, ?_⟩
  unfold cross classOfCycle
  rw [ordinaryIso_apply_inv, ordinaryIso_apply_inv, he]

theorem crossPointLeft : PontryaginHomologySpec.crossPointLeft.{u} := by
  intro A B a n b
  obtain ⟨z, rfl⟩ := classOfCycle_surjective B n b
  change regrade (Nat.zero_add n) (cross 0 n (classOfCycle (pointCycles A a))
    (classOfCycle z)) = Hmap (sliceLeft a) n (classOfCycle z)
  obtain ⟨w, hw, hcross⟩ := cross_cycles (pointCycles A a) z
  rw [hcross, classOfCycle_map, regrade_classOfCycle]
  apply congrArg classOfCycle
  apply (ModuleCat.mono_iff_injective ((SChains (productSpace A B)).iCycles n)).mp inferInstance
  rw [regradeCycle_i, cycle_i_map, hw, pointCycles_i]
  exact DFunLike.congr_fun (P202.ShuffleBoundary.component_zero_left_map ℤ (pointSimplex A a) n)
    ((SChains B).iCycles n z)

private theorem shuffle_exchange_chains (A B : TopCat.{u}) (p q : ℕ)
    (a : Chains ℤ A p) (b : Chains ℤ B q) :
    castChains ℤ (Nat.add_comm q p) (shuffleComponent ℤ B A q p (b ⊗ₜ[ℤ] a)) =
      (-1 : ℤ) ^ (p * q) • (chainMap ℤ ℤ (P202.ShuffleBoundary.swapMap A B)).f (p + q)
        (shuffleComponent ℤ A B p q (a ⊗ₜ[ℤ] b)) := by
  let V := Chains ℤ A p
  let W := Chains ℤ B q
  let L : V ⊗[ℤ] W →ₗ[ℤ] Chains ℤ (productSpace B A) (p + q) :=
    (castChains ℤ (Nat.add_comm q p)).comp
      ((shuffleComponent ℤ B A q p).comp (TensorProduct.comm ℤ V W).toLinearMap)
  let R : V ⊗[ℤ] W →ₗ[ℤ] Chains ℤ (productSpace B A) (p + q) :=
    (-1 : ℤ) ^ (p * q) •
      (((chainMap ℤ ℤ (P202.ShuffleBoundary.swapMap A B)).f (p + q)).hom.comp
        (shuffleComponent ℤ A B p q))
  have h : L = R := by
    apply ((Finsupp.basisSingleOne : Module.Basis (Simplex A p) ℤ V).tensorProduct
      (Finsupp.basisSingleOne : Module.Basis (Simplex B q) ℤ W)).ext
    intro ⟨σ, τ⟩
    simp only [Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne]
    change castChains ℤ (Nat.add_comm q p) (shuffleComponent ℤ B A q p
      (Finsupp.single τ 1 ⊗ₜ[ℤ] Finsupp.single σ 1)) =
        (-1 : ℤ) ^ (p * q) • (chainMap ℤ ℤ (P202.ShuffleBoundary.swapMap A B)).f (p + q)
          (shuffleComponent ℤ A B p q (Finsupp.single σ 1 ⊗ₜ[ℤ] Finsupp.single τ 1))
    rw [P202.ShuffleBoundary.component_basis, P202.ShuffleBoundary.component_basis]
    exact P202.ShuffleBoundary.transpose_shuffleGenerator ℤ σ τ
  exact DFunLike.congr_fun h (a ⊗ₜ[ℤ] b)

private theorem classOfCycle_zsmul {X : TopCat.{u}} {n : ℕ}
    (k : ℤ) (z : (SChains X).cycles n) :
    classOfCycle (k • z) = k • classOfCycle z := by
  unfold classOfCycle
  rw [map_zsmul, map_zsmul]

private theorem regrade_zsmul {X : TopCat.{u}} {n m : ℕ}
    (h : n = m) (k : ℤ) (a : H X n) :
    regrade h (k • a) = k • regrade h a := by
  subst m
  rfl

theorem crossExchange : PontryaginHomologySpec.crossExchange.{u} := by
  intro A B p q a b
  obtain ⟨x, rfl⟩ := classOfCycle_surjective A p a
  obtain ⟨y, rfl⟩ := classOfCycle_surjective B q b
  obtain ⟨z, hz, he⟩ := cross_cycles x y
  obtain ⟨w, hw, hf⟩ := cross_cycles y x
  let k : ℤ := (-1) ^ (p * q)
  let t := cyclesMap (chainMap ℤ ℤ (P202.ShuffleBoundary.swapMap A B)) (p + q) z
  have h : regradeCycle (Nat.add_comm q p) w = k • t := by
    apply (ModuleCat.mono_iff_injective
      ((SChains (productSpace B A)).iCycles (p + q))).mp inferInstance
    rw [regradeCycle_i, map_zsmul, hw]
    change _ = k • (SChains (productSpace B A)).iCycles (p + q)
      (cyclesMap (chainMap ℤ ℤ (P202.ShuffleBoundary.swapMap A B)) _ z)
    rw [cycle_i_map, hz]
    exact shuffle_exchange_chains A B p q _ _
  have hh := congrArg (classOfCycle (X := productSpace B A)) h
  rw [← regrade_classOfCycle, classOfCycle_zsmul] at hh
  have hh' := congrArg (regrade (A := productSpace B A) (Nat.add_comm p q)) hh
  have cancel {n m : ℕ} (h : n = m) (a : H (productSpace B A) n) :
      regrade h.symm (regrade h a) = a := by subst m; rfl
  rw [cancel (Nat.add_comm q p), regrade_zsmul] at hh'
  rw [he, hf, classOfCycle_map]
  change regrade (Nat.add_comm p q) (classOfCycle t) = k • classOfCycle w
  rw [hh', smul_smul]
  have hk : k * k = 1 := by
    change (-1 : ℤ) ^ (p * q) * (-1 : ℤ) ^ (p * q) = 1
    rw [← pow_two, ← pow_mul, Nat.mul_comm (p * q) 2, pow_mul]
    norm_num
  rw [hk, one_smul]

private theorem Hmap_comp_apply {A B C : TopCat.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) (a : H A n) :
    Hmap (f ≫ g) n a = Hmap g n (Hmap f n a) :=
  congrArg (fun k ↦ k a) ((TopologyModelSpec.integralHomology (n : ℤ)).map_comp f g)

private theorem regrade_Hmap {A B : TopCat.{u}} (f : A ⟶ B) {n m : ℕ}
    (h : n = m) (a : H A n) :
    regrade h (Hmap f n a) = Hmap f m (regrade h a) := by
  subst m
  rfl

private theorem of_regrade {A : TopCat.{u}} {n m : ℕ} (h : n = m) (a : H A n) :
    DirectSum.of (H A) m (regrade h a) = DirectSum.of (H A) n a := by
  subst m
  rfl

theorem componentClassCentral : PontryaginHomologySpec.componentClassCentral.{u} := by
  intro X R hR _ ⟨t, htIn, htOut⟩
  letI := R
  intro x a
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add, ha, hb, add_mul]
  | of n a =>
    let A := monoidSpace X
    let b := pointClass A x
    obtain ⟨c, hc, hmul⟩ := hR.2 0 n b a
    obtain ⟨_, _, hmul'⟩ := hR.2 n 0 a b
    have hct : Hmap (productInput X) (n + 0)
        (regrade (Nat.add_comm 0 n) (Hmap t (0 + n) c)) = cross n 0 a b := by
      have hh := crossExchange A A 0 n b a
      simp only [Nat.zero_mul, pow_zero, one_smul] at hh
      rw [← regrade_Hmap, ← Hmap_comp_apply, htIn, Hmap_comp_apply, hc, hh]
    rw [DirectSum.of_mul_of, DirectSum.of_mul_of, hmul c hc, hmul' _ hct]
    rw [← regrade_Hmap, of_regrade, ← Hmap_comp_apply, htOut]

section ShuffleAssociativity

open P202Specs.ShuffleModel (LatticePath shuffleSimplex shuffleGenerator)
open P202Specs.ShuffleModel.LatticePath

private def addCoordinate {n p q : ℕ}
    (x : Fin (n + 1) →o Fin (p + 1)) (y : Fin (n + 1) →o Fin (q + 1)) :
    Fin (n + 1) →o Fin (p + q + 1) :=
  ⟨fun i ↦ ⟨(x i).val + (y i).val, by have := (x i).isLt; have := (y i).isLt; omega⟩,
    fun i j h ↦ Nat.add_le_add (x.monotone h) (y.monotone h)⟩

private theorem horizontal_surjective {p q : ℕ} (s : LatticePath p q) :
    Function.Surjective s.horizontal := by
  intro j
  have hLast : (s.horizontal (Fin.last (p + q))).val = p := by
    have h := s.rank (Fin.last (p + q))
    have hx := (s.horizontal (Fin.last (p + q))).isLt
    have hy := (s.vertical (Fin.last (p + q))).isLt
    simp only [Fin.val_last] at h
    omega
  let P (k : ℕ) := ∃ h : k < p + q + 1, j.val ≤ (s.horizontal ⟨k, h⟩).val
  have hP : ∃ k, P k := ⟨p + q, by omega, by rw [show (s.horizontal ⟨p+q, _⟩).val = p from hLast]; omega⟩
  obtain ⟨hk, hj⟩ := Nat.find_spec hP
  refine ⟨⟨Nat.find hP, hk⟩, Fin.ext (le_antisymm ?_ hj)⟩
  by_cases h : Nat.find hP = 0
  · have hr := s.rank (0 : Fin (p + q + 1))
    have he : (⟨Nat.find hP, hk⟩ : Fin (p + q + 1)) = 0 := Fin.ext h
    rw [he]
    change (s.horizontal 0).val + (s.vertical 0).val = 0 at hr
    omega
  · obtain ⟨k, h⟩ := Nat.exists_eq_succ_of_ne_zero h
    let i : Fin (p+q) := ⟨k, by omega⟩
    have hnot : ¬P k := Nat.find_min hP (by omega)
    have hlt : (s.horizontal i.castSucc).val < j.val :=
      Nat.lt_of_not_ge (fun hh ↦ hnot ⟨i.castSucc.isLt, hh⟩)
    have he : (⟨Nat.find hP, hk⟩ : Fin (p + q + 1)) = i.succ := Fin.ext h
    rw [he]
    rcases s.step i with hstep | hstep
    · omega
    · exact hstep.1.le.trans hlt.le

private theorem vertical_surjective {p q : ℕ} (s : LatticePath p q) :
    Function.Surjective s.vertical := by
  intro j
  obtain ⟨i, hi⟩ := horizontal_surjective (P202.ShuffleBoundary.LatticePath.transpose s) j
  exact ⟨Fin.cast (congrArg (· + 1) (Nat.add_comm q p)) i, hi⟩

private def compress {n p q : ℕ} (x : Fin (n + 1) →o Fin (p + 1))
    (y : Fin (n + 1) →o Fin (q + 1)) (hs : Function.Surjective (addCoordinate x y)) :
    LatticePath p q := by
  let g := Function.surjInv hs
  have hg := Function.rightInverse_surjInv hs
  have hgmono : Monotone g := by
    intro i j hij
    rcases hij.eq_or_lt with h | h
    · subst j
      rfl
    · by_contra! h'
      have hh := (addCoordinate x y).monotone h'.le
      rw [hg j, hg i] at hh
      exact h.not_ge hh
  refine ⟨(⟨fun i ↦ x (g i), x.monotone.comp hgmono⟩,
    ⟨fun i ↦ y (g i), y.monotone.comp hgmono⟩), ?_⟩
  intro i
  exact congrArg Fin.val (hg i)

private theorem compress_coordinates {n p q : ℕ}
    (x : Fin (n + 1) →o Fin (p + 1)) (y : Fin (n + 1) →o Fin (q + 1))
    (hs : Function.Surjective (addCoordinate x y)) (i : Fin (n+1)) :
    (compress x y hs).horizontal (addCoordinate x y i) = x i ∧
    (compress x y hs).vertical (addCoordinate x y i) = y i := by
  let j := Function.surjInv hs (addCoordinate x y i)
  have hj : (x j).val + (y j).val = (x i).val + (y i).val :=
    congrArg Fin.val (Function.rightInverse_surjInv hs (addCoordinate x y i))
  change x j = x i ∧ y j = y i
  rcases le_total i j with h | h
  · have hx := x.monotone h
    have hy := y.monotone h
    simp only [Fin.le_def] at hx hy
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · have hx := x.monotone h
    have hy := y.monotone h
    simp only [Fin.le_def] at hx hy
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem latticePath_ext {p q : ℕ} {s t : LatticePath p q}
    (hx : ∀ i, s.horizontal i = t.horizontal i) (hy : ∀ i, s.vertical i = t.vertical i) :
    s = t := by
  exact Subtype.ext (Prod.ext (DFunLike.ext _ _ hx) (DFunLike.ext _ _ hy))

private theorem compress_comp {n p q : ℕ} (s : LatticePath p q)
    (k : Fin (n+1) →o Fin (p+q+1)) (hk : Function.Surjective k)
    (hs : Function.Surjective (addCoordinate (s.horizontal.comp k) (s.vertical.comp k))) :
    compress (s.horizontal.comp k) (s.vertical.comp k) hs = s := by
  have h (i : Fin (n+1)) :
      addCoordinate (s.horizontal.comp k) (s.vertical.comp k) i = k i :=
    Fin.ext (s.rank (k i))
  apply latticePath_ext
  · intro i
    obtain ⟨j, rfl⟩ := hk i
    have he := (compress_coordinates _ _ hs j).1
    rw [h j] at he
    exact he
  · intro i
    obtain ⟨j, rfl⟩ := hk i
    have he := (compress_coordinates _ _ hs j).2
    rw [h j] at he
    exact he

/-- The three vertex coordinates of a path in a triple product of simplices. -/
private structure TriplePath (p q r : ℕ) where
  first : Fin ((p+q)+r+1) →o Fin (p+1)
  second : Fin ((p+q)+r+1) →o Fin (q+1)
  third : Fin ((p+q)+r+1) →o Fin (r+1)
  rank : ∀ i, (first i).val + (second i).val + (third i).val = i.val

private theorem TriplePath.ext_values {p q r : ℕ} {s t : TriplePath p q r}
    (h₁ : ∀ i, s.first i = t.first i) (h₂ : ∀ i, s.second i = t.second i)
    (h₃ : ∀ i, s.third i = t.third i) : s = t := by
  have h₁' := DFunLike.ext _ _ h₁
  have h₂' := DFunLike.ext _ _ h₂
  have h₃' := DFunLike.ext _ _ h₃
  cases s
  cases t
  congr

private def leftTriple {p q r : ℕ}
    (s : LatticePath p q × LatticePath (p+q) r) : TriplePath p q r where
  first := s.1.horizontal.comp s.2.horizontal
  second := s.1.vertical.comp s.2.horizontal
  third := s.2.vertical
  rank i := by
    change (s.1.horizontal (s.2.horizontal i)).val +
      (s.1.vertical (s.2.horizontal i)).val + (s.2.vertical i).val = i.val
    rw [s.1.rank, s.2.rank]

private def assocFin (p q r : ℕ) :
    Fin ((p+q)+r+1) ≃o Fin (p+(q+r)+1) :=
  Fin.castOrderIso (congrArg (· + 1) (Nat.add_assoc p q r))

private def orderIsoHom {m n : ℕ} (e : Fin m ≃o Fin n) : Fin m →o Fin n :=
  ⟨e, e.monotone⟩

private def rightTriple {p q r : ℕ}
    (s : LatticePath p (q+r) × LatticePath q r) : TriplePath p q r where
  first := s.1.horizontal.comp (orderIsoHom (assocFin p q r))
  second := s.2.horizontal.comp (s.1.vertical.comp (orderIsoHom (assocFin p q r)))
  third := s.2.vertical.comp (s.1.vertical.comp (orderIsoHom (assocFin p q r)))
  rank i := by
    let j := assocFin p q r i
    change (s.1.horizontal j).val + (s.2.horizontal (s.1.vertical j)).val +
      (s.2.vertical (s.1.vertical j)).val = j.val
    rw [Nat.add_assoc, s.2.rank, s.1.rank]

private def outerLeft {p q r : ℕ} (s : TriplePath p q r) : LatticePath (p+q) r :=
  ⟨(addCoordinate s.first s.second, s.third), s.rank⟩

private def outerRight {p q r : ℕ} (s : TriplePath p q r) : LatticePath p (q+r) where
  val := (s.first.comp (orderIsoHom (assocFin p q r).symm),
    (addCoordinate s.second s.third).comp (orderIsoHom (assocFin p q r).symm))
  property i := by
    have h := s.rank ((assocFin p q r).symm i)
    change (s.first ((assocFin p q r).symm i)).val +
      ((s.second ((assocFin p q r).symm i)).val +
        (s.third ((assocFin p q r).symm i)).val) = i.val
    rw [← Nat.add_assoc]
    exact h

private def splitLeft {p q r : ℕ} (s : TriplePath p q r) :
    LatticePath p q × LatticePath (p+q) r :=
  (compress s.first s.second (horizontal_surjective (outerLeft s)), outerLeft s)

private def splitRight {p q r : ℕ} (s : TriplePath p q r) :
    LatticePath p (q+r) × LatticePath q r :=
  (outerRight s, compress s.second s.third (by
    intro i
    obtain ⟨j, hj⟩ := vertical_surjective (outerRight s) i
    exact ⟨(assocFin p q r).symm j, hj⟩))

private theorem leftTriple_splitLeft {p q r : ℕ} (s : TriplePath p q r) :
    leftTriple (splitLeft s) = s := by
  apply TriplePath.ext_values
  · intro i
    exact (compress_coordinates _ _ _ i).1
  · intro i
    exact (compress_coordinates _ _ _ i).2
  · intro i
    rfl

private theorem rightTriple_splitRight {p q r : ℕ} (s : TriplePath p q r) :
    rightTriple (splitRight s) = s := by
  have h (i : Fin ((p+q)+r+1)) : (assocFin p q r).symm (assocFin p q r i) = i :=
    (assocFin p q r).symm_apply_apply i
  apply TriplePath.ext_values
  · intro i
    change s.first ((assocFin p q r).symm (assocFin p q r i)) = _
    rw [h]
  · intro i
    change (compress s.second s.third _).horizontal
      (addCoordinate s.second s.third ((assocFin p q r).symm (assocFin p q r i))) = _
    rw [h]
    exact (compress_coordinates _ _ _ i).1
  · intro i
    change (compress s.second s.third _).vertical
      (addCoordinate s.second s.third ((assocFin p q r).symm (assocFin p q r i))) = _
    rw [h]
    exact (compress_coordinates _ _ _ i).2

private theorem splitLeft_leftTriple {p q r : ℕ}
    (s : LatticePath p q × LatticePath (p+q) r) : splitLeft (leftTriple s) = s := by
  apply Prod.ext
  · exact compress_comp s.1 s.2.horizontal (horizontal_surjective s.2) _
  · apply latticePath_ext
    · intro i
      exact Fin.ext (s.1.rank (s.2.horizontal i))
    · intro i
      rfl

private theorem splitRight_rightTriple {p q r : ℕ}
    (s : LatticePath p (q+r) × LatticePath q r) : splitRight (rightTriple s) = s := by
  have h (i : Fin (p+(q+r)+1)) : assocFin p q r ((assocFin p q r).symm i) = i :=
    (assocFin p q r).apply_symm_apply i
  apply Prod.ext
  · apply latticePath_ext
    · intro i
      change s.1.horizontal (assocFin p q r ((assocFin p q r).symm i)) = _
      rw [h]
    · intro i
      change addCoordinate s.2.horizontal s.2.vertical
        (s.1.vertical (assocFin p q r ((assocFin p q r).symm i))) = _
      rw [h]
      exact Fin.ext (s.2.rank (s.1.vertical i))
  · exact compress_comp s.2 (s.1.vertical.comp (orderIsoHom (assocFin p q r)))
      ((vertical_surjective s.1).comp (assocFin p q r).surjective) _

private def tripleEquiv (p q r : ℕ) :
    LatticePath p q × LatticePath (p+q) r ≃ LatticePath p (q+r) × LatticePath q r :=
  (Equiv.mk leftTriple splitLeft splitLeft_leftTriple leftTriple_splitLeft).trans
    (Equiv.mk rightTriple splitRight splitRight_rightTriple rightTriple_splitRight).symm

private def extendPermLeft {n : ℕ} (s : Equiv.Perm (Fin n)) (r : ℕ) :
    Equiv.Perm (Fin (n+r)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr s (Equiv.refl (Fin r)))

private def extendPermRight {n : ℕ} (p : ℕ) (s : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (p+n)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl (Fin p)) s)

private theorem extendPermLeft_castAdd {n r : ℕ} (s : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermLeft s r (i.castAdd r) = (s i).castAdd r := by
  simp [extendPermLeft, Equiv.permCongr_apply]

private theorem extendPermLeft_natAdd {n r : ℕ} (s : Equiv.Perm (Fin n)) (i : Fin r) :
    extendPermLeft s r (i.natAdd n) = i.natAdd n := by
  simp [extendPermLeft, Equiv.permCongr_apply]

private theorem extendPermRight_castAdd {p n : ℕ} (s : Equiv.Perm (Fin n)) (i : Fin p) :
    extendPermRight p s (i.castAdd n) = i.castAdd n := by
  simp [extendPermRight, Equiv.permCongr_apply]

private theorem extendPermRight_natAdd {p n : ℕ} (s : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermRight p s (i.natAdd p) = (s i).natAdd p := by
  simp [extendPermRight, Equiv.permCongr_apply]

private def tripleStepLabel {p q r : ℕ} (s : TriplePath p q r) (i : Fin ((p+q)+r)) : ℕ :=
  if (s.first i.succ).val = (s.first i.castSucc).val + 1 then (s.first i.castSucc).val
  else if (s.second i.succ).val = (s.second i.castSucc).val + 1 then p + (s.second i.castSucc).val
  else p + q + (s.third i.castSucc).val

private theorem tripleStepLabel_left {p q r : ℕ}
    (s : LatticePath p q × LatticePath (p+q) r) (i : Fin ((p+q)+r)) :
    (extendPermLeft s.1.permutation r (s.2.permutation i)).val =
      tripleStepLabel (leftTriple s) i := by
  rcases s.2.step i with ⟨h, hv⟩ | ⟨h, hv⟩
  · let j : Fin (p+q) := ⟨(s.2.horizontal i.castSucc).val, by
      have := (s.2.horizontal i.succ).isLt
      omega⟩
    have h₀ : s.2.horizontal i.castSucc = j.castSucc := rfl
    have h₁ : s.2.horizontal i.succ = j.succ := Fin.ext h
    have hs : s.2.permutation i = j.castAdd r := by
      change s.2.stepLabel i = _
      simp [LatticePath.stepLabel, h, j]
    rw [hs, extendPermLeft_castAdd]
    change (s.1.stepLabel j).val =
      (if (s.1.horizontal (s.2.horizontal i.succ)).val =
          (s.1.horizontal (s.2.horizontal i.castSucc)).val + 1
        then (s.1.horizontal (s.2.horizontal i.castSucc)).val
        else if (s.1.vertical (s.2.horizontal i.succ)).val =
          (s.1.vertical (s.2.horizontal i.castSucc)).val + 1
        then p + (s.1.vertical (s.2.horizontal i.castSucc)).val
        else p + q + (s.2.vertical i.castSucc).val)
    rw [h₀,h₁]
    rcases s.1.step j with ⟨hh, _⟩ | ⟨hh, hvv⟩
    · simp [LatticePath.stepLabel, hh]
    · simp [LatticePath.stepLabel, hh, hvv]
  · let j : Fin r := ⟨(s.2.vertical i.castSucc).val, by
      have := (s.2.vertical i.succ).isLt
      omega⟩
    have hs : s.2.permutation i = j.natAdd (p+q) := by
      change s.2.stepLabel i = _
      simp [LatticePath.stepLabel, h, j]
    rw [hs, extendPermLeft_natAdd]
    change p + q + (s.2.vertical i.castSucc).val =
      (if (s.1.horizontal (s.2.horizontal i.succ)).val =
          (s.1.horizontal (s.2.horizontal i.castSucc)).val + 1
        then (s.1.horizontal (s.2.horizontal i.castSucc)).val
        else if (s.1.vertical (s.2.horizontal i.succ)).val =
          (s.1.vertical (s.2.horizontal i.castSucc)).val + 1
        then p + (s.1.vertical (s.2.horizontal i.castSucc)).val
        else p + q + (s.2.vertical i.castSucc).val)
    simp [h]

private theorem tripleStepLabel_right {p q r : ℕ}
    (s : LatticePath p (q+r) × LatticePath q r) (i : Fin ((p+q)+r)) :
    (extendPermRight p s.2.permutation (s.1.permutation (Fin.cast (Nat.add_assoc p q r) i))).val =
      tripleStepLabel (rightTriple s) i := by
  let k := Fin.cast (Nat.add_assoc p q r) i
  change (extendPermRight p s.2.permutation (s.1.permutation k)).val = _
  have h₀ : assocFin p q r i.castSucc = k.castSucc := rfl
  have h₁ : assocFin p q r i.succ = k.succ := rfl
  unfold tripleStepLabel
  change _ =
    (if (s.1.horizontal (assocFin p q r i.succ)).val =
        (s.1.horizontal (assocFin p q r i.castSucc)).val + 1
      then (s.1.horizontal (assocFin p q r i.castSucc)).val
      else if (s.2.horizontal (s.1.vertical (assocFin p q r i.succ))).val =
        (s.2.horizontal (s.1.vertical (assocFin p q r i.castSucc))).val + 1
      then p + (s.2.horizontal (s.1.vertical (assocFin p q r i.castSucc))).val
      else p + q + (s.2.vertical (s.1.vertical (assocFin p q r i.castSucc))).val)
  rw [h₀,h₁]
  rcases s.1.step k with ⟨h, hv⟩ | ⟨h, hv⟩
  · let j : Fin p := ⟨(s.1.horizontal k.castSucc).val, by
      have := (s.1.horizontal k.succ).isLt
      omega⟩
    have hs : s.1.permutation k = j.castAdd (q+r) := by
      change s.1.stepLabel k = _
      simp [LatticePath.stepLabel, h, j]
    rw [hs, extendPermRight_castAdd]
    exact (ite_eq_left h).symm
  · let j : Fin (q+r) := ⟨(s.1.vertical k.castSucc).val, by
      have := (s.1.vertical k.succ).isLt
      omega⟩
    have hs : s.1.permutation k = j.natAdd p := by
      change s.1.stepLabel k = _
      simp [LatticePath.stepLabel, h, j]
    have hj₀ : s.1.vertical k.castSucc = j.castSucc := rfl
    have hj₁ : s.1.vertical k.succ = j.succ := Fin.ext hv
    rw [hs, extendPermRight_natAdd, ite_eq_right (by simp [h]), hj₀,hj₁]
    change p + (s.2.stepLabel j).val = _
    rcases s.2.step j with ⟨hh, _⟩ | ⟨hh, _⟩
    · simp [LatticePath.stepLabel, hh]
    · simp [LatticePath.stepLabel, hh, Nat.add_assoc]

private theorem tripleEquiv_coordinates {p q r : ℕ}
    (s : LatticePath p q × LatticePath (p+q) r) :
    rightTriple (tripleEquiv p q r s) = leftTriple s :=
  rightTriple_splitRight (leftTriple s)

private theorem tripleEquiv_sign {p q r : ℕ}
    (s : LatticePath p q × LatticePath (p+q) r) :
    let t := tripleEquiv p q r s
    s.1.sign * s.2.sign = t.1.sign * t.2.sign := by
  let t := tripleEquiv p q r s
  let e := finCongr (Nat.add_assoc p q r)
  have he : e.permCongr (s.2.permutation.trans (extendPermLeft s.1.permutation r)) =
      t.1.permutation.trans (extendPermRight p t.2.permutation) := by
    apply Equiv.ext
    intro i
    let j := e.symm i
    have hj : e j = i := e.apply_symm_apply i
    apply Fin.ext
    change (extendPermLeft s.1.permutation r (s.2.permutation j)).val =
      (extendPermRight p t.2.permutation (t.1.permutation i)).val
    rw [tripleStepLabel_left, ← hj]
    change _ = (extendPermRight p t.2.permutation
      (t.1.permutation (Fin.cast (Nat.add_assoc p q r) j))).val
    rw [tripleStepLabel_right]
    exact congrArg (fun w ↦ tripleStepLabel w j) (tripleEquiv_coordinates s).symm
  have h := congrArg Equiv.Perm.sign he
  change Equiv.Perm.sign (e.permCongr (extendPermLeft s.1.permutation r * s.2.permutation)) =
    Equiv.Perm.sign (extendPermRight p t.2.permutation * t.1.permutation) at h
  simp only [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, extendPermLeft, extendPermRight,
    Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one, one_mul] at h
  exact congrArg (fun z : ℤˣ ↦ (z : ℤ)) (h.trans (mul_comm _ _))

open P202Specs.SingularChains (simplexEquiv)
open P202Specs.AlexanderWhitney (postSimplex)
open P202.ShuffleBoundary (castSimplex castSimplex_formula castChains_single)
open P202.ShuffleModel (simplex_formula)

private theorem tripleEquiv_simplex {A B C : TopCat.{u}} {p q r : ℕ}
    (s : LatticePath p q × LatticePath (p+q) r)
    (a : Simplex A p) (b : Simplex B q) (c : Simplex C r) :
    let t := tripleEquiv p q r s
    castSimplex (Nat.add_assoc p q r)
      (postSimplex (productAssoc A B C) ((p+q)+r)
        (shuffleSimplex s.2 (shuffleSimplex s.1 a b) c)) =
      shuffleSimplex t.1 a (shuffleSimplex t.2 b c) := by
  let t := tripleEquiv p q r s
  apply (simplexEquiv (productSpace A (productSpace B C)) (p+(q+r))).injective
  apply ContinuousMap.ext
  intro z
  rw [castSimplex_formula]
  simp only [postSimplex, P202.SingularChains.simplexEquiv_postcomp, ContinuousMap.comp_apply]
  rw [simplex_formula, simplex_formula, simplex_formula, simplex_formula]
  change
    (simplexEquiv A p a (((z.map _).map s.2.horizontal).map s.1.horizontal),
      simplexEquiv B q b (((z.map _).map s.2.horizontal).map s.1.vertical),
      simplexEquiv C r c ((z.map _).map s.2.vertical)) =
    (simplexEquiv A p a (z.map t.1.horizontal),
      simplexEquiv B q b ((z.map t.1.vertical).map t.2.horizontal),
      simplexEquiv C r c ((z.map t.1.vertical).map t.2.vertical))
  simp only [← Convexity.StdSimplex.map_comp]
  have he := tripleEquiv_coordinates s
  have he₁ (i : Fin (p+(q+r)+1)) :=
    congrArg (fun (w : TriplePath p q r) ↦ w.first ((assocFin p q r).symm i)) he
  have he₂ (i : Fin (p+(q+r)+1)) :=
    congrArg (fun (w : TriplePath p q r) ↦ w.second ((assocFin p q r).symm i)) he
  have he₃ (i : Fin (p+(q+r)+1)) :=
    congrArg (fun (w : TriplePath p q r) ↦ w.third ((assocFin p q r).symm i)) he
  have h₁ : s.1.horizontal ∘ s.2.horizontal ∘ (assocFin p q r).symm = t.1.horizontal := by
    funext i
    have h := he₁ i
    change t.1.horizontal (assocFin p q r ((assocFin p q r).symm i)) = _ at h
    rw [(assocFin p q r).apply_symm_apply] at h
    exact h.symm
  have h₂ : s.1.vertical ∘ s.2.horizontal ∘ (assocFin p q r).symm =
      t.2.horizontal ∘ t.1.vertical := by
    funext i
    have h := he₂ i
    change t.2.horizontal (t.1.vertical (assocFin p q r ((assocFin p q r).symm i))) = _ at h
    rw [(assocFin p q r).apply_symm_apply] at h
    exact h.symm
  have h₃ : s.2.vertical ∘ (assocFin p q r).symm = t.2.vertical ∘ t.1.vertical := by
    funext i
    have h := he₃ i
    change t.2.vertical (t.1.vertical (assocFin p q r ((assocFin p q r).symm i))) = _ at h
    rw [(assocFin p q r).apply_symm_apply] at h
    exact h.symm
  change
    (simplexEquiv A p a (z.map (s.1.horizontal ∘ s.2.horizontal ∘ (assocFin p q r).symm)),
      simplexEquiv B q b (z.map (s.1.vertical ∘ s.2.horizontal ∘ (assocFin p q r).symm)),
      simplexEquiv C r c (z.map (s.2.vertical ∘ (assocFin p q r).symm))) = _
  rw [h₁,h₂,h₃]

private abbrev shufflePair {A B : TopCat.{u}} {p q : ℕ}
    (a : Chains ℤ A p) (b : Chains ℤ B q) :=
  shuffleComponent ℤ A B p q (a ⊗ₜ[ℤ] b)

private theorem shufflePair_add_left {A B : TopCat.{u}} {p q : ℕ}
    (a a' : Chains ℤ A p) (b : Chains ℤ B q) :
    shufflePair (a + a') b = shufflePair a b + shufflePair a' b := by
  simp only [shufflePair, TensorProduct.add_tmul, map_add]

private theorem shufflePair_add_right {A B : TopCat.{u}} {p q : ℕ}
    (a : Chains ℤ A p) (b b' : Chains ℤ B q) :
    shufflePair a (b + b') = shufflePair a b + shufflePair a b' := by
  simp only [shufflePair, TensorProduct.tmul_add, map_add]

private theorem shufflePair_zsmul_left {A B : TopCat.{u}} {p q : ℕ}
    (k : ℤ) (a : Chains ℤ A p) (b : Chains ℤ B q) :
    shufflePair (k • a) b = k • shufflePair a b := by
  simp only [shufflePair, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_zsmul]

private theorem shufflePair_zsmul_right {A B : TopCat.{u}} {p q : ℕ}
    (k : ℤ) (a : Chains ℤ A p) (b : Chains ℤ B q) :
    shufflePair a (k • b) = k • shufflePair a b := by
  simp only [shufflePair, TensorProduct.tmul_smul, map_zsmul]

private def shuffleAssocMap (A B C : TopCat.{u}) (p q r : ℕ) :
    Chains ℤ (productSpace (productSpace A B) C) ((p+q)+r) →ₗ[ℤ]
      Chains ℤ (productSpace A (productSpace B C)) (p+(q+r)) :=
  (castChains ℤ (Nat.add_assoc p q r)).comp
    (((chainMap ℤ ℤ (productAssoc A B C)).f ((p+q)+r)).hom)

private theorem shuffle_assoc_basis {A B C : TopCat.{u}} {p q r : ℕ}
    (a : Simplex A p) (b : Simplex B q) (c : Simplex C r) :
    shuffleAssocMap A B C p q r
      (shufflePair (shufflePair (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1)) =
    shufflePair (Finsupp.single a 1) (shufflePair (Finsupp.single b 1) (Finsupp.single c 1)) := by
  let L (s : LatticePath p q × LatticePath (p+q) r) :
      Chains ℤ (productSpace A (productSpace B C)) (p+(q+r)) :=
    (s.1.sign * s.2.sign) • Finsupp.single
      (castSimplex (Nat.add_assoc p q r)
        (postSimplex (productAssoc A B C) ((p+q)+r)
          (shuffleSimplex s.2 (shuffleSimplex s.1 a b) c))) 1
  let R (t : LatticePath p (q+r) × LatticePath q r) :
      Chains ℤ (productSpace A (productSpace B C)) (p+(q+r)) :=
    (t.1.sign * t.2.sign) • Finsupp.single
      (shuffleSimplex t.1 a (shuffleSimplex t.2 b c)) 1
  trans ∑ s, L s
  · rw [Fintype.sum_prod_type]
    change shuffleAssocMap A B C p q r
      (shufflePair (shuffleComponent ℤ A B p q
        (Finsupp.single a 1 ⊗ₜ[ℤ] Finsupp.single b 1)) (Finsupp.single c 1)) = _
    rw [P202.ShuffleBoundary.component_basis]
    simp only [shufflePair, shuffleGenerator, TensorProduct.sum_tmul, map_sum,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_zsmul,
      P202.ShuffleBoundary.component_basis, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    have h := P202.SingularChains.chainMap_single ℤ ℤ (productAssoc A B C) ((p+q)+r)
      (shuffleSimplex t (shuffleSimplex s a b) c) 1
    change (s.sign * t.sign) • castChains ℤ (Nat.add_assoc p q r)
      (((chainMap ℤ ℤ (productAssoc A B C)).f ((p+q)+r)).hom
        (Finsupp.single (shuffleSimplex t (shuffleSimplex s a b) c) 1)) = _
    rw [h, castChains_single]
    rfl
  · trans ∑ t, R t
    · rw [← (tripleEquiv p q r).sum_comp R]
      apply Finset.sum_congr rfl
      intro s _
      change (_ • _ : Chains ℤ (productSpace A (productSpace B C)) _) = _
      simp only [R, tripleEquiv_sign s, tripleEquiv_simplex s a b c]
    · rw [Fintype.sum_prod_type_right]
      change _ = shufflePair (Finsupp.single a 1)
        (shuffleComponent ℤ B C q r (Finsupp.single b 1 ⊗ₜ[ℤ] Finsupp.single c 1))
      rw [P202.ShuffleBoundary.component_basis]
      simp only [shufflePair, shuffleGenerator, TensorProduct.tmul_sum, map_sum,
        TensorProduct.tmul_smul, map_zsmul,
        P202.ShuffleBoundary.component_basis, Finset.smul_sum, smul_smul, R, mul_comm]

private theorem shuffle_assoc_chains {A B C : TopCat.{u}} {p q r : ℕ}
    (a : Chains ℤ A p) (b : Chains ℤ B q) (c : Chains ℤ C r) :
    shuffleAssocMap A B C p q r (shufflePair (shufflePair a b) c) =
      shufflePair a (shufflePair b c) := by
  have hsingle {T : Type u} (a : T) (k : ℤ) :
      Finsupp.single a k = k • (Finsupp.single a 1 : T →₀ ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  induction a using Finsupp.induction_linear with
  | zero => simp only [shufflePair, TensorProduct.zero_tmul, map_zero]
  | add a a' ha ha' => rw [shufflePair_add_left, shufflePair_add_left, map_add, ha, ha',
      shufflePair_add_left]
  | single a k =>
    rw [hsingle a k, shufflePair_zsmul_left, shufflePair_zsmul_left, map_zsmul, shufflePair_zsmul_left]
    congr 1
    induction b using Finsupp.induction_linear with
    | zero => simp only [shufflePair, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
    | add b b' hb hb' => rw [shufflePair_add_right, shufflePair_add_left, map_add, hb, hb',
        shufflePair_add_left, shufflePair_add_right]
    | single b k =>
      rw [hsingle b k, shufflePair_zsmul_right, shufflePair_zsmul_left, map_zsmul,
        shufflePair_zsmul_left, shufflePair_zsmul_right]
      congr 1
      induction c using Finsupp.induction_linear with
      | zero => simp only [shufflePair, TensorProduct.tmul_zero, map_zero]
      | add c c' hc hc' => rw [shufflePair_add_right, map_add, hc, hc',
          shufflePair_add_right, shufflePair_add_right]
      | single c k =>
        rw [hsingle c k, shufflePair_zsmul_right, map_zsmul, shufflePair_zsmul_right,
          shufflePair_zsmul_right]
        congr 1
        exact shuffle_assoc_basis a b c

theorem crossAssociative : PontryaginHomologySpec.crossAssociative.{u} := by
  intro A B C p q r a b c
  obtain ⟨x, rfl⟩ := classOfCycle_surjective A p a
  obtain ⟨y, rfl⟩ := classOfCycle_surjective B q b
  obtain ⟨z, rfl⟩ := classOfCycle_surjective C r c
  obtain ⟨xy, hxy, h₁⟩ := cross_cycles x y
  obtain ⟨yz, hyz, h₂⟩ := cross_cycles y z
  obtain ⟨l, hl, h₃⟩ := cross_cycles xy z
  obtain ⟨r', hr, h₄⟩ := cross_cycles x yz
  rw [h₁, h₂, h₃, h₄, classOfCycle_map, regrade_classOfCycle]
  apply congrArg classOfCycle
  apply (ModuleCat.mono_iff_injective
    ((SChains (productSpace A (productSpace B C))).iCycles (p+(q+r)))).mp inferInstance
  rw [regradeCycle_i, cycle_i_map, hl, hr, hxy, hyz]
  exact shuffle_assoc_chains _ _ _

end ShuffleAssociativity

private theorem homologyMap_eq_of_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (n : ℕ) : Hmap f n = Hmap g n :=
  (P202.PrismHomotopy.homology ℤ ℤ h.some n).1


theorem crossPointRight : PontryaginHomologySpec.crossPointRight.{u} := by
  intro A B b n a
  exact cross_pointRight n a b

/-- The class of a point depends on its path component. -/
theorem pointClass_path {X : TopCat.{u}} {x y : X} (p : Path x y) :
    pointClass X x = pointClass X y := by
  let P := TopCat.of (PUnit.{u + 1})
  let f : P ⟶ X := TopCat.ofHom (ContinuousMap.const P x)
  let g : P ⟶ X := TopCat.ofHom (ContinuousMap.const P y)
  have h : f.hom.Homotopic g.hom :=
    ⟨⟨⟨fun q ↦ p q.1, p.continuous.comp continuous_fst⟩,
      fun _ ↦ p.source, fun _ ↦ p.target⟩⟩
  have he := congrArg (fun φ ↦ φ (pointClass P PUnit.unit)) (homologyMap_eq_of_homotopic h 0)
  change Hmap f 0 (pointClass P PUnit.unit) = Hmap g 0 (pointClass P PUnit.unit) at he
  rw [pointClass_naturality, pointClass_naturality] at he
  exact he

private def pathInPathSpace {X : Type u} [TopologicalSpace X] {x y : X}
    {a b : Path x y} (h : a.Homotopy b) : Path a b :=
  ⟨⟨h.eval, Path.continuous_uncurry_iff.mp h.continuous⟩, h.eval_zero, h.eval_one⟩


theorem loopClassInverse : PontryaginHomologySpec.loopClassInverse.{u} := by
  intro M s hs
  letI := s
  intro p
  let A := completedSpace M
  let z := basepoint (realizedRows M)
  constructor
  · rw [DirectSum.of_mul_of, hs.2, cross_pointClasses, pointClass_naturality]
    change DirectSum.of (H A) 0 (pointClass A (p.trans p.symm)) = _
    rw [pointClass_path (pathInPathSpace (Path.Homotopy.reflTransSymm p).symm)]
    change DirectSum.of (H A) 0 (pointClass A (TopologyModelSpec.loopBasepoint z)) = _
    rw [← hs.1]
    rfl
  · rw [DirectSum.of_mul_of, hs.2, cross_pointClasses, pointClass_naturality]
    change DirectSum.of (H A) 0 (pointClass A (p.symm.trans p)) = _
    rw [pointClass_path (pathInPathSpace (Path.Homotopy.reflSymmTrans p).symm)]
    change DirectSum.of (H A) 0 (pointClass A (TopologyModelSpec.loopBasepoint z)) = _
    rw [← hs.1]
    rfl


private theorem cross_zero_left {X Y : TopCat.{u}} (p q : ℕ) (b : H Y q) :
    cross p q (0 : H X p) b = 0 := by
  simp only [cross, map_zero, TensorProduct.zero_tmul]

private theorem cross_zero_right {X Y : TopCat.{u}} (p q : ℕ) (a : H X p) :
    cross p q a (0 : H Y q) = 0 := by
  simp only [cross, map_zero, TensorProduct.tmul_zero]

private theorem cross_add_left {X Y : TopCat.{u}} (p q : ℕ) (a a' : H X p) (b : H Y q) :
    cross p q (a + a') b = cross p q a b + cross p q a' b := by
  simp only [cross, map_add, TensorProduct.add_tmul]

private theorem cross_add_right {X Y : TopCat.{u}} (p q : ℕ) (a : H X p) (b b' : H Y q) :
    cross p q a (b + b') = cross p q a b + cross p q a b' := by
  simp only [cross, map_add, TensorProduct.tmul_add]

private theorem gradedEq {A : TopCat.{u}} {n m : ℕ} (h : n = m)
    {a : H A n} {b : H A m} (hab : regrade h a = b) :
    GradedMonoid.mk n a = GradedMonoid.mk m b := by
  subst m
  exact congrArg (GradedMonoid.mk n) hab

@[instance_reducible] private def gradedRingOfProduct {A : TopCat.{u}} (e : H A 0)
    (h : ∀ n, H (productSpace A A) n →ₗ[ℤ] H A n)
    (leftUnit : ∀ n (a : H A n), regrade (Nat.zero_add n) (h _ (cross 0 n e a)) = a)
    (rightUnit : ∀ n (a : H A n), h _ (cross n 0 a e) = a)
    (assoc : ∀ p q r (a : H A p) (b : H A q) (c : H A r),
      regrade (Nat.add_assoc p q r) (h _ (cross (p+q) r (h _ (cross p q a b)) c)) =
        h _ (cross p (q+r) a (h _ (cross q r b c)))) : DirectSum.GRing (H A) := by
  letI one : GradedMonoid.GOne (H A) := ⟨e⟩
  letI mul : GradedMonoid.GMul (H A) := ⟨fun a b ↦ h _ (cross _ _ a b)⟩
  let gm : GradedMonoid.GMonoid (H A) := {
    toGOne := one
    toGMul := mul
    one_mul := by
      rintro ⟨n, a⟩
      exact gradedEq (Nat.zero_add n) (leftUnit n a)
    mul_one := by
      rintro ⟨n, a⟩
      exact gradedEq rfl (rightUnit n a)
    mul_assoc := by
      rintro ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩
      exact gradedEq (Nat.add_assoc p q r) (assoc p q r a b c) }
  exact {
    toGMonoid := gm
    mul_zero := fun a ↦ by change h _ (cross _ _ a 0) = _; rw [cross_zero_right, map_zero]
    zero_mul := fun b ↦ by change h _ (cross _ _ 0 b) = _; rw [cross_zero_left, map_zero]
    mul_add := fun a b b' ↦ by
      change h _ (cross _ _ a (b+b')) = _
      rw [cross_add_right, map_add]
      rfl
    add_mul := fun a a' b ↦ by
      change h _ (cross _ _ (a+a') b) = _
      rw [cross_add_left, map_add]
      rfl
    natCast := fun n ↦ n • e
    natCast_zero := zero_nsmul _
    natCast_succ := fun n ↦ succ_nsmul e n
    intCast := fun n ↦ n • e
    intCast_ofNat := fun n ↦ by simp
    intCast_negSucc_ofNat := fun _ ↦ by simp [negSucc_zsmul] }

open unitInterval

private theorem homotopic_of_family_reparam
    {T Y : TopCat.{u}} {x y : Y} {f g : T ⟶ TopCat.of (Path x y)}
    (s : I → I) (hs : Continuous s) (hs₀ : s 0 = 0) (hs₁ : s 1 = 1)
    (h : ∀ t, f t = (g t).reparam s hs hs₀ hs₁) :
    f.hom.Homotopic g.hom := by
  let H (q : I × T) := (Path.Homotopy.reparam (g q.2) s hs hs₀ hs₁).eval q.1
  have hH : Continuous H := by
    apply Path.continuous_uncurry_iff.mp
    let K (q : (I × T) × I) : I :=
      ⟨(σ q.1.1 : ℝ) * (q.2 : ℝ) + (q.1.1 : ℝ) * (s q.2 : ℝ), by
        exact convex_Icc _ _ q.2.property (s q.2).property (σ q.1.1).property.1
          q.1.1.property.1 (by simp)⟩
    have hk : Continuous K := by
      apply Continuous.subtype_mk
      fun_prop
    change Continuous (fun q : (I × T) × I ↦ g q.1.2 (K q))
    have hg : Continuous (fun q : T × I ↦ g q.1 q.2) :=
      Path.continuous_uncurry_iff.mpr g.hom.continuous
    exact hg.comp ((continuous_snd.comp continuous_fst).prodMk hk)
  refine ⟨(⟨⟨H, hH⟩, ?_, ?_⟩ : g.hom.Homotopy f.hom).symm⟩
  · intro t
    exact (Path.Homotopy.reparam (g t) s hs hs₀ hs₁).eval_zero
  · intro t
    exact (Path.Homotopy.reparam (g t) s hs hs₀ hs₁).eval_one.trans (h t).symm

private def loopUnit (X : ReducedSimplicialBar.{u}) : completedSpace X :=
  TopologyModelSpec.loopBasepoint (basepoint (realizedRows X))

private theorem loop_right_unit (X : ReducedSimplicialBar.{u}) :
    ((sliceRight (loopUnit X)) ≫ loopProduct X).hom.Homotopic (𝟙 (completedSpace X) : completedSpace X ⟶ completedSpace X).hom := by
  exact homotopic_of_family_reparam
    (fun t ↦ ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩)
    (by fun_prop) (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
    (Subtype.ext Path.Homotopy.transReflReparamAux_one)
    (fun p ↦ Path.Homotopy.trans_refl_reparam p)

private theorem loop_left_unit (X : ReducedSimplicialBar.{u}) :
    ((sliceLeft (loopUnit X)) ≫ loopProduct X).hom.Homotopic (𝟙 (completedSpace X) : completedSpace X ⟶ completedSpace X).hom := by
  let s (t : I) : I := σ ⟨Path.Homotopy.transReflReparamAux (σ t),
    Path.Homotopy.transReflReparamAux_mem_I (σ t)⟩
  refine homotopic_of_family_reparam s (by fun_prop) (Subtype.ext ?_) (Subtype.ext ?_) ?_
  · change (1 : ℝ) - Path.Homotopy.transReflReparamAux (σ (0 : I)) = 0
    simp [Path.Homotopy.transReflReparamAux_one]
  · change (1 : ℝ) - Path.Homotopy.transReflReparamAux (σ (1 : I)) = 1
    simp [Path.Homotopy.transReflReparamAux_zero]
  · intro p
    have hh := congrArg Path.symm (Path.Homotopy.trans_refl_reparam p.symm)
    ext t
    change ((Path.refl _).trans p) t = p (s t)
    have h := congrArg (fun (v : Path _ _) ↦ v t) hh
    rw [Path.trans_symm, Path.refl_symm, Path.symm_symm] at h
    exact h

private theorem loop_assoc (X : ReducedSimplicialBar.{u}) :
    let A := completedSpace X
    (productMap (loopProduct X) (𝟙 A) ≫ loopProduct X).hom.Homotopic
      (productAssoc A A A ≫ productMap (𝟙 A) (loopProduct X) ≫ loopProduct X).hom := by
  intro A
  exact homotopic_of_family_reparam
    (fun t ↦ ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩)
    (by fun_prop) (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_one)
    (fun p ↦ Path.Homotopy.trans_assoc_reparam p.1.1 p.1.2 p.2)

theorem loopPontryagin : PontryaginHomologySpec.loopPontryagin.{u} := by
  intro X
  let A := completedSpace X
  let m := loopProduct X
  let e := pointClass A (loopUnit X)
  let h (n : ℕ) := (Hmap m n).hom
  refine ⟨gradedRingOfProduct e h ?_ ?_ ?_, rfl, fun _ _ _ _ ↦ rfl⟩
  · intro n a
    change regrade (Nat.zero_add n) (Hmap m (0+n) (cross 0 n e a)) = a
    rw [regrade_Hmap, crossPointLeft, ← Hmap_comp_apply,
      homologyMap_eq_of_homotopic (loop_left_unit X)]
    exact congrArg (fun f ↦ f a) ((TopologyModelSpec.integralHomology (n : ℤ)).map_id A)
  · intro n a
    change Hmap m n (cross n 0 a e) = a
    rw [crossPointRight, ← Hmap_comp_apply, homologyMap_eq_of_homotopic (loop_right_unit X)]
    exact congrArg (fun f ↦ f a) ((TopologyModelSpec.integralHomology (n : ℤ)).map_id A)
  · intro p q r a b c
    have idH (n : ℕ) (a : H A n) : Hmap (𝟙 A) n a = a :=
      congrArg (fun f ↦ f a) ((TopologyModelSpec.integralHomology (n : ℤ)).map_id A)
    change regrade (Nat.add_assoc p q r)
      (Hmap m _ (cross (p+q) r (Hmap m _ (cross p q a b)) c)) =
        Hmap m _ (cross p (q+r) a (Hmap m _ (cross q r b c)))
    rw [← idH r c, ← cross_naturality, ← Hmap_comp_apply,
      homologyMap_eq_of_homotopic (loop_assoc X)]
    rw [Hmap_comp_apply, regrade_Hmap, crossAssociative, Hmap_comp_apply, cross_naturality,
      idH]
    rw [idH]

section SegalProducts

open SimplexCategory (δ mkOfSucc)
open ContinuousMap (HomotopyEquiv)
open private realizationIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison

private abbrev barMap (X : ReducedSimplicialBar.{u}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    row X n ⟶ row X m :=
  (realizedRows X).space.map f.op

private theorem barMap_comp (X : ReducedSimplicialBar.{u}) {m n l : ℕ}
    (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋l⦌) :
    barMap X b ≫ barMap X a = barMap X (a ≫ b) :=
  ((realizedRows X).space.map_comp b.op a.op).symm

private theorem Hmap_iso_of_singularIso {A B : TopCat.{u}} (f : A ⟶ B)
    [IsIso (TopCat.toSSet.map f)] (n : ℕ) : IsIso (Hmap f n) := by
  change IsIso ((TopologyModelSpec.integralHomology (n : ℤ)).map f)
  dsimp [TopologyModelSpec.integralHomology, P202Specs.SingularChains.homologyFunctor,
    P202Specs.SingularChains.ordinaryFunctor, P202Specs.SingularChains.chainFunctor]
  infer_instance

private theorem prodMap_singularIso {A B C D : TopCat.{u}} (f : A ⟶ B) (g : C ⟶ D)
    [IsIso (TopCat.toSSet.map f)] [IsIso (TopCat.toSSet.map g)] :
    IsIso (TopCat.toSSet.map (productMap f g)) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro n
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  have hf := (CategoryTheory.isIso_iff_bijective ((TopCat.toSSet.map f).app n)).mp inferInstance
  have hg := (CategoryTheory.isIso_iff_bijective ((TopCat.toSSet.map g).app n)).mp inferInstance
  let PA := productSpace A C
  let PB := productSpace B D
  let a := TopCat.ofHom (X := PA) (Y := A) ⟨Prod.fst, continuous_fst⟩
  let b := TopCat.ofHom (X := PA) (Y := C) ⟨Prod.snd, continuous_snd⟩
  let c := TopCat.ofHom (X := PB) (Y := B) ⟨Prod.fst, continuous_fst⟩
  let d := TopCat.ofHom (X := PB) (Y := D) ⟨Prod.snd, continuous_snd⟩
  let m := productMap f g
  have hc : m ≫ c = a ≫ f := by ext x; rfl
  have hd : m ≫ d = b ≫ g := by ext x; rfl
  have hca (s : (TopCat.toSSet.obj PA).obj n) :
      (TopCat.toSSet.map c).app n ((TopCat.toSSet.map m).app n s) =
        (TopCat.toSSet.map f).app n ((TopCat.toSSet.map a).app n s) := by
    have h := TopCat.toSSet.congr_map hc
    simp only [Functor.map_comp] at h
    exact congrArg (fun k ↦ k s) (NatTrans.congr_app h n)
  have hdb (s : (TopCat.toSSet.obj PA).obj n) :
      (TopCat.toSSet.map d).app n ((TopCat.toSSet.map m).app n s) =
        (TopCat.toSSet.map g).app n ((TopCat.toSSet.map b).app n s) := by
    have h := TopCat.toSSet.congr_map hd
    simp only [Functor.map_comp] at h
    exact congrArg (fun k ↦ k s) (NatTrans.congr_app h n)
  constructor
  · intro s t h
    have h₁ := hf.1 ((hca s).symm.trans ((congrArg ((TopCat.toSSet.map c).app n) h).trans (hca t)))
    have h₂ := hg.1 ((hdb s).symm.trans ((congrArg ((TopCat.toSSet.map d).app n) h).trans (hdb t)))
    apply (PA.toSSetObjEquiv n).injective
    ext v : 1
    exact Prod.ext (congrArg (fun k ↦ A.toSSetObjEquiv n k v) h₁)
      (congrArg (fun k ↦ C.toSSetObjEquiv n k v) h₂)
  · intro t
    obtain ⟨s₁, hs₁⟩ := hf.2 ((TopCat.toSSet.map c).app n t)
    obtain ⟨s₂, hs₂⟩ := hg.2 ((TopCat.toSSet.map d).app n t)
    let s := (PA.toSSetObjEquiv n).symm ((A.toSSetObjEquiv n s₁).prodMk (C.toSSetObjEquiv n s₂))
    have ha : (TopCat.toSSet.map a).app n s = s₁ := by
      apply (A.toSSetObjEquiv n).injective
      ext v
      change ((PA.toSSetObjEquiv n) s v).1 = _
      simp only [s, Equiv.apply_symm_apply]
      rfl
    have hb : (TopCat.toSSet.map b).app n s = s₂ := by
      apply (C.toSSetObjEquiv n).injective
      ext v
      change ((PA.toSSetObjEquiv n) s v).2 = _
      simp only [s, Equiv.apply_symm_apply]
      rfl
    refine ⟨s, (PB.toSSetObjEquiv n).injective ?_⟩
    ext v : 1
    have h₁ := (hca s).trans ((congrArg ((TopCat.toSSet.map f).app n) ha).trans hs₁)
    have h₂ := (hdb s).trans ((congrArg ((TopCat.toSSet.map g).app n) hb).trans hs₂)
    exact Prod.ext (congrArg (fun k ↦ B.toSSetObjEquiv n k v) h₁)
      (congrArg (fun k ↦ D.toSSetObjEquiv n k v) h₂)

private theorem homotopyEquiv_homologyIso {A B : TopCat.{u}} (e : @HomotopyEquiv A B A.str B.str) (n : ℕ) :
    IsIso (Hmap (TopCat.ofHom e.toFun) n) :=
  (P202.PrismHomotopy.homologyIso ℤ ℤ (TopCat.ofHom e.toFun)
    (TopCat.ofHom e.invFun) e.left_inv.some e.right_inv.some (n : ℤ)).1

private def segalHomotopyEquiv (X : ReducedSimplicialBar.{u}) (hX : IsSegal X) (n : ℕ) :
    @HomotopyEquiv (row X n) (realizedBarPower X n) (row X n).str (realizedBarPower X n).str := by
  let f := SSet.toTop.map (segalMap X n)
  let h := KTheoryFoundations.Topology.realizationWhitehead f.hom (hX n)
  let e : HomotopyEquiv (SSet.toTop.obj (X.rows.obj (op ⦋n⦌))) (SSet.toTop.obj (segalTarget X n)) :=
    ⟨f.hom, h.choose, h.choose_spec.1, h.choose_spec.2⟩
  letI := KTheoryFoundations.Topology.realizedBarPowerComparison_isIso X n
  exact (TopCat.homeoOfIso (realizationIso (X.rows.obj (op ⦋n⦌)))).toHomotopyEquiv.trans
    (e.trans ((TopCat.homeoOfIso (realizationIso (segalTarget X n))).symm.toHomotopyEquiv.trans
      (TopCat.homeoOfIso (asIso (realizedBarPowerComparison X n))).toHomotopyEquiv))

private theorem segalHomotopyEquiv_coordinate (X : ReducedSimplicialBar.{u}) (hX : IsSegal X)
    (n : ℕ) (x : row X n) (i : Fin n) :
    segalHomotopyEquiv X hX n x i = barMap X (mkOfSucc i) x := by
  let K := DerivedBarSegalComparisonSpec.kRealization
  let f := segalMap X n
  let π := DerivedBarSegalComparisonSpec.powerProjection (X.rows.obj (op ⦋1⦌)) i
  change K.map π (K.map f x) = _
  have hf : f ≫ π = X.rows.map (mkOfSucc i).op := rfl
  exact congrArg (fun (a : row X n ⟶ row X 1) ↦ a x)
    ((K.map_comp f π).symm.trans (K.congr_map hf))

private def productInputEquiv (X : ReducedSimplicialBar.{u}) (hX : IsSegal X) :
    @HomotopyEquiv (row X 2) (kification (productSpace (monoidSpace X) (monoidSpace X)))
      (row X 2).str (kification (productSpace (monoidSpace X) (monoidSpace X))).str :=
  (segalHomotopyEquiv X hX 2).trans (TopCat.homeoOfIso (binaryPowerIso (monoidSpace X))).toHomotopyEquiv

private theorem productInput_factor (X : ReducedSimplicialBar.{u}) (hX : IsSegal X) :
    productInput X =
      @TopCat.ofHom _ _ (row X 2).str (kification (productSpace (monoidSpace X) (monoidSpace X))).str
        (productInputEquiv X hX).toFun ≫ kifyForget.app (productSpace (monoidSpace X) (monoidSpace X)) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact Prod.ext (segalHomotopyEquiv_coordinate X hX 2 x 0).symm
    (segalHomotopyEquiv_coordinate X hX 2 x 1).symm

private theorem productMap_comp_apply {A B C D E F : TopCat.{u}}
    (f : A ⟶ B) (g : C ⟶ D) (h : B ⟶ E) (k : D ⟶ F) :
    productMap (f ≫ h) (g ≫ k) = productMap f g ≫ productMap h k := by
  ext x
  rfl

private theorem productInput_prod_left_iso (X : ReducedSimplicialBar.{u}) (hX : IsSegal X)
    (A : TopCat.{u}) (n : ℕ) : IsIso (Hmap (productMap (productInput X) (𝟙 A)) n) := by
  let E := productInputEquiv X hX
  let B := productSpace (monoidSpace X) (monoidSpace X)
  have h₁ := homotopyEquiv_homologyIso (A := productSpace (row X 2) A)
    (B := productSpace (kification B) A)
    (E.prodCongr (ContinuousMap.HomotopyEquiv.refl A)) n
  have h₁' : IsIso (Hmap (productMap (@TopCat.ofHom _ _ (row X 2).str (kification B).str E.toFun) (𝟙 A)) n) := h₁
  have := kifyForget_singularIso B
  have := prodMap_singularIso (kifyForget.app B) (𝟙 A)
  have := Hmap_iso_of_singularIso (productMap (kifyForget.app B) (𝟙 A)) n
  nth_rewrite 1 [productInput_factor X hX]
  rw [← Category.id_comp (𝟙 A), productMap_comp_apply]
  change IsIso ((TopologyModelSpec.integralHomology (n : ℤ)).map (_ ≫ _))
  rw [Functor.map_comp]
  infer_instance

private theorem productInput_prod_right_iso (X : ReducedSimplicialBar.{u}) (hX : IsSegal X)
    (A : TopCat.{u}) (n : ℕ) : IsIso (Hmap (productMap (𝟙 A) (productInput X)) n) := by
  let E := productInputEquiv X hX
  let B := productSpace (monoidSpace X) (monoidSpace X)
  have h₁ := homotopyEquiv_homologyIso (A := productSpace A (row X 2))
    (B := productSpace A (kification B))
    ((ContinuousMap.HomotopyEquiv.refl A).prodCongr E) n
  have h₁' : IsIso (Hmap (productMap (𝟙 A) (@TopCat.ofHom _ _ (row X 2).str (kification B).str E.toFun)) n) := h₁
  have := kifyForget_singularIso B
  have := prodMap_singularIso (𝟙 A) (kifyForget.app B)
  have := Hmap_iso_of_singularIso (productMap (𝟙 A) (kifyForget.app B)) n
  nth_rewrite 1 [productInput_factor X hX]
  rw [← Category.id_comp (𝟙 A), productMap_comp_apply]
  change IsIso ((TopologyModelSpec.integralHomology (n : ℤ)).map (_ ≫ _))
  rw [Functor.map_comp]
  infer_instance

private def tripleInput (X : ReducedSimplicialBar.{u}) :
    row X 3 ⟶ productSpace (productSpace (monoidSpace X) (monoidSpace X)) (monoidSpace X) :=
  let p (i : Fin 3) := barMap X (mkOfSucc i)
  @TopCat.ofHom _ _ (row X 3).str _ ⟨fun x ↦ ((p 0 x, p 1 x), p 2 x),
    ( (p 0).hom.continuous.prodMk (p 1).hom.continuous).prodMk (p 2).hom.continuous⟩

private def tripleHomeo (A : TopCat.{u}) :
    (Fin 3 → A) ≃ₜ ((A × A) × A) where
  toFun x := ((x 0, x 1), x 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk (continuous_apply 2)
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd

private theorem tripleInput_homologyIso (X : ReducedSimplicialBar.{u}) (hX : IsSegal X)
    (n : ℕ) : IsIso (Hmap (tripleInput X) n) := by
  let A := monoidSpace X
  let B := productSpace (productSpace A A) A
  let e := kifyFunctor.mapIso (TopCat.isoOfHomeo (X := TopCat.of (Fin 3 → A)) (Y := B)
    (tripleHomeo A))
  let E := (segalHomotopyEquiv X hX 3).trans (TopCat.homeoOfIso e).toHomotopyEquiv
  have he : tripleInput X = TopCat.ofHom E.toFun ≫ kifyForget.app B := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Prod.ext (Prod.ext (segalHomotopyEquiv_coordinate X hX 3 x 0).symm
      (segalHomotopyEquiv_coordinate X hX 3 x 1).symm)
      (segalHomotopyEquiv_coordinate X hX 3 x 2).symm
  rw [he]
  have := homotopyEquiv_homologyIso E n
  have := kifyForget_homologyIso B (n : ℤ)
  change IsIso ((TopologyModelSpec.integralHomology (n : ℤ)).map (_ ≫ _))
  rw [Functor.map_comp]
  infer_instance

private def pairMap {A B C : TopCat.{u}} (f : A ⟶ B) (g : A ⟶ C) :
    A ⟶ productSpace B C :=
  TopCat.ofHom ⟨fun x ↦ (f x, g x), f.hom.continuous.prodMk g.hom.continuous⟩

private def leftSpine (X : ReducedSimplicialBar.{u}) :
    row X 3 ⟶ productSpace (row X 2) (monoidSpace X) :=
  pairMap (barMap X (δ (3 : Fin 4))) (barMap X (mkOfSucc (2 : Fin 3)))

private def rightSpine (X : ReducedSimplicialBar.{u}) :
    row X 3 ⟶ productSpace (monoidSpace X) (row X 2) :=
  pairMap (barMap X (mkOfSucc (0 : Fin 3))) (barMap X (δ (0 : Fin 4)))

private theorem leftSpine_input (X : ReducedSimplicialBar.{u}) :
    leftSpine X ≫ productMap (productInput X) (𝟙 (monoidSpace X)) = tripleInput X := by
  have h₀ : barMap X (δ (3 : Fin 4)) ≫ barMap X (mkOfSucc (0 : Fin 2)) =
      barMap X (mkOfSucc (0 : Fin 3)) := by
    rw [barMap_comp]
    congr 1
    decide
  have h₁ : barMap X (δ (3 : Fin 4)) ≫ barMap X (mkOfSucc (1 : Fin 2)) =
      barMap X (mkOfSucc (1 : Fin 3)) := by
    rw [barMap_comp]
    congr 1
    decide
  ext x : 1
  exact Prod.ext (Prod.ext (congrArg (fun f ↦ f x) h₀) (congrArg (fun f ↦ f x) h₁)) rfl

private theorem rightSpine_input (X : ReducedSimplicialBar.{u}) :
    rightSpine X ≫ productMap (𝟙 (monoidSpace X)) (productInput X) =
      tripleInput X ≫ productAssoc (monoidSpace X) (monoidSpace X) (monoidSpace X) := by
  have h₁ : barMap X (δ (0 : Fin 4)) ≫ barMap X (mkOfSucc (0 : Fin 2)) =
      barMap X (mkOfSucc (1 : Fin 3)) := by
    rw [barMap_comp]
    congr 1
    decide
  have h₂ : barMap X (δ (0 : Fin 4)) ≫ barMap X (mkOfSucc (1 : Fin 2)) =
      barMap X (mkOfSucc (2 : Fin 3)) := by
    rw [barMap_comp]
    congr 1
    decide
  ext x : 1
  exact Prod.ext rfl (Prod.ext (congrArg (fun f ↦ f x) h₁) (congrArg (fun f ↦ f x) h₂))

private theorem leftSpine_output (X : ReducedSimplicialBar.{u}) :
    leftSpine X ≫ productMap (productOutput X) (𝟙 (monoidSpace X)) =
      barMap X (δ (1 : Fin 4)) ≫ productInput X := by
  have h₀ : barMap X (δ (3 : Fin 4)) ≫ productOutput X =
      barMap X (δ (1 : Fin 4)) ≫ barMap X (mkOfSucc (0 : Fin 2)) := by
    change _ ≫ barMap X (δ (1 : Fin 3)) = _
    rw [barMap_comp, barMap_comp]
    congr 1
    decide
  have h₁ : barMap X (mkOfSucc (2 : Fin 3)) =
      barMap X (δ (1 : Fin 4)) ≫ barMap X (mkOfSucc (1 : Fin 2)) := by
    rw [barMap_comp]
    congr 1
    decide
  ext x : 1
  exact Prod.ext (congrArg (fun f ↦ f x) h₀) (congrArg (fun f ↦ f x) h₁)

private theorem rightSpine_output (X : ReducedSimplicialBar.{u}) :
    rightSpine X ≫ productMap (𝟙 (monoidSpace X)) (productOutput X) =
      barMap X (δ (2 : Fin 4)) ≫ productInput X := by
  have h₀ : barMap X (mkOfSucc (0 : Fin 3)) =
      barMap X (δ (2 : Fin 4)) ≫ barMap X (mkOfSucc (0 : Fin 2)) := by
    rw [barMap_comp]
    congr 1
    decide
  have h₁ : barMap X (δ (0 : Fin 4)) ≫ productOutput X =
      barMap X (δ (2 : Fin 4)) ≫ barMap X (mkOfSucc (1 : Fin 2)) := by
    change _ ≫ barMap X (δ (1 : Fin 3)) = _
    rw [barMap_comp, barMap_comp]
    congr 1
    decide
  ext x : 1
  exact Prod.ext (congrArg (fun f ↦ f x) h₀) (congrArg (fun f ↦ f x) h₁)

private theorem middleFaces_comp (X : ReducedSimplicialBar.{u}) :
    barMap X (δ (1 : Fin 4)) ≫ productOutput X =
      barMap X (δ (2 : Fin 4)) ≫ productOutput X := by
  change _ ≫ barMap X (δ (1 : Fin 3)) = _ ≫ barMap X (δ (1 : Fin 3))
  rw [barMap_comp, barMap_comp]
  congr 1
  decide

private theorem unit_degeneracy_slice (X : ReducedSimplicialBar.{u}) (i : Fin 2) :
    barMap X (SimplexCategory.σ i) ≫ productInput X =
      if i = 0 then sliceLeft (monoidalUnit (realizedRows X))
      else sliceRight (monoidalUnit (realizedRows X)) := by
  classical
  have unit_at (j : Fin 2) (x : monoidSpace X) :
      barMap X (SimplexCategory.σ (0 : Fin 1) ≫ δ j) x = monoidalUnit (realizedRows X) := by
    rw [← barMap_comp]
    change barMap X (SimplexCategory.σ (0 : Fin 1)) (barMap X (δ j) x) = _
    rw [(realizedRows X).eq_zero (barMap X (δ j) x)]
    rfl
  have id_at (x : monoidSpace X) : barMap X (𝟙 ⦋1⦌) x = x :=
    congrArg (fun (f : monoidSpace X ⟶ monoidSpace X) ↦ f x)
      ((realizedRows X).space.map_id (op ⦋1⦌))
  have comp_at (i : Fin 2) (x : monoidSpace X) :
      ((barMap X (SimplexCategory.σ i) ≫ productInput X) x : monoidSpace X × monoidSpace X) =
        (barMap X (mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ i) x,
          barMap X (mkOfSucc (1 : Fin 2) ≫ SimplexCategory.σ i) x) := by
    rw [← barMap_comp, ← barMap_comp]
    rfl
  fin_cases i
  · change _ = sliceLeft _
    ext x : 1
    rw [comp_at]
    have h₀ : mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ δ (1 : Fin 2) := by decide
    have h₁ : mkOfSucc (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
    change (barMap X (mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 2)) x,
      barMap X (mkOfSucc (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 2)) x) = _
    rw [h₀, h₁]
    exact Prod.ext (unit_at 1 x) (id_at x)
  · change _ = sliceRight _
    ext x : 1
    rw [comp_at]
    have h₀ : mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by decide
    have h₁ : mkOfSucc (1 : Fin 2) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ δ (0 : Fin 2) := by decide
    change (barMap X (mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ (1 : Fin 2)) x,
      barMap X (mkOfSucc (1 : Fin 2) ≫ SimplexCategory.σ (1 : Fin 2)) x) = _
    rw [h₀, h₁]
    exact Prod.ext (id_at x) (unit_at 0 x)

private theorem unit_degeneracy_output (X : ReducedSimplicialBar.{u}) (i : Fin 2) :
    barMap X (SimplexCategory.σ i) ≫ productOutput X = 𝟙 (monoidSpace X) := by
  change _ ≫ barMap X (δ (1 : Fin 3)) = _
  rw [barMap_comp]
  have h : δ (1 : Fin 3) ≫ SimplexCategory.σ i = 𝟙 ⦋1⦌ := by fin_cases i <;> decide
  rw [h]
  exact (realizedRows X).space.map_id _

variable (X : ReducedSimplicialBar.{u}) (hX : IsSegal X)

private noncomputable def inputInv (n : ℕ) :
    (TopologyModelSpec.integralHomology (n : ℤ)).obj
        (productSpace (monoidSpace X) (monoidSpace X)) ⟶
      (TopologyModelSpec.integralHomology (n : ℤ)).obj (row X 2) :=
  letI := productInputHomologyIso X hX n
  inv (Hmap (productInput X) n)

private theorem inputInv_right (n : ℕ)
    (a : H (productSpace (monoidSpace X) (monoidSpace X)) n) :
    Hmap (productInput X) n (inputInv X hX n a) = a := by
  letI := productInputHomologyIso X hX n
  exact congrArg (fun f ↦ f a) (IsIso.inv_hom_id (Hmap (productInput X) n))

private theorem inputInv_left (n : ℕ) (a : H (row X 2) n) :
    inputInv X hX n (Hmap (productInput X) n a) = a := by
  letI := productInputHomologyIso X hX n
  exact congrArg (fun f ↦ f a) (IsIso.hom_inv_id (Hmap (productInput X) n))

private theorem source_unit_formula (i : Fin 2) (n : ℕ) (a : H (monoidSpace X) n) :
    Hmap (productOutput X) n
      (inputInv X hX n
        (Hmap (if i = 0 then sliceLeft (monoidalUnit (realizedRows X))
          else sliceRight (monoidalUnit (realizedRows X))) n a)) = a := by
  rw [← unit_degeneracy_slice, Hmap_comp_apply, inputInv_left,
    ← Hmap_comp_apply, unit_degeneracy_output]
  exact congrArg (fun f ↦ f a) ((TopologyModelSpec.integralHomology (n : ℤ)).map_id _)

private theorem inputInv_regrade {n m : ℕ} (h : n = m)
    (a : H (productSpace (monoidSpace X) (monoidSpace X)) n) :
    regrade h (inputInv X hX n a) = inputInv X hX m (regrade h a) := by
  subst m
  rfl

private theorem source_mul_assoc (p q r : ℕ) (a : H (monoidSpace X) p)
    (b : H (monoidSpace X) q) (c : H (monoidSpace X) r) :
    let h := fun n d ↦ Hmap (productOutput X) n (inputInv X hX n d)
    regrade (Nat.add_assoc p q r) (h _ (cross (p+q) r (h _ (cross p q a b)) c)) =
      h _ (cross p (q+r) a (h _ (cross q r b c))) := by
  intro h
  let A := monoidSpace X
  let d := (p+q)+r
  let d' := p+(q+r)
  let z₁ := inputInv X hX (p+q) (cross p q a b)
  let z₂ := inputInv X hX (q+r) (cross q r b c)
  let e := Nat.add_assoc p q r
  letI := tripleInput_homologyIso X hX d
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (Hmap (tripleInput X) d)).2
    (cross (p+q) r (cross p q a b) c)
  let z' : H (row X 3) d' := regrade e z
  have hz' : Hmap (tripleInput X ≫ productAssoc A A A) d' z' =
      cross p (q+r) a (cross q r b c) := by
    change Hmap (tripleInput X ≫ productAssoc A A A) d' (regrade e z) = _
    rw [← regrade_Hmap, Hmap_comp_apply, hz]
    exact crossAssociative A A A p q r a b c
  have idH (n : ℕ) (a : H A n) : Hmap (𝟙 A) n a = a :=
    congrArg (fun f ↦ f a) ((TopologyModelSpec.integralHomology (n : ℤ)).map_id A)
  have h₁ : Hmap (leftSpine X) d z = cross (p+q) r z₁ c := by
    letI := productInput_prod_left_iso X hX A d
    apply (ConcreteCategory.bijective_of_isIso (Hmap (productMap (productInput X) (𝟙 A)) d)).1
    rw [← Hmap_comp_apply, leftSpine_input, hz, cross_naturality, idH]
    change _ = cross (p+q) r (Hmap (productInput X) (p+q)
      (inputInv X hX (p+q) (cross p q a b))) c
    rw [inputInv_right]
  have h₂ : Hmap (rightSpine X) d' z' = cross p (q+r) a z₂ := by
    letI := productInput_prod_right_iso X hX A d'
    apply (ConcreteCategory.bijective_of_isIso (Hmap (productMap (𝟙 A) (productInput X)) d')).1
    rw [← Hmap_comp_apply, rightSpine_input, hz', cross_naturality, idH]
    change _ = cross p (q+r) a (Hmap (productInput X) (q+r)
      (inputInv X hX (q+r) (cross q r b c)))
    rw [inputInv_right]
  have hleft : Hmap (productInput X) d (Hmap (barMap X (δ (1 : Fin 4))) d z) =
      cross (p+q) r (Hmap (productOutput X) (p+q) z₁) c := by
    rw [← Hmap_comp_apply, ← leftSpine_output, Hmap_comp_apply, h₁, cross_naturality, idH]
  have hright : Hmap (productInput X) d' (Hmap (barMap X (δ (2 : Fin 4))) d' z') =
      cross p (q+r) a (Hmap (productOutput X) (q+r) z₂) := by
    rw [← Hmap_comp_apply, ← rightSpine_output, Hmap_comp_apply, h₂, cross_naturality, idH]
  change regrade e (Hmap (productOutput X) d (inputInv X hX d
    (cross (p+q) r (Hmap (productOutput X) (p+q) z₁) c))) =
    Hmap (productOutput X) d' (inputInv X hX d'
      (cross p (q+r) a (Hmap (productOutput X) (q+r) z₂)))
  rw [← hleft, ← hright, inputInv_left, inputInv_left,
    ← Hmap_comp_apply, ← Hmap_comp_apply, middleFaces_comp, regrade_Hmap]

theorem sourcePontryagin : PontryaginHomologySpec.sourcePontryagin.{u} := by
  intro X hX
  let A := monoidSpace X
  let e := pointClass A (monoidalUnit (realizedRows X))
  let h (n : ℕ) := (Hmap (productOutput X) n).hom.comp (inputInv X hX n).hom
  have leftUnit (n : ℕ) (a : H A n) :
      regrade (Nat.zero_add n) (h _ (cross 0 n e a)) = a := by
    change regrade (Nat.zero_add n) (Hmap (productOutput X) (0+n)
      (inputInv X hX (0+n) (cross 0 n e a))) = a
    rw [regrade_Hmap, inputInv_regrade, crossPointLeft]
    simpa only [ite_true] using source_unit_formula X hX 0 n a
  have rightUnit (n : ℕ) (a : H A n) : h _ (cross n 0 a e) = a := by
    change Hmap (productOutput X) n (inputInv X hX n (cross n 0 a e)) = a
    rw [crossPointRight]
    simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false] using source_unit_formula X hX 1 n a
  refine ⟨gradedRingOfProduct e h leftUnit rightUnit (source_mul_assoc X hX), rfl, ?_⟩
  intro p q a b
  refine ⟨inputInv X hX _ (cross p q a b), inputInv_right X hX _ _, ?_⟩
  intro c hc
  change Hmap (productOutput X) _ (inputInv X hX _ (cross p q a b)) = _
  rw [← hc, inputInv_left]

end SegalProducts

end KTheoryFoundations.PontryaginHomology
