import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.AlgebraicTensorComparison

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory
open scoped TensorProduct DirectSum
open P103.Specs.Ch10.Complexes (cycles Homology homologyClass homologyMap)
open P103.Specs.Ch11.TorBalance P103.Specs.Ch11.KunnethSequence
open P103.Specs.Ch11.KunnethFreeSplitting
open P103.Specs.Ch11.ExtTorDefinitions (tensorMap scalarMap)
open P103.Ch11.FlatResolutions (ordinaryProjection ordinaryProjection_d ordinaryProjection_inclusion
  ordinaryProjection_inclusion_ne)
open P103.Ch11.KunnethFlatColumns (ordinary_reconstruction)
open P202.TopologicalKunneth (balancedTensorCongr quotientCyclesEquiv quotientCyclesEquiv_val
  quotientHomologyEquiv quotientHomologyEquiv_class quotientHomologyEquiv_natural
  scalarChainMap_homology restriction_homologyπ rightFunctor_homologyπ)

namespace Top03.Products.AlgebraicTensorComparison

open AlgebraicTensorComparisonSpec
open P202.ThomClass (tensorTotalBoundary tensorLeftBoundary tensorRightBoundary
  tensorTotalMap totalTensorMap)

universe u v
variable {R : Type u} [CommRing R]

private def balancedEquiv (A B : ModuleCat.{max u v} R) :
    P103.BalancedTensor.Tensor R ((commRightFunctor R).obj A) B ≃ₗ[ℤ] A ⊗[R] B := by
  letI opModule : Module Rᵐᵒᵖ A := ((commRightFunctor R).obj A).isModule
  letI : SMul Rᵐᵒᵖ A := opModule.toSMul
  letI : IsCentralScalar R A := ⟨fun _ _ => rfl⟩
  exact (P103.BalancedTensor.commAddEquiv (K := R) (A := A) (B := B)).toIntLinearEquiv

private theorem balancedEquiv_map {A B A' B' : ModuleCat.{max u v} R}
    (f : A ⟶ A') (g : B ⟶ B')
    (z : P103.BalancedTensor.Tensor R ((commRightFunctor R).obj A) B) :
    balancedEquiv A' B' (tensorMap ((commRightFunctor R).map f).hom g.hom z) =
      TensorProduct.map f.hom g.hom (balancedEquiv A B z) := by
  induction z using P103.BalancedTensor.induction_on with
  | h0 => simp only [map_zero]
  | ht a b => rfl
  | ha a b ha hb => simp only [map_add, ha, hb]

/-- Degreewise comparison using P103's ordinary projections and inclusions. -/
def degreeCoordinates (C D : Chain.{u,v} R) (n : ℕ) :
    (BalancedTotal R C D).X n ≃ₗ[ℤ] P202.ThomClass.TensorTotal R C D n where
  toFun z i := balancedEquiv (C.X i.val.1) (D.X i.val.2)
    (ordinaryProjection (commRightOrdinaryComplex C) D i.val.1 i.val.2 n i.property z)
  invFun z := ∑ i : Diagonal n,
    ordinaryInclusion (commRightOrdinaryComplex C) D i.val.1 i.val.2 n i.property
      ((balancedEquiv (C.X i.val.1) (D.X i.val.2)).symm (z i))
  left_inv z := by
    simpa only [LinearEquiv.symm_apply_apply] using
      ordinary_reconstruction (commRightOrdinaryComplex C) D n z
  right_inv z := by
    classical
    funext i
    simp only [map_sum]
    rw [Finset.sum_eq_single i]
    · rw [ordinaryProjection_inclusion, LinearEquiv.apply_symm_apply]
    · intro j _ hj
      have hne : j.val.1 ≠ i.val.1 ∨ j.val.2 ≠ i.val.2 := by
        by_contra! h
        exact hj (Subtype.ext (Prod.ext h.1 h.2))
      rw [ordinaryProjection_inclusion_ne _ _ _ _ _ _ _ _ _ hne, map_zero]
    · simp
  map_add' x y := by funext i; rw [map_add, map_add]; rfl
  map_smul' r x := by
    funext i
    exact ((balancedEquiv (C.X i.val.1) (D.X i.val.2)).toLinearMap.comp
      (ordinaryProjection (commRightOrdinaryComplex C) D i.val.1 i.val.2 n i.property)).map_smul r x

private theorem degreeCoordinates_boundary (C D : Chain.{u,v} R) (n : ℕ)
    (z : (BalancedTotal R C D).X (n+1)) :
    degreeCoordinates C D n ((BalancedTotal R C D).d (n+1) n z) =
      tensorTotalBoundary R C D n (degreeCoordinates C D (n+1) z) := by
  funext i
  have hd := LinearMap.congr_fun
    (ordinaryProjection_d (commRightOrdinaryComplex C) D i.val.1 i.val.2 n i.property) z
  dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at hd
  change balancedEquiv (C.X i.val.1) (D.X i.val.2) _ = _
  rw [hd, map_add, Units.smul_def, map_zsmul, Int.coe_negOnePow_natCast]
  change _ = tensorLeftBoundary R C D i.val.1 i.val.2
      (balancedEquiv (C.X (i.val.1+1)) (D.X i.val.2) _) +
    (-1 : ℤ)^i.val.1 • tensorRightBoundary R C D i.val.1 i.val.2
      (balancedEquiv (C.X i.val.1) (D.X (i.val.2+1)) _)
  congr 1
  · exact balancedEquiv_map (C.d (i.val.1+1) i.val.1) (𝟙 (D.X i.val.2)) _
  · exact congrArg ((-1 : ℤ)^i.val.1 • ·)
      (balancedEquiv_map (𝟙 (C.X i.val.1)) (D.d (i.val.2+1) i.val.2) _)

/-- The algebraic balanced total is the scalar restriction of the signed R-linear total. -/
def totalIso (C D : Chain.{u,v} R) : TotalIso C D :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    ((degreeCoordinates C D n).toAddEquiv.toIntLinearEquiv
      (modM := ((BalancedTotal R C D).X n).isModule)
      (modM₂ := (((integerComplex R).obj (TensorTotal R C D)).X n).isModule)).toModuleIso)
    (by
      intro n m h
      change m + 1 = n at h
      subst n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      simp only [Functor.mapHomologicalComplex_obj_d, P202.ThomClass.totalTensorComplex,
        ChainComplex.of_d, ModuleCat.hom_comp, LinearMap.comp_apply]
      exact (degreeCoordinates_boundary C D m z).symm)

theorem totalIso_inclusion (C D : Chain.{u,v} R) (p q n : ℕ)
    (h : p + q = n) (a : C.X p) (b : D.X q) :
    (totalIso C D).hom.f n
      (ordinaryInclusion (commRightOrdinaryComplex C) D p q n h
        (P103.BalancedTensor.tmul R a b)) =
      LinearMap.single R (fun i : Diagonal n => C.X i.val.1 ⊗[R] D.X i.val.2)
        ⟨(p, q), h⟩ (a ⊗ₜ[R] b) := by
  classical
  funext i
  by_cases hi : i = (⟨(p,q),h⟩ : Diagonal n)
  · subst i
    change balancedEquiv (C.X p) (D.X q) _ = _
    rw [ordinaryProjection_inclusion]
    simp only [LinearMap.single_apply, Pi.single_eq_same]
    rfl
  · have hne : p ≠ i.val.1 ∨ q ≠ i.val.2 := by
      by_contra! h'
      exact hi (Subtype.ext (Prod.ext h'.1.symm h'.2.symm))
    change balancedEquiv (C.X i.val.1) (D.X i.val.2) _ = _
    rw [ordinaryProjection_inclusion_ne _ _ _ _ _ _ _ _ _ hne]
    simp only [map_zero, LinearMap.single_apply, Pi.single_eq_of_ne hi]

theorem totalIso_natural {C D C' D' : Chain.{u,v} R} (f : C ⟶ C') (g : D ⟶ D') :
    mapBalancedTotal f g ≫ (totalIso C' D').hom =
      (totalIso C D).hom ≫ (integerComplex R).map (totalTensorMap R f g) := by
  ext n z
  funext i
  have hp := P103.Ch11.KunnethTotalConnector.projection_totalMap
    (commRightOrdinaryMap f) g i.val.1 i.val.2 n i.property z
  exact (congrArg (balancedEquiv (C'.X i.val.1) (D'.X i.val.2)) hp).trans
    (balancedEquiv_map (f.f i.val.1) (g.f i.val.2) _)

theorem totalIso_scalar (C D : Chain.{u,v} R) (r : R) :
    scaleBalancedTotal C D r ≫ (totalIso C D).hom =
      (totalIso C D).hom ≫ (integerComplex R).map (scalarChainMap (TensorTotal R C D) r) := by
  ext n z
  funext i
  let A := commRightOrdinaryComplex C
  let e := balancedEquiv (C.X i.val.1) (D.X i.val.2)
  have hp := P103.Ch11.KunnethTotalConnector.projection_totalMap
    (𝟙 A) (scalarChainMap D r) i.val.1 i.val.2 n i.property z
  refine (congrArg e hp).trans ?_
  change e (tensorMap LinearMap.id (scalarMap (D.X i.val.2) r).hom
    (ordinaryProjection A D i.val.1 i.val.2 n i.property z)) =
      r • e (ordinaryProjection A D i.val.1 i.val.2 n i.property z)
  generalize ordinaryProjection A D i.val.1 i.val.2 n i.property z = t
  induction t using P103.BalancedTensor.induction_on with
  | h0 => simp only [map_zero, smul_zero]
  | ht a b =>
    let a' : C.X i.val.1 := a
    exact TensorProduct.tmul_smul r a' b
  | ha a b ha hb => simp only [map_add, ha, hb, smul_add]

theorem totalCycle_val {C D : Chain.{u,v} R} (e : TotalIso C D) (n : ℕ)
    (z : cycles (BalancedTotal R C D) n) :
    (TensorTotal R C D).iCycles n (totalCycle e n z) = e.hom.f n z.val := by
  let w := HomologicalComplex.cyclesMap e.hom n (quotientCyclesEquiv ℤ _ n z)
  have hi := congrArg (fun f => f.hom w)
    (((TensorTotal R C D).sc n).mapCyclesIso_hom_iCycles (integerRestriction R))
  change (TensorTotal R C D).iCycles n (totalCycle e n z) = _ at hi
  rw [hi]
  have hc := congrArg (fun f => f.hom (quotientCyclesEquiv ℤ _ n z))
    (HomologicalComplex.cyclesMap_i e.hom n)
  change _ = (e.hom.f n).hom ((BalancedTotal R C D).iCycles n
    (quotientCyclesEquiv ℤ _ n z)) at hc
  rw [quotientCyclesEquiv_val] at hc
  exact hc

private theorem totalHomology_apply {C D : Chain.{u,v} R} (e : TotalIso C D) (n : ℕ)
    (x : Homology (BalancedTotal R C D) n) :
    totalHomology e n x = (((TensorTotal R C D).sc n).mapHomologyIso (integerRestriction R)).hom
      (HomologicalComplex.homologyMap e.hom n (quotientHomologyEquiv ℤ _ n x)) := rfl

theorem totalHomology_class {C D : Chain.{u,v} R} (e : TotalIso C D) (n : ℕ)
    (z : cycles (BalancedTotal R C D) n) :
    totalHomology e n (homologyClass _ n z) =
      (TensorTotal R C D).homologyπ n (totalCycle e n z) := by
  let w := HomologicalComplex.cyclesMap e.hom n (quotientCyclesEquiv ℤ _ n z)
  rw [totalHomology_apply, quotientHomologyEquiv_class]
  have hn := congrArg (fun f => f.hom (quotientCyclesEquiv ℤ _ n z))
    (HomologicalComplex.homologyπ_naturality e.hom n)
  change HomologicalComplex.homologyMap e.hom n
      ((BalancedTotal R C D).homologyπ n (quotientCyclesEquiv ℤ _ n z)) = _ at hn
  erw [hn]
  exact congrArg (fun f => f.hom w) (restriction_homologyπ R (TensorTotal R C D) n)

private theorem totalHomology_natural_of_square {C D C' D' : Chain.{u,v} R}
    {e : TotalIso C D} {e' : TotalIso C' D'}
    (f : BalancedTotal R C D ⟶ BalancedTotal R C' D')
    (g : TensorTotal R C D ⟶ TensorTotal R C' D')
    (h : f ≫ e'.hom = e.hom ≫ (integerComplex R).map g)
    (n : ℕ) (x : Homology (BalancedTotal R C D) n) :
    totalHomology e' n (homologyMap f n x) =
      HomologicalComplex.homologyMap g n (totalHomology e n x) := by
  let y := quotientHomologyEquiv ℤ (BalancedTotal R C D) n x
  have hh := congrArg (fun (k : BalancedTotal R C D ⟶
      (integerComplex R).obj (TensorTotal R C' D')) =>
    (HomologicalComplex.homologyMap k n).hom y) h
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at hh
  rw [totalHomology_apply, totalHomology_apply]
  erw [quotientHomologyEquiv_natural, hh]
  exact congrArg (fun t => t.hom (HomologicalComplex.homologyMap e.hom n y))
    (ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map g) (integerRestriction R))

theorem totalHomology_natural {C D C' D' : Chain.{u,v} R} (f : C ⟶ C') (g : D ⟶ D')
    (n : ℕ) (x : Homology (BalancedTotal R C D) n) :
    totalHomology (totalIso C' D') n (homologyMap (mapBalancedTotal f g) n x) =
      HomologicalComplex.homologyMap (totalTensorMap R f g) n
        (totalHomology (totalIso C D) n x) :=
  totalHomology_natural_of_square _ _ (totalIso_natural f g) n x

theorem totalHomology_scalar (C D : Chain.{u,v} R) (n : ℕ) (r : R)
    (x : Homology (BalancedTotal R C D) n) :
    totalHomology (totalIso C D) n (totalScalar (commRightOrdinaryComplex C) D n r x) =
      r • totalHomology (totalIso C D) n x :=
  (totalHomology_natural_of_square _ _ (totalIso_scalar C D r) n x).trans
    (scalarChainMap_homology R (TensorTotal R C D) n r _)

theorem totalComparison : totalComparisonType.{u,v} := by
  intro R _
  exact ⟨totalIso, totalIso_inclusion, @totalIso_natural R _,
    totalIso_scalar, fun C D n z => ⟨totalCycle_val (totalIso C D) n z,
      totalHomology_class (totalIso C D) n z⟩, @totalHomology_natural R _,
    totalHomology_scalar⟩

theorem rightHomology_natural {C D : Chain.{u,v} R} (f : C ⟶ D) (n : ℕ) :
    ModuleCat.ofHom (homologyMap (commRightOrdinaryMap f) n) ≫ (rightHomology D n).hom =
      (rightHomology C n).hom ≫ (commRightFunctor R).map
        (HomologicalComplex.homologyMap f n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((D.sc n).mapHomologyIso (commRightFunctor R)).hom
    (quotientHomologyEquiv Rᵐᵒᵖ _ n (homologyMap (commRightOrdinaryMap f) n x)) = _
  rw [quotientHomologyEquiv_natural]
  exact congrArg (fun t => t.hom (quotientHomologyEquiv Rᵐᵒᵖ _ n x))
    (ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map f) (commRightFunctor R))

theorem rightCycle_val (C : Chain.{u,v} R) (n : ℕ)
    (z : cycles (commRightOrdinaryComplex C) n) :
    C.iCycles n (rightCycle C n z) = z.val := by
  have hi := congrArg (fun f => f.hom (quotientCyclesEquiv Rᵐᵒᵖ _ n z))
    ((C.sc n).mapCyclesIso_hom_iCycles (commRightFunctor R))
  exact hi.trans (quotientCyclesEquiv_val Rᵐᵒᵖ _ n z)

theorem rightHomology_class (C : Chain.{u,v} R) (n : ℕ)
    (z : cycles (commRightOrdinaryComplex C) n) :
    (rightHomology C n).hom (homologyClass _ n z) = C.homologyπ n (rightCycle C n z) := by
  change ((C.sc n).mapHomologyIso (commRightFunctor R)).hom
    (quotientHomologyEquiv Rᵐᵒᵖ _ n (homologyClass _ n z)) = _
  rw [quotientHomologyEquiv_class]
  exact congrArg (fun f => f.hom (quotientCyclesEquiv Rᵐᵒᵖ _ n z))
    (rightFunctor_homologyπ R C n)

theorem rightHomologyComparison : rightHomologyType.{u,v} := by
  intro R _
  exact ⟨@rightHomology_natural R _, fun C n z =>
    ⟨rightCycle_val C n z, rightHomology_class C n z⟩⟩


private def balancedHomologyEquiv (C D : Chain.{u,v} R) (p q : ℕ) :
    P103.BalancedTensor.Tensor R (Homology (commRightOrdinaryComplex C) p) (Homology D q)
      ≃+ C.homology p ⊗[R] D.homology q :=
  (balancedTensorCongr R (rightHomology C p).toLinearEquiv
    (quotientHomologyEquiv R D q)).trans (balancedEquiv (C.homology p) (D.homology q)).toAddEquiv

private theorem balancedHomologyEquiv_tmul (C D : Chain.{u,v} R) (p q : ℕ)
    (x : Homology (commRightOrdinaryComplex C) p) (y : Homology D q) :
    balancedHomologyEquiv C D p q (P103.BalancedTensor.tmul R x y) =
      (rightHomology C p).hom x ⊗ₜ[R] quotientHomologyEquiv R D q y := rfl

/-- The algebraic tensor diagonal has the categorical homology tensors as its summands. -/
def tensorDiagonalEquiv (C D : Chain.{u,v} R) (n : ℕ) :
    TensorDiagonal (commRightOrdinaryComplex C) D n ≃ₗ[ℤ] HomologyTensorSum C D n :=
  DirectSum.congrLinearEquiv (fun i : Diagonal n =>
    (balancedHomologyEquiv C D i.val.1 i.val.2).toIntLinearEquiv)

private theorem tensorDiagonalEquiv_lof (C D : Chain.{u,v} R) (n : ℕ) (i : Diagonal n)
    (z : TensorTerm (commRightOrdinaryComplex C) D i.val) :
    tensorDiagonalEquiv C D n (DirectSum.lof ℤ _ _ i z) =
      DirectSum.lof R _ (fun j : Diagonal n => C.homology j.val.1 ⊗[R] D.homology j.val.2) i
        (balancedHomologyEquiv C D i.val.1 i.val.2 z) := by
  dsimp only [tensorDiagonalEquiv]
  simp only [DirectSum.lof_eq_of]
  erw [DirectSum.map_of]
  rfl

theorem tensorDiagonalEquiv_tmul (C D : Chain.{u,v} R) (n : ℕ) (i : Diagonal n)
    (x : Homology (commRightOrdinaryComplex C) i.val.1) (y : Homology D i.val.2) :
    tensorDiagonalEquiv C D n (DirectSum.lof ℤ _ _ i (P103.BalancedTensor.tmul R x y)) =
      DirectSum.lof R _ (fun j : Diagonal n => C.homology j.val.1 ⊗[R] D.homology j.val.2) i
        ((rightHomology C i.val.1).hom x ⊗ₜ[R] quotientHomologyEquiv R D i.val.2 y) := by
  rw [tensorDiagonalEquiv_lof, balancedHomologyEquiv_tmul]

theorem tensorDiagonalEquiv_class (C D : Chain.{u,v} R) (n : ℕ) (i : Diagonal n)
    (x : cycles (commRightOrdinaryComplex C) i.val.1) (y : cycles D i.val.2) :
    tensorDiagonalEquiv C D n
      (DirectSum.lof ℤ _ _ i (P103.BalancedTensor.tmul R
        (homologyClass _ i.val.1 x) (homologyClass D i.val.2 y))) =
      DirectSum.lof R _ (fun j : Diagonal n => C.homology j.val.1 ⊗[R] D.homology j.val.2) i
        (C.homologyπ i.val.1 (rightCycle C i.val.1 x) ⊗ₜ[R]
          D.homologyπ i.val.2 (quotientCyclesEquiv R D i.val.2 y)) := by
  rw [tensorDiagonalEquiv_tmul, rightHomology_class, quotientHomologyEquiv_class]

theorem tensorDiagonalEquiv_natural {C D C' D' : Chain.{u,v} R} (f : C ⟶ C') (g : D ⟶ D')
    (n : ℕ) (z : TensorDiagonal (commRightOrdinaryComplex C) D n) :
    tensorDiagonalEquiv C' D' n (tensorDiagonalMap (commRightOrdinaryMap f) g n z) =
      homologyTensorSumMap f g n (tensorDiagonalEquiv C D n z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i z =>
    change tensorDiagonalEquiv C' D' n
      (tensorDiagonalMap (commRightOrdinaryMap f) g n (DirectSum.lof ℤ _ _ i z)) =
      homologyTensorSumMap f g n (tensorDiagonalEquiv C D n (DirectSum.lof ℤ _ _ i z))
    rw [tensorDiagonalMap, DirectSum.lmap_lof, tensorDiagonalEquiv_lof,
      tensorDiagonalEquiv_lof, homologyTensorSumMap, DirectSum.lmap_lof]
    induction z using P103.BalancedTensor.induction_on with
    | h0 => simp only [map_zero]
    | ha a b ha hb => simp only [map_add, ha, hb]
    | ht a b =>
      have h := congrArg (fun t => t.hom a) (rightHomology_natural f i.val.1)
      change (rightHomology C' i.val.1).hom (homologyMap (commRightOrdinaryMap f) i.val.1 a) =
        HomologicalComplex.homologyMap f i.val.1 ((rightHomology C i.val.1).hom a) at h
      simp only [P103.Specs.Ch11.TorBalance.tensorMap_tmul, balancedHomologyEquiv_tmul,
        TensorProduct.map_tmul, h, quotientHomologyEquiv_natural]

theorem tensorDiagonalEquiv_scalar (C D : Chain.{u,v} R) (n : ℕ) (r : R)
    (z : TensorDiagonal (commRightOrdinaryComplex C) D n) :
    tensorDiagonalEquiv C D n
        (tensorDiagonalMap (𝟙 (commRightOrdinaryComplex C)) (scalarChainMap D r) n z) =
      r • tensorDiagonalEquiv C D n z := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | of i z =>
    change tensorDiagonalEquiv C D n
      (tensorDiagonalMap (𝟙 (commRightOrdinaryComplex C)) (scalarChainMap D r) n
        (DirectSum.lof ℤ _ _ i z)) = r • tensorDiagonalEquiv C D n (DirectSum.lof ℤ _ _ i z)
    rw [tensorDiagonalMap, DirectSum.lmap_lof, tensorDiagonalEquiv_lof, tensorDiagonalEquiv_lof]
    induction z using P103.BalancedTensor.induction_on with
    | h0 => simp only [map_zero, smul_zero]
    | ha a b ha hb => simp only [map_add, ha, hb, smul_add]
    | ht a b =>
      have hid : homologyMap (𝟙 (commRightOrdinaryComplex C)) i.val.1 = LinearMap.id :=
        P103.Ch10.Complexes.homologyMap_id (commRightOrdinaryComplex C) i.val.1
      have hsc : homologyMap (scalarChainMap D r) i.val.2 = r • LinearMap.id :=
        P103.Ch11.KunnethFreeSplitting.homologyMap_scalar D i.val.2 r
      rw [hid, hsc]
      change DirectSum.lof R _ (fun j : Diagonal n => C.homology j.val.1 ⊗[R] D.homology j.val.2) i
        (balancedHomologyEquiv C D i.val.1 i.val.2 (P103.BalancedTensor.tmul R a (r • b))) = _
      rw [balancedHomologyEquiv_tmul, balancedHomologyEquiv_tmul, map_smul,
        TensorProduct.tmul_smul, map_smul]

theorem tensorDiagonalComparison : tensorDiagonalComparisonType.{u,v} := by
  intro R _
  exact ⟨tensorDiagonalEquiv, tensorDiagonalEquiv_tmul,
    @tensorDiagonalEquiv_natural R _, tensorDiagonalEquiv_scalar⟩

end Top03.Products.AlgebraicTensorComparison
