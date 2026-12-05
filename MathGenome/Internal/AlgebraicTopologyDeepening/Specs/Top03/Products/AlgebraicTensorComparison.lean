import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.TopologicalKunneth

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

open CategoryTheory
open scoped TensorProduct DirectSum
open P103.Specs.Ch10.Complexes
open P103.Specs.Ch11.TorBalance P103.Specs.Ch11.KunnethSequence
open P103.Specs.Ch11.KunnethFreeSplitting
open P202.TopologicalKunneth (quotientCyclesEquiv quotientHomologyEquiv)

namespace Top03.Products.AlgebraicTensorComparisonSpec

universe u v
variable (R : Type u) [CommRing R]

abbrev Chain := P202.ThomClass.Chain.{u,v} R
abbrev BalancedTotal (C D : Chain R) := ordinaryTotal (commRightOrdinaryComplex C) D
abbrev TensorTotal (C D : Chain R) := P202.ThomClass.totalTensorComplex R C D
abbrev integerRestriction := (ModuleCat.restrictScalars
  (Int.castRingHom R) : ModuleCat.{max u v} R ⥤ ModuleCat.{max u v} ℤ)
abbrev integerComplex := (integerRestriction.{u,v} R).mapHomologicalComplex (ComplexShape.down ℕ)

variable {R}

abbrev TotalIso (C D : Chain R) := BalancedTotal R C D ≅ (integerComplex R).obj (TensorTotal R C D)

abbrev mapBalancedTotal {C D C' D' : Chain R} (f : C ⟶ C') (g : D ⟶ D') :=
  ordinaryTotalMap (commRightOrdinaryMap f) g

abbrev scaleBalancedTotal (C D : Chain R) (r : R) :=
  ordinaryTotalMap (𝟙 (commRightOrdinaryComplex C)) (scalarChainMap D r)

/-- Transport a concrete cycle through the chain isomorphism and remove scalar restriction. -/
def totalCycle {C D : Chain R} (e : TotalIso C D) (n : ℕ)
    (z : cycles (BalancedTotal R C D) n) : (TensorTotal R C D).cycles n :=
  (((TensorTotal R C D).sc n).mapCyclesIso (integerRestriction R)).hom
    (HomologicalComplex.cyclesMap e.hom n (quotientCyclesEquiv ℤ _ n z))

/-- The induced map on homology uses the quotient class bridge and exact restriction of scalars. -/
def totalHomology {C D : Chain R} (e : TotalIso C D) (n : ℕ) :
    Homology (BalancedTotal R C D) n ≃ₗ[ℤ] (TensorTotal R C D).homology n :=
  by
    let A := BalancedTotal R C D
    let h := (HomologicalComplex.homologyFunctor _ _ n).mapIso e ≪≫
      ((TensorTotal R C D).sc n).mapHomologyIso (integerRestriction R)
    let a : Homology A n ≃+ A.homology n := by
      letI : Module ℤ (cycles A n) := (cycles A n).module
      letI : Module ℤ (Homology A n) := Submodule.Quotient.module _
      exact (quotientHomologyEquiv ℤ A n).toAddEquiv
    exact (a.trans h.toLinearEquiv.toAddEquiv).toIntLinearEquiv
      (modM := AddCommGroup.toIntModule _) (modM₂ := AddCommGroup.toIntModule _)

/-- On the first factor, identify quotient homology using the canonical right action. -/
def rightHomology (C : Chain R) (n : ℕ) :
    ModuleCat.of Rᵐᵒᵖ (Homology (commRightOrdinaryComplex C) n) ≅
      (commRightFunctor R).obj (C.homology n) :=
  (quotientHomologyEquiv Rᵐᵒᵖ (commRightOrdinaryComplex C) n).toModuleIso ≪≫
    (C.sc n).mapHomologyIso (commRightFunctor R)

/-- The corresponding cycle of the original first complex. -/
def rightCycle (C : Chain R) (n : ℕ) (z : cycles (commRightOrdinaryComplex C) n) : C.cycles n :=
  ((C.sc n).mapCyclesIso (commRightFunctor R)).hom (quotientCyclesEquiv Rᵐᵒᵖ _ n z)

abbrev HomologyTensorSum (C D : Chain R) (n : ℕ) :=
  ⨁ i : Diagonal n, (C.homology i.val.1) ⊗[R] (D.homology i.val.2)

def homologyTensorSumMap {C D C' D' : Chain R} (f : C ⟶ C') (g : D ⟶ D') (n : ℕ) :
    HomologyTensorSum C D n →ₗ[R] HomologyTensorSum C' D' n :=
  DirectSum.lmap fun i : Diagonal n =>
    TensorProduct.map (HomologicalComplex.homologyMap f i.val.1).hom
      (HomologicalComplex.homologyMap g i.val.2).hom

/-- The chain comparison is constrained on every generator and commutes with both
factor maps. The homology identification uses exactly its induced map. -/
def totalComparisonType : Prop :=
  ∀ (R : Type u) [CommRing R],
    ∃ e : ∀ C D : Chain.{u,v} R, TotalIso C D,
      (∀ (C D : Chain R) (p q n : ℕ) (h : p + q = n) (a : C.X p) (b : D.X q),
        (e C D).hom.f n
          (ordinaryInclusion (commRightOrdinaryComplex C) D p q n h
            (P103.BalancedTensor.tmul R a b)) =
          LinearMap.single R (fun i : Diagonal n => C.X i.val.1 ⊗[R] D.X i.val.2)
            ⟨(p, q), h⟩ (a ⊗ₜ[R] b)) ∧
      (∀ {C D C' D' : Chain R} (f : C ⟶ C') (g : D ⟶ D'),
        mapBalancedTotal f g ≫ (e C' D').hom =
          (e C D).hom ≫ (integerComplex R).map (P202.ThomClass.totalTensorMap R f g)) ∧
      (∀ (C D : Chain R) (r : R),
        scaleBalancedTotal C D r ≫ (e C D).hom =
          (e C D).hom ≫ (integerComplex R).map (scalarChainMap (TensorTotal R C D) r)) ∧
      (∀ (C D : Chain R) (n : ℕ) (z : cycles (BalancedTotal R C D) n),
        (TensorTotal R C D).iCycles n (totalCycle (e C D) n z) = (e C D).hom.f n z.val ∧
        totalHomology (e C D) n (homologyClass _ n z) =
          (TensorTotal R C D).homologyπ n (totalCycle (e C D) n z)) ∧
      (∀ {C D C' D' : Chain R} (f : C ⟶ C') (g : D ⟶ D') (n : ℕ)
        (x : Homology (BalancedTotal R C D) n),
        totalHomology (e C' D') n (homologyMap (mapBalancedTotal f g) n x) =
          HomologicalComplex.homologyMap (P202.ThomClass.totalTensorMap R f g) n
            (totalHomology (e C D) n x)) ∧
      (∀ (C D : Chain R) (n : ℕ) (r : R) (x : Homology (BalancedTotal R C D) n),
        totalHomology (e C D) n (totalScalar (commRightOrdinaryComplex C) D n r x) =
          r • totalHomology (e C D) n x)

/-- The same right-action comparison can transport the actual Tor inputs. -/
def rightHomologyType : Prop :=
  ∀ (R : Type u) [CommRing R],
    (∀ {C D : Chain.{u,v} R} (f : C ⟶ D) (n : ℕ),
      ModuleCat.ofHom (homologyMap (commRightOrdinaryMap f) n) ≫ (rightHomology D n).hom =
        (rightHomology C n).hom ≫ (commRightFunctor R).map
          (HomologicalComplex.homologyMap f n)) ∧
    (∀ (C : Chain.{u,v} R) (n : ℕ) (z : cycles (commRightOrdinaryComplex C) n),
      C.iCycles n (rightCycle C n z) = z.val ∧
      (rightHomology C n).hom (homologyClass _ n z) = C.homologyπ n (rightCycle C n z))

/-- The entire tensor diagonal uses the actual homology of each factor. -/
def tensorDiagonalComparisonType : Prop :=
  ∀ (R : Type u) [CommRing R],
    ∃ e : ∀ (C D : Chain.{u,v} R) (n : ℕ),
        TensorDiagonal (commRightOrdinaryComplex C) D n ≃ₗ[ℤ] HomologyTensorSum C D n,
      (∀ (C D : Chain R) (n : ℕ) (i : Diagonal n)
        (x : Homology (commRightOrdinaryComplex C) i.val.1) (y : Homology D i.val.2),
        e C D n (DirectSum.lof ℤ _ _ i (P103.BalancedTensor.tmul R x y)) =
          DirectSum.lof R _ (fun j : Diagonal n => C.homology j.val.1 ⊗[R] D.homology j.val.2) i
            ((rightHomology C i.val.1).hom x ⊗ₜ[R] quotientHomologyEquiv R D i.val.2 y)) ∧
      (∀ {C D C' D' : Chain R} (f : C ⟶ C') (g : D ⟶ D') (n : ℕ)
        (x : TensorDiagonal (commRightOrdinaryComplex C) D n),
        e C' D' n (tensorDiagonalMap (commRightOrdinaryMap f) g n x) =
          homologyTensorSumMap f g n (e C D n x)) ∧
      (∀ (C D : Chain R) (n : ℕ) (r : R) (x : TensorDiagonal (commRightOrdinaryComplex C) D n),
        e C D n (tensorDiagonalMap (𝟙 (commRightOrdinaryComplex C)) (scalarChainMap D r) n x) =
          r • e C D n x)

end Top03.Products.AlgebraicTensorComparisonSpec
