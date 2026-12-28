import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Thom

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory P202Specs.LocalOrientation P202Specs.RelativeSingularChains
  P202Specs.SingularChains P202Specs.CohomologyPairs
open scoped TensorProduct ChangeOfRings Topology
namespace JointTopology.BundleOrientationSpec
open BOrientationSpec LinearSignSpec LocalSystems ThomSpec
universe u v
variable {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X)

abbrev orientationSystemType := ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X),
  Orientation V → System.{0,0,u} ℤ X

def orientationSystem : orientationSystemType.{u} := fun _ O => O.system

def existsType : Prop := BOrientationSpec.assemblyType.{u} ∧
  BOrientationSpec.transitionType.{u} ∧ BOrientationSpec.fiberType.{u}

abbrev constLine (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] :=
  constant (TopCat.of X) (ModuleCat.of R R)

abbrev line (O : Orientation V) (R : Type v) [CommRing R] :=
  over R (X := TopCat.of X) O.system

def image (O : Orientation V) (R : Type v) [CommRing R] (x : X) (a : H V x) :
    (line V O R).obj ⟨x⟩ :=
  (1 : R) ⊗ₜ[ℤ,Int.castRingHom R] (O.fiber x a)

def squareType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V),
    ∃ e : tensor (X := TopCat.of X) O.system O.system ≅ constLine ℤ X,
      ∀ x (a : H V x), IsGenerator ℤ a →
        e.hom.app ⟨x⟩ (O.fiber x a ⊗ₜ[ℤ] O.fiber x a) = (1 : ℤ)

def scalarType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (R : Type v) [CommRing R],
    (∀ x (a : H V x), IsGenerator ℤ a → IsGenerator R (image V O R x a)) ∧
    ∃ e : tensor (X := TopCat.of X) (line V O R) (line V O R) ≅ constLine R X,
      ∀ x (a : H V x), IsGenerator ℤ a →
        e.hom.app ⟨x⟩ (image V O R x a ⊗ₜ[R] image V O R x a) = (1 : R)

def modTwoType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V),
    ∃ e : line V O (ZMod 2) ≅ constLine (ZMod 2) X,
      ∀ x (a : H V x), IsGenerator ℤ a →
        e.hom.app ⟨x⟩ (image V O (ZMod 2) x a) = (1 : ZMod 2)

def baseType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (V : VBundle ℝ X)
    (O : Orientation V) (f : C(Y,X)) (D : Orientation (V.pullback f)),
    ∃ e : D.system ≅ pullback (TopCat.ofHom f) O.system,
      ∀ y (a : H (V.pullback f) y), e.hom.app ⟨y⟩ (D.fiber y a) = O.fiber (f y) a

/-- Locally constant choices in bundle charts, even on bases which are
not locally path connected. -/
def LocalChoice (a : ∀ x, H V x) : Prop :=
  ∀ x, ∃ (i : Chart V) (U : Set X), IsOpen U ∧ x ∈ U ∧
    ∃ (h : U ⊆ i.val.baseSet) (s : ℤˣ), ∀ y (hy : y ∈ U),
      ∃ b, Oriented ℤ (frame V i y (h hy)) 1 b ∧ a y = s.val • b

def orientationType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (a : ∀ x, H V x), LocalChoice V a →
    (∀ x, IsGenerator ℤ (a x)) ∧
    ∃ e : constLine ℤ X ≅ O.system, ∀ x, e.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (a x)

def coords (P : Pair.{u}) (n : ℕ) :=
  (ordinaryDegreeIso ℤ ℤ P n).toLinearEquiv.trans (chainQuotientEquiv ℤ ℤ P n)

def raiseSimplex (x : X) (n : ℕ) :
    Simplex (localPair (V.E x) 0).space n ≃ Simplex (fiberPair V x).space n :=
  (simplexEquiv _ n).trans
    ((Homeomorph.continuousMapCongr (Homeomorph.refl _) Homeomorph.ulift.symm).trans
      (simplexEquiv (fiberPair V x).space n).symm)

def cycleValue {R : Type} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℤ)
    (n : ℤ) (z : (C.sc n).g.hom.ker) : C.homology n :=
  (C.sc n).moduleCatHomologyIso.toLinearEquiv.symm (Submodule.Quotient.mk z)

def LiftCompatible (x : X) (e : H V x ≃ₗ[ℤ] orientationFiber V x) : Prop :=
  let P := localPair (V.E x) 0
  let Q := fiberPair V x
  let n := V.rank
  let C := ordinary ℤ ℤ P
  let D := ordinary ℤ ℤ Q
  ∀ z : (C.sc (n : ℤ)).g.hom.ker, ∀ a : P202Specs.SingularChains.Chains ℤ P.space n,
    coords P n z.val = Submodule.Quotient.mk a →
    ∃ w : (D.sc (n : ℤ)).g.hom.ker,
      coords Q n w.val = Submodule.Quotient.mk (Finsupp.mapDomain (raiseSimplex V x n) a) ∧
      e (cycleValue C n z) = cycleValue D n w

def bridgeType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (x : X),
    (∃ e, LiftCompatible V x e) ∧
    ∀ j : ℕ, j ≠ V.rank → Limits.IsZero (relativeHomology ℤ ℤ (fiberPair V x) j)

def identityType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (x : X)
    (M : Type v) [AddCommGroup M] [Module ℤ M]
    (f : orientationFiber V x →ₗ[ℤ] M),
    ∃! c : relativeCohomology ℤ M (fiberPair V x) V.rank,
      JointTopology.Chains.relativePairing_value ℤ M (fiberPair V x) V.rank c = f

def generatorType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (R : Type v) [CommRing R] (x : X) (e : H V x ≃ₗ[ℤ] orientationFiber V x),
    ∃ c : relativeCohomology ℤ ((line V O R).obj ⟨x⟩) (fiberPair V x) V.rank,
      (∀ z, JointTopology.Chains.relativePairing_value ℤ ((line V O R).obj ⟨x⟩)
        (fiberPair V x) V.rank c z = image V O R x (e.symm z)) ∧
      ∀ a : H V x, IsGenerator ℤ a → ∀ d,
        JointTopology.Chains.relativePairing_value ℤ ((line V O R).obj ⟨x⟩)
          (fiberPair V x) V.rank d (e a) = image V O R x a → d = c

end JointTopology.BundleOrientationSpec
