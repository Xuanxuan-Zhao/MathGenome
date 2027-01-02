import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsCoefficients
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality

noncomputable section
open CategoryTheory HomologicalComplex Opposite
open JointGeometry.HigherDiagonals.Specs (F₂ Operation Coherent IsAlexanderWhitney)
open JointGeometry.Homology.Specs JointGeometry.Squares.Specs JointGeometry.Cartan.Specs
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs.Foundations
open P202Specs.ChainLES P202Specs.CohomologyPairs
open scoped unitInterval
universe w
namespace IndexGeometry.TOP05.CupSquaresSpec
open OrdinarySpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev aug (X : TopCat.{w}) (k : ℤ) :=
  homologyMap (P202.AlexanderDuality.ordinaryToReducedCochains F₂ X) k

abbrev relativeIso (P : Pair.{w}) (k : ℤ) : HCR F₂ P k ≅ reducedHCR F₂ P k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso
    ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).mapIso
      (P202.MayerVietoris.reducedOrdinaryRelativeIso F₂ P).op)

abbrev project (X : BasedSpace.{w}) (k : ℤ) : HCR F₂ (pointPair X) k ⟶ reducedHC F₂ X.space k :=
  (relativeIso (pointPair X) k).hom ≫ reducedPairProjection F₂ (pointPair X) k

def Consistent (A : AbsoluteFamily.{w}) (R : RelativeFamily.{w}) (U : ReducedFamily.{w}) : Prop :=
  (∀ (X : BasedSpace.{w}) k, IsIso (project X k)) ∧
  (∀ (P : Pair.{w}) k, (relativeIso P k).hom ≫ reducedPairProjection F₂ P k =
    homologyMap (relativeToAbsolute F₂ F₂ P) k ≫ aug P.space k) ∧
  (∀ X n j x, U X n j (aug X n x) = aug X (n+j : ℕ) (A X n j x)) ∧
  (∀ P n j x, A P.space n j (homologyMap (relativeToAbsolute F₂ F₂ P) (n : ℤ) x) =
    homologyMap (relativeToAbsolute F₂ F₂ P) ((n+j : ℕ) : ℤ) (R P n j x)) ∧
  ∀ X n j x, U X.space n j (project X n x) = project X (n+j : ℕ) (R (pointPair X) n j x)

abbrev localRed (M : ScalarSpec.Comparison.{0,w} F₂) (X : BasedSpace.{w}) (k : ℤ)
    (x : Chains.reducedCohomology X F₂ k) :=
  project X k ((M.rel (pointPair X)).coh k x)

abbrev SigmaIso (X : BasedSpace.{w}) (k : ℤ) :=
  reducedHC F₂ X.space k ≅ reducedHC F₂ (suspension X).space (k+1)

/-- The cylinder in the mapping cone starts at the attached space,
whereas the reduced cone in Cartan ends there. -/
def ConeComparison (M : ScalarSpec.Comparison.{0,w} F₂) (U : ReducedFamily.{w}) : Prop :=
  ∀ (X : BasedSpace.{w}), Nonempty (Spaces.basedCells X) →
    let S := coneSeq (BasedMap.id X)
    ∃ (p : BasedMap (mappingCone (BasedMap.id X)) (suspension X))
      (q : S.X₃ ⟶ red (suspension X))
      (h : DegreewiseShortExact (S.op.map (contra F₂)))
      (r : BasedMap (suspension X) (suspension X)) (e : ∀ k, SigmaIso X k),
      CofiberSpec.Boundary (BasedMap.id X) p ∧ S.g ≫ q = push p ∧
      (∀ t x, r (suspMk X t x) = suspMk X (unitInterval.symm t) x) ∧
      (∀ k, IsIso (connecting h k (k+1) (by simp)) ∧
        IsIso (homologyMap ((contra F₂).map q.op) (k+1)) ∧
        ∀ (x : Chains.reducedCohomology X F₂ k)
          (y : Chains.reducedCohomology (suspension X) F₂ (k+1)),
          connecting h k (k+1) (by simp) x = homologyMap ((contra F₂).map q.op) (k+1) y →
          (e k).hom (localRed M X k x) =
            JointGeometry.SpaceCofibers.Specs.pullback F₂ (k+1) r
              (localRed M (suspension X) (k+1) y)) ∧
      ∀ (n j : ℕ) (a : reducedHC F₂ X.space n),
        U (suspension X).space (n+1) j ((e n).hom a) =
          regrade (fun k => reducedHC F₂ (suspension X).space k)
            (show (n+j)+1 = (n+1)+j by omega) ((e (n+j : ℕ)).hom (U X.space n j a))

def squares : Prop :=
  ∃ (D : ∀ i, Operation.{w} i) (A : AbsoluteFamily.{w}) (R : RelativeFamily.{w})
    (U : ReducedFamily.{w}) (M : ScalarSpec.Comparison.{0,w} F₂),
    Coherent D ∧ IsAlexanderWhitney (D 0) ∧ Laws D A R U ∧
    External A ∧ Internal A ∧ Suspension U ∧ Connecting A R ∧ Consistent A R U ∧
    ScalarSpec.Cups F₂ M ∧ ScalarSpec.Crosses F₂ M ∧ ConeComparison M U

end IndexGeometry.TOP05.CupSquaresSpec
