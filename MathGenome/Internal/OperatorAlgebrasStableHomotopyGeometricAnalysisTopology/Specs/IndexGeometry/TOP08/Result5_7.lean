import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.GoodPairQuotient
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.QuaternionEuler
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chern

noncomputable section
open scoped Quaternion
open JointTopology Characteristic P202Specs.CupProduct
namespace IndexGeometry.TOP08.QuaternionClutch

def realBundle (E : Core) : VBundle ℝ S4 where
  F := ℍ
  E := E.Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup ℍ)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ ℍ)

abbrev H4 := H ℤ (TopCat.of S4) 4

open CategoryTheory CategoryTheory.Limits P202Specs.SingularChains
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def quat := Quaternion.linearIsometryEquivTuple.symm

def hemisphere (south : Bool) : disk 4 ⟶ TopCat.of S4 :=
  TopCat.ofHom ⟨fun x => ⟨(quat x.val, if south then -Real.sqrt (1 - ‖x.val‖^2)
      else Real.sqrt (1 - ‖x.val‖^2)), by
    have h := mem_closedBall_zero_iff.mp x.property
    have e : 0 ≤ 1 - ‖x.val‖^2 := by nlinarith [norm_nonneg x.val]
    cases south <;> simp [Real.sq_sqrt e]⟩, by cases south <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop⟩

/-- Double a relative chain, using the second disk with positive sign. -/
def doubleChain : ordinary ℤ ℤ (diskPair 4) ⟶ ordinaryComplex ℤ ℤ (TopCat.of S4) :=
  cokernel.desc (inclusion (ordinaryFunctor ℤ ℤ) (diskPair 4))
    ((ordinaryFunctor ℤ ℤ).map (hemisphere true) -
      (ordinaryFunctor ℤ ℤ).map (hemisphere false)) (by
    rw [Preadditive.comp_sub, sub_eq_zero]
    unfold inclusion
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext x : 1
    have h : ‖x.val.val‖ = 1 := x.property
    change hemisphere true x.val = hemisphere false x.val
    simp [hemisphere,h])

abbrev CellH := EulerOb.diskH 4
def evaluateCell (k : CellH) : H4 →ₗ[ℤ] ℤ :=
  (P202Specs.UniversalCoefficientsCohomology.evaluation ℤ ℤ
    (ordinaryComplex ℤ ℤ (TopCat.of S4)) 4).flip
      (HomologicalComplex.homologyMap doubleChain 4 k)

def sphereFrame : EulerOb.S 4 ≃ₜ S3 :=
  quat.toHomeomorph.subtype fun x => by simp

abbrev Delta := CellH ≅ (DiskDegree.B 4).obj (diskPair 4).sub
def outwardCycle (δ : Delta) (k : CellH) :=
  (DiskDegree.B 4).map (TopCat.ofHom (⟨EulerOb.rim 4, (EulerOb.rim 4).continuous⟩ : C((diskPair 4).sub,EulerOb.S 4))) (δ.hom k)

/-- Primary obstruction definition on the two closed cells. The section on
the first disk extends there, contributing zero. The second cell contributes
its boundary image in the oriented fiber, measured against the outward
boundary of k. Test the singular class on doubles of all relative cycles. -/
def IsEulerClass (E : Core) (k : CellH) (δ : Delta) (y : H4) : Prop :=
  ∀ s : C(Disk,S3), s (edge 1) = 1 →
    ∃ f : C(EulerOb.S 4,EulerOb.S 4),
      (∀ u, (sphereFrame (f u)).val = E.coordChange false true (rim (sphereFrame u))
        (s (edge (sphereFrame u))).val) ∧
      ∀ t : CellH, (DiskDegree.B 4).map (TopCat.ofHom f) (outwardCycle δ t) =
        evaluateCell t y • outwardCycle δ k

def orientedFormula (E : ℤ → ℤ → Core) : Prop :=
  (∃ k : CellH, EulerOb.Positive k) ∧ (∃ δ : Delta, DiskDegree.Outward 4 δ) ∧
  ∀ k : CellH, EulerOb.Positive k → ∀ δ : Delta, DiskDegree.Outward 4 δ →
    ∀ x : H4, Function.Bijective (fun n : ℤ => n • x) → evaluateCell k x = 1 →
      ∀ h j : ℤ, ∀ y : H4, IsEulerClass (E h j) k δ y ↔ y = (h+j) • x

open P202Specs.GoodPairQuotient
abbrev diskQuot := quotientPair (diskPair 4)
abbrev doubled := HomologicalComplex.homologyMap doubleChain 4

/-- Collapse the first hemisphere. On the second the comparison is
the actual quotient map with its given parametrization and positive sign. -/
def signedComparison : Prop :=
  (∃ c : TopCat.of S4 ⟶ diskQuot.space,
    hemisphere true ≫ c = quotientProjection (diskPair 4) ∧
    (∀ z, c (hemisphere false z) ∈ diskQuot.subspace) ∧
    doubleChain ≫ (ordinaryFunctor ℤ ℤ).map c ≫ projection (ordinaryFunctor ℤ ℤ) diskQuot =
      relativeMap (ordinaryFunctor ℤ ℤ) (quotientPairMap (diskPair 4)) ∧
    IsIso (HomologicalComplex.homologyMap
      (relativeMap (ordinaryFunctor ℤ ℤ) (quotientPairMap (diskPair 4))) 4)) ∧
  Function.Bijective doubled ∧
  ∀ k : CellH, EulerOb.Positive k →
    Function.Bijective (evaluateCell k) ∧
    ∃ x : H4, Function.Bijective (fun n : ℤ => n • x) ∧ evaluateCell k x = 1

def characteristicClassesSpec : Prop :=
  ∃ E : ℤ → ℤ → Core,
    (∀ h j, Presents (E h j) h j ∧ EulerNumber (E h j) (h+j)) ∧
    orientedFormula E ∧ signedComparison ∧
    ∀ (μ : TOP05.ChernSpec.ZRing) (x : H4), Function.Bijective (fun n : ℤ => n • x) →
      ∃ a : ℤ, (a = 2 ∨ a = -2) ∧ ∀ h j : ℤ,
        ∀ A : Complexification (realBundle (E h j)),
          pontryaginValue μ A 1 = (a * (h-j)) • x

end IndexGeometry.TOP08.QuaternionClutch
