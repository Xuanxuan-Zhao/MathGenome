import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_09
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators

noncomputable section
namespace IndexGeometry.TOP08.SignatureEight
open GEO12 GEO12.Geometry GEO12.Forms GEO12.DeRhamCompare GEO12.SignatureTrace
open TOP05 TOP05.ProductSpec JointTopology.ProjectiveFormula
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def Transitions (M : Manifold) : Prop :=
  ∀ a b : M, ∀ v : Geometry.Model M, ∀ i : Fin M.dim,
    ScalarOn M ((extChartAt M.model a).source ∩ (extChartAt M.model b).source)
      (fun x => (chartBasis a x).equivFun ((chartBasis b x).equivFun.symm v) i)

def tangent (M : Manifold) (h : Transitions M) : SmoothBundle M ℝ where
  rank := M.dim
  fiber := Tangent M
  patch a := (extChartAt M.model a).source
  opened a := isOpen_extChartAt_source a
  covers a := mem_extChartAt_source a
  coord a x := (chartBasis a x).equivFun
  transition := h

/-- Evaluate integral Pontryagin cocycles and their Alexander–Whitney product
on the very cycle used in the real cup model. -/
def result : Prop :=
  ∀ (M : Manifold), Closed M → ∀ (hd : M.dim = 8) (o : Orientation M)
    (z : IC M M.dim), Fundamental o z →
    ∃ (h : Transitions M) (V : Submodule ℝ (ScalarForm M ℝ 4))
      (B : LinearMap.BilinForm ℝ V), FiniteDimensional ℝ V ∧ CupModel hd.symm z V B ∧
    ∀ (μ : ChernSpec.ZRing) (W : PlaneBundle ℝ M) (u : Forget.Underlying (tangent M h) W)
      (T : JointTopology.Characteristic.Complexification (ChernForms.fixed u))
      (a : Co (TopCat.of M) 4 ℤ) (b : Co (TopCat.of M) 8 ℤ),
      Rep (JointTopology.Characteristic.pontryaginValue μ T 1) (fun s => a (Finsupp.single s 1)) →
      Rep (JointTopology.Characteristic.pontryaginValue μ T 2) (fun s => b (Finsupp.single s 1)) →
      let c : IC M 8 := hd ▸ z
      45 * signature B = 7 * b c - cup (LinearMap.mul ℤ ℤ) rfl a a c

end IndexGeometry.TOP08.SignatureEight
