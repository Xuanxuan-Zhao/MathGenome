import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignKernel

noncomputable section
namespace IndexGeometry.GEO12.SignKernel
open JointExpansions.AN19 SignBlock Filter MeasureTheory Topology TopologicalSpace
open scoped Real
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def Spec.action : Prop :=
  ∀ (K D : ℂ → ℂ), RayData K D →
  ∀ (V U : Opens (E 1)), Set.InjOn point U →
    (∃ a : ℝ, ∀ y ∈ U, a < y 0 ∧ y 0 < a + 2 * π) →
  ∀ (v : TestSpace V) (u : TestSpace U) (f : C(AddCircle (2 * π), ℂ)),
    (∀ t ∉ point '' (U : Set (E 1)), f t = 0) →
    (∀ y ∈ U, u y = f (point y)) →
  ∀ (c : H), (∀ n, c n = fourierCoeff f n) →
  ∀ (B : Op), Rays B 0 1 1 (1/2) (1/2) →
    Summable (fun n => c n) → Summable (fun n => B c n) →
    Tendsto (fun s => ∫ z, regular K s z * productTest v u z
      ∂(euclideanVolume 1).prod (euclideanVolume 1))
      (𝓝[>] 0) (𝓝 (testPairing (fun x : E 1 => synth (B c) (x 0)) v))

end IndexGeometry.GEO12.SignKernel
