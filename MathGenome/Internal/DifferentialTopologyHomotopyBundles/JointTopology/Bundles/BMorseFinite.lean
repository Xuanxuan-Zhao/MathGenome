import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMorseFinite
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Products
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare

namespace JointTopology.Bundles
open SmoothManifolds ModelData FiltrationRanks MorseInequalities P202Specs.EulerPoincare
open Set Filter Topology
universe v
set_option maxHeartbeats 800000

theorem morseFinite : morseFiniteType.{v} := by
  intro n a M _ S closed
  letI := closed.1
  have dense := (Differential.morseGeneric S closed.2).2.1
  letI := Separation.scalarSmoothTopology S
  let z : MorseOpen.Functions S := ⟨fun _ => 0, scalarContDiff_const _ _ _⟩
  obtain ⟨f, _, hf⟩ := mem_closure_iff_nhds.mp (dense z) univ univ_mem
  have h := (inequalities ℚ S f.val closed.2 hf).1
  let X := TopCat.of M
  let C := P202Specs.CupProduct.H ℚ X
  let d (j : ℕ) : C j ≃ₗ[ℚ] Module.Dual ℚ (H ℚ X j) :=
    LinearEquiv.ofBijective _ (P202.UniversalCoefficients.evaluation_bijective ℚ
      (P202Specs.SingularChains.ordinaryComplex ℚ ℚ X) (j : ℤ))
  have eq (j : ℕ) : Module.finrank ℚ (C j) = b ℚ X j :=
    (d j).finrank_eq.trans Subspace.dual_finrank_eq
  constructor
  · intro j
    haveI : FiniteDimensional ℚ (H ℚ X j) := (h j).2.1
    refine ⟨this, (d j).symm.finiteDimensional, eq j, fun hj => ?_⟩
    haveI : Subsingleton (H ℚ X j) := (h j).2.2 hj
    exact ⟨this, (d j).injective.subsingleton⟩
  · have hz (j : ℕ) (hj : n + 1 ≤ j) : CategoryTheory.Limits.IsZero (H ℚ X j) :=
      ModuleCat.isZero_iff_subsingleton.mpr ((h j).2.2 hj)
    have fin : HomologyFiniteType ℚ M := ⟨fun j => (h j).2.1, n+1, hz⟩
    have sum : topologicalEuler M fin = eulerSum (b ℚ X) n :=
      P202.Homology.EulerPoincare.finiteSumFormula ℚ M fin (n+1) hz
    exact ⟨fin, sum, sum.trans (congrArg (fun m => eulerSum m n) (funext eq).symm)⟩

end JointTopology.Bundles
