import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Products
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.TopologicalKunneth
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
import Mathlib.LinearAlgebra.Dual.Lemmas
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory HomologicalComplex
open P202Specs.TopologicalKunneth
open P202Specs.GoodPairQuotient (emptyPair)
open Top03Specs.AbsoluteProductAlgebra (empty_open)
open private Top03.Products.crossGrade_bijective from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth

namespace JointTopology.Products
universe u v

theorem externalProduct : ProductsSpec.externalProduct_type.{u,v} :=
  P202.EilenbergZilber.externalProduct

theorem kunneth : ProductsSpec.kunneth_type.{u,v} :=
  P202.TopologicalKunneth.kunneth

theorem relativeKunneth : ProductsSpec.relativeKunneth_type.{u,v} :=
  Top03.Products.relativeHomologyKunneth

theorem relativeCohomologyKunneth : ProductsSpec.relativeCohomologyKunneth_type.{u,v} :=
  Top03.Products.relativeCohomologyKunneth

theorem crossCup : ProductsSpec.crossCup_type.{u,v} :=
  Top03.Products.absoluteCross_cup

theorem fieldHomology : ProductsSpec.fieldHomology_type.{u,v} := by
  intro k _ M T s X Y n
  have ht : Subsingleton (TorSum k M T X Y n) := by
    let (i : TailDiagonal n) : Subsingleton (TorSummand k M X Y i.val) :=
      P103.Ch11.VanishingAndFlatness.tor_left_flat k _ (H k Y i.val.2)
        (P103.Ch02.FlatnessTests.projective_flat k (H k Y i.val.2) inferInstance)
        (M X i.val.1).val (M X i.val.1).property 0
    unfold TorSum
    infer_instance
  exact ⟨ht, s.injective_α X Y n, fun z => (s.exact X Y n z).mp (Subsingleton.elim _ _)⟩

private theorem finiteOfDual (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    [FiniteDimensional k (Module.Dual k V)] : FiniteDimensional k V :=
  FiniteDimensional.of_injective (Module.Dual.eval k V)
    (Module.Free.chooseBasis k V).eval_injective

theorem finiteEmptyPair (k : Type u) [Field k] (X : TopCat.{v})
    (h : ProductsSpec.FiniteDegrees k X) (n : ℕ) :
    FiniteDimensional k (Top03Specs.RelativeHomologyKunneth.H k (emptyPair X) n) := by
  let e : Top03Specs.RelativeHomologyKunneth.H k (emptyPair X) n ≃ₗ[k] H k X n :=
    ((homologyFunctor _ _ (n : ℤ)).mapIso
    (P202.GoodPairQuotient.emptyRelativeIso k X)).toLinearEquiv
  have : FiniteDimensional k (H k X n) := by
    rcases h n with hH | hC
    · exact hH
    let d : P202Specs.CupProduct.H k X n ≃ₗ[k] Module.Dual k (H k X n) :=
      LinearEquiv.ofBijective _ (P202.UniversalCoefficients.evaluation_bijective k
        (P202Specs.SingularChains.ordinaryComplex k k X) (n : ℤ))
    let := d.finiteDimensional
    exact finiteOfDual k (H k X n)
  exact e.symm.finiteDimensional

theorem fieldCohomology : ProductsSpec.fieldCohomology_type.{u,v} := by
  intro k _ X Y h
  have hf : Top03Specs.RelativeCohomologyKunneth.FiniteFactor k (emptyPair X) (emptyPair Y) :=
    h.imp (finiteEmptyPair k X) (finiteEmptyPair k Y)
  obtain ⟨hb, _, hg⟩ := relativeCohomologyKunneth k
  exact ⟨Top03.Products.crossGrade_bijective k X Y
    (hb ⟨emptyPair X, empty_open X⟩ ⟨emptyPair Y, empty_open Y⟩ hf), hg X Y hf⟩

end JointTopology.Products
