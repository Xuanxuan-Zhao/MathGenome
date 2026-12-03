import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.HigherModelComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Matsumoto
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.SteinbergDegreeTwo
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.RingQuillenComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SmallModuleModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import Mathlib.Topology.Connected.TotallyDisconnected

/-! The Matsumoto comparison followed by the based plus and Q identifications. -/

noncomputable section

open CategoryTheory.Limits P202Specs.Topology

namespace KTheoryFoundations.Milnor

open _root_.Specs.KTheoryFoundations.Milnor (group mapDegree symbol)
open Specs.C04 Specs.HigherModelComparison Specs.RingQuillenComparison
open FreeStabilizationSpec (Projectives)
open PlusExtensionSpec RingPlusModelSpec TopologyModelSpec
open Specs.SteinbergPresentation (k₂Map)

universe u

private theorem degreeTwo_discrete {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
    (x : X) : Subsingleton (HigherPi 2 X x) := by
  have constant (p : CubeMap 2 x) : p = GenLoop.const := by
    ext t
    exact (TotallyDisconnectedSpace.eq_of_continuous p p.val.continuous t 0).trans
      (GenLoop.boundary p 0 ⟨0, Or.inl rfl⟩)
  refine ⟨fun a b => MulOpposite.unop_injective ?_⟩
  induction MulOpposite.unop a using Quotient.inductionOn with
  | _ p =>
    induction MulOpposite.unop b using Quotient.inductionOn with
    | _ q => exact congrArg (Quotient.mk _) ((constant p).trans (constant q).symm)

/-- The raw and paper multiplication conventions agree in degree two. -/
private def degreeTwoUnop {X : Type u} [TopologicalSpace X] (x : X) :
    HigherPi 2 X x ≃* PiSucc 1 x :=
  MulOpposite.opMulEquiv.symm

set_option maxHeartbeats 800000 in
/-- Identify the Milnor symbols in the two based models, given the full ring comparison. -/
theorem higherModelComparison_conditional
    (ringComparison : Specs.RingQuillenComparison.ringQuillenComparison.{u}) :
    Specs.HigherModelComparison.higherModelComparison.{u} := by
  obtain ⟨A, M, d, F, C, _, scalarNatural⟩ := ringComparison
  obtain ⟨_, _, o, b, k, j, hurewicz, e, s, barNatural, commuting, kernelNatural,
      factorization, steinbergNatural⟩ :=
    KTheoryFoundations.Plus.steinbergDegreeTwo.{u}
  obtain ⟨adj, adjFormula, adjNatural⟩ := QuillenKSpace.positiveAdjunction.{u}
  let biproducts (L : Type u) [Field L] : HasFiniteBiproducts (Projectives L) :=
    KTheoryFoundations.SmallFiniteProjective.hasFiniteBiproducts L
  let model (L : Type u) [Field L] : @Comparison L _ (biproducts L) := by
    let := biproducts L
    refine
      { projectives := A L
        plusPair := M L
        extension := F L
        product := C L
        plusToKernel := s L (M L)
        milnorToPlus := (matsumotoEquiv L).trans (s L (M L)).symm.toAdditive
        kernel_formula := ?_
        delooping := (degreeTwoUnop _).trans (adj (zeroVertex (A L).exact) 1)
        delooping_formula := ?_ }
    · intro x
      exact (s L (M L)).apply_symm_apply ((matsumotoEquiv L x).toMul)
    · intro p q h
      exact adjFormula p q h
  refine ⟨biproducts, model, ?_, ?_, ?_, ?_⟩
  · refine ⟨o, b, fun L _ => k L, barNatural, fun L _ => commuting L,
      fun f a => kernelNatural f a, ?_⟩
    intro L _
    exact ⟨j L (M L), hurewicz L (M L), e L (M L), factorization L (M L)⟩
  · intro L _ a b
    let := biproducts L
    have h : (model L).plusToKernel ((model L).milnorToPlus (symbol L ![a, b])).toMul =
        RootLifts.symbol a b := by
      rw [(model L).kernel_formula]
      exact congrArg Additive.toMul (symbolMap_symbol L ![a, b])
    have hPlus := (model L).plusToKernel.injective
      (h.trans ((model L).plusToKernel.apply_symm_apply (RootLifts.symbol a b)).symm)
    exact ⟨RootLifts.symbol_coe a b, hPlus, congrArg (model L).plusToQuillen hPlus⟩
  · intro L _ k
    let : DiscreteTopology (discreteKZero L) := ⟨rfl⟩
    exact degreeTwo_discrete k
  · intro L N _ _ f
    let := biproducts L
    let := biproducts N
    obtain ⟨a, ha⟩ := scalarNatural f
    refine ⟨a.plus, a.scalar, a.isExact, a.q, a.plus_formula, ?_⟩
    intro x
    have hPlus :
        higherInduced 1 a.plus ((model L).milnorToPlus x).toMul =
          ((model N).milnorToPlus (mapDegree f 2 x)).toMul := by
      apply (model N).plusToKernel.injective
      calc
        _ = k₂Map f ((model L).plusToKernel ((model L).milnorToPlus x).toMul) :=
          (steinbergNatural f (M L) (M N) a.plus a.plus_formula _).2
        _ = (model N).plusToKernel ((model N).milnorToPlus (mapDegree f 2 x)).toMul := by
          rw [(model L).kernel_formula, (model N).kernel_formula]
          exact congrArg Additive.toMul (DFunLike.congr_fun (symbolMap_natural f) x)
    refine ⟨hPlus, ?_⟩
    let y := ((model L).milnorToPlus x).toMul
    have hLoop :
        higherInduced 1 a.q.space ((C L).group 1 y) =
          (C N).group 1 (((model N).milnorToPlus (mapDegree f 2 x)).toMul) :=
      (DFunLike.congr_fun (ha 1) y).symm.trans (congrArg ((C N).group 1) hPlus)
    have hDeloop (z : HigherPi 2 (KSpace (A L).exact) (KBasepoint (A L).exact)) :
        a.q.group 2 ((model L).delooping z) =
          (model N).delooping (higherInduced 1 a.q.space z) := by
      change a.q.group 2 (adj (zeroVertex (A L).exact) 1 (MulOpposite.unop z)) =
        adj (zeroVertex (A N).exact) 1 (piSuccMap 1 a.q.space (MulOpposite.unop z))
      rw [a.q.group_formula 2, a.q.space_formula]
      exact (DFunLike.congr_fun (adjNatural a.q.bq 1) (MulOpposite.unop z)).symm
    exact (hDeloop _).trans (congrArg (model N).delooping hLoop)

/-- The natural degree-two Milnor comparison for the ring plus and Quillen models. -/
theorem higherModelComparison : Specs.HigherModelComparison.higherModelComparison.{u} :=
  higherModelComparison_conditional KTheoryFoundations.RingQuillenComparison.ringQuillenComparison

end KTheoryFoundations.Milnor
