import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ModuleSize
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenWaldhausenComparison
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.RingQuillenComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Topology

universe u

namespace KTheoryFoundations.Specs.ProjectiveThreeModels

open TopologyModelSpec P202Specs.Topology
open FreeStabilizationSpec (Projectives zeroPoint)
open PlusExtensionSpec (PlusPair)
open RingPlusModelSpec (plusK)
open RingQuillenComparison (ProjectiveModel ProductComparison discreteKZero)
open _root_.KTheoryFoundations.Waldhausen
open ConnectiveSpectrumSpec (RelativeSModels ConnectiveSpectrum)

variable {R : Type u} [Ring R] [HasFiniteBiproducts (Projectives R)]

/-- The quotient-presentation model realizes the category of finite projective right
modules. Its comparison and inverse preserve the exact structures and give the
based comparison of Quillen spaces. -/
def RealizesFiniteProjectives (A : ProjectiveModel R) : Prop :=
  let F := C02SmallModels.projectiveComparison.{u,0} R
  ∃ e : F.IsEquivalence,
    letI := e
    ∃ h : HasFiniteBiproducts (FiniteProjective.{u,u} R),
      letI := h
      ∃ B : ExactStructureData (FiniteProjective.{u,u} R),
        (∀ T : ShortComplex (FiniteProjective.{u,u} R),
          (B.IsConflation T ↔ Nonempty T.Splitting) ∧
          (B.IsConflation T ↔ (T.map (inclusion R)).ShortExact)) ∧
        ∃ (hF : C01.isExactFunctorValue A.exact B F)
          (hG : C01.isExactFunctorValue B A.exact F.inv),
          Nonempty (C02Size.Comparison F.asEquivalence hF hG)

/-- The product comparisons and induced group identifications use the same
based equivalence obtained by looping the flag comparison. -/
structure Comparison (A : ProjectiveModel R) (P : PlusPair R)
    (f : BasedMap P.point (zeroPoint R)) (W : WaldhausenStructure (Projectives R)) where
  realization : RealizesFiniteProjectives A
  delooped : BasedHomotopyEquiv (SConstructionSpec.realizedBasepoint W) (C04.zeroVertex A.exact)
  looped : BasedHomotopyEquiv (SConstructionSpec.KBasepoint W) (C04.KBasepoint A.exact)
  looped_forward : looped.forward = loopMap delooped.forward
  looped_backward : looped.backward = loopMap delooped.backward
  quillenPlus : ProductComparison A P f
  waldhausenProduct_inverse : HasHomotopyInverse (looped.backward.map.comp quillenPlus.product)
  waldhausenZero_slice :
    ((looped.backward.map.comp quillenPlus.product).comp
      (⟨fun z => ((0 : KZero R), z), continuous_const.prodMk continuous_id⟩ :
        C(P.space, discreteKZero R × P.space))).Homotopic
      (looped.backward.comp quillenPlus.atZero).map
  quillenComponents : KZero R ≃ PiZero (C04.KSpace A.exact)
  quillenComponents_formula : ∀ k z, quillenComponents k =
    ZerothHomotopy.mk (quillenPlus.product (k, z))
  waldhausenComponents : KZero R ≃ PiZero (SConstructionSpec.KSpace W)
  waldhausenComponents_formula : ∀ k, waldhausenComponents k =
    piZeroMap looped.backward.map (quillenComponents k)
  sToQ : ∀ n, HigherPi (n + 1) (SConstructionSpec.KSpace W) (SConstructionSpec.KBasepoint W) ≃*
    HigherPi (n + 1) (C04.KSpace A.exact) (C04.KBasepoint A.exact)
  sToQ_formula : ∀ n, (sToQ n).toMonoidHom = higherInduced n looped.forward
  plusToS : ∀ n, plusK P n ≃*
    HigherPi (n + 1) (SConstructionSpec.KSpace W) (SConstructionSpec.KBasepoint W)
  plusToS_formula : ∀ n, (plusToS n).toMonoidHom =
    higherInduced n (looped.backward.comp quillenPlus.atZero)
  groups_agree : ∀ n, (plusToS n).trans (sToQ n) = quillenPlus.group n

/-- For every unital ring, the Quillen and Waldhausen connective K-spaces of
finite projectives identify with the full product of discrete K₀ and the stable
plus space. In positive degrees the comparison uses the zero slice. -/
def projectiveThreeModels : Prop :=
  ∃ M : RelativeSModels.{u}, @ConnectiveSpectrum M ∧
    ∀ (R : Type u) [Ring R],
      ∃ h : HasFiniteBiproducts (Projectives R),
        letI := h
        ∃ (A : ProjectiveModel R) (P : PlusPair R)
          (f : BasedMap P.point (zeroPoint R)) (W : WaldhausenStructure (Projectives R)),
          C09Flags.Models A.exact W ∧ Nonempty (Comparison A P f W)

end KTheoryFoundations.Specs.ProjectiveThreeModels
