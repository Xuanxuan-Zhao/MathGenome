import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SplitExactComparison
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.StabilizationPlusComparison

/-! The ring specialization of the plus–Q comparison. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Topology

namespace KTheoryFoundations.Specs.RingQuillenComparison

open C04 C07 SplitExactComparison
open TopologyModelSpec P202Specs.Topology
open FreeStabilizationSpec PlusExtensionSpec RingPlusModelSpec StabilizationPlusComparisonSpec

universe u

/-- The projective Grothendieck group with the discrete topology. -/
def discreteKZero (R : Type u) [Ring R] : TopCat.{u} :=
  @TopCat.of (KZero R) ⊥

/-- The realization of a small projective presentation as a finite projective. -/
abbrev realizedProjective {R : Type u} [Ring R] (X : Projectives R) :
    FiniteProjective.{u,u} R :=
  (C02SmallModels.projectiveComparison.{u,0} R).obj X

/-- The module exact structure on the fixed small projective category. -/
structure ProjectiveModel (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)] where
  exact : ExactStructureData (Projectives R)
  split : ExtensionBase.IsSplit exact
  ambient : ∀ S : ShortComplex (Projectives R),
    exact.IsConflation S ↔
      (S.map (C02SmallModels.projectiveComparison.{u,0} R ⋙ inclusion R)).ShortExact

variable {R S : Type u} [Ring R] [Ring S]
  [HasFiniteBiproducts (Projectives R)] [HasFiniteBiproducts (Projectives S)]

/-- Scalar extension on the two models, with its free-stage compatibility. -/
structure ScalarComparison (A : ProjectiveModel R) (B : ProjectiveModel S)
    (M : PlusPair R) (N : PlusPair S) (d : FreeStabilizationSpec.Comparison R)
    (e : FreeStabilizationSpec.Comparison S)
    (F : BasedMap M.point (zeroPoint R)) (G : BasedMap N.point (zeroPoint S))
    (f : R →+* S) where
  scalar : ScalarExtension R f
  isExact : C01.isExactFunctorValue A.exact B.exact scalar.projectives
  q : ExactMaps isExact
  plus : BasedMap M.point N.point
  plus_formula : plus.map.comp M.incl = N.incl.comp (classifyingRingMap f)
  free_natural : (scalar.onZeroComponent.map.comp d.map.map).HomotopicRel
    (e.map.map.comp (classifyingRingMap f)) {stablePoint R}
  plus_natural : (scalar.onZeroComponent.map.comp F.map).HomotopicRel
    (G.map.comp plus.map) {M.point}

/-- The full product comparison. The labels on the components are the
formal differences of the two projective slots, with the numerator second. -/
structure ProductComparison (A : ProjectiveModel R) (M : PlusPair R)
    (F : BasedMap M.point (zeroPoint R)) where
  stabilized : SplitExactComparison.Comparison A.split
  degree : PiZero (FractionSpace R) ≃ KZero R
  degree_pair : ∀ L P : Projectives R,
    degree (ZerothHomotopy.mk (classifyingVertex (pair L P))) =
      KZero.of (realizedProjective P) - KZero.of (realizedProjective L)
  product : C(discreteKZero R × M.space, KSpace A.exact)
  product_inverse : HasHomotopyInverse product
  product_degree : ∀ (k : discreteKZero R) (z : M.space),
    ZerothHomotopy.mk (product (k, z)) = piZeroMap stabilized.toLoops.map (degree.symm k)
  atZero : BasedMap M.point (KBasepoint A.exact)
  zero_slice : (product.comp (⟨fun z => ((0 : KZero R), z), continuous_const.prodMk continuous_id⟩ :
    C(M.space, discreteKZero R × M.space))).Homotopic atZero.map
  zero_formula : atZero.map.Homotopic
    (stabilized.toLoops.map.comp ((componentInclusion R).hom.comp F.map))
  group : ∀ n : ℕ, plusK M n ≃* HigherPi (n + 1) (KSpace A.exact) (KBasepoint A.exact)
  group_formula : ∀ n, (group n).toMonoidHom = higherInduced n atZero

/-- The actual Q-space of finitely generated projectives is homotopy equivalent
to the product of discrete K₀ and the actual stable plus space. The zero
comparison identifies all positive homotopy groups under scalar extension.
The target groups are the shifted groups via the natural positive adjunction of C04. -/
def ringQuillenComparison : Prop :=
  ∃ (A : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)], ProjectiveModel R)
    (M : ∀ (R : Type u) [Ring R], PlusPair R)
    (d : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)],
      FreeStabilizationSpec.Comparison R)
    (F : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)],
      BasedMap (M R).point (zeroPoint R))
    (C : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)],
      ProductComparison (A R) (M R) (F R)),
    (∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)],
      (d R).Homology ∧ Compares (M R) (d R) (F R)) ∧
    ∀ {R S : Type u} [Ring R] [Ring S] [HasFiniteBiproducts (Projectives R)]
      [HasFiniteBiproducts (Projectives S)] (f : R →+* S),
      ∃ a : ScalarComparison (A R) (A S) (M R) (M S) (d R) (d S) (F R) (F S) f,
        (∀ n, ((C S).group n).toMonoidHom.comp (higherInduced n a.plus) =
          (higherInduced n a.q.space).comp ((C R).group n).toMonoidHom)

end KTheoryFoundations.Specs.RingQuillenComparison
