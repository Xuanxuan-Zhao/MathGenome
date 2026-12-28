import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.OrdinaryHomologyAxioms
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SmallChainEquivalence
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.ExcisionMayerVietoris
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.SpheresDisks
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.ChainLES P202Specs.RelativeFundamentalClass.Triple
namespace JointTopology.Homology
universe u v w

def ordinary_les_type : Prop :=
  P202Specs.RelativeSingularChains.ordinary_les_type.{u,v,w}

def reduced_les_type : Prop :=
  P202Specs.RelativeSingularChains.reduced_les_type.{u,v,w}

def ordinary_endpoint_type : Prop :=
  P202Specs.RelativeSingularChains.ordinary_endpoint_type.{u,v,w}

def homology_type : Prop :=
  P202Specs.PrismHomotopy.Expected.homology.{u,v,w}

def relativeHomology_type : Prop :=
  P202Specs.PrismHomotopy.Expected.relativeHomology.{u,v,w}

def relative_type : Prop :=
  P202Specs.PrismHomotopy.Expected.relative.{u,v,w}

def long_exact_type : Prop :=
  P202Specs.CohomologyPairs.long_exact_type.{u,v,w}

def homotopy_invariant_type : Prop :=
  P202Specs.CohomologyPairs.homotopy_invariant_type.{u,v,w}

def isomorphism_type : Prop :=
  P202Specs.Excision.isomorphism_type.{u,v}

def naturality_type : Prop :=
  P202Specs.Excision.naturality_type.{u,v}

def absoluteEquivalence_type : Prop :=
  P202Specs.SmallChainEquivalence.absoluteEquivalence_type.{u,v,w}

def relativeEquivalence_type : Prop :=
  P202Specs.SmallChainEquivalence.relativeEquivalence_type.{u,v,w}

def mayerVietoris_type : Prop :=
  P202Specs.MayerVietoris.mayerVietoris_type.{u,v,w}

def excision_type : Prop :=
  P202Specs.CohomologyExcisionMV.excision_type.{u,v,w}

def excision_naturality_type : Prop :=
  P202Specs.CohomologyExcisionMV.excision_naturality_type.{u,v,w}

def mayer_vietoris_type : Prop :=
  P202Specs.CohomologyExcisionMV.mayer_vietoris_type.{u,v,w}

def sphereHomology_type : Prop :=
  P202Specs.SpheresDisks.sphereHomology_type.{u,v}

def diskHomology_type : Prop :=
  P202Specs.SpheresDisks.diskHomology_type.{u,v}

def chainAdditivity_type : Prop :=
  P202Specs.OrdinaryHomologyAxioms.chainAdditivity_type.{u,v,w}

def ordinaryChainAdditivity_type : Prop :=
  P202Specs.OrdinaryHomologyAxioms.ordinaryChainAdditivity_type.{u,v,w}

def homologyAdditivity_type : Prop :=
  P202Specs.OrdinaryHomologyAxioms.homologyAdditivity_type.{u,v,w}

def diskContractible_type : Prop :=
  ∀ n, ContractibleSpace (P202Specs.SpheresDisks.disk n)

def ordinaryExcision_type : Prop :=
  ∀ (R : Type u) [CommRing R] (D : P202Specs.Excision.Data.{v}),
    QuasiIso (relativeMap (ordinaryFunctor R R) D.inclusion)


/-- Exactness with the positive connecting morphism, natural for all maps of
short sequences. This includes the maps induced by continuous maps of triples. -/
def LongSequence {R : Type u} [CommRing R] {c : ComplexShape ℤ}
    (S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)) : Prop :=
  ∃ h : DegreewiseShortExact S,
    (∀ n, (HomologySequence.composableArrows₂ S n).Exact) ∧
    (∀ i j (hij : c.Rel i j), (segment h i j hij).Exact) ∧
    (LiftsExist S h ∧ LiftFormula S h ∧ Independence S h) ∧
    ∀ {T : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)}
      (φ : S ⟶ T) (k : DegreewiseShortExact T),
      (∀ n, homologyMap S.f n ≫ homologyMap φ.τ₂ n =
        homologyMap φ.τ₁ n ≫ homologyMap T.f n) ∧
      (∀ n, homologyMap S.g n ≫ homologyMap φ.τ₃ n =
        homologyMap φ.τ₂ n ≫ homologyMap T.g n) ∧
      ∀ i j (hij : c.Rel i j), connecting h i j hij ≫ homologyMap φ.τ₁ j =
        homologyMap φ.τ₃ i ≫ connecting k i j hij

/-- Dual of C(B,A) → C(X,A) → C(X,B), using the same Hom functor as for pairs. -/
abbrev tripleCochains (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] {X : Type w} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) :=
  (tripleSequence (ordinaryFunctor R R) h).op.map
    (dualComplexFunctor R M (ComplexShape.down ℤ))

def tripleHomology_type : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (X : Type w) [TopologicalSpace X] (A B : Set X) (h : A ⊆ B),
    LongSequence (tripleSequence (ordinaryFunctor R M) h) ∧
    LongSequence (tripleSequence (reducedFunctor R M) h)

def tripleCohomology_type : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (X : Type w) [TopologicalSpace X] (A B : Set X) (h : A ⊆ B),
    LongSequence (tripleCochains R M h)

def cohomologyProduct_type : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (I : Type w) (X : I → TopCat.{w}) (q : ℤ),
    Function.Bijective (fun a : ordinaryCohomology R M (TopCat.of (Σ i, X i)) q =>
      fun i => (ordinaryCohomologyFunctor R M q).map (TopCat.sigmaι X i).op a)

end JointTopology.Homology
