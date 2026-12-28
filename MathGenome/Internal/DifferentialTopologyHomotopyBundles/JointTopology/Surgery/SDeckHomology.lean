import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDeckHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDeckAction

noncomputable section
namespace JointTopology.Surgery.SDeckHomology
open CategoryTheory HomologicalComplex Spec
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.ChainLES
open P202Specs.RelativeFundamentalClass.CollarLocalization
open JointTopology.Surgery.SDeckAction.Spec
universe u v w t s

theorem rowCoordinates : Spec.rowCoordinatesType.{u,v,w,t,s} := by
  intro R _ M N _ _ _ _ I J _ b d f x
  funext j
  change d.repr (f x) j = ∑ i, b.repr x i * d.repr (f (b i)) j
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem deckModule : Spec.deckModuleType.{u,v,w} := by
  intro B E _ p G _ ρ V A n
  let a := action p ρ V A
  refine ⟨inferInstanceAs (Module (MonoidAlgebra ℤ G) (rep a n).asModule), ?_⟩
  intro r x
  refine ⟨rfl, fun g => ?_⟩
  change (rep a n).asAlgebraHom (MonoidAlgebra.single g 1) x = _
  rw [Representation.asAlgebraHom_single_one]
  rfl

theorem linear_of_commutes {G : Type w} [Group G] {C D : ComplexZ.{v}}
    (a : G →* End C) (b : G →* End D) (i j : ℤ)
    (f : C.homology i ⟶ D.homology j)
    (h : ∀ g, f ≫ homologyMap (b g).asHom j = homologyMap (a g).asHom i ≫ f) :
    actsLinearly a b i j f := by
  intro r x
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs => simp only [map_add, LinearMap.add_apply, hr, hs]
  | single g r =>
    have he : f (rep a i g x) = rep b j g (f x) :=
      congrArg (fun k : C.homology i ⟶ D.homology j => k x) (h g).symm
    simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply]
    rw [← he]
    exact f.hom.map_smul r _

theorem deckTriple : Spec.deckTripleType.{u,v,w} := by
  intro B E _ p G _ ρ V A D h
  let S := liftedSequence p V h
  let l : stageSet p V A ⊆ stageSet p V D := fun _ hx => h hx
  let φ : G → (S ⟶ S) := fun g =>
    tripleSequenceMap (ordinaryFunctor ℤ ℤ) (stageAction p V (ρ g)).asHom.hom l l
      (pairAction p V A (ρ g)).asHom.mapsTo (pairAction p V D (ρ g)).asHom.mapsTo
  obtain ⟨k, e, seg, lift, nat⟩ :=
    (JointTopology.Singular.tripleHomology ℤ ℤ (fullLift p V) _ _ l).1
  refine ⟨fun g => ⟨(φ g).comm₁₂, (φ g).comm₂₃⟩, k, e, seg, lift, ?_, ?_, ?_⟩
  · intro n
    exact linear_of_commutes _ _ _ _ _ (fun g => (nat (φ g) k).1 n)
  · intro n
    exact linear_of_commutes _ _ _ _ _ (fun g => (nat (φ g) k).2.1 n)
  · intro i j hij
    exact linear_of_commutes _ _ _ _ _ (fun g => (nat (φ g) k).2.2 i j hij)

end JointTopology.Surgery.SDeckHomology
