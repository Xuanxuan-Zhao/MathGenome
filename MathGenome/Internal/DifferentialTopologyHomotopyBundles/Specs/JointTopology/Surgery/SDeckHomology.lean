import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDeckAction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology
import Mathlib.RepresentationTheory.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.Defs

noncomputable section
namespace JointTopology.Surgery.SDeckHomology.Spec
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.ChainLES
open P202Specs.RelativeFundamentalClass.Triple
open JointTopology.Surgery.SDeckAction.Spec
universe u v w t s

abbrev ComplexZ := ChainComplex (ModuleCat.{v} ℤ) ℤ

variable {G : Type w} [Group G]

def rep {C : ComplexZ.{v}} (a : G →* End C) (n : ℤ) :
    Representation ℤ G (C.homology n) :=
  (ModuleCat.endRingEquiv _).toMonoidHom.comp
    (((HomologicalComplex.homologyFunctor _ _ n).mapEnd C).comp a)

def actsLinearly {C D : ComplexZ.{v}} (a : G →* End C) (b : G →* End D)
    (i j : ℤ) (f : C.homology i ⟶ D.homology j) : Prop :=
  ∀ (r : MonoidAlgebra ℤ G) (x : C.homology i),
    f ((rep a i).asAlgebraHom r x) = (rep b j).asAlgebraHom r (f x)

variable {B : Type u} {E : Type v} [TopologicalSpace E] (p : E → B)
  (ρ : G →* deckGroup p) (V A D : Set B)

abbrev action (ρ : G →* deckGroup p) (V A : Set B) :=
  (relativeChainAction p V A).comp ρ

def deckModuleType : Prop :=
  ∀ {B : Type u} {E : Type v} [TopologicalSpace E] (p : E → B)
    {G : Type w} [Group G] (ρ : G →* deckGroup p) (V A : Set B) (n : ℤ),
    let H := relativeHomology ℤ ℤ (liftedPair p V A) n
    ∃ m : Module (MonoidAlgebra ℤ G) H,
      letI := m
      ∀ (r : MonoidAlgebra ℤ G) (x : H),
        r • x = (rep (action p ρ V A) n).asAlgebraHom r x ∧
        ∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x =
          homologyMap (relativeChainAction p V A (ρ g)).asHom n x

abbrev stageSet (V A : Set B) : Set (fullLift p V) :=
  (liftedPair p V A).subspace

def lowerPairAction (ρ : G →* deckGroup p) (V A D : Set B) :
    G →* End (subspacePair (stageSet p V A) (stageSet p V D)) where
  toFun g := .of (P202Specs.RelativeFundamentalClass.CollarLocalization.subspacePairMap
    (stageAction p V (ρ g)).asHom.hom
    (pairAction p V A (ρ g)).asHom.mapsTo (pairAction p V D (ρ g)).asHom.mapsTo)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

abbrev lowerAction (ρ : G →* deckGroup p) (V A D : Set B) :=
  ((relativeFunctor (ordinaryFunctor ℤ ℤ)).mapEnd _).comp (lowerPairAction p ρ V A D)

abbrev liftedSequence (V : Set B) {A D : Set B} (h : A ⊆ D) :=
  tripleSequence (ordinaryFunctor ℤ ℤ)
    (show stageSet p V A ⊆ stageSet p V D from fun _ hx => h hx)

def deckTripleType : Prop :=
  ∀ {B : Type u} {E : Type v} [TopologicalSpace E] (p : E → B)
    {G : Type w} [Group G] (ρ : G →* deckGroup p) (V A D : Set B) (h : A ⊆ D),
    let S := liftedSequence p V h
    let a := lowerAction p ρ V A D
    let b := action p ρ V A
    let c := action p ρ V D
    (∀ g, (a g).asHom ≫ S.f = S.f ≫ (b g).asHom ∧
      (b g).asHom ≫ S.g = S.g ≫ (c g).asHom) ∧
    ∃ k : DegreewiseShortExact S,
      (∀ n, (HomologySequence.composableArrows₂ S n).Exact) ∧
      (∀ i j (hij : (ComplexShape.down ℤ).Rel i j), (segment k i j hij).Exact) ∧
      (LiftsExist S k ∧ LiftFormula S k ∧ Independence S k) ∧
      (∀ n, actsLinearly a b n n (homologyMap S.f n)) ∧
      (∀ n, actsLinearly b c n n (homologyMap S.g n)) ∧
      ∀ i j (hij : (ComplexShape.down ℤ).Rel i j),
        actsLinearly c a i j (connecting k i j hij)

def rowCoordinatesType : Prop :=
  ∀ {R : Type u} [Ring R] {M : Type v} {N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {I : Type t} {J : Type s} [Fintype I] (b : Module.Basis I R M)
    (d : Module.Basis J R N) (f : M →ₗ[R] N) (x : M),
    (fun j => d.repr (f x) j) =
      Matrix.vecMul (fun i => b.repr x i) (Matrix.of fun i j => d.repr (f (b i)) j)

end JointTopology.Surgery.SDeckHomology.Spec
