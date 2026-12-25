import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

universe u w

namespace JointGeometry.CohomologyRing.Specs

open Homology.Specs
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.CohomologyPairs (cochainSequence)
open P202Specs.RelativeSingularChains (sequence)
open P202Specs.ChainLES (connecting)
open P202Specs.RelativeCupProduct (TwoSubspaces sumCochains)

abbrev F₂ := ZMod 2

def naturalRing_type := P202Specs.CupProduct.NaturalCohomologyRing.{0,w} F₂

def naturalRing : naturalRing_type.{w} :=
  P202.CupProduct.naturalCupRing F₂ P202.EilenbergZilber.equivalence

def naturalRelativeProduct_type :=
  P202Specs.RelativeCupProduct.NaturalRelativeCupProduct.{0,w} F₂

def naturalRelativeProduct : naturalRelativeProduct_type.{w} :=
  P202.RelativeCupProduct.cupProductOfComparison F₂ P202.RelativeCupProduct.comparison

def ringProduct_type : Prop :=
  ∀ (X : TopCat.{w}) (p q : ℕ), (naturalRing.ring X).product p q = cup F₂ X p q

def relativeProduct_type : Prop :=
  ∀ (P : TwoSubspaces.{w}) (h : P.IsOpen) (p q : ℕ),
    naturalRelativeProduct.product P h p q = relativeCup F₂ P h p q

def cupComm_type : Prop :=
  ∀ (X : TopCat.{w}) (p q : ℕ) (a : HC F₂ X p) (b : HC F₂ X q),
    GradedMonoid.mk (A := fun n : ℕ => HC F₂ X n) (p+q) (cup F₂ X p q a b) =
      GradedMonoid.mk (A := fun n : ℕ => HC F₂ X n) (q+p) (cup F₂ X q p b a)

def crossEvaluation_type : Prop :=
  ∀ (X Y : TopCat.{w}) (p q : ℕ) (a : HC F₂ X p) (b : HC F₂ Y q)
      (z : H F₂ X p) (t : H F₂ Y q),
    kronecker F₂ (productSpace X Y) ((p+q : ℕ) : ℤ) (cohomologyCross F₂ X Y p q a b)
      (homologyCross F₂ X Y p q (z ⊗ₜ[F₂] t)) =
      kronecker F₂ X p a z * kronecker F₂ Y q b t

def evaluationDuality_type : Prop :=
  ∀ (K : Type u) [Field K],
    (∀ (X : TopCat.{w}) (n : ℤ), Function.Bijective (kronecker K X n)) ∧
    (∀ (P : Pair.{w}) (n : ℤ), Function.Bijective (relativeKronecker K P n))

/-- Restriction and pushforward are adjoint for ordinary and relative classes. -/
def evaluationNaturality_type : Prop :=
  (∀ {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℤ) (a : HC F₂ Y n) (z : H F₂ X n),
    kronecker F₂ X n ((cohomologyFunctor F₂ n).map f.op a) z =
      kronecker F₂ Y n a ((homologyFunctor F₂ n).map f z)) ∧
  (∀ {P Q : Pair.{w}} (f : P ⟶ Q) (n : ℤ) (a : HCR F₂ Q n) (z : HR F₂ P n),
    relativeKronecker F₂ P n ((relativeCohomologyFunctor F₂ n).map f.op a) z =
      relativeKronecker F₂ Q n a ((relativeHomologyFunctor F₂ n).map f z))

def relativeCochainCup_type :=
  ∀ (P : TwoSubspaces.{w}) (p q : ℕ),
    ((relativeCochains F₂).obj (op P.leftPair)).X (p : ℤ) →ₗ[F₂]
      ((relativeCochains F₂).obj (op P.rightPair)).X (q : ℤ) →ₗ[F₂]
        (sumCochains F₂ P).X ((p+q : ℕ) : ℤ)

def relativeCochainCup : relativeCochainCup_type.{w} :=
  P202.RelativeCupProduct.cochainCup F₂

/-- Product rule in the sum-quotient complex, before open-cover comparison. -/
def relativeLeibniz_type : Prop :=
  ∀ (P : TwoSubspaces.{w}) (p q : ℕ)
      (a : ((relativeCochains F₂).obj (op P.leftPair)).X (p : ℤ))
      (b : ((relativeCochains F₂).obj (op P.rightPair)).X (q : ℤ)),
    let L := (relativeCochains F₂).obj (op P.leftPair)
    let R := (relativeCochains F₂).obj (op P.rightPair)
    let S := sumCochains F₂ P
    S.d ((p+q : ℕ) : ℤ) ((p+q+1 : ℕ) : ℤ) (relativeCochainCup P p q a b) =
      ((show (p+1+q : ℕ) = p+q+1 by omega) ▸
        relativeCochainCup P (p+1) q (L.d (p : ℤ) ((p+1 : ℕ) : ℤ) a) b) +
      relativeCochainCup P p (q+1) a (R.d (q : ℤ) ((q+1 : ℕ) : ℤ) b)

/-- The positive connecting maps of a pair are adjoint under evaluation. -/
def connectingEvaluation_type : Prop :=
  ∀ (P : Pair.{w}) (n : ℤ) (a : HC F₂ P.sub n) (z : HR F₂ P (n+1)),
    relativeKronecker F₂ P (n+1)
      (connecting (P202.CohomologyPairs.short_exact F₂ F₂ P) n (n+1) (by simp) a) z =
    kronecker F₂ P.sub n a
      (connecting (P202.RelativeSingularChains.ordinary_short_exact F₂ F₂ P)
        (n+1) n (by simp) z)

/-- An absolute class restricted to the subspace vanishes on each boundary
coming from the relative homology of the pair. -/
def restrictedClassOnBoundary_type : Prop :=
  ∀ (P : Pair.{w}) (n : ℤ) (a : HC F₂ P.space n) (z : HR F₂ P (n+1)),
    kronecker F₂ P.sub n ((cohomologyFunctor F₂ n).map P.inclusion.op a)
      (connecting (P202.RelativeSingularChains.ordinary_short_exact F₂ F₂ P)
        (n+1) n (by simp) z) = 0

end JointGeometry.CohomologyRing.Specs
