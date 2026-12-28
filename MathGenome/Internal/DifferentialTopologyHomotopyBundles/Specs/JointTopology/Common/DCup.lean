import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CapProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology

noncomputable section
open CategoryTheory HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.CupProduct P202Specs.RelativeCupProduct P202Specs.CapProducts
open P202Specs.UniversalCoefficientsCohomology (evaluation)
namespace JointTopology.DCupSpec
universe u w
variable (R : Type u) [CommRing R]

abbrev empty (X : TopCat.{w}) : Pair := ⟨X, ∅⟩
def weaken (X : TopCat.{w}) {U V : Set X} (h : U ⊆ V) :
    (⟨X,U⟩ : Pair) ⟶ (⟨X,V⟩ : Pair) := ⟨𝟙 X, fun _ hx => h hx⟩

/-- Both mixed products, using the canonical identification with the empty pair. -/
structure Mixed where
  emptyIso : ∀ (X : TopCat.{w}) (n : ℕ), Function.Bijective (forget R (empty X) n)
  left : ∀ (P : Pair.{w}) (p k : ℕ),
    HR R P p →ₗ[R] HR R (empty P.space) k →ₗ[R] HR R P (p+k)
  right : ∀ (P : Pair.{w}) (p k : ℕ),
    HR R (empty P.space) p →ₗ[R] HR R P k →ₗ[R] HR R P (p+k)
  leftRep : ∀ (P : Pair.{w}) (p k : ℕ)
      (a : (relativeCochains R R P).cycles (p : ℤ))
      (b : (relativeCochains R R (empty P.space)).cycles (k : ℤ)),
    ∃ c : (relativeCochains R R P).cycles ((p+k : ℕ) : ℤ),
      relativeCocycleValue R P (p+k) c = cup R P.space p k
        (relativeCocycleValue R P p a) (relativeCocycleValue R (empty P.space) k b) ∧
      left P p k ((relativeCochains R R P).homologyπ (p : ℤ) a)
        ((relativeCochains R R (empty P.space)).homologyπ (k : ℤ) b) =
          (relativeCochains R R P).homologyπ ((p+k : ℕ) : ℤ) c
  rightRep : ∀ (P : Pair.{w}) (p k : ℕ)
      (a : (relativeCochains R R (empty P.space)).cycles (p : ℤ))
      (b : (relativeCochains R R P).cycles (k : ℤ)),
    ∃ c : (relativeCochains R R P).cycles ((p+k : ℕ) : ℤ),
      relativeCocycleValue R P (p+k) c = cup R P.space p k
        (relativeCocycleValue R (empty P.space) p a) (relativeCocycleValue R P k b) ∧
      right P p k ((relativeCochains R R (empty P.space)).homologyπ (p : ℤ) a)
        ((relativeCochains R R P).homologyπ (k : ℤ) b) =
          (relativeCochains R R P).homologyπ ((p+k : ℕ) : ℤ) c

def Compatible (m : Mixed.{u,w} R) (t : NaturalRelativeCupProduct.{u,w} R) : Prop :=
  ∀ (P : TwoSubspaces.{w}) (h : P.IsOpen) (p k : ℕ)
    (a : HR R P.leftPair p) (b : HR R P.rightPair k),
  relativePullback R (weaken P.space (Set.subset_union_left (s := P.left) (t := P.right)))
    (p+k) (t.product P h p k (a ⊗ₜ[R] b)) =
      m.left P.leftPair p k a (relativePullback R (weaken P.space (Set.empty_subset P.right)) k b) ∧
  relativePullback R (weaken P.space (Set.subset_union_right (s := P.left) (t := P.right)))
    (p+k) (t.product P h p k (a ⊗ₜ[R] b)) =
      m.right P.rightPair p k (relativePullback R (weaken P.space (Set.empty_subset P.left)) p a) b

def Natural (d : PairProducts.{u,w} R) : Prop :=
  ∀ {P Q : Pair.{w}} (f : P ⟶ Q) (p : ℕ) (q : ℤ) (z : relativeHomology R R P q),
  (∀ a : HR R Q p,
    homologyMap ((ordinaryFunctor R R).map f.map) (q-p)
      (d.relative P p q (relativePullback R f p a ⊗ₜ[R] z)) =
    d.relative Q p q (a ⊗ₜ[R] homologyMap (relativeMap (ordinaryFunctor R R) f) q z)) ∧
  (∀ a : H R Q.space p,
    homologyMap (relativeMap (ordinaryFunctor R R) f) (q-p)
      (d.absolute P p q (hPullback R f.map p a ⊗ₜ[R] z)) =
    d.absolute Q p q (a ⊗ₜ[R] homologyMap (relativeMap (ordinaryFunctor R R) f) q z))

def shiftH (K : ChainComplex (ModuleCat.{max u w} R) ℤ) {i j : ℤ} (h : i = j) :
    K.homology i →ₗ[R] K.homology j :=
  (eqToIso (congrArg (fun n => K.homology n) h)).hom.hom

def Adjunction (m : Mixed.{u,w} R) (d : PairProducts.{u,w} R) : Prop :=
  ∀ (P : Pair.{w}) (p k : ℕ) (z : relativeHomology R R P ((p+k : ℕ) : ℤ)),
  (∀ (a : HR R P p) (b : HR R (empty P.space) k),
    evaluation R R (ordinaryComplex R R P.space) (k : ℤ) (forget R (empty P.space) k b)
      (shiftH R _ (by omega : ((p+k : ℕ) : ℤ)-p=(k : ℤ))
        (d.relative P p ((p+k : ℕ) : ℤ) (a ⊗ₜ[R] z))) =
      evaluation R R (ordinary R R P) ((p+k : ℕ) : ℤ) (m.left P p k a b) z) ∧
  (∀ (a : HR R (empty P.space) p) (b : HR R P k),
    evaluation R R (ordinary R R P) (k : ℤ) b
      (shiftH R _ (by omega : ((p+k : ℕ) : ℤ)-p=(k : ℤ))
        (d.absolute P p ((p+k : ℕ) : ℤ) (forget R (empty P.space) p a ⊗ₜ[R] z))) =
      evaluation R R (ordinary R R P) ((p+k : ℕ) : ℤ) (m.right P p k a b) z)

def products_type : Prop :=
  cochainLaws_type.{u,w} ∧ cohomologyRing_type.{u,w} ∧ comparison_type.{u,w} ∧
  pairing_type.{u,w} ∧ ordinaryNaturality_type.{u,w} ∧
  ∀ (R : Type u) [CommRing R], ∃ (m : Mixed.{u,w} R)
    (t : NaturalRelativeCupProduct.{u,w} R) (d : PairProducts.{u,w} R),
    Compatible R m t ∧ Natural R d ∧ Adjunction R m d
end JointTopology.DCupSpec
