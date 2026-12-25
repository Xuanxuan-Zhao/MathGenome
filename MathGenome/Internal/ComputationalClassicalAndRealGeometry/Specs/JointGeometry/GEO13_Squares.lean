import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_HigherDiagonals

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open scoped TensorProduct Simplicial

universe w

namespace JointGeometry.Squares.Specs

open HigherDiagonals.Specs Homology.Specs
open P202Specs.CupProduct (Cochain cocycleValue)
open P202Specs.RelativeCupProduct (relativeCocycleValue)
open P202Specs.SingularChains (reducedNonnegativeIso)

abbrev NormalizedCochain (S : SSet.{w}) (n : ℕ) := C S n →ₗ[F₂] F₂

def normalizedCoboundary (S : SSet.{w}) (n : ℕ) :
    NormalizedCochain S n →ₗ[F₂] NormalizedCochain S (n+1) :=
  LinearMap.lcomp F₂ F₂ ((normalized S).d (n+1) n).hom

/-- Evaluation on the indicated bidegree of the higher diagonal. -/
def cupI (D : ∀ i, Operation.{w} i) {S : SSet.{w}} {p q m i : ℕ}
    (h : p + q = m + i) (a : NormalizedCochain S p) (b : NormalizedCochain S q) :
    NormalizedCochain S m :=
  ((LinearMap.mul' F₂ F₂).comp (TensorProduct.map a b)).comp
    ((LinearMap.proj (R := F₂)
      (φ := fun j : Split (m+i) => C S j.val.1 ⊗[F₂] C S j.val.2)
      ⟨(p,q), h⟩).comp (D i S m))

/-- The natural normalization equivalence sends a raw cochain to its
restriction along the Moore complex inclusion. -/
def squareCochain (D : ∀ i, Operation.{w} i) (X : TopCat.{w}) (n j : ℕ)
    (a : Cochain F₂ X n) : Cochain F₂ X (n+j) :=
  if h : j ≤ n then
    (cupI D (i := n-j) (by omega) (a.comp ((inclusion (singular X)).f n).hom)
      (a.comp ((inclusion (singular X)).f n).hom)).comp
        ((projection (singular X)).f (n+j)).hom
  else 0

abbrev AComplex (X : TopCat.{w}) := (cochains F₂).obj (op X)
abbrev RComplex (P : Pair.{w}) := (relativeCochains F₂).obj (op P)
abbrev UComplex (X : TopCat.{w}) := (reducedCochains F₂).obj (op X)

def reducedCocycleValue (X : TopCat.{w}) (n : ℕ)
    (a : (UComplex X).cycles (n : ℤ)) : Cochain F₂ X n :=
  ((UComplex X).iCycles (n : ℤ) a).comp (reducedNonnegativeIso F₂ F₂ X n).inv.hom

abbrev AbsoluteFamily := ∀ (X : TopCat.{w}) (n j : ℕ), HC F₂ X n →ₗ[F₂] HC F₂ X (n+j : ℕ)
abbrev RelativeFamily := ∀ (P : Pair.{w}) (n j : ℕ), HCR F₂ P n →ₗ[F₂] HCR F₂ P (n+j : ℕ)
abbrev ReducedFamily := ∀ (X : TopCat.{w}) (n j : ℕ),
  reducedHC F₂ X n →ₗ[F₂] reducedHC F₂ X (n+j : ℕ)

/-- Both the cocycle assertion and descent for every representative are
expressed by the induced operation's representation formula. -/
structure Laws (D : ∀ i, Operation.{w} i) (A : AbsoluteFamily.{w})
    (R : RelativeFamily.{w}) (U : ReducedFamily.{w}) : Prop where
  absolute_represents : ∀ (X : TopCat.{w}) (n j : ℕ) (a : (AComplex X).cycles (n : ℤ)),
    ∃ b : (AComplex X).cycles ((n+j : ℕ) : ℤ),
      cocycleValue F₂ X (n+j) b = squareCochain D X n j (cocycleValue F₂ X n a) ∧
      A X n j ((AComplex X).homologyπ (n : ℤ) a) =
        (AComplex X).homologyπ ((n+j : ℕ) : ℤ) b
  relative_represents : ∀ (P : Pair.{w}) (n j : ℕ) (a : (RComplex P).cycles (n : ℤ)),
    ∃ b : (RComplex P).cycles ((n+j : ℕ) : ℤ),
      relativeCocycleValue F₂ P (n+j) b =
        squareCochain D P.space n j (relativeCocycleValue F₂ P n a) ∧
      R P n j ((RComplex P).homologyπ (n : ℤ) a) =
        (RComplex P).homologyπ ((n+j : ℕ) : ℤ) b
  reduced_represents : ∀ (X : TopCat.{w}) (n j : ℕ) (a : (UComplex X).cycles (n : ℤ)),
    ∃ b : (UComplex X).cycles ((n+j : ℕ) : ℤ),
      reducedCocycleValue X (n+j) b = squareCochain D X n j (reducedCocycleValue X n a) ∧
      U X n j ((UComplex X).homologyπ (n : ℤ) a) =
        (UComplex X).homologyπ ((n+j : ℕ) : ℤ) b
  absolute_natural : ∀ {X Y : TopCat.{w}} (f : X ⟶ Y) (n j : ℕ) (a : HC F₂ Y n),
    A X n j ((cohomologyFunctor F₂ n).map f.op a) =
      (cohomologyFunctor F₂ (n+j : ℕ)).map f.op (A Y n j a)
  relative_natural : ∀ {P Q : Pair.{w}} (f : P ⟶ Q) (n j : ℕ) (a : HCR F₂ Q n),
    R P n j ((relativeCohomologyFunctor F₂ n).map f.op a) =
      (relativeCohomologyFunctor F₂ (n+j : ℕ)).map f.op (R Q n j a)
  reduced_natural : ∀ {X Y : TopCat.{w}} (f : X ⟶ Y) (n j : ℕ) (a : reducedHC F₂ Y n),
    U X n j ((reducedCohomologyFunctor F₂ n).map f.op a) =
      (reducedCohomologyFunctor F₂ (n+j : ℕ)).map f.op (U Y n j a)
  absolute_zero : ∀ (X : TopCat.{w}) (n : ℕ), A X n 0 = LinearMap.id
  relative_zero : ∀ (P : Pair.{w}) (n : ℕ), R P n 0 = LinearMap.id
  reduced_zero : ∀ (X : TopCat.{w}) (n : ℕ), U X n 0 = LinearMap.id
  absolute_top : ∀ (X : TopCat.{w}) (n : ℕ) (a : HC F₂ X n), A X n n a = Homology.Specs.cup F₂ X n n a a
  relative_top : ∀ (P : Pair.{w}) (n : ℕ) (a : (RComplex P).cycles (n : ℤ)),
    ∃ b : (RComplex P).cycles ((n+n : ℕ) : ℤ),
      relativeCocycleValue F₂ P (n+n) b =
        P202Specs.CupProduct.cup F₂ P.space n n
          (relativeCocycleValue F₂ P n a) (relativeCocycleValue F₂ P n a) ∧
      R P n n ((RComplex P).homologyπ (n : ℤ) a) =
        (RComplex P).homologyπ ((n+n : ℕ) : ℤ) b
  reduced_top : ∀ (X : TopCat.{w}) (n : ℕ) (a : (UComplex X).cycles (n : ℤ)),
    ∃ b : (UComplex X).cycles ((n+n : ℕ) : ℤ),
      reducedCocycleValue X (n+n) b =
        P202Specs.CupProduct.cup F₂ X n n (reducedCocycleValue X n a) (reducedCocycleValue X n a) ∧
      U X n n ((UComplex X).homologyπ (n : ℤ) a) =
        (UComplex X).homologyπ ((n+n : ℕ) : ℤ) b
  absolute_unstable : ∀ (X : TopCat.{w}) (n j : ℕ), n < j → A X n j = 0
  relative_unstable : ∀ (P : Pair.{w}) (n j : ℕ), n < j → R P n j = 0
  reduced_unstable : ∀ (X : TopCat.{w}) (n j : ℕ), n < j → U X n j = 0

namespace Expected

def squares : Prop :=
  ∃ (D : ∀ i, Operation.{w} i) (A : AbsoluteFamily.{w}) (R : RelativeFamily.{w})
    (U : ReducedFamily.{w}), Coherent D ∧ IsAlexanderWhitney (D 0) ∧ Laws D A R U

end Expected
end JointGeometry.Squares.Specs
