import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsSmashComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary
import Mathlib.LinearAlgebra.Quotient.Bilinear
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeCohomologyKunneth
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeExternalProducts
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeEZ
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology

noncomputable section
open CategoryTheory
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.AlexanderWhitney
open Top03Specs.RelativeHomologyKunneth Top03Specs.HomologyCrossProduct
universe u v w t
namespace IndexGeometry.TOP05.ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev Co (X : TopCat.{w}) (n : ℕ) (A : Type u) [AddCommGroup A] :=
  Chains ℤ X n →ₗ[ℤ] A

variable {X Y : TopCat.{w}} {A : Type u} {B : Type v} {C : Type t}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def d {p : ℕ} (a : Co X p A) : Co X (p+1) A :=
  a.comp (boundary ℤ ℤ X p)

def pull {Z : TopCat.{w}} (f : Z ⟶ X) {p : ℕ} (a : Co X p A) : Co Z p A :=
  a.comp ((chainMap ℤ ℤ f).f p).hom

def cross (m : A →ₗ[ℤ] B →ₗ[ℤ] C) {p q n : ℕ} (h : p+q=n)
    (a : Co X p A) (b : Co Y q B) : Co (productSpace X Y) n C :=
  (TensorProduct.lift m).comp ((TensorProduct.map a b).comp
    ((LinearMap.proj (⟨(p,q),h⟩ : Diagonal n)).comp (aw ℤ X Y n)))

def cup (m : A →ₗ[ℤ] B →ₗ[ℤ] C) {p q n : ℕ} (h : p+q=n)
    (a : Co X p A) (b : Co X q B) : Co X n C :=
  pull (P202Specs.CupProduct.diagonalMap X) (cross m h a b)

def leibniz : Prop :=
  ∀ (X Y : TopCat.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) (a : Co X p A) (b : Co Y q B),
    d (cross m rfl a b) = cross m (by omega) (d a) b +
      (-1 : ℤ)^p • cross m (by omega) a (d b)

def natural : Prop :=
  ∀ {X Y X' Y' : TopCat.{w}} (f : X' ⟶ X) (g : Y' ⟶ Y)
    (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) (a : Co X p A) (b : Co Y q B),
    pull (productMap f g) (cross m rfl a b) = cross m rfl (pull f a) (pull g b)

def fieldHomology : Prop :=
  ∀ (k : Type u) [Field k] (P Q : OpenPair.{w}),
    ∃ e : ∀ n, TensorSum k P.val Q.val n ≃ₗ[k] H k (unionPair P.val Q.val) n,
      ∀ p q : ℕ, (e (p+q)).toLinearMap.comp (DirectSum.lof k _ _
        (⟨(p,q),rfl⟩ : Diagonal (p+q))) = homologyCrossProduct k P.val Q.val p q

open JointGeometry.Homology.Specs in
def comparison : Prop :=
  ∀ (R : Type u) [CommRing R] (P Q : P202Specs.RelativeSingularChains.Pair.{w})
    (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) (p q : ℕ)
    (a : HCR R P p) (b : HCR R Q q),
    absoluteCrossProduct R P.space Q.space p q = homologyCross R P.space Q.space p q ∧
    P202Specs.RelativeCupProduct.forget R (unionPair P Q) (p+q)
      (Top03Specs.CohomologyCrossProduct.product R P Q hP hQ p q (a ⊗ₜ[R] b)) =
    cohomologyCross R P.space Q.space p q
      (P202Specs.RelativeCupProduct.forget R P p a)
      (P202Specs.RelativeCupProduct.forget R Q q b)

def ringLaws : Prop :=
  Top03Specs.RelativeEZ.relativeEZ_type.{u,w} ∧
  Top03Specs.RelativeExternalProducts.relativeExternalProducts_type.{u,w} ∧
  Top03Specs.RelativeCohomologyKunneth.relativeCohomologyKunneth_type.{u,w} ∧
  P202Specs.CupProduct.cochainLaws_type.{u,w} ∧
  P202Specs.CupProduct.cohomologyRing_type.{u,w} ∧
  P202Specs.CapProducts.pairing_type.{u,w} ∧
  P202Specs.CapProducts.ordinaryBoundary_type.{u,w} ∧
  P202Specs.CapProducts.ordinaryNaturality_type.{u,w} ∧
  P202Specs.CapProducts.pairProducts_type.{u,w}

def cupLeibniz : Prop :=
  ∀ (X : TopCat.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) (a : Co X p A) (b : Co X q B),
    d (cup m rfl a b) = cup m (by omega) (d a) b +
      (-1 : ℤ)^p • cup m (by omega) a (d b)

def cupAssoc : Prop :=
  ∀ (X : TopCat.{w}) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = ae a (bc b c)) →
    ∀ (p q r : ℕ) (a : Co X p A) (b : Co X q B) (c : Co X r C),
      cup dc (Nat.add_assoc p q r) (cup ab rfl a b) c =
        cup ae rfl a (cup bc rfl b c)

/-- Evaluate the front face and retain the back chain with its paired coefficient.
The arguments z and b are the factors of a pure input z ⊗ b. -/
def capPure (m : A →ₗ[ℤ] B →ₗ[ℤ] C) {p q n : ℕ} (h : p+q=n)
    (a : Co X p A) (b : B) : Co X n (Chains ℤ X q ⊗[ℤ] C) :=
  cup ((TensorProduct.mk ℤ (Chains ℤ X q) C).flip.comp (m.flip b)) h a LinearMap.id

def capBoundary : Prop :=
  ∀ (X : TopCat.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) (a : Co X p A) (b : B)
    (z : Chains ℤ X (p+q+1)),
    capPure m rfl a b (boundary ℤ ℤ X (p+q) z) =
      capPure m (q := q) (by omega) (d a) b z +
      (-1 : ℤ)^p • (P202Specs.CupProduct.chainBoundary ℤ X q).rTensor C
        (capPure m (q := q+1) (by omega) a b z)

abbrev WithCoeff (X : TopCat.{w}) (n : ℕ) (B : Type v) [AddCommGroup B] :=
  Chains ℤ X n ⊗[ℤ] B

abbrev CapFamily (X : TopCat.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] :=
  ∀ {p q n : ℕ}, p+q=n → Co X p A →ₗ[ℤ] WithCoeff X n B →ₗ[ℤ] WithCoeff X q C

def capChains : Prop :=
  ∀ (X : TopCat.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C),
    ∃ cap : CapFamily X A B C,
      (∀ {p q n : ℕ} (h : p+q=n) (a : Co X p A) (b : B) (z : Chains ℤ X n),
        cap h a (z ⊗ₜ[ℤ] b) = capPure m h a b z) ∧
      ∀ (p q : ℕ) (a : Co X p A) (z : WithCoeff X (p+q+1) B),
        cap (q := q) rfl a ((P202Specs.CupProduct.chainBoundary ℤ X (p+q)).rTensor B z) =
          cap (q := q) (by omega) (d a) z +
          (-1 : ℤ)^p • (P202Specs.CupProduct.chainBoundary ℤ X q).rTensor C
            (cap (q := q+1) (by omega) a z)


def cupNatural : Prop :=
  ∀ {X Y : TopCat.{w}} (f : Y ⟶ X) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q n : ℕ) (h : p+q=n) (a : Co X p A) (b : Co X q B),
    pull f (cup m h a b) = cup m h (pull f a) (pull f b)

/-- Vanishing after restriction to either subspace. Testing all maps also covers
the two inclusions of an excisive triad. -/
def supported {p q n : ℕ} (a : Co X p A) (b : Co X q B) (c : Co X n C) : Prop :=
  ∀ {Z : TopCat.{w}} (i : Z ⟶ X), pull i a = 0 ∨ pull i b = 0 → pull i c = 0

def gradedCup : Prop :=
  ∀ (X : TopCat.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q n : ℕ) (h : p+q=n) (a : Co X p A) (b : Co X q B),
    d a = 0 → d b = 0 →
    supported a b (cup m h a b) ∧
    let diff := cup m h a b - (-1 : ℤ)^(p*q) • cup m.flip (by omega : q+p=n) b a
    (n = 0 → diff = 0) ∧
    ∀ (k : ℕ) (e : n = k+1), ∃ c : Co X k C, supported a b c ∧
      d c = (e ▸ diff)

open P202Specs.ShuffleModel (castChains shuffleComponent)

def shufflePair (m : A →ₗ[ℤ] B →ₗ[ℤ] C) {p q n : ℕ} (h : p+q=n) :
    WithCoeff X p A →ₗ[ℤ] WithCoeff Y q B →ₗ[ℤ] WithCoeff (productSpace X Y) n C :=
  TensorProduct.curry ((TensorProduct.map
    ((castChains ℤ h).comp (shuffleComponent ℤ X Y p q)) (TensorProduct.lift m)).comp
      (TensorProduct.tensorTensorTensorComm ℤ (Chains ℤ X p) A (Chains ℤ Y q) B).toLinearMap)

def bd (X : TopCat.{w}) (A : Type u) [AddCommGroup A] (p : ℕ) :
    WithCoeff X (p+1) A →ₗ[ℤ] WithCoeff X p A :=
  (P202Specs.CupProduct.chainBoundary ℤ X p).rTensor A

def pushChain (f : X ⟶ Y) (A : Type u) [AddCommGroup A] (p : ℕ) :
    WithCoeff X p A →ₗ[ℤ] WithCoeff Y p A :=
  ((chainMap ℤ ℤ f).f p).hom.rTensor A

def shuffleBoundary : Prop :=
  ∀ (X Y : TopCat.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C),
    (∀ (p q : ℕ) (x : WithCoeff X (p+1) A) (y : WithCoeff Y (q+1) B),
      bd (productSpace X Y) C (p+q+1) (shufflePair m (by omega) x y) =
        shufflePair m (by omega) (bd X A p x) y +
        (-1 : ℤ)^(p+1) • shufflePair m (by omega) x (bd Y B q y)) ∧
    (∀ (p : ℕ) (x : WithCoeff X (p+1) A) (y : WithCoeff Y 0 B),
      bd (productSpace X Y) C p (shufflePair m rfl x y) =
        shufflePair m rfl (bd X A p x) y) ∧
    (∀ (q : ℕ) (x : WithCoeff X 0 A) (y : WithCoeff Y (q+1) B),
      bd (productSpace X Y) C q (shufflePair m (Nat.zero_add _) x y) =
        shufflePair m (Nat.zero_add _) x (bd Y B q y))

def shuffleNatural : Prop :=
  ∀ {X X' Y Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) (x : WithCoeff X p A) (y : WithCoeff Y q B),
    pushChain (productMap f g) C (p+q) (shufflePair m rfl x y) =
      shufflePair m rfl (pushChain f A p x) (pushChain g B q y)


def swapMap (X Y : TopCat.{w}) : productSpace X Y ⟶ productSpace Y X :=
  TopCat.ofHom ⟨Prod.swap, continuous_swap⟩

def gradedCross : Prop :=
  ∀ (X Y : TopCat.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q n : ℕ) (h : p+q=n) (a : Co X p A) (b : Co Y q B),
    let a' := pull (firstProjection X Y) a
    let b' := pull (secondProjection X Y) b
    cross m h a b = cup m h a' b' ∧
    (d a = 0 → d b = 0 →
      supported a' b' (cross m h a b) ∧
      let diff := cross m h a b - (-1 : ℤ)^(p*q) •
        pull (swapMap X Y) (cross m.flip (by omega : q+p=n) b a)
      (n = 0 → diff = 0) ∧
      ∀ (k : ℕ) (e : n = k+1), ∃ c : Co (productSpace X Y) k C,
        supported a' b' c ∧ d c = (e ▸ diff))

def IsFront (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (cap : CapFamily X A B C) : Prop :=
  ∀ {p q n : ℕ} (h : p+q=n) (a : Co X p A) (b : B) (z : Chains ℤ X n),
    cap h a (z ⊗ₜ[ℤ] b) = capPure m h a b z

def capNatural : Prop :=
  ∀ {X Y : TopCat.{w}} (f : Y ⟶ X) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (cx : CapFamily X A B C) (cy : CapFamily Y A B C),
    IsFront m cx → IsFront m cy →
    ∀ (p q n : ℕ) (h : p+q=n) (a : Co X p A) (z : WithCoeff Y n B),
      cx h a (pushChain f B n z) = pushChain f C q (cy h (pull f a) z)

def capAssoc : Prop :=
  ∀ (X : TopCat.{w}) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (ac : A →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (be : B →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = be b (ac a c)) →
    ∀ (ca : CapFamily X A C E) (cb : CapFamily X B E F) (cd : CapFamily X D C F),
    IsFront ac ca → IsFront be cb → IsFront dc cd →
    ∀ (p q r : ℕ) (a : Co X p A) (b : Co X q B) (z : WithCoeff X (p+(q+r)) C),
      cd (Nat.add_assoc p q r) (cup ab rfl a b) z = cb rfl b (ca rfl a z)

/-- Relative chain formula on the quotient by the sum of subcomplexes. -/
def capRelative : Prop :=
  ∀ {X U V : TopCat.{w}} (i : U ⟶ X) (j : V ⟶ X)
    (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q n : ℕ) (h : p+q=n) (a : Co X p A),
    pull i a = 0 →
    let S := LinearMap.range (pushChain i B n) ⊔ LinearMap.range (pushChain j B n)
    let T := LinearMap.range (pushChain j C q)
    ∃ op : (WithCoeff X n B ⧸ S) →ₗ[ℤ] (WithCoeff X q C ⧸ T),
      ∀ (z : Chains ℤ X n) (b : B), op (S.mkQ (z ⊗ₜ[ℤ] b)) = T.mkQ (capPure m h a b z)

def shuffleRelative : Prop :=
  ∀ {X Y U V : TopCat.{w}} (i : U ⟶ X) (j : V ⟶ Y)
    (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
    let S := LinearMap.range (pushChain i A p)
    let T := LinearMap.range (pushChain j B q)
    let W := LinearMap.range (pushChain (productMap i (𝟙 Y)) C (p+q)) ⊔
      LinearMap.range (pushChain (productMap (𝟙 X) j) C (p+q))
    ∃ op : (WithCoeff X p A ⧸ S) →ₗ[ℤ] (WithCoeff Y q B ⧸ T) →ₗ[ℤ]
        (WithCoeff (productSpace X Y) (p+q) C ⧸ W),
      ∀ x y, op (S.mkQ x) (T.mkQ y) = W.mkQ (shufflePair m rfl x y)

def cupRelative : Prop :=
  ∀ {X U V : TopCat.{w}} (i : U ⟶ X) (j : V ⟶ X)
    (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q n : ℕ) (h : p+q=n) (a : Co X p A) (b : Co X q B),
    pull i a = 0 → pull j b = 0 →
    let S := LinearMap.range ((chainMap ℤ ℤ i).f n).hom ⊔
      LinearMap.range ((chainMap ℤ ℤ j).f n).hom
    ∃ op : (Chains ℤ X n ⧸ S) →ₗ[ℤ] C, ∀ z, op (S.mkQ z) = cup m h a b z

/-- The sum-to-union comparison in the coefficient models of TOP05. -/
def openComparison : Prop :=
  ∀ (P : P202Specs.RelativeCupProduct.TwoSubspaces.{w}), P.IsOpen →
    ∀ (A : Type u) [AddCommGroup A],
      OrdinarySpec.isoOnGroups (P202Specs.RelativeCupProduct.sumToUnion ℤ P) A

open P202Specs.RelativeCupProduct (TwoSubspaces sumQuotient sumProjection sumChains)

def sumCoord (P : TwoSubspaces.{w}) (n : ℕ) :
    Chains ℤ P.space n →ₗ[ℤ] (sumQuotient ℤ P).X (n : ℤ) :=
  ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫ (sumProjection ℤ P).f (n : ℤ)).hom

def sumCoordinates : Prop :=
  ∀ (P : TwoSubspaces.{w}) (n : ℕ),
    Function.Surjective (sumCoord P n) ∧
    (sumCoord P n).ker = sumChains ℤ P n ∧
    ∀ z : Chains ℤ P.space (n+1),
      (sumQuotient ℤ P).d ((n+1 : ℕ) : ℤ) n (sumCoord P (n+1) z) =
        sumCoord P n (boundary ℤ ℤ P.space n z)

def sumCup : Prop :=
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q n : ℕ) (h : p+q=n)
    (a : Co P.space p A) (b : Co P.space q B),
    pull P.leftPair.inclusion a = 0 → pull P.rightPair.inclusion b = 0 →
    ∃! c : (sumQuotient ℤ P).X (n : ℤ) →ₗ[ℤ] C, c.comp (sumCoord P n) = cup m h a b

abbrev SumCo (P : TwoSubspaces.{w}) (n : ℕ) (C : Type t) [AddCommGroup C] :=
  (sumQuotient ℤ P).X (n : ℤ) →ₗ[ℤ] C

def sumD (P : TwoSubspaces.{w}) (n : ℕ) (c : SumCo P n C) : SumCo P (n+1) C :=
  c.comp ((sumQuotient ℤ P).d ((n+1 : ℕ) : ℤ) n).hom

/-- Actual cocycles on the integral sum quotient and the relative coboundary
witness for their Koszul swap. -/
def relativeSwap : Prop :=
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q n : ℕ) (h : p+q=n)
    (a : Co P.space p A) (b : Co P.space q B),
    pull P.leftPair.inclusion a = 0 → pull P.rightPair.inclusion b = 0 →
    d a = 0 → d b = 0 →
    ∃ c c' : SumCo P n C, c.comp (sumCoord P n) = cup m h a b ∧
      c'.comp (sumCoord P n) = cup m.flip (by omega) b a ∧
      sumD P n c = 0 ∧ sumD P n c' = 0 ∧
      let diff := c - (-1 : ℤ)^(p*q) • c'
      (n = 0 → diff = 0) ∧
      ∀ (k : ℕ) (e : n = k+1), ∃ z : SumCo P k C, sumD P k z = (e ▸ diff)


open P202Specs.RelativeSingularChains (Pair projection)
open HomologicalComplex Opposite
abbrev RC (P : Pair.{w}) (A : Type u) [AddCommGroup A] := Chains.relativeCochains P A
abbrev SC (P : TwoSubspaces.{w}) (C : Type t) [AddCommGroup C] :=
  Chains.homCochains (sumQuotient ℤ P) C

def relCoord (P : Pair.{w}) (n : ℕ) :
    Chains ℤ P.space n →ₗ[ℤ] (Chains.integralChains P).X (n : ℤ) :=
  ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫ (projection OrdinarySpec.sing P).f (n : ℤ)).hom

def relVal (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :
    (RC P A).X (n : ℤ) →ₗ[ℤ] Co P.space n A :=
  (relCoord P n).lcomp ℤ A

def rVal (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :
    (RC P A).cycles (n : ℤ) →ₗ[ℤ] Co P.space n A :=
  (relVal P A n).comp ((RC P A).iCycles (n : ℤ)).hom

def sVal (P : TwoSubspaces.{w}) (C : Type t) [AddCommGroup C] (n : ℕ) :
    (SC P C).cycles (n : ℤ) →ₗ[ℤ] Co P.space n C :=
  ((sumCoord P n).lcomp ℤ C).comp ((SC P C).iCycles (n : ℤ)).hom

abbrev rClass (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  ((RC P A).homologyπ (n : ℤ)).hom

abbrev sClass (P : TwoSubspaces.{w}) (C : Type t) [AddCommGroup C] (n : ℕ) :=
  ((SC P C).homologyπ (n : ℤ)).hom

abbrev toSum (P : TwoSubspaces.{w}) (C : Type t) [AddCommGroup C] (n : ℕ) :=
  homologyMap ((OrdinarySpec.contra C).map
    (P202Specs.RelativeCupProduct.sumToUnion ℤ P).op) (n : ℤ)

abbrev Bilin (R : Type) [CommRing R] (M : ModuleCat.{u} R) (N : ModuleCat.{v} R)
    (L : ModuleCat.{t} R) := M →ₗ[R] N →ₗ[R] L

abbrev CupOp (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (p q : ℕ) :=
  Bilin ℤ (Chains.relativeCohomology P.leftPair A p)
    (Chains.relativeCohomology P.rightPair B q)
      (Chains.relativeCohomology P.unionPair C ((p+q : ℕ) : ℤ))

def RepresentsCup (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CupOp P A B C p q) : Prop :=
  ∀ (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (RC P.rightPair B).cycles (q : ℤ)),
    ∃ c : (SC P C).cycles ((p+q : ℕ) : ℤ),
      sVal P C (p+q) c = cup m rfl (rVal P.leftPair A p a) (rVal P.rightPair B q b) ∧
      toSum P C (p+q) (μ (rClass P.leftPair A p a) (rClass P.rightPair B q b)) =
        sClass P C (p+q) c

def cupClasses : Prop :=
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
    (P.IsOpen ∨ IsIso (toSum P C (p+q))) →
    ∃! μ : CupOp P A B C p q, RepresentsCup P m p q μ

open Top03.Products.Expected (productSubspaces fstPairMap sndPairMap productPairMap)
open P202Specs.RelativeSingularChains (relativeMap)

abbrev relPull {P Q : Pair.{w}} (f : P ⟶ Q) (A : Type u) [AddCommGroup A] :=
  (OrdinarySpec.contra A).map (relativeMap OrdinarySpec.sing f).op

abbrev hPull {P Q : Pair.{w}} (f : P ⟶ Q) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  (homologyMap (relPull f A) (n : ℤ)).hom

abbrev CrossOp (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (p q : ℕ) :=
  Bilin ℤ (Chains.relativeCohomology P A p) (Chains.relativeCohomology Q B q)
    (Chains.relativeCohomology (productSubspaces P Q).unionPair C ((p+q : ℕ) : ℤ))

def RepresentsCross (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CrossOp P Q A B C p q) : Prop :=
  ∀ (a : (RC P A).cycles (p : ℤ)) (b : (RC Q B).cycles (q : ℤ)),
    ∃ c : (SC (productSubspaces P Q) C).cycles ((p+q : ℕ) : ℤ),
      sVal (productSubspaces P Q) C (p+q) c = cross m rfl (rVal P A p a) (rVal Q B q b) ∧
      toSum (productSubspaces P Q) C (p+q) (μ (rClass P A p a) (rClass Q B q b)) =
        sClass (productSubspaces P Q) C (p+q) c

def crossClasses : Prop :=
  ∀ (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
    ((IsOpen P.subspace ∧ IsOpen Q.subspace) ∨ IsIso (toSum (productSubspaces P Q) C (p+q))) →
    ∃! μ : CrossOp P Q A B C p q, RepresentsCross P Q m p q μ

def cupClassNatural : Prop :=
  ∀ {P Q : TwoSubspaces.{w}} (f : P.Map Q) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CupOp P A B C p q) (ν : CupOp Q A B C p q),
    (P.IsOpen ∨ IsIso (toSum P C (p+q))) →
    RepresentsCup P m p q μ → RepresentsCup Q m p q ν →
    ∀ x y, hPull f.unionMap C (p+q) (ν x y) =
      μ (hPull f.leftMap A p x) (hPull f.rightMap B q y)

def crossClassNatural : Prop :=
  ∀ {P P' Q Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q') (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CrossOp P Q A B C p q) (ν : CrossOp P' Q' A B C p q),
    ((IsOpen P.subspace ∧ IsOpen Q.subspace) ∨ IsIso (toSum (productSubspaces P Q) C (p+q))) →
    RepresentsCross P Q m p q μ → RepresentsCross P' Q' m p q ν →
    ∀ x y, hPull (productPairMap f g).unionMap C (p+q) (ν x y) =
      μ (hPull f A p x) (hPull g B q y)
def flipPair (P : TwoSubspaces.{w}) : TwoSubspaces.{w} := ⟨P.space, P.right, P.left⟩

def revUnion {P Q : TwoSubspaces.{w}} (f : P.Map (flipPair Q)) :
    P.unionPair ⟶ Q.unionPair :=
  ⟨f.map, fun _ h => h.elim (fun hx => Or.inr (f.left hx)) (fun hx => Or.inl (f.right hx))⟩

def swapProduct (P Q : Pair.{w}) :
    (productSubspaces P Q).Map (flipPair (productSubspaces Q P)) :=
  ⟨swapMap P.space Q.space, fun _ h => h, fun _ h => h⟩

def regrade {P : Pair.{w}} {n k : ℕ} (h : n=k) (x : Chains.relativeCohomology P C n) :
    Chains.relativeCohomology P C k := h ▸ x

def cupClassSwap : Prop :=
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CupOp P A B C p q) (ν : CupOp (flipPair P) B A C q p),
    (P.IsOpen ∨ IsIso (toSum P C (p+q))) →
    RepresentsCup P m p q μ → RepresentsCup (flipPair P) m.flip q p ν →
    ∀ x y, μ x y = (-1 : ℤ)^(p*q) • hPull
      (revUnion (P := P) (Q := flipPair P) ⟨𝟙 P.space, fun _ h => h, fun _ h => h⟩)
      C (p+q) (regrade (Nat.add_comm q p) (ν y x))

def crossClassSwap : Prop :=
  ∀ (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CrossOp P Q A B C p q) (ν : CrossOp Q P B A C q p),
    ((IsOpen P.subspace ∧ IsOpen Q.subspace) ∨ IsIso (toSum (productSubspaces P Q) C (p+q))) →
    RepresentsCross P Q m p q μ → RepresentsCross Q P m.flip q p ν →
    ∀ x y, μ x y = (-1 : ℤ)^(p*q) • hPull (revUnion (swapProduct P Q))
      C (p+q) (regrade (Nat.add_comm q p) (ν y x))


def intPairing : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ where
  toFun a := a • LinearMap.id
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

open JointGeometry.Homology.Specs in
def integralCupComparison : Prop :=
  ∀ (P : TwoSubspaces.{w}) (h : P.IsOpen) (p q : ℕ) (μ : CupOp P ℤ ℤ ℤ p q),
    RepresentsCup P intPairing p q μ →
    ∀ x y, μ x y = relativeCup ℤ P h p q (x ⊗ₜ[ℤ] y) ∧
      P202Specs.RelativeCupProduct.forget ℤ P.unionPair (p+q) (μ x y) =
        JointGeometry.Homology.Specs.cup ℤ P.space p q
          (P202Specs.RelativeCupProduct.forget ℤ P.leftPair p x)
          (P202Specs.RelativeCupProduct.forget ℤ P.rightPair q y)

def integralCrossComparison : Prop :=
  ∀ (P Q : Pair.{w}) (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace)
    (p q : ℕ) (μ : CrossOp P Q ℤ ℤ ℤ p q), RepresentsCross P Q intPairing p q μ →
    ∀ x y, μ x y =
      Top03Specs.CohomologyCrossProduct.product ℤ P Q hP hQ p q (x ⊗ₜ[ℤ] y) ∧
      P202Specs.RelativeCupProduct.forget ℤ (productSubspaces P Q).unionPair (p+q) (μ x y) =
        JointGeometry.Homology.Specs.cohomologyCross ℤ P.space Q.space p q
          (P202Specs.RelativeCupProduct.forget ℤ P p x)
          (P202Specs.RelativeCupProduct.forget ℤ Q q y)


abbrev HC (P : Pair.{w}) (A : Type u) [AddCommGroup A] := Chains.relativeChains P A
abbrev boxPair (P Q : Pair.{w}) : Pair.{w} :=
  ⟨productSpace P.space Q.space, (productSubspaces P Q).unionPair.subspace⟩

def projectChains (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :
    WithCoeff P.space n A →ₗ[ℤ] (HC P A).X (n : ℤ) :=
  { toFun := (relCoord P n).rTensor A
    map_add' := map_add _
    map_smul' := fun r x => map_zsmul ((relCoord P n).rTensor A) r x }

def relBd (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  ((HC P A).d ((n+1 : ℕ) : ℤ) (n : ℤ)).hom

def chainCoordinates : Prop :=
  ∀ (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ),
    Function.Surjective (projectChains P A n) ∧
    Function.Exact (pushChain P.inclusion A n) (projectChains P A n) ∧
    ∀ z, relBd P A n (projectChains P A (n+1) z) = projectChains P A n (bd P.space A n z)

abbrev hVal (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  ((HC P A).iCycles (n : ℤ)).hom

abbrev hClass (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  ((HC P A).homologyπ (n : ℤ)).hom

abbrev HomologyOp (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (p q : ℕ) :=
  Bilin ℤ (Chains.relativeHomology P A p) (Chains.relativeHomology Q B q)
    (Chains.relativeHomology (boxPair P Q) C ((p+q : ℕ) : ℤ))

def RepresentsShuffle (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : HomologyOp P Q A B C p q) : Prop :=
  ∀ (a : (HC P A).cycles (p : ℤ)) (b : (HC Q B).cycles (q : ℤ))
    (x : WithCoeff P.space p A) (y : WithCoeff Q.space q B),
    projectChains P A p x = hVal P A p a → projectChains Q B q y = hVal Q B q b →
    ∃ c : (HC (boxPair P Q) C).cycles ((p+q : ℕ) : ℤ),
      hVal (boxPair P Q) C (p+q) c =
        projectChains (boxPair P Q) C (p+q) (shufflePair m rfl x y) ∧
      μ (hClass P A p a) (hClass Q B q b) = hClass (boxPair P Q) C (p+q) c

def shuffleClasses : Prop :=
  ∀ (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
    ∃! μ : HomologyOp P Q A B C p q, RepresentsShuffle P Q m p q μ

def relPush {P Q : Pair.{w}} (f : P ⟶ Q) (A : Type u) [AddCommGroup A] :
    HC P A ⟶ HC Q A where
  f i := ModuleCat.ofHom (((relativeMap OrdinarySpec.sing f).f i).hom.rTensor A)
  comm' i j _ := by
    let k := relativeMap OrdinarySpec.sing f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h : (((Chains.integralChains Q).d i j).hom.rTensor A).comp ((k.f i).hom.rTensor A) =
        ((k.f j).hom.rTensor A).comp (((Chains.integralChains P).d i j).hom.rTensor A) := by
      rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← ModuleCat.hom_comp,
        ← ModuleCat.hom_comp, k.comm]
    exact DFunLike.congr_fun h x

abbrev hPush {P Q : Pair.{w}} (f : P ⟶ Q) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  (homologyMap (relPush f A) (n : ℤ)).hom

def boxMap {P P' Q Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q') :
    boxPair P Q ⟶ boxPair P' Q' :=
  ⟨productMap f.map g.map, fun _ hz => Or.imp (fun h => f.mapsTo h) (fun h => g.mapsTo h) hz⟩

def shuffleClassNatural : Prop :=
  ∀ {P P' Q Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q')
    (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : HomologyOp P Q A B C p q) (ν : HomologyOp P' Q' A B C p q),
    RepresentsShuffle P Q m p q μ → RepresentsShuffle P' Q' m p q ν →
    ∀ x y, hPush (boxMap f g) C (p+q) (μ x y) = ν (hPush f A p x) (hPush g B q y)


abbrev SH (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] :=
  (OrdinarySpec.cov B).obj (sumQuotient ℤ P)

def sumProject (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] (n : ℕ) :
    WithCoeff P.space n B →ₗ[ℤ] (SH P B).X (n : ℤ) :=
  { toFun := (sumCoord P n).rTensor B
    map_add' := map_add _
    map_smul' := fun r x => (map_zsmul ((sumCoord P n).rTensor B) r x).trans
      (int_smul_eq_zsmul ((SH P B).X (n : ℤ)).isModule r ((sumCoord P n).rTensor B x)).symm }

def sumBd (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] (n : ℕ) :=
  ((SH P B).d ((n+1 : ℕ) : ℤ) (n : ℤ)).hom

def sumChainCoordinates : Prop :=
  ∀ (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] (n : ℕ),
    Function.Surjective (sumProject P B n) ∧
    (sumProject P B n).ker = (pushChain P.leftPair.inclusion B n).range ⊔
      (pushChain P.rightPair.inclusion B n).range ∧
    ∀ z, sumBd P B n (sumProject P B (n+1) z) = sumProject P B n (bd P.space B n z)

abbrev SumCapOp (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (p q n : ℕ) :=
  Bilin ℤ ((RC P.leftPair A).X (p : ℤ)) ((SH P B).X (n : ℤ))
    ((HC P.rightPair C).X (q : ℤ))

def sumCap : Prop :=
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q n : ℕ) (h : p+q=n),
    ∃! μ : SumCapOp P A B C p q n,
      ∀ a (z : Chains ℤ P.space n) (b : B), μ a (sumProject P B n (z ⊗ₜ[ℤ] b)) =
        projectChains P.rightPair C q (capPure m h (relVal P.leftPair A p a) b z)

abbrev shVal (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] (n : ℕ) :=
  ((SH P B).iCycles (n : ℤ)).hom

abbrev shClass (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] (n : ℕ) :=
  ((SH P B).homologyπ (n : ℤ)).hom

abbrev CapOp (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (p q : ℕ) :=
  Bilin ℤ (Chains.relativeCohomology P.leftPair A p)
    (Chains.relativeHomology P.unionPair B ((p+q : ℕ) : ℤ))
    (Chains.relativeHomology P.rightPair C q)

abbrev unionHom (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] (n : ℕ) :=
  homologyMap ((OrdinarySpec.cov B).map (P202Specs.RelativeCupProduct.sumToUnion ℤ P)) (n : ℤ)

abbrev ModelEq (P : Pair.{w}) (B : Type v) [AddCommGroup B] :=
  (OrdinarySpec.cov B).obj (Chains.integralChains P) = HC P B

def unionClass (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] (n : ℕ)
    (e : ModelEq P.unionPair B) :=
  unionHom P B n ≫ homologyMap (eqToHom e) (n : ℤ)

def RepresentsCap (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CapOp P A B C p q) : Prop :=
  ∃ e : ModelEq P.unionPair B, ∀ (a : (RC P.leftPair A).cycles (p : ℤ))
    (b : (SH P B).cycles ((p+q : ℕ) : ℤ)) (z : WithCoeff P.space (p+q) B),
    sumProject P B (p+q) z = shVal P B (p+q) b →
    ∀ c : CapFamily P.space A B C, IsFront m c →
    ∃ d : (HC P.rightPair C).cycles (q : ℤ),
      hVal P.rightPair C q d =
        projectChains P.rightPair C q (c rfl (rVal P.leftPair A p a) z) ∧
      μ (rClass P.leftPair A p a) (unionClass P B (p+q) e (shClass P B (p+q) b)) =
        hClass P.rightPair C q d

def capClasses : Prop :=
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
    (P.IsOpen ∨ IsIso (unionHom P B (p+q))) →
    ∃! μ : CapOp P A B C p q, RepresentsCap P m p q μ


def capClassNatural : Prop :=
  ∀ {P Q : TwoSubspaces.{w}} (f : P.Map Q) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CapOp P A B C p q) (ν : CapOp Q A B C p q),
    (P.IsOpen ∨ IsIso (unionHom P B (p+q))) →
    RepresentsCap P m p q μ → RepresentsCap Q m p q ν →
    ∀ x y, hPush f.rightMap C q (μ (hPull f.leftMap A p x) y) =
      ν x (hPush f.unionMap B (p+q) y)

end IndexGeometry.TOP05.ProductSpec

namespace IndexGeometry.TOP05.ProductTheorems
open ProductSpec HomologicalComplex
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.RelativeCupProduct (TwoSubspaces HR relativePullback)
open Top03.Products.Expected (productSubspaces)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

/- The maps reassociate the union and the ordered product respectively. -/
abbrev triad (X : TopCat.{w}) (U V : Set X) : TwoSubspaces := ⟨X,U,V⟩

def unionAssoc {X : TopCat.{w}} (U V W : Set X) :
    (triad X (U ∪ V) W).unionPair ⟶ (triad X U (V ∪ W)).unionPair :=
  ⟨𝟙 X, fun _ h => or_assoc.mp h⟩

def productAssoc (P Q R : Pair.{w}) :
    boxPair (boxPair P Q) R ⟶ boxPair P (boxPair Q R) :=
  ⟨TopCat.ofHom ⟨fun x => (x.1.1,x.1.2,x.2), by fun_prop⟩, fun _ h => or_assoc.mp h⟩

def cupAssociative : Prop :=
  ∀ (X : TopCat.{w}) (U V W : Set X) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = ae a (bc b c)) →
    IsOpen U → IsOpen V → IsOpen W →
    ∀ (p q r : ℕ) (i : CupOp (triad X U V) A B D p q) (j : CupOp (triad X V W) B C E q r)
      (l : CupOp (triad X (U ∪ V) W) D C F (p+q) r)
      (k : CupOp (triad X U (V ∪ W)) A E F p (q+r)),
    RepresentsCup _ ab p q i → RepresentsCup _ bc q r j →
    RepresentsCup _ dc (p+q) r l → RepresentsCup _ ae p (q+r) k →
    ∀ a b c, regrade (Nat.add_assoc p q r) (l (i a b) c) =
      hPull (unionAssoc U V W) F (p+(q+r)) (k a (j b c))

def crossAssociative : Prop :=
  ∀ (P Q R : Pair.{w}) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = ae a (bc b c)) →
    IsOpen P.subspace → IsOpen Q.subspace → IsOpen R.subspace →
    ∀ (p q r : ℕ) (i : CrossOp P Q A B D p q) (j : CrossOp Q R B C E q r)
      (l : CrossOp (boxPair P Q) R D C F (p+q) r)
      (k : CrossOp P (boxPair Q R) A E F p (q+r)),
    RepresentsCross P Q ab p q i → RepresentsCross Q R bc q r j →
    RepresentsCross (boxPair P Q) R dc (p+q) r l → RepresentsCross P (boxPair Q R) ae p (q+r) k →
    ∀ a b c, regrade (Nat.add_assoc p q r) (l (i a b) c) =
      hPull (productAssoc P Q R) F (p+(q+r)) (k a (j b c))

def capAssociative : Prop :=
  ∀ (X : TopCat.{w}) (U V W : Set X) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (ac : A →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (be : B →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = be b (ac a c)) →
    IsOpen U → IsOpen V → IsOpen W →
    ∀ (p q r : ℕ) (i : CupOp (triad X U V) A B D p q) (j : CapOp (triad X U (V ∪ W)) A C E p (q+r))
      (l : CapOp (triad X (U ∪ V) W) D C F (p+q) r)
      (k : CapOp (triad X V W) B E F q r),
    RepresentsCup _ ab p q i → RepresentsCap _ ac p (q+r) j →
    RepresentsCap _ dc (p+q) r l → RepresentsCap _ be q r k →
    ∀ a b z, l (i a b) z = k b (j a (hPush (unionAssoc U V W) C (p+(q+r))
      ((Nat.add_assoc p q r) ▸ z)))


def homologyRegrade {P : Pair.{w}} {A : Type u} [AddCommGroup A] {p q : ℕ}
    (h : p=q) : Chains.relativeHomology P A p → Chains.relativeHomology P A q := h ▸ id

def shuffleSwap : Prop :=
  ∀ (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : HomologyOp P Q A B C p q) (ν : HomologyOp Q P B A C q p),
    RepresentsShuffle P Q m p q μ → RepresentsShuffle Q P m.flip q p ν →
    ∀ x y, hPush (revUnion (swapProduct P Q)) C (p+q) (μ x y) =
      (-1 : ℤ)^(p*q) • homologyRegrade (Nat.add_comm q p) (ν y x)

universe d' e' g'

def shuffleAssociative : Prop :=
  ∀ (P Q R : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    (D : Type d') (E : Type e') (F : Type g')
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = ae a (bc b c)) →
    ∀ (p q r : ℕ) (μ : HomologyOp P Q A B D p q) (ν : HomologyOp Q R B C E q r)
      (opL : HomologyOp (boxPair P Q) R D C F (p+q) r)
      (opR : HomologyOp P (boxPair Q R) A E F p (q+r)),
    RepresentsShuffle P Q ab p q μ → RepresentsShuffle Q R bc q r ν →
    RepresentsShuffle (boxPair P Q) R dc (p+q) r opL →
    RepresentsShuffle P (boxPair Q R) ae p (q+r) opR →
    ∀ x y z, homologyRegrade (Nat.add_assoc p q r)
      (hPush (productAssoc P Q R) F (p+q+r) (opL (μ x y) z)) = opR x (ν y z)


open P202Specs.RelativeCupProduct (forget)
open JointGeometry.Homology.Specs (relativeCup cohomologyCross homologyCross)

/-- Natural identifications with native ring coefficients. -/
abbrev HomComparison (R : Type u) [CommRing R] :=
  ∀ (P : Pair.{w}) (n : ℕ), Chains.relativeHomology P R n ≃+ H R P n

abbrev CohComparison (R : Type u) [CommRing R] :=
  ∀ (P : Pair.{w}) (n : ℕ), Chains.relativeCohomology P R n ≃+ HR R P n

def comparisonNatural (R : Type u) [CommRing R] (h : HomComparison.{u,w} R)
    (c : CohComparison.{u,w} R) : Prop :=
  ∀ {P Q : Pair.{w}} (f : P ⟶ Q) (n : ℕ),
    (∀ x, h Q n (hPush f R n x) = hMap R f n (h P n x)) ∧
    (∀ y, c P n (hPull f R n y) = relativePullback R f n (c Q n y))

def scalarProducts : Prop :=
  ∀ (R : Type u) [CommRing R], ∃ (h : HomComparison.{u,w} R) (c : CohComparison.{u,w} R),
    comparisonNatural R h c ∧
    (∀ (P : TwoSubspaces.{w}) (ho : P.IsOpen) (p q : ℕ) (μ : CupOp P R R R p q),
      RepresentsCup P (LinearMap.mul ℤ R) p q μ → ∀ x y,
      let a := c P.leftPair p x
      let b := c P.rightPair q y
      let z := c P.unionPair (p+q) (μ x y)
      z = relativeCup R P ho p q (a ⊗ₜ[R] b) ∧
      forget R P.unionPair (p+q) z = JointGeometry.Homology.Specs.cup R P.space p q
        (forget R P.leftPair p a) (forget R P.rightPair q b)) ∧
    (∀ (P Q : Pair.{w}) (ho : IsOpen P.subspace) (ko : IsOpen Q.subspace)
        (p q : ℕ) (μ : CrossOp P Q R R R p q),
      RepresentsCross P Q (LinearMap.mul ℤ R) p q μ → ∀ x y,
      let a := c P p x
      let b := c Q q y
      let z := c (boxPair P Q) (p+q) (μ x y)
      z = Top03Specs.CohomologyCrossProduct.product R P Q ho ko p q (a ⊗ₜ[R] b) ∧
      forget R (boxPair P Q) (p+q) z = cohomologyCross R P.space Q.space p q
        (forget R P p a) (forget R Q q b)) ∧
    ∀ (P Q : Pair.{w}) (p q : ℕ) (μ : HomologyOp P Q R R R p q),
      RepresentsShuffle P Q (LinearMap.mul ℤ R) p q μ →
      (∀ x y, h (boxPair P Q) (p+q) (μ x y) =
        homologyCrossProduct R P Q p q (h P p x ⊗ₜ[R] h Q q y)) ∧
      ∀ x y, h (boxPair P Q) (p+q)
        (μ ((h P p).symm (absoluteToRelative R P p x))
           ((h Q q).symm (absoluteToRelative R Q q y))) =
        absoluteToRelative R (boxPair P Q) (p+q) (homologyCross R P.space Q.space p q (x ⊗ₜ[R] y))

open JointGeometry.Spectra.Specs (BasedSpace BasedMap)
open SmashSpec (pt kFat fat forgetK collapse pointed fatMap)
open Top03Specs.RelativeCohomologyKunneth (CohomologySum FiniteFactor pullbackSum)

abbrev basedCW (X : BasedSpace.{w}) := Nonempty (Spaces.basedCells X)

def finiteCohomology (k : Type u) [Field k] (P : Pair.{w}) : Prop :=
  ∀ n : ℕ, FiniteDimensional k (HR k P n)

/-- The summands are the products defined on TOP05 representatives. The collapse
from the compactly generated product identifies the fat wedge quotient with the smash. -/
def reducedKunneth : Prop :=
  ∀ (k : Type u) [Field k], ∃ (h : HomComparison.{u,w} k) (c : CohComparison.{u,w} k)
    (φ : ∀ (X Y : BasedSpace.{w}), basedCW X → basedCW Y → ∀ n : ℕ,
      TensorSum k (pt X) (pt Y) n ≃ₗ[k] H k (pt (Spaces.smashProduct X Y)) n)
    (ψ : ∀ (X Y : BasedSpace.{w}), basedCW X → basedCW Y → ∀ n : ℕ,
      CohomologySum k (pt X) (pt Y) n →ₗ[k] HR k (pt (Spaces.smashProduct X Y)) n),
    comparisonNatural k h c ∧
    (∀ (X Y : BasedSpace.{w}) (a : basedCW X) (b : basedCW Y),
      ((FiniteFactor k (pt X) (pt Y) ∨ finiteCohomology k (pt X) ∨ finiteCohomology k (pt Y)) →
        ∀ n, Function.Bijective (ψ X Y a b n)) ∧
      ∀ p q : ℕ,
        (∃ μ : HomologyOp (pt X) (pt Y) k k k p q,
          RepresentsShuffle (pt X) (pt Y) (LinearMap.mul ℤ k) p q μ ∧
          ∀ x y, ∃ z : H k (kFat X Y) (p+q),
            hMap k (forgetK X Y) (p+q) z = h (fat X Y) (p+q) (μ x y) ∧
            hMap k (collapse X Y) (p+q) z = φ X Y a b (p+q)
              (DirectSum.lof k _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q))
                (h (pt X) p x ⊗ₜ[k] h (pt Y) q y))) ∧
        (∃ μ : CrossOp (pt X) (pt Y) k k k p q,
          RepresentsCross (pt X) (pt Y) (LinearMap.mul ℤ k) p q μ ∧
          ∀ x y, relativePullback k (collapse X Y) (p+q) (ψ X Y a b (p+q)
            (DirectSum.lof k _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q))
              (c (pt X) p x ⊗ₜ[k] c (pt Y) q y))) =
            relativePullback k (forgetK X Y) (p+q) (c (fat X Y) (p+q) (μ x y)))) ∧
    ∀ {X Y X' Y' : BasedSpace.{w}} (f : BasedMap X X') (g : BasedMap Y Y')
        (a : basedCW X) (b : basedCW Y) (a' : basedCW X') (b' : basedCW Y'),
      ∃ (r : kFat X Y ⟶ kFat X' Y') (s : BasedMap (Spaces.smashProduct X Y)
          (Spaces.smashProduct X' Y')),
        r ≫ forgetK X' Y' = forgetK X Y ≫ fatMap f g ∧
        r ≫ collapse X' Y' = collapse X Y ≫ pointed s ∧
        ∀ n : ℕ,
          (∀ z, hMap k (pointed s) n (φ X Y a b n z) =
            φ X' Y' a' b' n (tensorSumMap k (pointed f) (pointed g) n z)) ∧
          ∀ z, relativePullback k (pointed s) n (ψ X' Y' a' b' n z) =
            ψ X Y a b n (pullbackSum k (pointed f) (pointed g) n z)

end IndexGeometry.TOP05.ProductTheorems
