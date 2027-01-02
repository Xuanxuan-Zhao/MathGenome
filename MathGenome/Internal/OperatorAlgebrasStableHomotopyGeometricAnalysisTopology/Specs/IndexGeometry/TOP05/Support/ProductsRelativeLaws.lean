import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Products

noncomputable section
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.AlexanderWhitney
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.RelativeCupProduct (TwoSubspaces)
open Top03.Products.Expected (productSubspaces)
universe u v w t
namespace IndexGeometry.TOP05.RelativeSpec
open ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

variable {X : TopCat.{w}} {A : Type u} {B : Type v} {C : Type t}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Graph of the connecting map evaluated on the restriction of a lift to
the sum subcomplex. The output is in union cohomology via comparison. -/
def Connects (P : TwoSubspaces.{w}) {k n : ℕ} (h : k+1=n)
    (lift : Co P.space k C) (x : Chains.relativeCohomology P.unionPair C n) : Prop :=
  ∃ c : (SC P C).cycles (n : ℤ),
    sVal P C n c = (h ▸ d lift) ∧ toSum P C n x = sClass P C n c

/-- The connecting map of the quotient chain complex, evaluated on
a class by lifting a representative and taking its boundary. -/
def Bounds (P : Pair.{w}) (q : ℕ)
    (x : Chains.relativeHomology P C ((q+1 : ℕ) : ℤ)) (y : WithCoeff P.space q C) : Prop :=
  ∃ (c : (HC P C).cycles ((q+1 : ℕ) : ℤ)) (z : WithCoeff P.space (q+1) C),
    hClass P C (q+1) c = x ∧ projectChains P C (q+1) z = hVal P C (q+1) c ∧
    bd P.space C q z = y ∧ projectChains P C q y = 0

def cupConnecting : Prop :=
  cupLeibniz.{u,v,w,t} →
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CupOp P A B C (p+1) q) (ν : CupOp P A B C p (q+1)),
    RepresentsCup P m (p+1) q μ → RepresentsCup P m p (q+1) ν →
    (∀ (a : Co P.space p A) (a' : (RC P.leftPair A).cycles ((p+1 : ℕ) : ℤ))
      (b : (RC P.rightPair B).cycles (q : ℤ)), rVal P.leftPair A (p+1) a' = d a →
      Connects P (by omega) (cup m rfl a (rVal P.rightPair B q b))
        (μ (rClass P.leftPair A (p+1) a') (rClass P.rightPair B q b))) ∧
    (∀ (a : (RC P.leftPair A).cycles (p : ℤ)) (b : Co P.space q B)
      (b' : (RC P.rightPair B).cycles ((q+1 : ℕ) : ℤ)), rVal P.rightPair B (q+1) b' = d b →
      Connects P (by omega) (cup m rfl (rVal P.leftPair A p a) b)
        ((-1 : ℤ)^p • ν (rClass P.leftPair A p a) (rClass P.rightPair B (q+1) b')))

def crossConnecting : Prop :=
  leibniz.{u,v,w,t} →
  ∀ (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CrossOp P Q A B C (p+1) q) (ν : CrossOp P Q A B C p (q+1)),
    RepresentsCross P Q m (p+1) q μ → RepresentsCross P Q m p (q+1) ν →
    (∀ (a : Co P.space p A) (a' : (RC P A).cycles ((p+1 : ℕ) : ℤ))
      (b : (RC Q B).cycles (q : ℤ)), rVal P A (p+1) a' = d a →
      Connects (productSubspaces P Q) (by omega) (cross m rfl a (rVal Q B q b))
        (μ (rClass P A (p+1) a') (rClass Q B q b))) ∧
    (∀ (a : (RC P A).cycles (p : ℤ)) (b : Co Q.space q B)
      (b' : (RC Q B).cycles ((q+1 : ℕ) : ℤ)), rVal Q B (q+1) b' = d b →
      Connects (productSubspaces P Q) (by omega) (cross m rfl (rVal P A p a) b)
        ((-1 : ℤ)^p • ν (rClass P A p a) (rClass Q B (q+1) b')))

def capConnecting : Prop :=
  capChains.{u,v,w,t} → chainCoordinates.{t,w} →
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) (μ : CapOp P A B C p (q+1)),
    RepresentsCap P m p (q+1) μ →
    ∃ e : ModelEq P.unionPair B,
    ∀ (a : (RC P.leftPair A).cycles (p : ℤ))
      (b : (SH P B).cycles ((p+(q+1) : ℕ) : ℤ)) (z : WithCoeff P.space (p+(q+1)) B),
      sumProject P B (p+(q+1)) z = shVal P B (p+(q+1)) b →
      ∀ c : CapFamily P.space A B C, IsFront m c →
      Bounds P.rightPair q
        (μ (rClass P.leftPair A p a) (unionClass P B (p+(q+1)) e (shClass P B (p+(q+1)) b)))
        ((-1 : ℤ)^p • c rfl (rVal P.leftPair A p a) (bd P.space B (p+q) z))

def capCoboundary : Prop :=
  capChains.{u,v,w,t} → chainCoordinates.{t,w} →
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) (μ : CapOp P A B C (p+1) q),
    RepresentsCap P m (p+1) q μ →
    ∃ e : ModelEq P.unionPair B,
    ∀ (a : Co P.space p A) (a' : (RC P.leftPair A).cycles ((p+1 : ℕ) : ℤ)),
      rVal P.leftPair A (p+1) a' = d a →
    ∀ (b : (SH P B).cycles ((p+1+q : ℕ) : ℤ)) (z : WithCoeff P.space (p+1+q) B),
      sumProject P B (p+1+q) z = shVal P B (p+1+q) b →
    ∀ c : CapFamily P.space A B C, IsFront m c →
    ∃ y : (HC P.rightPair C).cycles (q : ℤ),
      hVal P.rightPair C q y = projectChains P.rightPair C q
        (c rfl a (bd P.space B (p+q) ((show p+1+q=p+q+1 by omega) ▸ z))) ∧
      hClass P.rightPair C q y =
        μ (rClass P.leftPair A (p+1) a') (unionClass P B (p+1+q) e (shClass P B (p+1+q) b))

abbrev tri (X : TopCat.{w}) (U V : Set X) : TwoSubspaces := ⟨X,U,V⟩

def Separate (U V W : Set X) {k : ℕ} (a : Co X k A) : Prop :=
  ∀ S ∈ ({U,V,W} : Set (Set X)), pull (Pair.mk X S).inclusion a = 0

/-- Injectivity into cohomology modulo the sum of the three subcomplexes. -/
def Detects (U V W : Set X) (A : Type u) [AddCommGroup A] (n : ℕ) : Prop :=
  let P : Pair := ⟨X,U ∪ V ∪ W⟩
  ∀ a : (RC P A).cycles (n : ℤ),
    (n = 0 → rVal P A n a = 0) →
    (∀ k (e : n=k+1), ∃ b : Co X k A, Separate U V W b ∧ d b = (e ▸ rVal P A n a)) →
    rClass P A n a = 0

def carrier (U : Set X) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  (pushChain (Pair.mk X U).inclusion A n).range

/-- Surjectivity from homology modulo the sum of the three subcomplexes. -/
def Lifts (U V W : Set X) (A : Type u) [AddCommGroup A] (n : ℕ) : Prop :=
  let P : Pair := ⟨X,U ∪ V ∪ W⟩
  ∀ x : Chains.relativeHomology P A n,
    ∃ (a : (HC P A).cycles (n : ℤ)) (z : WithCoeff X n A),
      hClass P A n a = x ∧ projectChains P A n z = hVal P A n a ∧
      ∀ k (e : n=k+1), bd X A k (e ▸ z) ∈
        carrier U A k ⊔ carrier V A k ⊔ carrier W A k

def openTriple : Prop :=
  ∀ (X : TopCat.{w}) (U V W : Set X), IsOpen U → IsOpen V → IsOpen W →
  ∀ (A : Type u) [AddCommGroup A] (n : ℕ), Detects U V W A n ∧ Lifts U V W A n

def reassociate (U V W : Set X) :
    (tri X (U ∪ V) W).unionPair ⟶ (tri X U (V ∪ W)).unionPair :=
  ⟨𝟙 X, fun _ h => or_assoc.mp h⟩

def reassociateBox (P Q R : Pair.{w}) :
    boxPair (boxPair P Q) R ⟶ boxPair P (boxPair Q R) :=
  ⟨TopCat.ofHom ⟨fun x => (x.1.1,x.1.2,x.2), by fun_prop⟩, fun _ h => or_assoc.mp h⟩

def cupAssociative : Prop :=
  cupAssoc.{u,w} → cupLeibniz.{u,u,w,u} → sumCoordinates.{w} →
  ∀ (X : TopCat.{w}) (U V W : Set X) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = ae a (bc b c)) →
    ∀ (p q r : ℕ), Detects U V W F (p+q+r) →
    ∀ (i : CupOp (tri X U V) A B D p q) (j : CupOp (tri X V W) B C E q r)
      (l : CupOp (tri X (U ∪ V) W) D C F (p+q) r)
      (k : CupOp (tri X U (V ∪ W)) A E F p (q+r)),
    RepresentsCup _ ab p q i → RepresentsCup _ bc q r j →
    RepresentsCup _ dc (p+q) r l → RepresentsCup _ ae p (q+r) k →
    ∀ a b c, regrade (Nat.add_assoc p q r) (l (i a b) c) =
      hPull (reassociate U V W) F (p+(q+r)) (k a (j b c))

def crossAssociative : Prop :=
  cupAssoc.{u,w} → cupLeibniz.{u,u,w,u} → sumCoordinates.{w} →
  ∀ (P Q R : Pair.{w}) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = ae a (bc b c)) →
    ∀ (p q r : ℕ), Detects (X := (boxPair (boxPair P Q) R).space)
      {x | x.1.1 ∈ P.subspace} {x | x.1.2 ∈ Q.subspace} {x | x.2 ∈ R.subspace} F (p+q+r) →
    ∀ (i : CrossOp P Q A B D p q) (j : CrossOp Q R B C E q r)
      (l : CrossOp (boxPair P Q) R D C F (p+q) r)
      (k : CrossOp P (boxPair Q R) A E F p (q+r)),
    RepresentsCross P Q ab p q i → RepresentsCross Q R bc q r j →
    RepresentsCross (boxPair P Q) R dc (p+q) r l → RepresentsCross P (boxPair Q R) ae p (q+r) k →
    ∀ a b c, regrade (Nat.add_assoc p q r) (l (i a b) c) =
      hPull (reassociateBox P Q R) F (p+(q+r)) (k a (j b c))

def capAssociative : Prop :=
  capAssoc.{u,w} → capChains.{u,u,w,u} → sumCoordinates.{w} →
  chainCoordinates.{u,w} → sumChainCoordinates.{u,w} →
  ∀ (X : TopCat.{w}) (U V W : Set X) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (ac : A →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (be : B →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = be b (ac a c)) →
    ∀ (p q r : ℕ), Lifts U V W C (p+q+r) →
    ∀ (i : CupOp (tri X U V) A B D p q) (j : CapOp (tri X U (V ∪ W)) A C E p (q+r))
      (l : CapOp (tri X (U ∪ V) W) D C F (p+q) r)
      (k : CapOp (tri X V W) B E F q r),
    RepresentsCup _ ab p q i → RepresentsCap _ ac p (q+r) j →
    RepresentsCap _ dc (p+q) r l → RepresentsCap _ be q r k →
    ∀ a b z, l (i a b) z = k b (j a (hPush (reassociate U V W) C (p+(q+r))
      ((Nat.add_assoc p q r) ▸ z)))

/-- On the subcomplex C(U)+C(V), restrictions of the two lifts represent
the same class if their difference is exact there. A primitive can be
extended to the ambient chains by zero on the remaining simplex generators. -/
def sameRestriction (P : TwoSubspaces.{w}) {k : ℕ} (a b : Co P.space k C) : Prop :=
  ∃ t : Co P.space k C,
    pull P.leftPair.inclusion t = 0 ∧ pull P.rightPair.inclusion t = 0 ∧
    (k = 0 → a - b = t) ∧
    ∀ j (e : k=j+1), ∃ u : Co P.space j C, (e ▸ (a - b - t)) = d u

def connectingClasses : Prop :=
  sumCoordinates.{w} →
  ∀ (P : TwoSubspaces.{w}) (C : Type t) [AddCommGroup C] (k n : ℕ) (e : k+1=n),
    IsIso (toSum P C n) →
    ∀ (a b : Co P.space k C) (x y : Chains.relativeCohomology P.unionPair C n),
    sameRestriction P a b → Connects P e a x → Connects P e b y → x = y

/-- Boundaries of lifts define one homology class in the kernel of the
projection. The kernel is the image of the subspace chain inclusion. -/
def boundaryClasses : Prop :=
  ∀ (P : Pair.{w}) (C : Type t) [AddCommGroup C] (q : ℕ)
    (x : Chains.relativeHomology P C ((q+1 : ℕ) : ℤ)) (a b : WithCoeff P.space q C),
    Bounds P q x a → Bounds P q x b →
    (∀ j (e : q=j+1), bd P.space C j (e ▸ a) = 0) ∧
    ∃ z : WithCoeff P.space (q+1) C,
      projectChains P C (q+1) z = 0 ∧ bd P.space C q z = a - b

end IndexGeometry.TOP05.RelativeSpec
