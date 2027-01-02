import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Products

noncomputable section
open CategoryTheory P202Specs.AlexanderWhitney
open P202Specs.RelativeSingularChains (Pair)
universe u v w t d e g
namespace IndexGeometry.TOP05.ShuffleSpec
open ProductSpec
set_option backward.isDefEq.respectTransparency false

def swap (P Q : Pair.{w}) : boxPair P Q ⟶ boxPair Q P :=
  ⟨swapMap _ _, fun _ h => Or.symm h⟩

def assoc (P Q R : Pair.{w}) : boxPair (boxPair P Q) R ⟶ boxPair P (boxPair Q R) :=
  ⟨TopCat.ofHom ⟨fun z => (z.1.1,z.1.2,z.2), by fun_prop⟩,
    fun _ h => or_assoc.mp h⟩

abbrev H (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  (Chains.relativeHomology P A (n : ℤ) : Type (max w u))

def move (P : Pair.{w}) (A : Type u) [AddCommGroup A] {n k : ℕ} (h : n = k) :
    H P A n → H P A k := h ▸ id

def interchange : Prop :=
  chainCoordinates.{u,w} → chainCoordinates.{v,w} →
  ∀ (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : HomologyOp P Q A B C p q) (ν : HomologyOp Q P B A C q p),
    RepresentsShuffle P Q m p q μ → RepresentsShuffle Q P m.flip q p ν →
    ∀ x y, hPush (swap P Q) C (p+q) (μ x y) =
      (-1 : ℤ)^(p*q) • move _ C (Nat.add_comm q p) (ν y x)

def associativity : Prop :=
  chainCoordinates.{u,w} → chainCoordinates.{v,w} → chainCoordinates.{t,w} →
  ∀ (P Q R : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    (D : Type d) (E : Type e) (F : Type g)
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
    ∀ x y z, move _ F (Nat.add_assoc p q r)
      (hPush (assoc P Q R) F (p+q+r) (opL (μ x y) z)) = opR x (ν y z)

def Rep (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ)
    (x : H P A n) (z : WithCoeff P.space n A) : Prop :=
  ∃ a, projectChains P A n z = hVal P A n a ∧ hClass P A n a = x

abbrev face (P : Pair.{w}) : Pair.{w} := ⟨P.sub, ∅⟩

/-- Graph of the connecting homomorphism followed by passage modulo S.
The boundary of the lifted chain is supported on the subspace. -/
def Connect (P : Pair.{w}) (S : Set P.sub) (A : Type u) [AddCommGroup A] (n : ℕ)
    (x : H P A (n+1)) (y : H ⟨P.sub,S⟩ A n) : Prop :=
  ∃ z w, Rep P A (n+1) x z ∧ Rep ⟨P.sub,S⟩ A n y w ∧
    bd P.space A n z = pushChain P.inclusion A n w

abbrev leftTarget (P Q : Pair.{w}) : Pair.{w} :=
  ⟨(boxPair P Q).sub, {z | z.val.2 ∈ Q.subspace}⟩
abbrev rightTarget (P Q : Pair.{w}) : Pair.{w} :=
  ⟨(boxPair P Q).sub, {z | z.val.1 ∈ P.subspace}⟩

def leftMap (P Q : Pair.{w}) : boxPair (face P) Q ⟶ leftTarget P Q :=
  ⟨TopCat.ofHom ⟨fun z => ⟨(z.1.val,z.2),Or.inl z.1.property⟩, by fun_prop⟩,
    fun _ h => h.resolve_left id⟩
def rightMap (P Q : Pair.{w}) : boxPair P (face Q) ⟶ rightTarget P Q :=
  ⟨TopCat.ofHom ⟨fun z => ⟨(z.1,z.2.val),Or.inr z.2.property⟩, by fun_prop⟩,
    fun _ h => h.resolve_right id⟩

def boundaries : Prop :=
  chainCoordinates.{u,w} → chainCoordinates.{v,w} → chainCoordinates.{t,w} →
  shuffleNatural.{u,v,w,t} → shuffleBoundary.{u,v,w,t} →
  ∀ (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
    (∀ (μ : HomologyOp P Q A B C (p+1) q) (ν : HomologyOp (face P) Q A B C p q),
      RepresentsShuffle P Q m (p+1) q μ → RepresentsShuffle (face P) Q m p q ν →
      ∀ x dx y, Connect P ∅ A p x dx →
        Connect (boxPair P Q) (leftTarget P Q).subspace C (p+q)
          (move _ C (by omega : p+1+q=p+q+1) (μ x y))
          (hPush (leftMap P Q) C (p+q) (ν dx y))) ∧
    (∀ (μ : HomologyOp P Q A B C p (q+1)) (ν : HomologyOp P (face Q) A B C p q),
      RepresentsShuffle P Q m p (q+1) μ → RepresentsShuffle P (face Q) m p q ν →
      ∀ x y dy, Connect Q ∅ B q y dy →
        Connect (boxPair P Q) (rightTarget P Q).subspace C (p+q)
          (μ x y) ((-1 : ℤ)^p • hPush (rightMap P Q) C (p+q) (ν x dy)))

end IndexGeometry.TOP05.ShuffleSpec
