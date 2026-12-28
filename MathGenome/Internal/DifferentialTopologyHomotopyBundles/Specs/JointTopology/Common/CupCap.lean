import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCup

noncomputable section
open CategoryTheory Opposite Classical
open scoped TensorProduct Simplicial DirectSum
open JointTopology.LocalSystems
open P202Specs.SingularChains (Simplex)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.AlexanderWhitney
open Top03Specs.LocalSingular (simplexArrow precompose postcompose vertex)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JointTopology.CupCapSpec
universe u v w t
variable {R : Type u} [CommRing R] {X Y : TopCat.{w}}
  {L K M : System.{u,v} R X} {p q r n : ℕ}

def along (L : System.{u,v} R X) (f : ⦋p⦌ ⟶ ⦋n⦌) (s : Simplex X n) :
    Fiber L s ≃ₗ[R] Fiber L (precompose f.op s) :=
  (L.mapIso ((Groupoid.isoEquivHom _ _).symm (simplexArrow f.op s))).toLinearEquiv

def readFace (a : Cochain L p) (f : ⦋p⦌ ⟶ ⦋n⦌) (s : Simplex X n) : Fiber L s :=
  (along L f s).symm (a (precompose f.op s))

def cup (h : p+q=n) (a : Cochain L p) (b : Cochain K q) : Cochain (tensor L K) n :=
  fun s => readFace a (intervalInclusion 0 p n (by omega)) s ⊗ₜ[R]
    readFace b (intervalInclusion p q n (by omega)) s

def cap (K : System.{u,v} R X) (h : p+q=n) (a : Cochain L p) :
    Chain K n →ₗ[R] Chain (tensor K L) q :=
  DirectSum.toModule (M := fun s : Simplex X n => Fiber K s) R _ _ fun s =>
    (generator (tensor K L) (interval s p q (by omega))).comp
      ((along (tensor K L) (intervalInclusion p q n (by omega)) s).toLinearMap.comp
        ((TensorProduct.mk R (Fiber K s) (Fiber L s)).flip
          (readFace a (intervalInclusion 0 p n (by omega)) s)))

def external {N : System.{u,v} R Y} (a : Cochain L p) (b : Cochain N q) :
    Cochain (tensor (pullback (firstProjection X Y) L)
      (pullback (secondProjection X Y) N)) (p+q) :=
  cup rfl (pull (firstProjection X Y) (K := L) (𝟙 _) p a)
    (pull (secondProjection X Y) (K := N) (𝟙 _) q b)

variable {D : ModuleCat.{v} R}

def pairing (e : tensor K L ⟶ constant X D) (a : Cochain L n) :
    Chain K n →ₗ[R] D :=
  DirectSum.toModule (M := fun s : Simplex X n => Fiber K s) R _ _ fun s =>
    (e.app ⟨vertex s 0⟩).hom.comp
      ((TensorProduct.mk R (Fiber K s) (Fiber L s)).flip (a s))

def boundaryType : Prop :=
  ∀ {R : Type u} [CommRing R] {X : TopCat.{w}} (L K : System.{u,v} R X)
    (p q : ℕ) (a : Cochain L p) (b : Cochain K q),
  coboundary (tensor L K) (p+q) (cup rfl a b) =
    cup (by omega) (coboundary L p a) b + (-1 : ℤ)^p • cup (by omega) a (coboundary K q b) ∧
  ∀ c : Chain K (p+q+1),
  boundary (tensor K L) q (cap K (by omega) a c) =
    (-1 : ℤ)^p • (cap K rfl a (boundary K (p+q) c) -
      cap K (by omega) (coboundary L p a) c)

def assocType : Prop :=
  ∀ {R : Type u} [CommRing R] {X : TopCat.{w}} (L K M : System.{u,v} R X)
    (p q r : ℕ) (a : Cochain L p) (b : Cochain K q) (c : Cochain M r)
    (s : Simplex X (p+q+r)),
  TensorProduct.assoc R (Fiber L s) (Fiber K s) (Fiber M s)
    (cup rfl (cup rfl a b) c s) = cup (Nat.add_assoc p q r).symm a (cup rfl b c) s

def pairingLawsType : Prop :=
  ∀ {R : Type u} [CommRing R] {X : TopCat.{w}} (M L K : System.{u,v} R X)
    (D : ModuleCat.{v} R) (p q : ℕ) (a : Cochain L p),
  (∀ (e : tensor M L ⟶ constant X D) (c : Chain M (p+1)),
    pairing e (coboundary L p a) c = pairing e a (boundary M p c)) ∧
  ∀ (e : tensor (tensor M L) K ⟶ constant X D)
    (d : tensor M (tensor L K) ⟶ constant X D),
    (∀ x m l k, e.app x ((m ⊗ₜ[R] l) ⊗ₜ[R] k) =
      d.app x (m ⊗ₜ[R] (l ⊗ₜ[R] k))) →
    ∀ (b : Cochain K q) (c : Chain M (p+q)),
      pairing e b (cap M rfl a c) = pairing d (cup rfl a b) c

def supportType : Prop :=
  ∀ {R : Type u} [CommRing R] (P : Pair.{w}) (L K : System.{u,v} R P.space)
    (D : ModuleCat.{v} R) (p q : ℕ) (a : Cochain L p) (b : Cochain K q),
  (a ∈ vanishing P L p ∨ b ∈ vanishing P K q →
    cup rfl a b ∈ vanishing P (tensor L K) (p+q)) ∧
  (∀ c ∈ supported P K (p+q), cap K rfl a c ∈ supported P (tensor K L) q) ∧
  (a ∈ vanishing P L p → (∀ c ∈ supported P K (p+q), cap K rfl a c = 0) ∧
    ∀ (e : tensor K L ⟶ constant P.space D) (c : Chain K p),
      c ∈ supported P K p → pairing e a c = 0)

def exactIn (L : System.{u,v} R X) (U V : Set X)
    (n : ℕ) (z : Cochain L n) : Prop := match n, z with
  | 0, z => z = 0
  | n+1, z => ∃ b ∈ vanishing ⟨X,U⟩ L n ⊓ vanishing ⟨X,V⟩ L n,
    coboundary L n b = z

/-- The inclusion of union-relative cochains in the intersection induces
a surjection and injection on classes, including degree zero. -/
def unionType : Prop :=
  ∀ {R : Type u} [CommRing R] {X : TopCat.{w}} (L : System.{u,v} R X)
    (U V : Set X), IsOpen U → IsOpen V → ∀ n (z : Cochain L n), coboundary L n z = 0 →
  (z ∈ vanishing ⟨X,U⟩ L n ⊓ vanishing ⟨X,V⟩ L n →
    ∃ y ∈ vanishing ⟨X,U ∪ V⟩ L n, coboundary L n y = 0 ∧ exactIn L U V n (z-y)) ∧
  (z ∈ vanishing ⟨X,U ∪ V⟩ L n → exactIn L U V n z →
    exactIn L (U ∪ V) (U ∪ V) n z)

def flipCoeffs (z : Cochain (tensor K L) n) : Cochain (tensor L K) n :=
  fun s => TensorProduct.comm R (Fiber K s) (Fiber L s) (z s)

def interchangeType : Prop :=
  ∀ {R : Type u} [CommRing R] {X : TopCat.{w}} (L K : System.{u,v} R X)
    (U V : Set X) (p q : ℕ) (a : Cochain L p) (b : Cochain K q),
    a ∈ vanishing ⟨X,U⟩ L p → b ∈ vanishing ⟨X,V⟩ K q →
    coboundary L p a = 0 → coboundary K q b = 0 →
    exactIn (tensor L K) U V (p+q) (cup rfl a b - (-1 : ℤ)^(p*q) •
      flipCoeffs (cup (Nat.add_comm q p) b a))

def restrictAlong (f : X ⟶ Y) {A : System.{u,v} R Y} (a : Cochain A p) :
    Cochain (pullback f A) p := fun s => a (postcompose f s)

def naturalityType : Prop :=
  ∀ {R : Type u} [CommRing R] {X Y : TopCat.{w}} (f : X ⟶ Y)
    (L K : System.{u,v} R Y) (p q : ℕ) (a : Cochain L p) (b : Cochain K q),
  restrictAlong f (cup rfl a b) = cup rfl (restrictAlong f a) (restrictAlong f b) ∧
  ∀ (c : Chain (pullback f K) (p+q)),
    push f (K := tensor K L) (𝟙 _) q (cap (pullback f K) rfl (restrictAlong f a) c) =
    cap K rfl a (push f (K := K) (𝟙 _) (p+q) c)

section
variable {S : Type t} [CommRing S] {A B : System.{t,max v t} S X}

/-- Includes change of ring along any homomorphism, via the underlying
additive maps of the coefficient morphisms. -/
structure Change (L : System.{u,v} R X) (A : System.{t,max v t} S X) where
  app : ∀ x, L.obj x →+ A.obj x
  comm : ∀ {x y} (g : x ⟶ y) z, app y (L.map g z) = A.map g (app x z)

def coMap (f : Change L A) (a : Cochain L p) : Cochain A p :=
  fun s => f.app ⟨vertex s 0⟩ (a s)

def chMap (f : Change L A) (n : ℕ) : Chain L n →+ Chain A n :=
  DirectSum.toAddMonoid (β := fun s : Simplex X n => Fiber L s) fun s =>
    (generator A s).toAddMonoidHom.comp (f.app ⟨vertex s 0⟩)

def scalarType : Prop :=
  ∀ {R : Type u} [CommRing R] {S : Type t} [CommRing S] {X : TopCat.{w}}
    (L K : System.{u,v} R X) (A B : System.{t,max v t} S X)
    (f : Change L A) (g : Change K B) (d : Change (tensor L K) (tensor A B)),
    (∀ x l k, d.app x (l ⊗ₜ[R] k) = f.app x l ⊗ₜ[S] g.app x k) →
    ∀ (p q : ℕ) (a : Cochain L p) (b : Cochain K q) (c : Chain L (q+p)),
      coMap d (cup rfl a b) = cup rfl (coMap f a) (coMap g b) ∧
      chMap d p (cap L rfl b c) = cap A rfl (coMap g b) (chMap f (q+p) c)
end

def constantType : Prop :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w}) (p q : ℕ)
    (a : Cochain (constant X (ModuleCat.of R R)) p)
    (b : Cochain (constant X (ModuleCat.of R R)) q)
    (s : Simplex X (p+q)) (r : R),
    TensorProduct.lid R R (cup rfl a b s) =
      P202Specs.CupProduct.cup R X p q (Compare.evaluate X _ p a) (Compare.evaluate X _ q b)
        (Finsupp.single s 1) ∧
    Finsupp.mapRange.linearMap (TensorProduct.lid R R).toLinearMap
      (Compare.coordinates X (ModuleCat.of R (TensorProduct R R R)) q
        (cap (constant X (ModuleCat.of R R)) rfl a
          (generator (constant X (ModuleCat.of R R)) s r))) =
      P202Specs.CapProducts.capAt R X p (p+q) q rfl (Compare.evaluate X _ p a)
        (Finsupp.single s r)

def linearityType : Prop :=
  ∀ {R : Type u} [CommRing R] {X : TopCat.{w}} (L K : System.{u,v} R X)
    (p q : ℕ),
  (∃ m : Cochain L p →ₗ[R] Cochain K q →ₗ[R] Cochain (tensor L K) (p+q),
    ∀ a b, m a b = cup rfl a b) ∧
  (∃ m : Cochain L p →ₗ[R] Chain K (p+q) →ₗ[R] Chain (tensor K L) q,
    ∀ a, m a = cap K rfl a) ∧
  ∀ (D : ModuleCat.{v} R) (e : tensor K L ⟶ constant X D),
    ∃ m : Cochain L p →ₗ[R] Chain K p →ₗ[R] D, ∀ a, m a = pairing e a

set_option linter.checkUnivs false
private abbrev typeOf {α : Sort _} (_ : α) := α
abbrev cupValue := @cup.{u,v,w}
abbrev cupType := typeOf (@cupValue.{u,v,w})
abbrev capValue := @cap.{u,v,w}
abbrev capType := typeOf (@capValue.{u,v,w})
abbrev externalValue := @external.{u,v,w}
abbrev externalType := typeOf (@externalValue.{u,v,w})
abbrev pairingValue := @pairing.{u,v,w}
abbrev pairingType := typeOf (@pairingValue.{u,v,w})
end JointTopology.CupCapSpec
