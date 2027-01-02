import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bockstein
import Mathlib.Data.ZMod.Basic

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains (Pair inclusion projection)
open Top03.Products.Expected (productSubspaces)
universe w
namespace IndexGeometry.TOP05.OddPowerSpec
open ProductSpec OrdinarySpec BocksteinSpec SmashSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev Coh (p : ℕ) (X : Pair.{w}) (n : ℕ) := Chains.relativeCohomology X (ZMod p) n
abbrev absPair (X : TopCat.{w}) : Pair := ⟨X, ∅⟩
abbrev deg (p i n : ℕ) := n + 2 * i * (p-1)
abbrev Powers (p : ℕ) := ∀ (X : Pair.{w}) (i n : ℕ), Coh p X n →ₗ[ℤ] Coh p X (deg p i n)
abbrev Beta (p : ℕ) := ∀ (X : Pair.{w}) (n : ℕ), Coh p X n →ₗ[ℤ] Coh p X (n+1)

/-- The connecting relation for (E,F). Transgression along (E,F) → (B,*)
means this relation holds after pulling the base class back to (E,F). -/
def Boundary {p n : ℕ} (X : Pair.{w}) (x : Coh p (absPair X.sub) n)
    (y : Coh p X (n+1)) : Prop :=
  let K := sing.obj X.sub
  let L := sing.obj X.space
  let M := Chains.integralChains X
  let i : ℤ := n
  let j : ℤ := (n+1 : ℕ)
  ∃ (a : (C K (ZMod p)).cycles i) (b : (C M (ZMod p)).cycles j)
    (l : L.X i →ₗ[ℤ] ZMod p),
    (C K (ZMod p)).homologyπ i a = back (projection sing (absPair X.sub)) (ZMod p) i x ∧
    (C M (ZMod p)).homologyπ j b = y ∧
    l.comp ((inclusion sing X).f i).hom = valZ K _ i a ∧
    l.comp (L.d j i).hom = (valZ M _ j b).comp ((projection sing X).f j).hom

def Coeff (p : ℕ) : Prop :=
  ∃ s : Sequence (ZMod p) (ZMod (p^2)) (ZMod p),
    (∀ a : ℕ, s.inc a = ↑(p*a)) ∧ (∀ a : ℕ, s.proj a = ↑a) ∧
    ∃ β : Beta.{w} p,
      (∀ X (n : ℕ), Formula s (Chains.integralChains X) n ((n+1 : ℕ) : ℤ) (β X n)) ∧
      (∀ {X Y : Pair.{w}} (f : X ⟶ Y) n x,
        β X n (hPull f (ZMod p) n x) = hPull f (ZMod p) (n+1) (β Y n x)) ∧
      (∀ (X Y : BasedSpace.{w}) n x z y, RightProduct (A := ZMod p) X Y n x z y →
        RightProduct X Y (n+1) (β (pt X) n x) z (β (pt (Spaces.smashProduct X Y)) (n+1) y)) ∧
      ∀ (X : Pair.{w}) n (x : Coh p (absPair X.sub) n) y, Boundary X x y →
        Boundary X (β _ n x) (-(β X (n+1) y))

abbrev Cups (p : ℕ) (X : Pair.{w}) := ∀ m n : ℕ,
  Coh p X m →ₗ[ℤ] Coh p X n →ₗ[ℤ] Coh p X (m+n)

def IsCup {p : ℕ} {X : Pair.{w}} (c : Cups p X) : Prop :=
  ∀ (m n : ℕ) (a : (RC X (ZMod p)).cycles (m : ℤ)) (b : (RC X (ZMod p)).cycles (n : ℤ)),
    ∃ z : (RC X (ZMod p)).cycles ((m+n : ℕ) : ℤ),
      rVal X _ (m+n) z = cup (LinearMap.mul ℤ (ZMod p)) rfl (rVal X _ m a) (rVal X _ n b) ∧
      rClass X _ (m+n) z = c m n (rClass X _ m a) (rClass X _ n b)

def iterateCup {p n : ℕ} {X : Pair.{w}} (c : Cups p X) (x : Coh p X n) :
    (k : ℕ) → Coh p X ((k+1)*n)
  | 0 => regrade (by simp) x
  | k+1 => regrade (by rw [Nat.succ_mul (k+1)]) (c _ n (iterateCup c x k) x)

def Laws {p : ℕ} (P : Powers.{w} p) : Prop :=
  (∀ {X Y : Pair.{w}} (f : X ⟶ Y) i n x,
    P X i n (hPull f (ZMod p) n x) = hPull f (ZMod p) _ (P Y i n x)) ∧
  (∀ X n x, regrade (by simp [deg]) (P X 0 n x) = (x : Coh p X n)) ∧
  (∀ X i n, n < 2*i → P X i n = 0) ∧
  (∀ (X Y : BasedSpace.{w}) i n x z y, RightProduct (A := ZMod p) X Y n x z y →
    RightProduct X Y (deg p i n) (P (pt X) i n x) z
      (regrade (by unfold deg; omega) (P (pt (Spaces.smashProduct X Y)) i (n+1) y))) ∧
  (∀ (X : Pair.{w}) i n (x : Coh p (absPair X.sub) n) y, Boundary X x y →
    Boundary X (P _ i n x) (regrade (by unfold deg; omega) (P X i (n+1) y))) ∧
  (∀ X : Pair.{w}, ∃ c : Cups p X, IsCup c ∧
    (∀ i (x : Coh p X (2*i)), P X i (2*i) x =
      regrade (by unfold deg; rw [Nat.succ_mul,Nat.mul_comm (p-1)]; ring) (iterateCup c x (p-1))) ∧
    ∀ i m n x y, P X i (m+n) (c m n x y) =
      ∑ j ∈ Finset.antidiagonal i, (if h : j.1+j.2=i then
        regrade (by unfold deg; rw [← h]; ring) (c _ _ (P X j.1 m x) (P X j.2 n y)) else 0)) ∧
  ∀ X Y : Pair.{w}, IsOpen X.subspace → IsOpen Y.subspace →
    ∀ c : ∀ m n, CrossOp X Y (ZMod p) (ZMod p) (ZMod p) m n,
    (∀ m n, RepresentsCross X Y (LinearMap.mul ℤ (ZMod p)) m n (c m n)) →
    ∀ i m n x y, P (productSubspaces X Y).unionPair i (m+n) (c m n x y) =
      ∑ j ∈ Finset.antidiagonal i, (if h : j.1+j.2=i then
        regrade (by unfold deg; rw [← h]; ring) (c _ _ (P X j.1 m x) (P Y j.2 n y)) else 0)

def bockstein : Prop := ∀ p : ℕ, Nat.Prime p → Odd p → Coeff.{w} p
def reducedPowers : Prop := ∀ p : ℕ, Nat.Prime p → Odd p → ∃ P : Powers.{w} p, Laws P
end IndexGeometry.TOP05.OddPowerSpec
