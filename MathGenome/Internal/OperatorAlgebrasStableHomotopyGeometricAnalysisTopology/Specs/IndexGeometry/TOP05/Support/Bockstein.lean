import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Products
import Mathlib.Algebra.Category.ModuleCat.Projective

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains (Pair)
universe u v t w
namespace IndexGeometry.TOP05.BocksteinSpec
open OrdinarySpec ProductSpec SmashSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : Type u} {D : Type v} {A : Type t}
  [AddCommGroup B] [AddCommGroup D] [AddCommGroup A]

structure Sequence (B : Type u) (D : Type v) (A : Type t)
    [AddCommGroup B] [AddCommGroup D] [AddCommGroup A] where
  inc : B →ₗ[ℤ] D
  proj : D →ₗ[ℤ] A
  inj : Function.Injective inc
  surj : Function.Surjective proj
  exactness : LinearMap.range inc = LinearMap.ker proj

abbrev C := Chains.homCochains.{w,t}
abbrev H (K : Ch.{w}) (A : Type t) [AddCommGroup A] (i : ℤ) := (C K A).homology i
abbrev Op (K : Ch.{w}) (A : Type t) (B : Type u) [AddCommGroup A] [AddCommGroup B]
    (i j : ℤ) := H K A i →ₗ[ℤ] H K B j
abbrev valZ (K : Ch.{w}) (A : Type t) [AddCommGroup A] (i : ℤ)
    (a : (C K A).cycles i) : K.X i →ₗ[ℤ] A := (C K A).iCycles i a

def Formula (s : Sequence B D A) (K : Ch.{w}) (i j : ℤ) (δ : Op K A B i j) : Prop :=
  ∀ a : (C K A).cycles i,
    (∃ l : K.X i →ₗ[ℤ] D, s.proj.comp l = valZ K A i a) ∧
    ∀ l : K.X i →ₗ[ℤ] D, s.proj.comp l = valZ K A i a →
      ∃! b : (C K B).cycles j, s.inc.comp (valZ K B j b) = l.comp (K.d j i).hom ∧
        δ ((C K A).homologyπ i a) = (C K B).homologyπ j b

abbrev back {K L : Ch.{w}} (f : K ⟶ L) (A : Type t) [AddCommGroup A] (i : ℤ) :=
  homologyMap ((contra A).map f.op) i

def connecting : Prop :=
  ∀ {B : Type u} {D : Type v} {A : Type t} [AddCommGroup B] [AddCommGroup D]
    [AddCommGroup A] (s : Sequence B D A) (i j : ℤ), i+1=j →
    (∀ (K : Ch.{w}) [∀ n, Projective (K.X n)], ∃! δ, Formula s K i j δ) ∧
    (∀ P : Pair.{w}, ∃! δ, Formula s (Chains.integralChains P) i j δ) ∧
    ∀ {K L : Ch.{w}} (f : K ⟶ L) (δ : Op K A B i j) (ε : Op L A B i j),
      Formula s K i j δ → Formula s L i j ε →
      ∀ x, δ (back f A i x) = back f B j (ε x)

def times (A : Type t) [AddCommGroup A] : A →ₗ[ℤ] ℤ →ₗ[ℤ] A :=
  (LinearMap.lsmul ℤ A).flip

abbrev R (X : BasedSpace.{w}) (A : Type t) [AddCommGroup A] (n : ℕ) :=
  Chains.relativeCohomology (pt X) A n

/-- Right exterior product transported from open pairs to the smash. -/
def RightProduct (X Y : BasedSpace.{w}) (n : ℕ) (x : R X A n) (z : R Y ℤ 1)
    (y : R (Spaces.smashProduct X Y) A (n+1)) : Prop :=
  ∃ (μ : CrossOp (thick X) (thick Y) A ℤ A n 1)
    (b : Chains.relativeCohomology (fat X Y) A ((n+1 : ℕ) : ℤ)),
    RepresentsCross _ _ (times A) n 1 μ ∧
    hPull (downProd X Y) A (n+1) b = μ (hPull (down X) A n x) (hPull (down Y) ℤ 1 z) ∧
    hPull (collapse X Y) A (n+1) y = hPull (forgetK X Y) A (n+1) b

def stability : Prop :=
  ∀ {B : Type u} {D : Type v} {A : Type t} [AddCommGroup B] [AddCommGroup D]
    [AddCommGroup A] (s : Sequence B D A) (X Y : BasedSpace.{w}) (n : ℕ)
    (z : R Y ℤ 1),
    (ProductTheorems.basedCW X → ProductTheorems.basedCW Y →
      ∀ x : R X A n, ∃! y, RightProduct X Y n x z y) ∧
    ∀ (δ : Op (red X) A B n ((n+1 : ℕ) : ℤ))
      (ε : Op (red (Spaces.smashProduct X Y)) A B ((n+1 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ)),
      Formula s _ _ _ δ → Formula s _ _ _ ε →
      ∀ x y, RightProduct X Y n x z y → RightProduct X Y (n+1) (δ x) z (ε y)

end IndexGeometry.TOP05.BocksteinSpec
