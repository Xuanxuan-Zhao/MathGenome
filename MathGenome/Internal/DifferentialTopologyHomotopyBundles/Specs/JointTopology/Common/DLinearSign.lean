import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DiskProduct
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open CategoryTheory P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open JointTopology.DiskSpec
namespace JointTopology.LinearSignSpec
universe u v

variable {n : ℕ} {V W : Type} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]

def induced (a : V ≃L[ℝ] W) : localPair V 0 ⟶ localPair W 0 where
  map := TopCat.ofHom ⟨a,a.continuous⟩
  mapsTo := fun _ h e => h (a.injective (e.trans a.map_zero.symm))

def sign (a : E n ≃L[ℝ] E n) : ℤ :=
  if 0 < (LinearEquiv.det a.toLinearEquiv).val then 1 else -1

variable (R : Type u) [CommRing R]

def orientedChain (b : E n ≃L[ℝ] V) (s : ℤˣ) (f : cube n ⟶ P202Specs.SpheresDisks.diskPair n) :=
  (s.val : ℤ) • push R (f ≫ intoLocal n ≫ induced b) (boxChain R n)

def Oriented (b : E n ≃L[ℝ] V) (s : ℤˣ) (x : relativeHomology R R (localPair V 0) n) :=
  ∀ f, Radial n f → Represents R (localPair V 0) (orientedChain R b s f) x

def generators_type : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (V : Type) [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] (b : E n ≃L[ℝ] V) (s : ℤˣ),
    ∃! x, Oriented R b s x ∧ IsGenerator R x

def action_type : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (V W : Type)
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    (b : E n ≃L[ℝ] V) (c : E n ≃L[ℝ] W) (a : V ≃L[ℝ] W)
    (s t : ℤˣ) (x : relativeHomology R R (localPair V 0) n)
    (y : relativeHomology R R (localPair W 0) n),
    Oriented R b s x → Oriented R c t y →
    (relativeHomologyFunctor R R n).map (induced a) x =
      (s.val * t.val * sign ((b.trans a).trans c.symm)) • y

def extension_type : Prop :=
  ∀ (R : Type u) [CommRing R] (S : Type v) [CommRing S] (φ : R →+* S)
    (n : ℕ) (V : Type) [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (b : E n ≃L[ℝ] V) (s : ℤˣ) (f : cube n ⟶ P202Specs.SpheresDisks.diskPair n),
    change R φ (orientedChain R b s f) = orientedChain S b s f

end JointTopology.LinearSignSpec
