import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.FiniteType

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open SchemeFoundations.LineBundleSpecs (sectionMap)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open GeoVolumeTwo

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.Veronese

variable {R : Type u} [CommRing R] (A : ℕ → AddSubgroup R) [GradedRing A]

def Standard (d : ℕ) : Prop :=
  ∀ n : ℕ, ∀ x : R, x ∈ A (d * n) → x ∈ Algebra.adjoin (A 0) (A d : Set R)

def generation : Prop :=
  ∀ {R : Type u} [CommRing R] (A : ℕ → AddSubgroup R) [GradedRing A],
    Algebra.FiniteType (A 0) R → ∃ d : ℕ, 0 < d ∧ Standard A d

def piece (d : ℕ) (B : Subring R) (n : ℕ) : AddSubgroup B :=
  (A (d * n)).comap B.subtype.toAddMonoidHom

structure Model (d : ℕ) where
  ring : Subring R
  contains : ∀ n, ∀ x ∈ A (d * n), x ∈ ring
  grading : GradedRing (piece A d ring)

attribute [instance] Model.grading

def existence : Prop :=
  ∀ {R : Type u} [CommRing R] (A : ℕ → AddSubgroup R) [GradedRing A],
    ∀ d : ℕ, 0 < d → Nonempty (Model A d)

variable {A} {d : ℕ}
abbrev Model.gr (V : Model A d) := piece A d V.ring

def Model.includeMem (V : Model A d) {n} {f : V.ring} (h : f ∈ V.gr n) :
    (f : R) ∈ A (d * n) := h

def Compatible (hd : 0 < d) (V : Model A d) (e : Proj A ≅ Proj V.gr) : Prop :=
  (∃ b : V.gr 0 ≃+* A 0, (∀ x, (b x : R) = (x.val : R)) ∧
    e.hom ≫ Proj.toSpecZero V.gr = Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom b.toRingHom)) ∧
  ∀ (n : ℕ) (hn : 0 < n) (f : V.ring) (hf : f ∈ V.gr n),
    ∃ a : Away V.gr f ≃+* Away A (f : R),
      (∀ (m : ℕ) (x : V.ring) (hx : x ∈ V.gr (m • n)),
        a (Away.mk V.gr hf m x hx) =
          Away.mk A (V.includeMem hf) m (x : R)
            (by simpa only [smul_eq_mul, mul_left_comm d m] using V.includeMem hx)) ∧
      Proj.awayι A (f : R) (V.includeMem hf) (Nat.mul_pos hd hn) ≫ e.hom =
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Proj.awayι V.gr f hf hn

def comparison : Prop :=
  ∀ {R : Type u} [CommRing R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (d : ℕ) (hd : 0 < d) (V : Model A d), ∃ e, Compatible hd V e

/-- O(d) specified on the covering D₊(f) by the frames f and coefficients g/f. -/
def Twist (A : ℕ → AddSubgroup R) [GradedRing A] (d : ℕ) (L : LineBundle (Proj A)) : Prop :=
  (⨆ f : A d, Proj.basicOpen A f.val) = ⊤ ∧
  ∃ s : A d → Γ(L.val, ⊤), ∀ f : A d,
    IsIso (sectionMap (restrictModule (le_top : Proj.basicOpen A f.val ≤ ⊤) (s f))) ∧
    ∀ g : A d, restrictModule (le_top : Proj.basicOpen A f.val ≤ ⊤) (s g) =
      Proj.awayToSection A f.val (Away.mk A f.property 1 g.val (by simpa using g.property)) •
        restrictModule (le_top : Proj.basicOpen A f.val ≤ ⊤) (s f)

def embedding : Prop :=
  ∀ {R : Type u} [CommRing R] (A : ℕ → AddSubgroup R) [GradedRing A],
    Algebra.FiniteType (A 0) R → ∀ (d : ℕ) (hd : 0 < d), Standard A d →
    ∀ (V : Model A d) (e : Proj A ≅ Proj V.gr), Compatible hd V e →
      ClassicallyProjective (Proj.toSpecZero A) ∧
      ∃ (L : LineBundle (Proj A)) (M : LineBundle (Proj V.gr)),
        Twist A d L ∧ Twist V.gr 1 M ∧ IsVeryAmple (Proj.toSpecZero A) L ∧
        IsVeryAmple (Proj.toSpecZero V.gr) M ∧
        Nonempty ((modulePullback e.hom).obj M.val ≅ L.val)

end Specs.GeoVolumeTwo.Veronese
