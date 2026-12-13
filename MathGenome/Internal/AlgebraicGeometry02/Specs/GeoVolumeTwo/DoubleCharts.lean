import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DoubleEquation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Blowup
import Mathlib.RingTheory.MvPowerSeries.Substitution

open IsLocalRing MvPowerSeries GeoVolumeTwo.DoubleEquation
open Specs.SchemeFoundations.BlowupOfIdeal
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.DoubleCharts

variable {k : Type u} [Field k]
abbrev S (k : Type u) [Field k] := MvPowerSeries (Fin 3) k

structure Quad (k : Type u) where
  a : k
  b : k
  c : k
  d : k
  e : k
  l : k

def Quad.val (q : Quad k) {R : Type u} [CommRing R] (i : k →+* R) (t x z : R) :=
  i q.a*t^2 + i q.b*t*x + i q.c*t*z + i q.d*x^2 + i q.e*x*z + i q.l*z^2

def Quad.atPt (q : Quad k) := q.val (RingHom.id k)
def Quad.series (q : Quad k) : S k := q.val C (X 0) (X 1) (X 2)
def Quad.singular (q : Quad k) (t x z : k) : Prop :=
  q.atPt t x z = 0 ∧ 2*q.a*t + q.b*x + q.c*z = 0 ∧
  q.b*t + 2*q.d*x + q.e*z = 0 ∧ q.c*t + q.e*x + 2*q.l*z = 0
def Quad.square (q : Quad k) : Prop :=
  ∃ s a b c : k, ∀ t x z, q.atPt t x z = s * (a*t+b*x+c*z)^2

def change (a b : k) : Fin 3 → S k :=
  ![X 0, X 0 * (C a + X 1), X 0 * (C b + X 2)]

def Strict (f g : S k) (a b : k) : Prop :=
  subst (change a b) f = X 0 ^ 2 * g ∧ ¬ X 0 ∣ g ∧
  ∀ (y : S k) (n : ℕ), g ∣ X 0 ^ n * y → g ∣ y

def Leading (q : Quad k) (f : S k) : Prop :=
  f - q.series ∈ maximalIdeal (S k) ^ 3

/-- The transverse binary form factors into independent linear forms. -/
def Split (q : Quad k) (a b : k) : Prop :=
  ∃ r s u v : k, r*v - s*u ≠ 0 ∧ ∀ t x z,
    q.atPt t x z = (r*(x-a*t)+s*(z-b*t))*(u*(x-a*t)+v*(z-b*t))

def Transition (q : Quad k) (a b : k) (g : S k) : Prop :=
  q.singular 1 a b ∧ ∃ q' : Quad k, Leading q' g ∧
    q'.d = q.d ∧ q'.e = q.e ∧ q'.l = q.l ∧
    (¬q.square → Split q a b ∧ ¬q'.square ∧
      (∀ t x z, q.singular t x z → x = a*t ∧ z = b*t) ∧
      (∀ x z, q'.singular 0 x z → x = 0 ∧ z = 0))

variable (A : CommRingCat.{u}) [IsLocalRing A]
abbrev Chart (x : Fin 3 → A) := chartAlgebra (maximalIdeal A) (x 0)
def ratio (x : Fin 3 → A) (h : Ideal.span (Set.range x) = maximalIdeal A)
    (i : Fin 3) : Chart A x :=
  ⟨IsLocalization.mk' (Localization.Away (x 0)) (x i) ⟨x 0, Submonoid.mem_powers _⟩,
    Algebra.subset_adjoin (Set.mem_range.mpr
      ⟨⟨x i, h ▸ Ideal.subset_span (Set.mem_range_self i)⟩, rfl⟩)⟩

def Presentation (x : Fin 3 → A) (F : Series A →+* Hat A) (f : Series A) : Prop :=
  Function.Surjective F ∧
  (∀ a : A, F (C (residue A a)) - algebraMap A (Hat A) a ∈
    (maximalIdeal A).map (algebraMap A (Hat A))) ∧
  (∀ i, F (X i) = algebraMap A (Hat A) (x i)) ∧ RingHom.ker F = Ideal.span {f}

def LocalChart (x : Fin 3 → A) (h : Ideal.span (Set.range x) = maximalIdeal A)
    (q : Quad (ResidueField A)) (f : Series A) : Prop :=
  let B := Chart A x
  let i := algebraMap A B
  let r := ratio A x h
  let K := ResidueField A
  (let D := B ⧸ (maximalIdeal A).map i
   let j := Ideal.Quotient.mk ((maximalIdeal A).map i)
   ∃ e : MvPolynomial (Fin 2) K →+* D, Function.Surjective e ∧
     (∀ y : A, e (MvPolynomial.C (residue A y)) = j (i y)) ∧
     e (MvPolynomial.X 0) = j (r 1) ∧ e (MvPolynomial.X 1) = j (r 2) ∧
     RingHom.ker e = Ideal.span {q.val MvPolynomial.C 1 (MvPolynomial.X 0) (MvPolynomial.X 1)}) ∧
  (∀ p : B →+* K, p.comp i = residue A → q.atPt 1 (p (r 1)) (p (r 2)) = 0) ∧
  ∀ a b : K, q.atPt 1 a b = 0 →
    (∃ p : B →+* K, p.comp i = residue A ∧ p (r 1) = a ∧ p (r 2) = b) ∧
    ∀ p : B →+* K, p.comp i = residue A → p (r 1) = a → p (r 2) = b →
      let P := RingHom.ker p
      letI : P.IsPrime := RingHom.ker_isPrime p
      let D := AdicCompletion P B
      let j := algebraMap B D
      ∃ (g : Series A) (G : Series A →+* D),
        Strict f g a b ∧ Function.Surjective G ∧ RingHom.ker G = Ideal.span {g} ∧
        G (X 0) = j (i (x 0)) ∧ G (C a + X 1) = j (r 1) ∧ G (C b + X 2) = j (r 2) ∧
        (∀ y : A, G (C (residue A y)) - j (i y) ∈ P.map j) ∧
        (¬ IsRegularLocalRing (Localization.AtPrime P) →
          g ∈ maximalIdeal (Series A) ^ 2 ∧ Transition q a b g)

end GeoVolumeTwo.DoubleCharts
open GeoVolumeTwo.DoubleCharts
namespace Specs.GeoVolumeTwo.DoubleCharts

def coordinates : Prop :=
  ∀ (k : Type u) [Field k] (Q : MvPolynomial (Fin 3) k), Q.IsHomogeneous 2 →
    ∃ q : Quad k, (Q : S k) = q.series

def division : Prop :=
  ∀ (k : Type u) [Field k] (q : Quad k) (f : S k), q.series ≠ 0 → Leading q f →
    ∀ a b : k, ∃ g : S k, Strict f g a b ∧
      X 0 ∣ g - q.val C 1 (C a + X 1) (C b + X 2)

def successor : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (q : Quad k) (f g : S k) (a b : k),
    Leading q f → Strict f g a b → g ∈ maximalIdeal (S k) ^ 2 → Transition q a b g

def completion : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A]
    (B : Type u) [CommRing B] [Algebra A B] (P : Ideal B),
    (maximalIdeal A).map (algebraMap A B) ≤ P →
    ∀ n : ℕ, Function.Bijective (algebraMap (B ⧸ P ^ n) ((B ⧸ P ^ n) ⊗[A] Hat A))

def charts : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A], Hyp A →
    ∀ (x : Fin 3 → A) (h : Ideal.span (Set.range x) = maximalIdeal A)
      (F : Series A →+* Hat A) (f : Series A) (q : Quad (ResidueField A)),
      Presentation A x F f → q.series ≠ 0 → Leading q f → LocalChart A x h q f

end Specs.GeoVolumeTwo.DoubleCharts

namespace GeoVolumeTwo.DoubleCharts

/-- Cyclic change of chart, so that the previous second coordinate comes first. -/
def rotate {k : Type u} (q : Quad k) : Quad k :=
  ⟨q.d,q.e,q.b,q.l,q.c,q.a⟩

def Smooth {k : Type u} [Field k] (q : Quad k) : Prop :=
  ∀ t x z, q.singular t x z → t = 0 ∧ x = 0 ∧ z = 0

def Crossing {k : Type u} [Field k] (q : Quad k) : Prop :=
  ∃ a b, q.singular 1 a b ∧ Split q a b ∧
    ∀ t x z, q.singular t x z → x = a*t ∧ z = b*t

end GeoVolumeTwo.DoubleCharts
namespace Specs.GeoVolumeTwo.DoubleCharts

def classification : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (q : Quad k), ¬ q.square →
    Smooth q ∨ Crossing q ∨ Crossing (rotate q) ∨ Crossing (rotate (rotate q))

def completedBaseChange : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A]
    (B : Type u) [CommRing B] [Algebra A B] (P : Ideal B),
    (maximalIdeal A).map (algebraMap A B) ≤ P →
    let T := B ⊗[A] Hat A
    let i := algebraMap B T
    ∃ E : AdicCompletion P B ≃+* AdicCompletion (P.map i) T,
      ∀ b, E (algebraMap B _ b) = algebraMap T _ (i b)

end Specs.GeoVolumeTwo.DoubleCharts
