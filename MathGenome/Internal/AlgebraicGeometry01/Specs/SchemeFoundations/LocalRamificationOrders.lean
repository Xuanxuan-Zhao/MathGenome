import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialRamification
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open SchemeFoundations.LineBundleSpecs (StalkRing)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.RelativeDifferentialRamification
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentials)
open scoped TensorProduct
open PowerSeries

namespace Specs.SchemeFoundations.LocalRamificationOrders

universe u

/-- Completion at the maximal ideal of a local ring. -/
abbrev Completion (A : Type*) [CommRing A] [IsLocalRing A] :=
  AdicCompletion (maximalIdeal A) A

/-- The completed coordinate isomorphisms send the chosen parameters to the
series variable. In the frames furnished by the parameter differentials the
completed differential is multiplication by the formal derivative. -/
def completedOrders : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (q : Y ⟶ Spec (.of k)) [IsFinite f] [Smooth q] [Smooth (f ≫ q)],
    ClassicallyProjective (f ≫ q) → topologicalKrullDim X = 1 →
    ClassicallyProjective q → topologicalKrullDim Y = 1 →
    Nonconstant f → Separable f →
    ∃ (df : (Scheme.Modules.pullback f).obj (relativeDifferentials q) ⟶
        relativeDifferentials (f ≫ q)), IsDifferential f q df ∧
      ∀ (x : X), IsClosed ({x} : Set X) →
        let A := StalkRing (f x)
        let B := StalkRing x
        letI := pointAlgebra q (f x)
        letI := pointAlgebra (f ≫ q) x
        letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
        letI : Algebra k (Completion A) :=
          ((algebraMap A (Completion A)).comp (algebraMap k A)).toAlgebra
        letI : Algebra k (Completion B) :=
          ((algebraMap B (Completion B)).comp (algebraMap k B)).toAlgebra
        IsClosed ({f x} : Set Y) ∧
        (∃ a : A, Ideal.span {a} = maximalIdeal A) ∧
        (∃ b : B, Ideal.span {b} = maximalIdeal B) ∧
        ∀ (a : A) (b : B), Ideal.span {a} = maximalIdeal A → Ideal.span {b} = maximalIdeal B →
          ∃ (i : Completion A ≃ₐ[k] PowerSeries k) (j : Completion B ≃ₐ[k] PowerSeries k)
            (F : PowerSeries k →ₐ[k] PowerSeries k) (v : PowerSeries k) (e : ℕ)
            (s : Ω[A⁄k] ≃ₗ[A] A) (t : Ω[B⁄k] ≃ₗ[B] B),
            let valA := fun z : A ↦ i (algebraMap A (Completion A) z)
            let valB := fun z : B ↦ j (algebraMap B (Completion B) z)
            let d := PowerSeries.derivative (F PowerSeries.X)
            valA a = PowerSeries.X ∧ valB b = PowerSeries.X ∧
            (∀ z : A, F (valA z) = valB ((f.stalkMap x).hom z)) ∧
            (∀ g : PowerSeries k, F g = g.subst (F PowerSeries.X)) ∧
            0 < e ∧ Ring.ord B ((f.stalkMap x).hom a) = e ∧
            F PowerSeries.X = (PowerSeries.X : PowerSeries k) ^ e * v ∧ v.constantCoeff ≠ 0 ∧
            s (KaehlerDifferential.D k A a) = 1 ∧ t (KaehlerDifferential.D k B b) = 1 ∧
            (∃ tower : IsScalarTower k A B, letI := tower
              ∀ (m : Ω[A⁄k]),
                valB (t (KaehlerDifferential.mapBaseChange k A B (1 ⊗ₜ m))) =
                  F (valA (s m)) * d) ∧
            d ≠ 0 ∧
            coefficient df x = Module.length (PowerSeries k)
              (PowerSeries k ⧸ Ideal.span {d}) ∧
            coefficient df x = d.order ∧
            (IsUnit (e : k) → coefficient df x = ((e - 1 : ℕ) : ℕ∞)) ∧
            (CharZero k → coefficient df x = ((e - 1 : ℕ) : ℕ∞))

/-- At infinity the affine coordinate is the inverse of the power series
parameter in the Laurent series field. The equality identifies the expansion
with the reciprocal of the Artin–Schreier polynomial in that coordinate. -/
def artinSchreierInfinity : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
    let U : PowerSeries k := (PowerSeries.X : PowerSeries k) ^ p *
      (1 - PowerSeries.X ^ (p - 1))⁻¹
    let z : LaurentSeries k := (HahnSeries.ofPowerSeries ℤ k (PowerSeries.X : PowerSeries k))⁻¹
    HahnSeries.ofPowerSeries ℤ k U = (z ^ p - z)⁻¹ ∧
    U.order = p ∧
    Module.length (PowerSeries k) (PowerSeries k ⧸ Ideal.span {U}) = p ∧
    (PowerSeries.derivative U).order = ((2 * p - 2 : ℕ) : ℕ∞) ∧
    Module.length (PowerSeries k)
      (PowerSeries k ⧸ Ideal.span {PowerSeries.derivative U}) = ((2 * p - 2 : ℕ) : ℕ∞)

open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.GluedAffineLines (affineLine projectiveLineModel chart origin)

/-- The infinity point and its local ring in the relative projective space. -/
def InfinityStalkComparison (k : Type u) [Field k] : Prop :=
  let S := Spec (CommRingCat.of k)
  ∃ (C : StandardCharts S 1) (e : projectiveLineModel k ≅ (projectiveSpace S 1).left)
    (a : affineLine k ≅ (C.opens (lineIndex true)).toScheme),
    a.hom ≫ (C.opens (lineIndex true)).ι = chart k .inversion true ≫ e.hom ∧
    a.hom.appTop ((C.opens (lineIndex true)).topIso.inv
      (C.coord (lineIndex true) (lineIndex false))) = (Scheme.ΓSpecIso _).inv Polynomial.X ∧
    let o := origin k
    letI : o.asIdeal.IsPrime := o.isPrime
    let j := chart k .inversion true ≫ e.hom
    ∃ i : StalkRing (j o) ≃+* Localization.AtPrime o.asIdeal,
      ∀ a : StalkRing (j o), i a = (AlgebraicGeometry.Spec.stalkIso
        (CommRingCat.of (Polynomial k)) o).hom (j.stalkMap o a)

/-- In the reciprocal affine chart of the projective line, the local ring at
infinity is the localization at the ideal of the origin. The local map sends
the target parameter to the indicated fraction. The image on the cotangent
lines is generated by its differential, and its cokernel has the stated
length before completing. -/
def artinSchreierStalk : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
    let I : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
    letI : I.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    let A := Localization.AtPrime I
    let t : A := algebraMap (Polynomial k) A Polynomial.X
    let U : PowerSeries k := (PowerSeries.X : PowerSeries k) ^ p *
      (1 - PowerSeries.X ^ (p - 1))⁻¹
    InfinityStalkComparison k ∧
    ∃ (g : A →ₐ[k] A) (val : A →ₐ[k] PowerSeries k) (s : Ω[A⁄k] ≃ₗ[A] A),
      IsLocalHom g.toRingHom ∧ val t = PowerSeries.X ∧ val (g t) = U ∧
      g t * (1 - t ^ (p - 1)) = t ^ p ∧
      s (KaehlerDifferential.D k A t) = 1 ∧
      Ring.ord A (g t) = p ∧
      Module.length A (Ω[A⁄k] ⧸ Submodule.span A {KaehlerDifferential.D k A (g t)}) =
        ((2 * p - 2 : ℕ) : ℕ∞)

/-- The actual Artin–Schreier endomorphism of the P06 projective line.
The stalk map at its fixed point at infinity is normalized by the reciprocal
coordinate, and the length is for the cokernel of the sheaf differential. -/
def artinSchreierProjectiveLine : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
    let S := Spec (CommRingCat.of k)
    let P := projectiveSpace S 1
    let o := origin k
    letI : o.asIdeal.IsPrime := o.isPrime
    let A := Localization.AtPrime o.asIdeal
    let t : A := algebraMap (Polynomial k) A Polynomial.X
    ∃ (C : StandardCharts S 1) (e : projectiveLineModel k ≅ P.left)
      (a : ∀ b : Bool, affineLine k ≅ (C.opens (lineIndex b)).toScheme)
      (f : P.left ⟶ P.left),
      (∀ b : Bool,
        (a b).hom ≫ (C.opens (lineIndex b)).ι = chart k .inversion b ≫ e.hom ∧
        (a b).hom.appTop ((C.opens (lineIndex b)).topIso.inv
          (C.coord (lineIndex b) (lineIndex (!b)))) =
            (Scheme.ΓSpecIso _).inv Polynomial.X) ∧
      f ≫ P.hom = P.hom ∧
      (let j := chart k .inversion false ≫ e.hom
       let φ : Polynomial k →ₐ[k] Polynomial k :=
         Polynomial.aeval ((Polynomial.X : Polynomial k) ^ p - Polynomial.X)
       j ≫ f = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j) ∧
      IsFinite f ∧ Nonconstant f ∧
      (∃ hP : IsIntegral P.left, letI := hP
        Separable f) ∧
      let jInfinity := chart k .inversion true ≫ e.hom
      let x := jInfinity o
      letI := pointAlgebra P.hom x
      IsClosed ({x} : Set P.left) ∧
      ∃ (h : f x = x) (i : StalkRing x ≃ₐ[k] A) (g : A →ₐ[k] A),
        let τ := (P.left.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom
        let v : StalkRing (f x) := τ (i.symm t)
        (∀ r : StalkRing x, i r = (AlgebraicGeometry.Spec.stalkIso
          (CommRingCat.of (Polynomial k)) o).hom (jInfinity.stalkMap o r)) ∧
        (∀ r : StalkRing x, i (f.stalkMap x (τ r)) = g (i r)) ∧
        g t * (1 - t ^ (p - 1)) = t ^ p ∧
        Ideal.span {v} = maximalIdeal (StalkRing (f x)) ∧
        Ring.ord (StalkRing x) (f.stalkMap x v) = (p : ℕ∞) ∧
        ∃ df : (Scheme.Modules.pullback f).obj (relativeDifferentials P.hom) ⟶
            relativeDifferentials (f ≫ P.hom),
          IsDifferential f P.hom df ∧ StalkComparison f P.hom df x ∧
          coefficient df x =
            Module.length A (Ω[A⁄k] ⧸ Submodule.span A {KaehlerDifferential.D k A (g t)}) ∧
          coefficient df x = ((2 * p - 2 : ℕ) : ℕ∞)

end Specs.SchemeFoundations.LocalRamificationOrders
