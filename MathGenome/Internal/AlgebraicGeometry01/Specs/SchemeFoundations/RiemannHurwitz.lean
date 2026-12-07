import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CurveRiemannRoch
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DegreeOfCurvePullback
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LocalRamificationOrders

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open SchemeFoundations.DivisorSpecs
open SchemeFoundations.LineBundleSpecs (StalkRing)
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.CurveRiemannRoch (cartierDegree genus)
open Specs.SchemeFoundations.DegreeOfCurvePullback (ramificationIndexValue)
open Specs.SchemeFoundations.RelativeDifferentialRamification
open Specs.SchemeFoundations.RelativeDifferentialSheaf

universe u

namespace Specs.SchemeFoundations.RiemannHurwitz

/-- The ramification divisor of a finite separable map, its canonical class
formula, the genus identity, and the tame ramification coefficients. -/
def RiemannHurwitzStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (p : Y ⟶ Spec (.of k)) [IsFinite f] [Smooth p] [Smooth (f ≫ p)],
    ClassicallyProjective (f ≫ p) → topologicalKrullDim X = 1 →
    ClassicallyProjective p → topologicalKrullDim Y = 1 →
    Nonconstant f → Separable f →
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
    ∃ (df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
          relativeDifferentials (f ≫ p)) (R : CartierDiv X) (W : WeilDiv X) (hd : IsDominant f),
      letI := hd
      letI := (genericStalkMap f).hom.toAlgebra
      ∃ pull : CartierDiv Y →+ CartierDiv X,
        IsDifferential f p df ∧
        (∀ (U : X.Opens) (a : X.functionFieldˣ), HasEquation R U a →
          ∀ x : U, weilCoefficient W x.1 = Scheme.ord a.val x.1) ∧
        (∀ x : X, coefficient df x ≠ ⊤ ∧
          weilCoefficient W x = ((coefficient df x).toNat : ℤ)) ∧
        (∀ (D : CartierDiv Y) (V : Y.Opens) (a : Y.functionFieldˣ), HasEquation D V a →
          HasEquation (pull D) (f ⁻¹ᵁ V) (Units.map (functionFieldPullback f).toMonoidHom a)) ∧
        (∀ (KX : CartierDiv X) (KY : CartierDiv Y),
          Nonempty (associatedModule KX ≅ relativeDifferentialForms (f ≫ p) 1) →
          Nonempty (associatedModule KY ≅ relativeDifferentialForms p 1) →
          KX - (pull KY + R) ∈ (principalCartierHom X).range) ∧
        (2 * (genus (f ≫ p) : ℤ) - 2 =
          (Module.finrank Y.functionField X.functionField : ℤ) *
            (2 * (genus p : ℤ) - 2) + cartierDegree (f ≫ p) R) ∧
        ∀ (x : X), IsClosed ({x} : Set X) → IsUnit (ramificationIndexValue f x : k) →
          coefficient df x = ((ramificationIndexValue f x - 1 : ℕ) : ℕ∞)

open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.GluedAffineLines (affineLine projectiveLineModel chart origin)

/-- The projective Artin–Schreier map in every prime characteristic. The
reciprocal parameter equation identifies the stalk map at infinity, where the
actual ramification index and differential cokernel length are computed. -/
def ArtinSchreierStatement : Prop :=
  LocalRamificationOrders.artinSchreierInfinity.{u} ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
    let P := projectiveSpace (Spec (CommRingCat.of k)) 1
    let o := origin k
    letI : o.asIdeal.IsPrime := o.isPrime
    let A := Localization.AtPrime o.asIdeal
    let t : A := algebraMap (Polynomial k) A Polynomial.X
    ∃ (C : StandardCharts (Spec (CommRingCat.of k)) 1) (e : projectiveLineModel k ≅ P.left)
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
      let x := (chart k .inversion true ≫ e.hom) o
      letI := pointAlgebra P.hom x
      IsClosed ({x} : Set P.left) ∧
      ∃ (h : f x = x) (i : StalkRing x ≃ₐ[k] A) (g : A →ₐ[k] A),
        let τ := (P.left.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom
        let v : StalkRing (f x) := τ (i.symm t)
        (∀ r : StalkRing x, i r = (AlgebraicGeometry.Spec.stalkIso
          (CommRingCat.of (Polynomial k)) o).hom
            ((chart k .inversion true ≫ e.hom).stalkMap o r)) ∧
        (∀ r : StalkRing x, i (f.stalkMap x (τ r)) = g (i r)) ∧
        g t * (1 - t ^ (p - 1)) = t ^ p ∧
        Ideal.span {v} = maximalIdeal (StalkRing (f x)) ∧
        ramificationIndexValue f x = p ∧
        ∃ df : (Scheme.Modules.pullback f).obj (relativeDifferentials P.hom) ⟶
            relativeDifferentials (f ≫ P.hom),
          IsDifferential f P.hom df ∧ coefficient df x = ((2 * p - 2 : ℕ) : ℕ∞)

end Specs.SchemeFoundations.RiemannHurwitz
