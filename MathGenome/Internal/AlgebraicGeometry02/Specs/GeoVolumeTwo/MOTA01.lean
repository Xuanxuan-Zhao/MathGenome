import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiRational
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiThom
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiLength
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiCap
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiDiagonalGerm
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Moving

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open P202Specs P202Specs.RelativeSingularChains
open GeoVolumeTwo.Analytification
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing
open Specs.SchemeFoundations.ProperIntersectionTorCycle
namespace GeoVolumeTwo.Betti.Comparison
open Fundamental GeoVolumeTwo.Betti.Dual Rational

abbrev RingData := CupProduct.NaturalCohomologyRing.{0,0} ℚ

def regrade (P : Pair.{0}) {i j : ℤ} (e : i = j) : Co P i ≃ₗ[ℚ] Co P j :=
  e ▸ LinearEquiv.refl ℚ (Co P i)

/-- Extend the ordinary cup by zero in negative input degrees. -/
def cup (R : RingData) (P : Pair.{0}) (n : ℕ) (i j : ℤ) :
    Co P (Rational.degree n (n-i)) →ₗ[ℚ] Co P (Rational.degree n (n-j)) →ₗ[ℚ] Co P (Rational.degree n (n-(i+j))) :=
  if h : 0 ≤ i ∧ 0 ≤ j then
    let a := regrade P (show Rational.degree n (n-i) = ↑(2*i.toNat : ℕ) by unfold Rational.degree; omega)
    let b := regrade P (show Rational.degree n (n-j) = ↑(2*j.toNat : ℕ) by unfold Rational.degree; omega)
    let c := regrade P (show ↑(2*i.toNat + 2*j.toNat : ℕ) = Rational.degree n (n-(i+j)) by
      unfold Rational.degree; omega)
    (((R.ring P.space).product (2*i.toNat) (2*j.toNat)).compr₂ c.toLinearMap).compl₁₂
      a.toLinearMap b.toLinearMap
  else 0

variable {X : Variety} {n : ℕ} {i j : ℤ}

abbrev Multiplication (X : Variety) [IsNoetherian X.left] (n : ℕ) (i j : ℤ) :=
  ChowQ X.left (n-i) →ₗ[ℚ] ChowQ X.left (n-j) →ₗ[ℚ] ChowQ X.left (n-(i+j))

def ChowLaw [IsNoetherian X.left] (m : Multiplication X n i j) : Prop :=
  ∀ a b, CyclesMeetProperly n a b →
    m (ofCycle X _ a) (ofCycle X _ b) = ofCycle X _ (gradedCycleProduct n a b)

def CompatibleProduct [IsNoetherian X.left] {M : Model X (full X)} (D : PD M n)
    (m : Multiplication X n i j) : Prop :=
  ∀ (R : RingData) (a : ClassMap X n (n-i)) (b : ClassMap X n (n-j))
    (c : ClassMap X n (n-(i+j))),
    RepresentsClass D _ a → RepresentsClass D _ b → RepresentsClass D _ c →
    ∀ x y, c (m x y) = cup R (full X) n i j (a x) (b y)

/-- On each smooth projective component, in every pair of integer codimensions. -/
def product : Prop :=
  ∀ (X : Variety) [IsIntegral X.left] [IsNoetherian X.left] (n : ℕ), projective X →
    SmoothOfRelativeDimension n X.hom →
    ∀ (M : Model X (full X)), (∀ t, M.incl t = t) → ∀ (D : PD M n) (i j : ℤ),
    (∃ m : Multiplication X n i j, ChowLaw m) ∧
    ∀ m : Multiplication X n i j, ChowLaw m → CompatibleProduct D m

variable {U V : Variety}

abbrev locus (f : full U ⟶ full X) (g : full V ⟶ full X) := DiagonalGerm.locus f g
abbrev back (f : full U ⟶ full X) (g : full V ⟶ full X) := DiagonalGerm.back f g

def intoX (f : full U ⟶ full X) (g : full V ⟶ full X) :
    Cap.out (locus f g) ⟶ full X :=
  ⟨TopCat.ofHom ⟨fun z => f.map z.val.1,
    f.map.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩,
    fun z h => h.elim (fun a => f.mapsTo a) (fun b => by
      have := g.mapsTo b
      exact (this trivial).elim)⟩

def FundamentalImage {r : ℤ} (x : CyclePoint X.left r)
    (f : full (support X x.val) ⟶ full X)
    (z : H (full (support X x.val)) (2*r.toNat : ℕ)) : Prop :=
  (∀ t, f.map t = Analytification.push (inclusion X x.val) t) ∧
  ∃ T : Model (support X x.val) (full (support X x.val)), (∀ t, T.incl t = t) ∧
    Positive T r.toNat z

/-- The answer before forgetting supports is the sum of the orientations
of the components with the Tor coefficients. The empty sum gives zero. -/
def SupportedCycle {r : ℤ} (f : full U ⟶ full X) (g : full V ⟶ full X)
    (a : Cycles X.left r) (w : H (Cap.out (locus f g)) (2*r)) : Prop :=
  ∃ v : a.support → H (Cap.out (locus f g)) (2*r),
    (∀ t : a.support, ∃ (k : full (support X t.val.val) ⟶ full X) (z : H (full (support X t.val.val)) (2*r.toNat : ℕ))
      (l : full (support X t.val.val) ⟶ Cap.out (locus f g)),
      FundamentalImage t.val k z ∧ l ≫ intoX f g = k ∧
      HEq (v t) (Betti.push l _ z)) ∧
    w = ∑ t, a t.val • v t

def supported : Prop :=
  ∃ a, Thom.powers a ∧ ∀ (X : Variety) [IsIntegral X.left] [IsNoetherian X.left]
    (n : ℕ), projective X → SmoothOfRelativeDimension n X.hom →
    ∃ (M : Model X (full X)) (_ : ∀ t, M.incl t = t) (D : PD M n)
      (u : HC (Thom.diag (Points X)) (2*n)),
    Thom.fiberValues D u ∧ Thom.coordinates M (a n) u ∧ Thom.capIdentity D u ∧
    ∀ (L : Mixed.{0}) (c : Cap.Operation), Cap.formula L c →
    ∀ (C : Cross.{0}) (R : RingData) (i j : ℤ)
      (x : CyclePoint X.left (n-i)) (y : CyclePoint X.left (n-j)),
    let A := Finsupp.single x (1 : ℤ)
    let B := Finsupp.single y (1 : ℤ)
    CyclesMeetProperly n A B →
    ∀ f z g t, FundamentalImage x f z → FundamentalImage y g t →
    ∃ h : Cap.Good (locus f g),
      ∃ w : H (Cap.out (locus f g)) (2*((n : ℤ)-(i+j))),
      HEq w (c _ h (2*n) _ (pull (back f g) _ u) (cross C _ _ _ _ z t)) ∧
      SupportedCycle f g (gradedCycleProduct n A B) w ∧
      ∀ (α : ClassMap X n (n-i)) (β : ClassMap X n (n-j)),
        RepresentsClass D _ α → RepresentsClass D _ β →
        Betti.push (intoX f g) _ w = D.atDegree _
          (cup R (full X) n i j (α (ofCycle X _ A)) (β (ofCycle X _ B)))

/-- The finite product of the component gradings, with a separate dimension
on each open and closed component. This includes the empty variety. -/
def componentProduct : Prop :=
  ∀ (X : Variety) [Smooth X.hom], projective X →
    ∃ (I : Type) (_ : Finite I) (B : ComponentPresentation X.hom I),
    let Y : I → Variety := fun t => Over.mk (B.inclusion t ≫ X.hom)
    letI (t : I) : AlgebraicGeometry.IsNoetherian (Y t).left := B.noetherian t
    ∃ (N : ∀ t, Model (Y t) (full (Y t))) (D : ∀ t, PD (N t) (B.dim t)),
      (∀ t x, (N t).incl x = x) ∧
      (∀ t (r : ℤ), ∃! a, RepresentsClass (D t) r a) ∧
      ∀ i j : ℤ,
        (∃ m : ∀ t, Multiplication (Y t) (B.dim t) i j, ∀ t, ChowLaw (m t)) ∧
        ∀ m : ∀ t, Multiplication (Y t) (B.dim t) i j, (∀ t, ChowLaw (m t)) →
        ∀ (R : RingData) (a : ∀ t, ClassMap (Y t) (B.dim t) (B.dim t-i))
          (b : ∀ t, ClassMap (Y t) (B.dim t) (B.dim t-j))
          (c : ∀ t, ClassMap (Y t) (B.dim t) (B.dim t-(i+j))),
        (∀ t, RepresentsClass (D t) _ (a t)) → (∀ t, RepresentsClass (D t) _ (b t)) →
        (∀ t, RepresentsClass (D t) _ (c t)) →
        ∀ (x : ∀ t, ChowQ (Y t).left (B.dim t-i)) (y : ∀ t, ChowQ (Y t).left (B.dim t-j)),
          (fun t => c t (m t (x t) (y t))) =
          (fun t => cup R (full (Y t)) (B.dim t) i j (a t (x t)) (b t (y t)))

def operations : Prop := descent ∧ proper ∧ Rational.projection
def comparison : Prop := operations ∧ supported ∧ Specs.GeoVolumeTwo.BettiLength.comparison.{0} ∧ product
end GeoVolumeTwo.Betti.Comparison
