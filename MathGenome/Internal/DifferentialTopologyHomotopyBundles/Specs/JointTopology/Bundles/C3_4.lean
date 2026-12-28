import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTorusLines
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

noncomputable section
open CategoryTheory P202Specs.CupProduct
namespace JointTopology.OrientedTorus
open ProjectiveFormula SphereRank Characteristic OddRing ProjectiveProducts BundleOrientationSpec EulerSpec
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev BT (m : ℕ) := Fin m → Line ℂ
abbrev factor (L : VBundle ℂ (Line ℂ)) {m : ℕ} (i : Fin m) :=
  L.pullback (ProjectiveProducts.proj (infinite ℂ) i).hom

/-- The block map classifies the realification of the sum of the coordinate
lines, with the complex orientation, i.e. consecutive pairs (v,iv). -/
structure Block {m : ℕ} {Y : Type} [TopologicalSpace Y] (U : Plane Y)
    (L : VBundle ℂ (Line ℂ)) (f : C(BT m,Y)) where
  W : VBundle ℂ (BT m)
  rank : W.rank = m
  split : LineSplitting W (fun i => factor L (Fin.cast rank i))
  realRank : W.underlyingReal.rank = 2 * W.rank
  eqRank : W.underlyingReal.rank = U.V.rank
  a : ∀ x, W.underlyingReal.E x ≃L[ℝ] U.V.E (f x)
  cont : Continuous (fun p : W.underlyingReal.Total => (⟨f p.1,a p.1 p.2⟩ : U.V.Total))
  positive : ∀ x b, ComplexFrame W realRank x b →
    ∀ z, LinearSignSpec.Oriented ℤ b 1 z →
      ThomClassSpec.homologyMap W.underlyingReal U.V f a eqRank x z = generator U (f x)

abbrev Pol (K : Type) [CommRing K] (m : ℕ) := MvPolynomial (Fin m) K
def sigma (K : Type) [CommRing K] (m i : ℕ) : Pol K m :=
  MvPolynomial.expand 2 (MvPolynomial.esymm (Fin m) K i)
def volume (K : Type) [CommRing K] (m : ℕ) : Pol K m :=
  ∏ i : Fin m, MvPolynomial.X i

def coordinatesType : Prop :=
  ∀ {K : Type} [CommRing K] (μ : NaturalCohomologyRing.{0,0} ℤ)
    (ν : NaturalCohomologyRing.{0,0} K) (m : ℕ)
    (L : VBundle ℂ (Line ℂ)), Bundles.LineClass.Taut L → L.rank = 1 →
    letI := (ν.ring (TopCat.of (BT m))).gradedRing
    letI := (ν.ring (TopCat.of (BT m))).algebra
    ∃ D : Pol K m ≃ₐ[K] HStar K (TopCat.of (BT m)), ∀ i : Fin m,
      (∃ h, Bundles.LineEuler.ComplexEuler (factor L i) h (chern μ (factor L i) 1)) ∧
      ∃ x : H K (TopCat.of (BT m)) 2, DirectSum.of _ _ x = D (MvPolynomial.X i) ∧
        ∀ g, Rep (chern μ (factor L i) 1) g → Rep x (fun s => (g s : K))

def restrictionType : Prop :=
  ∀ {K : Type} [CommRing K], IsUnit (2 : K) →
  ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} K)
    (m : ℕ), 0 < m →
  ∀ {Y P : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace P]
    [ContractibleSpace P] (U : Plane Y) (_ : Model U (2*m) P)
    (A : Complexification U.V) (L : VBundle ℂ (Line ℂ)),
    Bundles.LineClass.Taut L → L.rank = 1 →
    ∀ (f : C(BT m,Y)), Block U L f →
    letI := (ν.ring (TopCat.of (BT m))).gradedRing
    letI := (ν.ring (TopCat.of (BT m))).algebra
    let r := ν.pullback (TopCat.ofHom f)
    Function.Injective r ∧
    ∃ D : Pol K m ≃ₐ[K] HStar K (TopCat.of (BT m)),
      (∀ i : Fin m, ∃ x : H K (TopCat.of (BT m)) 2, DirectSum.of _ _ x = D (MvPolynomial.X i) ∧
        ∀ g, Rep (chern μ (factor L i) 1) g → Rep x (fun s => (g s : K))) ∧
      (∀ i : ℕ, ∃ p, IsP μ A i p ∧ r p = D (sigma K m i)) ∧
      ∃ e, IsEuler U e ∧ r e = D (volume K m)

def trivialType : Prop :=
  ∀ {K : Type} [CommRing K] (μ : NaturalCohomologyRing.{0,0} ℤ)
    (ν : NaturalCohomologyRing.{0,0} K) (V : VBundle ℝ (BT 0)) (h : V.rank = 0)
    (A : Complexification V),
    letI := (ν.ring (TopCat.of (BT 0))).gradedRing
    letI := (ν.ring (TopCat.of (BT 0))).algebra
    let r := ν.pullback (𝟙 (TopCat.of (BT 0)))
    Function.Injective r ∧
    ∃ D : Pol K 0 ≃ₐ[K] HStar K (TopCat.of (BT 0)),
      (∀ i : ℕ, ∃ p, IsP μ A i p ∧ r p = D (sigma K 0 i)) ∧
      ∃ a : ThomSpec.cycles K (base (BT 0)) (constLine K (BT 0)) 0,
        Submodule.Quotient.mk a = signedEuler V K h (Iso.refl _) ∧
        ∃ e : H K (TopCat.of (BT 0)) 0, Rep e a.val.val ∧
          r (DirectSum.of _ _ e) = D (volume K 0)
end JointTopology.OrientedTorus
