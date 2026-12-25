import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Torsion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Simple

noncomputable section

open AlgebraicGeometry
open scoped WeierstrassCurve.Affine

universe u

namespace JointGeometry.ShortWeierstrass.PrimeTorsion

open Specs.JointGeometry.ShortWeierstrass
open Specs.JointGeometry.ShortWeierstrass.PrimeTorsion
open Specs.JointGeometry.ShortWeierstrass.Cubic (originValue)
open Specs.JointGeometry.ShortWeierstrass.Differential (NonzeroDifferentialAt)

attribute [local instance] Classical.decEq
set_option linter.style.haveILetI false

private def pointCongr {K : Type u} [Field K] {W W' : WeierstrassCurve.Affine K}
    (h : W = W') : W.Point ≃+ W'.Point := by
  subst W'
  exact AddEquiv.refl _

private def geometricPointEquiv {k : Type u} [Field k] (E : Data k) :
    Point E (AlgebraicClosure k) ≃+ Point (geometricCurve E) (AlgebraicClosure k) :=
  pointCongr (by
    change (weierstrass E.A E.B).map (algebraMap k (AlgebraicClosure k)) =
      (weierstrass (geometricCurve E).A (geometricCurve E).B).map
        (algebraMap (AlgebraicClosure k) (AlgebraicClosure k))
    rw [Algebra.algebraMap_self, WeierstrassCurve.map_id]
    ext <;> simp [Specs.JointGeometry.ShortWeierstrass.weierstrass, geometricCurve])

private def torsionKernelEquiv {k : Type u} [Field k] (E : Data k) (ℓ : ℕ)
    (f : Endomorphism (geometricCurve E))
    (hf : ∀ P : Point (geometricCurve E) (AlgebraicClosure k),
      f.mapPoint (AlgebraicClosure k) P = ℓ • P) :
    (torsion E ℓ) ≃
      {P : Point (geometricCurve E) (AlgebraicClosure k) //
        f.mapPoint (AlgebraicClosure k) P = 0} :=
  (geometricPointEquiv E).toEquiv.subtypeEquiv fun P => by
    change ℓ • P = 0 ↔ f.mapPoint (AlgebraicClosure k) (geometricPointEquiv E P) = 0
    rw [hf, ← map_nsmul, ← map_zero (geometricPointEquiv E),
      (geometricPointEquiv E).injective.eq_iff]

set_option backward.isDefEq.respectTransparency false in
theorem primeToCharacteristicTorsion : PrimeToCharacteristicTorsion.{u} := by
  intro k _ _ hp E ℓ hℓ hne
  let K := AlgebraicClosure k
  let C := geometricCurve E
  change _ ∧ _
  have hchar : ringChar k = ringChar K := Algebra.ringChar_eq k K
  have hpK : 3 < ringChar K := hchar ▸ hp
  obtain ⟨hI, G, _, _, hsmul, _, _, _, _, _, hdegree⟩ := DegreeForm.degreeForm hpK C
  letI := hI
  letI := G
  let f : Endomorphism C := (ℓ : ℤ) •
    Specs.JointGeometry.ShortWeierstrass.CurveDegree.idEndomorphism C
  have hf (L : Type u) [Field L] [Algebra K L] (P : Point C L) :
      f.mapPoint L P = (ℓ : ℤ) • P := hsmul _ _ L P
  have hfn (L : Type u) [Field L] [Algebra K L] (P : Point C L) :
      f.mapPoint L P = ℓ • P := (hf L P).trans (natCast_zsmul P ℓ)
  have hd : degree f = ℓ ^ 2 := by
    have hdInt : (degree f : ℤ) = (ℓ : ℤ) ^ 2 := hdegree (ℓ : ℤ)
    exact_mod_cast hdInt
  have hℓK : (ℓ : K) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime K hℓ (hchar ▸ hne.symm)
  obtain ⟨a, ⟨ha, ha1⟩, _⟩ := Differential.originTangentCoordinates C (1 : K)
  have hdf : NonzeroDifferentialAt f.hom (originValue C) := by
    apply (Differential.originDifferentialCriterion C f).2
    refine ⟨a, ha, ?_⟩
    rw [Differential.integerDifferential hpK C (ℓ : ℤ) f hf a ha, ha1,
      natCast_zsmul, nsmul_eq_mul, mul_one]
    exact hℓK
  obtain ⟨hn, hs⟩ := Differential.simpleFibres hpK C f hdf
  obtain ⟨hfinite, _, _, _⟩ :=
    CurveDegree.finiteLocallyFreeRank C f.hom f.over_base hn
  obtain ⟨hkfinite, hkcard⟩ := Differential.kernelCard hpK C f hdf
  let e := torsionKernelEquiv E ℓ f (hfn K)
  have hfin : Finite (torsion E ℓ) := Finite.of_injective e e.injective
  have hcard : Nat.card (torsion E ℓ) = ℓ ^ 2 :=
    (Nat.card_congr e).trans (hkcard.trans hd)
  refine ⟨⟨hI, f, hfn, hdf, hn, hfinite, hd, hs⟩, hfin, hcard, ?_⟩
  letI : Module (ZMod ℓ) (torsion E ℓ) := torsionModule E ℓ
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  letI : Finite (torsion E ℓ) := hfin
  letI : Module.Finite (ZMod ℓ) (torsion E ℓ) := Module.Finite.of_finite
  have hdim : Module.finrank (ZMod ℓ) (torsion E ℓ) = 2 := by
    have hpow : Nat.card (torsion E ℓ) =
        Nat.card (ZMod ℓ) ^ Module.finrank (ZMod ℓ) (torsion E ℓ) :=
      @Module.natCard_eq_pow_finrank (ZMod ℓ) (torsion E ℓ)
        (inferInstance : DivisionRing (ZMod ℓ)) inferInstance (torsionModule E ℓ) inferInstance
    rw [Nat.card_zmod, hcard] at hpow
    exact Nat.pow_right_injective hℓ.two_le hpow.symm
  exact ⟨hdim, FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simpa using hdim)⟩

end JointGeometry.ShortWeierstrass.PrimeTorsion
