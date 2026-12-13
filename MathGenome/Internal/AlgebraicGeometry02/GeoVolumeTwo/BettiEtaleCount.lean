import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiEtaleCount
import Mathlib.RingTheory.TotallySplit
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Analytification
open scoped TensorProduct
namespace GeoVolumeTwo.BettiEtaleCount

private theorem countAlg (R A K : Type) [CommRing R] [CommRing A] [Field K]
    [IsSepClosed K] [Algebra R A] [Algebra R K] [Module.Finite R A]
    [Module.Flat R A] [Algebra.Etale R A] {n : ℕ}
    (h : ∀ a : PrimeSpectrum R, Module.rankAtStalk A a = n) :
    Nonempty ((A →ₐ[R] K) ≃ Fin n) := by
  classical
  let B := K ⊗[R] A
  have : IsArtinianRing B := isArtinian_of_tower K inferInstance
  let := Fintype.ofFinite (PrimeSpectrum B)
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed K B
  have hn : Module.finrank K B = n := by
    have hr := (Module.rankAtStalk_baseChange (R := R) (M := A)
      (⊥ : PrimeSpectrum K)).trans (h _)
    rw [Module.rankAtStalk_eq_finrank_of_free] at hr
    simpa using hr
  have hc : Fintype.card (PrimeSpectrum B) = n := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi] at hn
    exact hn
  exact ⟨(AlgHom.liftEquiv R K A K).trans
    ((Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum K B).trans (Fintype.equivFinOfCardEq hc))⟩

variable {V U : Variety}

private def fibreLifts (p : V ⟶ U) (y : origin ⟶ U) :
    (Analytification.push p ⁻¹' {(y : Points U)}) ≃
      {f : base ⟶ V.left // f ≫ p.left = y.left} where
  toFun x := ⟨(x.val : origin ⟶ V).left,
    congrArg (fun z : origin ⟶ U => z.left) (show Analytification.push p x.val = y from x.property)⟩
  invFun f := ⟨Over.homMk f.val (by
    rw [← Over.w p, ← Category.assoc, f.property, Over.w]),
    Over.OverMorphism.ext f.property⟩
  left_inv x := Subtype.ext (Over.OverMorphism.ext rfl)
  right_inv f := Subtype.ext rfl

private def affineLifts {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (p : X ⟶ Y) (y : base ⟶ Y) :
    {f : base ⟶ X // f ≫ p = y} ≃
    {f : base ⟶ Spec Γ(X,⊤) // f ≫ Spec.map p.appTop = y ≫ Y.isoSpec.hom} where
  toFun f := ⟨f.val ≫ X.isoSpec.hom, by
    rw [Category.assoc, Scheme.isoSpec_hom_naturality, ← Category.assoc, f.property]⟩
  invFun f := ⟨f.val ≫ X.isoSpec.inv, by
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc, f.property,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  left_inv f := Subtype.ext (by simp)
  right_inv f := Subtype.ext (by simp)

theorem count : Specs.GeoVolumeTwo.BettiEtaleCount.count := by
  intro V U p n _ _ hu hf he hr y
  have hv := isAffine_of_isAffineHom p.left
  let := p.left.appTop.hom.toAlgebra
  have hfin : Module.Finite Γ(U.left,⊤) Γ(V.left,⊤) := p.left.finite_appTop
  have het : Algebra.Etale Γ(U.left,⊤) Γ(V.left,⊤) :=
    HasRingHomProperty.appTop @Etale p.left he
  have hfl : Module.Flat Γ(U.left,⊤) Γ(V.left,⊤) :=
    HasRingHomProperty.appTop @Flat p.left inferInstance
  let g := (y : origin ⟶ U).left ≫ U.left.isoSpec.hom
  let := (Spec.preimage g).hom.toAlgebra
  obtain ⟨e⟩ := countAlg Γ(U.left,⊤) Γ(V.left,⊤) ℂ hr
  refine ⟨(fibreLifts p y).trans ((affineLifts p.left (y : origin ⟶ U).left).trans
    (Equiv.trans ?_ (Spec.homEquivAlgHom.trans e)))⟩
  change {f : base ⟶ Spec Γ(V.left,⊤) // f ≫ Spec.map p.left.appTop = g} ≃
    {f : base ⟶ Spec Γ(V.left,⊤) // f ≫ Spec.map p.left.appTop = Spec.map (Spec.preimage g)}
  rw [Spec.map_preimage]

end GeoVolumeTwo.BettiEtaleCount
