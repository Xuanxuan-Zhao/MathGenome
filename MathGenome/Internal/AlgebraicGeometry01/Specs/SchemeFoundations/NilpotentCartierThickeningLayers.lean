import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FormalFunctions
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v w

namespace Specs.SchemeFoundations.NilpotentCartierThickeningLayers

open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open Specs.SchemeFoundations.FormalFunctions (globalBaseMap)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)

variable {W : Scheme.{u}}

abbrev thickening (J : W.IdealSheafData) (n : ℕ) : Scheme.{u} := (J ^ n).subscheme

abbrev thickeningι (J : W.IdealSheafData) (n : ℕ) : thickening J n ⟶ W :=
  (J ^ n).subschemeι

def thickeningTransition (J : W.IdealSheafData) {m n : ℕ} (h : m ≤ n) :
    thickening J m ⟶ thickening J n :=
  Scheme.IdealSheafData.inclusion (fun _ ↦ Ideal.pow_le_pow_right h : J ^ n ≤ J ^ m)

theorem thickeningTransition_comp_ι (J : W.IdealSheafData) {m n : ℕ} (h : m ≤ n) :
    thickeningTransition J h ≫ thickeningι J n = thickeningι J m :=
  Scheme.IdealSheafData.inclusion_subschemeι _

theorem thickeningTransition_preimage (J : W.IdealSheafData) {m n : ℕ} (h : m ≤ n)
    (U : W.Opens) :
    (thickeningTransition J h) ⁻¹ᵁ ((thickeningι J n) ⁻¹ᵁ U) =
      (thickeningι J m) ⁻¹ᵁ U :=
  congrArg (fun f : thickening J m ⟶ W ↦ f ⁻¹ᵁ U) (thickeningTransition_comp_ι J h)

abbrev firstInclusion (J : W.IdealSheafData) (n : ℕ) :
    thickening J 1 ⟶ thickening J (n + 1) :=
  thickeningTransition J (Nat.succ_le_succ (Nat.zero_le n))

abbrev thickeningLayerMap (J : W.IdealSheafData) (n : ℕ) :=
  SheafOfModules.unitToPushforwardObjUnit
    (thickeningTransition J (Nat.le_succ n)).toRingCatSheafHom

abbrev thickeningLayer (J : W.IdealSheafData) (n : ℕ) := kernel (thickeningLayerMap J n)

abbrev firstPush (J : W.IdealSheafData) (n : ℕ) (M : (thickening J 1).Modules) :=
  (Scheme.Modules.pushforward (firstInclusion J n)).obj M

abbrev LayerComparison (J : W.IdealSheafData) (n : ℕ) (M : (thickening J 1).Modules) :=
  firstPush J n M ≅ thickeningLayer J n

/-- Include the actual layer in the structure module on the larger thickening. -/
abbrev layerInclusion (J : W.IdealSheafData) (n : ℕ) :=
  kernel.ι (thickeningLayerMap J n)

set_option maxHeartbeats 1200000 in
/-- Transport a section on the first thickening to the open used by direct image. -/
def pushChartSection (J : W.IdealSheafData) (n : ℕ) (M : (thickening J 1).Modules)
    (U : W.Opens) (s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U)) :
    Γ(firstPush J n M, (thickeningι J (n + 1)) ⁻¹ᵁ U) :=
  cast (congrArg (fun A : AddCommGrpCat.{u} ↦ (A : Type u))
    (Scheme.Modules.pushforward_obj_obj (firstInclusion J n) M
      ((thickeningι J (n + 1)) ⁻¹ᵁ U)).symm)
    (M.presheaf.map (eqToHom (thickeningTransition_preimage J
      (Nat.succ_le_succ (Nat.zero_le n)) U)).op s)

set_option maxHeartbeats 1200000 in
def layerChartValue (J : W.IdealSheafData) {n : ℕ} {M : (thickening J 1).Modules}
    (e : LayerComparison J n M) (U : W.Opens)
    (s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U)) :
    Γ(thickening J (n + 1), (thickeningι J (n + 1)) ⁻¹ᵁ U) :=
  (e.hom ≫ layerInclusion J n).app _ (pushChartSection J n M U s)

set_option maxHeartbeats 1200000 in
def layerGlobalValue (J : W.IdealSheafData) {n : ℕ} {M : (thickening J 1).Modules}
    (e : LayerComparison J n M) (s : Γ(M, ⊤)) : Γ(thickening J (n + 1), ⊤) :=
  (e.hom ≫ layerInclusion J n).app ⊤
    (cast (congrArg (fun A : AddCommGrpCat.{u} ↦ (A : Type u))
      ((Scheme.Modules.pushforward_obj_obj (firstInclusion J n) M ⊤).trans
        (congrArg (fun V ↦ Γ(M, V)) (firstInclusion J n).preimage_top)).symm) s)

/-- The local section obtained by tensoring a list of sections of the same line. -/
def tensorList {X : Scheme.{u}} {L : X.Modules} {U : X.Opens} :
    (xs : List Γ(L, U)) → Γ(tensorPower L xs.length, U)
  | [] => (1 : Γ(X, U))
  | x :: xs => tensorSection _ _ U (tensorList xs) x

/-- The section of the tensor power obtained by repeating one section. -/
def tensorRepeat {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (s : Γ(L, U)) : (n : ℕ) → Γ(tensorPower L n, U)
  | 0 => (1 : Γ(X, U))
  | n + 1 => tensorSection _ _ U (tensorRepeat s n) s

/-- An identification with the conormal is normalized by the classes of the local equations. -/
def FrameSystem (J : W.IdealSheafData) (L : (thickening J 1).Modules)
    (e : LayerComparison J 1 L) : Prop :=
  ∀ (U : W.affineOpens) (r : Γ(W, U.val)), r ∈ nonZeroDivisors _ →
    J.ideal U = Ideal.span {r} →
    ∃ s : Γ(L, (thickeningι J 1) ⁻¹ᵁ U.val),
      IsIso (sectionMap s) ∧ layerChartValue J e U.val s = (thickeningι J 2).app U.val r

def conormalLineType : Prop :=
  ∀ {W : Scheme.{u}} [IsLocallyNoetherian W] (J : W.IdealSheafData), IsEffectiveCartier J →
    ∃ (L : (thickening J 1).Modules) (e : LayerComparison J 1 L),
      IsLineBundle L ∧ FrameSystem J L e

/-- A comparison is normalized if the chosen line frame goes to the same power of the equation. -/
def IsPowerComparison (J : W.IdealSheafData) {L : (thickening J 1).Modules}
    (e₁ : LayerComparison J 1 L) {n : ℕ}
    (e : LayerComparison J n (tensorPower L n)) : Prop :=
  ∀ (U : W.affineOpens) (r : Γ(W, U.val)) (_ : r ∈ nonZeroDivisors _)
    (_ : J.ideal U = Ideal.span {r}) (s : Γ(L, (thickeningι J 1) ⁻¹ᵁ U.val)),
    layerChartValue J e₁ U.val s = (thickeningι J 2).app U.val r →
    ∀ a : Γ(W, U.val),
      layerChartValue J e U.val ((thickeningι J 1).app U.val a •
        tensorRepeat s n) =
        (thickeningι J (n + 1)).app U.val (a * r ^ n)

def higherLayersType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData), IsEffectiveCartier J →
    ∀ (L : (thickening J 1).Modules) (_ : IsLineBundle L)
      (e₁ : LayerComparison J 1 L), FrameSystem J L e₁ →
    ∀ n : ℕ, 0 < n →
      ∃ e : LayerComparison J n (tensorPower L n), IsPowerComparison J e₁ e

/-- A product of lifts to the higher thickening represents the tensor of their conormal classes. -/
def liftProductType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData), IsEffectiveCartier J →
    ∀ {L : (thickening J 1).Modules} (e₁ : LayerComparison J 1 L), FrameSystem J L e₁ →
    ∀ (xs : List Γ(L, ⊤)) (h : 2 ≤ xs.length + 1)
      (e : LayerComparison J xs.length (tensorPower L xs.length)),
      IsPowerComparison J e₁ e →
      ∀ ys : List Γ(thickening J (xs.length + 1), ⊤),
        ys.map (thickeningTransition J h).appTop = xs.map (layerGlobalValue J e₁) →
        ys.prod = layerGlobalValue J e (tensorList xs)

/-- Multiplication of two arbitrary layer sections agrees with tensor multiplication.
Both section lifts are evaluated on the one actual common higher thickening. -/
def layerProductType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData), IsEffectiveCartier J →
    ∀ {L : (thickening J 1).Modules} (e₁ : LayerComparison J 1 L), FrameSystem J L e₁ →
    ∀ (a b : ℕ), 0 < a → 0 < b →
    ∀ (ea : LayerComparison J a (tensorPower L a))
      (eb : LayerComparison J b (tensorPower L b))
      (eab : LayerComparison J (a + b) (tensorPower L (a + b))),
      IsPowerComparison J e₁ ea → IsPowerComparison J e₁ eb → IsPowerComparison J e₁ eab →
      ∃ m : tensor (tensorPower L a) (tensorPower L b) ≅ tensorPower L (a + b),
        (∀ (V : (thickening J 1).Opens) (s : Γ(L, V)),
          m.hom.app V (tensorSection _ _ V (tensorRepeat s a) (tensorRepeat s b)) =
            tensorRepeat s (a + b)) ∧
        ∀ (s : Γ(tensorPower L a, ⊤)) (t : Γ(tensorPower L b, ⊤))
          (x y : Γ(thickening J (a + b + 1), ⊤)),
          (thickeningTransition J (Nat.succ_le_succ (Nat.le_add_right a b))).appTop x =
            layerGlobalValue J ea s →
          (thickeningTransition J (Nat.succ_le_succ (Nat.le_add_left b a))).appTop y =
            layerGlobalValue J eb t →
          x * y = layerGlobalValue J eab (m.hom.app ⊤ (tensorSection _ _ ⊤ s t))

/-- The entire degree-zero layer is the structure module of the first thickening. -/
def degreeZeroLayerType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData),
    ∃ e : LayerComparison J 0 (unit (thickening J 1)),
      ∀ x : Γ(thickening J 1, ⊤), layerGlobalValue J e x = x

/-- The degree-zero class of a constant is its value on the first thickening,
with the field action coming from the structure morphism. -/
def degreeZeroType : Prop :=
  ∀ {k : Type u} [Field k] {W : Scheme.{u}} (J : W.IdealSheafData)
    (p : W ⟶ Spec (.of k)) (n : ℕ) (a : k),
    (firstInclusion J n).appTop
      (globalBaseMap (thickeningι J (n + 1) ≫ p) a) =
      globalBaseMap (thickeningι J 1 ≫ p) a

attribute [local instance] HasDerivedCategory.standard

def surjectiveOfPowerH1Type : Prop :=
  ∀ {k : Type u} [Field k] {W : Scheme.{u}} [IsLocallyNoetherian W] (J : W.IdealSheafData)
    (p : W ⟶ Spec (.of k)) {L : (thickening J 1).Modules},
    IsLineBundle L → ∀ (n : ℕ),
      LayerComparison J n (tensorPower L n) →
      IsZero ((baseCohomologyValue (thickeningι J 1 ≫ p) ⊤ 1).obj (tensorPower L n)) →
      Function.Surjective (thickeningTransition J (Nat.le_succ n)).appTop

open MvPolynomial

def thickeningAffineRingEquiv {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ) :
    (Γ(W, U.val) ⧸ (J.ideal U) ^ n) ≃+* Γ(thickening J n, (thickeningι J n) ⁻¹ᵁ U.val) :=
  (Ideal.quotEquivOfEq (Scheme.IdealSheafData.ker_subschemeι_app (J ^ n) U).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (Scheme.IdealSheafData.subschemeι_app_surjective (J ^ n) U))

abbrev principalIdeal {R : Type u} [CommRing R] (r : R) : Ideal R := Ideal.span {r}

abbrev principalPowerTransition {R : Type u} [CommRing R] (r : R) (n : ℕ) :=
  (Ideal.Quotient.factorₐ R
    (Ideal.pow_le_pow_right (I := principalIdeal r) (Nat.le_succ n))).toLinearMap

def principalPowerKernelType : Prop :=
  ∀ {R : Type u} [CommRing R] (r : R) (hr : r ∈ nonZeroDivisors R) (n : ℕ),
    ∃ e : (R ⧸ principalIdeal r) ≃ₗ[R] (principalPowerTransition r n).ker,
      ∀ a : R, (e (Ideal.Quotient.mk (principalIdeal r) a)).val =
        Ideal.Quotient.mk (principalIdeal r ^ (n + 1)) (a * r ^ n)

def thickeningAffineRingEquiv_mkType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ) (r : Γ(W, U.val)),
    thickeningAffineRingEquiv J U n (Ideal.Quotient.mk _ r) = (thickeningι J n).app U.val r

def thickeningAffineRingEquiv_transitionType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) {m n : ℕ} (h : m ≤ n) (x : Γ(W, U.val) ⧸ (J.ideal U) ^ n),
    (thickeningTransition J h).appLE ((thickeningι J n) ⁻¹ᵁ U.val)
      ((thickeningι J m) ⁻¹ᵁ U.val) (thickeningTransition_preimage J h U.val).ge
      (thickeningAffineRingEquiv J U n x) =
      thickeningAffineRingEquiv J U m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x)

def thickeningAffineRingEquiv_restrictType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData)
    {U V : W.affineOpens} (h : V ≤ U) (n : ℕ) (x : Γ(W, U.val) ⧸ (J.ideal U) ^ n),
    ((thickening J n).presheaf.map
      (homOfLE ((thickeningι J n).preimage_mono h)).op)
        (thickeningAffineRingEquiv J U n x) =
      thickeningAffineRingEquiv J V n
        (Ideal.quotientMap ((J.ideal V) ^ n)
          (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
          (show (J.ideal U) ^ n ≤ _ from (J ^ n).ideal_le_comap_ideal h) x)

def thickeningTransition_idealOnAffineType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData)
    {m n : ℕ} (hmn : m ≤ n) (U : W.affineOpens),
    let i := thickeningι J n
    let V : (thickening J n).affineOpens := ⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩
    ((thickeningTransition J hmn).ker.ideal V) =
      ((J ^ m).ideal U).map (i.app U.val).hom

def generatesModuloSquare_of_generatesOnSecondType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData)
    (D : Ideal Γ(W, ⊤))
    (h : (thickeningTransition J (by decide : 1 ≤ 2)).ker =
      Scheme.IdealSheafData.ofIdealTop (D.map (thickeningι J 2).appTop.hom)),
    J ≤ Scheme.IdealSheafData.ofIdealTop D ⊔ J ^ 2

def thickeningTransition_isClosedImmersionType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData)
    {m n : ℕ} (h : m ≤ n), IsClosedImmersion (thickeningTransition J h)

def surjective_globalSections_of_isZero_kernelH1Type : Prop :=
  ∀
    {A : CommRingCat.{u}} {W : Scheme.{u}} (p : W ⟶ Spec A)
    {M N : W.Modules} (f : M ⟶ N) [Epi f]
    (h : IsZero ((baseCohomologyValue p ⊤ 1).obj (kernel f))),
    Function.Surjective (f.app ⊤)

def surjective_thickeningTransition_of_isZero_layerH1Type : Prop :=
  ∀
    {A : CommRingCat.{u}} {W : Scheme.{u}} (p : W ⟶ Spec A)
    (J : W.IdealSheafData) (n : ℕ)
    (h : IsZero ((baseCohomologyValue (thickeningι J (n + 1) ≫ p) ⊤ 1).obj
      (thickeningLayer J n))),
    Function.Surjective (thickeningTransition J (Nat.le_succ n)).appTop

def thickeningLayer_affineFrameType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hJ : J.ideal U = Ideal.span {r}),
    let V := (thickeningι J (n + 1)) ⁻¹ᵁ U.val
    ∃ e : (Γ(W, U.val) ⧸ Ideal.span {r}) ≃ Γ(thickeningLayer J n, V),
      ∀ a : Γ(W, U.val),
        Scheme.Modules.Hom.app (kernel.ι (thickeningLayerMap J n)) V (e (Ideal.Quotient.mk _ a)) =
          (thickeningι J (n + 1)).app U.val (a * r ^ n)

def eval₂_mul_variables_of_isHomogeneousType : Prop :=
  ∀
    {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : σ → S) (r : S)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n),
    P.eval₂ f (fun i ↦ r * x i) = r ^ n * P.eval₂ f x

/-- On every affine Cartier chart, homogeneous evaluation in arbitrary lifts
has the coefficient obtained by evaluating on the first-layer coordinates. -/
def affineLiftEvalType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData) (U : W.affineOpens)
    (n : ℕ) (h : 2 ≤ n + 1)
    (r : Γ(W, U.val)) (_hr : r ∈ nonZeroDivisors _)
    (_hJ : J.ideal U = Ideal.span {r}) {σ k : Type*} [CommSemiring k]
    (f : k →+* Γ(W, U.val)) (a : σ → Γ(W, U.val))
    (x : σ → Γ(thickening J (n + 1), (thickeningι J (n + 1)) ⁻¹ᵁ U.val)),
    (∀ j, (thickeningTransition J h).appLE ((thickeningι J (n + 1)) ⁻¹ᵁ U.val)
      ((thickeningι J 2) ⁻¹ᵁ U.val) (thickeningTransition_preimage J h U.val).ge (x j) =
      (thickeningι J 2).app U.val (r * a j)) →
    ∀ {P : MvPolynomial σ k}, P.IsHomogeneous n →
      P.eval₂ (((thickeningι J (n + 1)).app U.val).hom.comp f) x =
        (thickeningι J (n + 1)).app U.val (P.eval₂ f a * r ^ n)

/-- A choice of the normalized affine kernel frames simultaneously for all charts. -/
def AffineLayerFrames {W : Scheme.{u}} (J : W.IdealSheafData) :=
  ∀ (U : W.affineOpens) (n : ℕ) (r : Γ(W, U.val)), r ∈ nonZeroDivisors _ →
    J.ideal U = Ideal.span {r} →
    (Γ(W, U.val) ⧸ Ideal.span {r}) ≃
      Γ(thickeningLayer J n, (thickeningι J (n + 1)) ⁻¹ᵁ U.val)

/-- The affine frames have the specified representatives and restriction by the
power of the ratio of the local equations. -/
def affineFramesType : Prop :=
  ∀ {W : Scheme.{u}} (J : W.IdealSheafData),
    ∃ F : AffineLayerFrames J,
      (∀ (U : W.affineOpens) (n : ℕ) (r : Γ(W, U.val))
          (hr : r ∈ nonZeroDivisors _) (hJ : J.ideal U = Ideal.span {r}) (a : Γ(W, U.val)),
         Scheme.Modules.Hom.app (layerInclusion J n) ((thickeningι J (n + 1)) ⁻¹ᵁ U.val)
          (F U n r hr hJ (Ideal.Quotient.mk _ a)) =
          (thickeningι J (n + 1)).app U.val (a * r ^ n)) ∧
      (∀ {U V : W.affineOpens} (h : V ≤ U) (n : ℕ)
          {r : Γ(W, U.val)} {s : Γ(W, V.val)}
          (hr : r ∈ nonZeroDivisors _) (hs : s ∈ nonZeroDivisors _)
          (hU : J.ideal U = Ideal.span {r}) (hV : J.ideal V = Ideal.span {s})
          (c : Γ(W, V.val)) (a : Γ(W, U.val)),
        let ρ := (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
        ρ r = c * s →
          (thickeningLayer J n).val.map
            (homOfLE ((thickeningι J (n + 1)).preimage_mono h)).op
            (F U n r hr hU (Ideal.Quotient.mk _ a)) =
          F V n s hs hV (Ideal.Quotient.mk _ (ρ a * c ^ n)))

end Specs.SchemeFoundations.NilpotentCartierThickeningLayers
