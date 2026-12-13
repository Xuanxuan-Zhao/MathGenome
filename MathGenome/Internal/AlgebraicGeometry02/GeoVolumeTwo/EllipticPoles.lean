import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Jacobson.Radical
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.MvPolynomial.Equiv
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticPoles
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EllipticSpread
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveRR
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DivFamilies
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PoleFiltrationBases
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PoleBasisChange
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PoleFibreEmbedding

/-!
# Pole sections on a pointed genus-one family

For the origin of a smooth separated relative curve we prove the Cartier
condition directly in étale coordinates, also after arbitrary base change.
For a proper genus-one family we compute the pole line on geometric fibres,
descend to a Noetherian stage for the perfect cohomology model, and transfer
the comparison isomorphisms back to the given family.

The last part constructs normalized lifts in orders two and three. The
restriction sequence identifies the successive kernels in the pole filtration.
The resulting bases give the relative closed immersion by the complete
degree-three system on every geometric fibre.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Elliptic
open Specs.GeoVolumeTwo.LineMaps (RegularSection Defines)
open SchemeFoundations.LineBundleSpecs (unit tensorPower IsLineBundle)
universe u
noncomputable section
namespace GeoVolumeTwo.EllipticPoles
set_option backward.isDefEq.respectTransparency false

lemma closedSection {B X : Scheme.{u}} (p : X ⟶ B) [IsSeparated p]
    (o : B ⟶ X) (h : o ≫ p = 𝟙 _) : IsClosedImmersion o := by
  have : IsClosedImmersion (o ≫ p) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp o p

theorem geometric : Specs.GeoVolumeTwo.EllipticPoles.geometric.{u} := by
  intro B _ F K _ _ g
  let p := structureMap (Over.mk F.π) g
  have := F.proper
  have := F.smooth
  have : IsProper p := inferInstanceAs (IsProper (pullback.snd F.π g))
  have : SmoothOfRelativeDimension 1 p :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd F.π g))
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : ConnectedSpace ((baseChange g).obj (Over.mk F.π)).left := (F.geometric K g).1
  obtain ⟨hi,hd⟩ := EllipticSpread.integralDim p
  obtain ⟨_,_,_,n,j,hj⟩ := CurveModel.smoothConnected p hd
  exact ⟨hi,hd,n,j.left,hj,Over.w j⟩

variable {B X T : Scheme.{u}}

lemma pullIdeal {Y : Scheme.{u}} {o : B ⟶ X} [IsClosedImmersion o]
    {g : T ⟶ B} {j : T ⟶ Y} {f : Y ⟶ X} (sq : IsPullback g j o f) :
    o.ker.comap f = j.ker := by
  have im : IsPullback o o.toImage (𝟙 X) o.imageι :=
    .of_vert_isIso ⟨by simp⟩
  have sq' := sq.flip.paste_vert im
  rw [Category.comp_id] at sq'
  change (pullback.fst f o.imageι).ker = j.ker
  rw [← sq'.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

lemma sectionIdeal (p : X ⟶ B) [IsSeparated p] (o : B ⟶ X)
    (h : o ≫ p = 𝟙 _) (g : T ⟶ B) :
    o.ker.comap (pullback.fst p g) =
      (pullback.lift (g ≫ o) (𝟙 T) (by simp [h]) : T ⟶ pullback p g).ker := by
  have := closedSection p o h
  let j : T ⟶ pullback p g := pullback.lift (g ≫ o) (𝟙 T) (by simp [h])
  have big : IsPullback g (j ≫ pullback.snd p g) (o ≫ p) g := by
    rw [h, show j ≫ pullback.snd p g = 𝟙 T from pullback.lift_snd _ _ _]
    exact .of_vert_isIso ⟨by simp⟩
  have sq : IsPullback g j o (pullback.fst p g) :=
    big.of_bot (by simp [j]) (IsPullback.of_hasPullback p g)
  exact pullIdeal sq

/-- Universality reduces to the absolute assertion for sections of smooth
separated curves, since both properties survive arbitrary base change. -/
lemma cartierOfSections
    (H : ∀ {S Y : Scheme.{u}} (q : Y ⟶ S) [IsSeparated q]
      [SmoothOfRelativeDimension 1 q] (s : S ⟶ Y), s ≫ q = 𝟙 S →
      IsEffectiveCartier s.ker) : Specs.GeoVolumeTwo.EllipticPoles.cartier.{u} := by
  intro B _ F
  have := F.proper
  have := F.smooth
  refine ⟨closedSection F.π _ F.section_eq, H F.π _ F.section_eq, ?_⟩
  intro T g
  rw [sectionIdeal F.π _ F.section_eq]
  exact H (pullback.snd F.π g) _ (pullback.lift_snd _ _ _)

open private SchemeFoundations.CurveRiemannRoch.scalarGlobalSections
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveRiemannRoch

variable {k : Type u} [Field k]
variable (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]

lemma degreePower (hc : IsIntegralCurve p) (L : LineBundle X) (m : ℕ)
    (hm : IsLineBundle (tensorPower L.val m)) :
    lineBundleDegree p ⟨_,hm⟩ = (m : ℤ) * lineBundleDegree p L := by
  induction m with
  | zero =>
    simp [lineBundleDegree, Specs.SchemeFoundations.VeryAmpleDegreeOnCurves.lineBundleDegree,
      tensorPower]
  | succ m ih =>
    have h : IsLineBundle (tensorPower L.val m) :=
      LineMaps.operations.2.2.2.1 _ _ L.property (.ofNat m)
    exact (CurveDegree.additive p hc ⟨_,h⟩ L hm).trans (by rw [ih h]; push_cast; ring)

variable [IsAlgClosed k]

lemma originDegree (hc : IsIntegralCurve p) (o : Spec (.of k) ⟶ X)
    (ho : o ≫ p = 𝟙 _) (h : IsEffectiveCartier o.ker)
    (s : RegularSection X) (hs : Defines s ⟨_,h⟩) (hl : IsLineBundle (dual s.M.val)) :
    lineBundleDegree p ⟨_,hl⟩ = 1 := by
  have := closedSection p o ho
  have : IsIntegral o.image := IsIntegral.of_isIso o.toImage
  let q := o.imageι ≫ p
  have : IsProper q := by unfold q; infer_instance
  obtain ⟨e,_⟩ := SchemeFoundations.CurveRiemannRoch.scalarGlobalSections q
  exact (CurveDegree.sectionLength p hc s ⟨_,h⟩ hs hl).2.trans
    (by exact_mod_cast (e.finrank_eq.symm.trans (CommSemiring.finrank_self k)))

omit [IsProper p] in
lemma poleCohomology [IsIntegral X] [Smooth p] (hp : ClassicallyProjective p)
    (hd : topologicalKrullDim X = 1) (hg : genus p = 1)
    (L : LineBundle X) (m : ℕ) (hm : 1 ≤ m) (hl : lineBundleDegree p L = m) :
    cohomologyDimension p L.val 0 = m ∧ Subsingleton ((baseCohomology p ⊤ 1).obj L.val) := by
  have hz := CurveRR.vanishing p hp hd L (by rw [hg,hl]; omega)
  have h1 : cohomologyDimension p L.val 1 = 0 := Module.finrank_zero_of_subsingleton
  have hrr := CurveRR.riemannRoch p hp hd L
  rw [h1,hg,hl] at hrr
  exact ⟨by omega,hz⟩

end GeoVolumeTwo.EllipticPoles

open scoped Pointwise
open MvPolynomial
namespace GeoVolumeTwo.EllipticPoles
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
lemma principalNearSection [Algebra.FinitePresentation R S]
    (f : S →ₐ[R] R) (g : MvPolynomial (Fin 1) R →+* S)
    (hg : g.comp C = algebraMap R S) (he : g.Etale) :
    let I := RingHom.ker f.toRingHom
    let t := g (X 0) - algebraMap R S (f (g (X 0)))
    t ∈ I ∧ ∃ r : S, r - 1 ∈ I ∧ r • I ≤ Ideal.span {t} := by
  let I := RingHom.ker f.toRingHom
  let t := g (X 0) - algebraMap R S (f (g (X 0)))
  have ht : t ∈ I := by simp [t,I]
  refine ⟨ht,?_⟩
  have hf : I.FG := Algebra.FinitePresentation.ker_fG_of_surjective f
    (fun x => ⟨algebraMap R S x, f.commutes x⟩)
  apply Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hf le_rfl
  let J := Ideal.span {t} ⊔ I ^ 2
  let q := Ideal.Quotient.mk J
  have hj : J ≤ I := sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))
    (Ideal.pow_le_self (by decide))
  let π := Ideal.Quotient.lift J f.toRingHom (fun _ h => hj h)
  have hn : IsNilpotent (RingHom.ker π) := by
    refine ⟨2,?_⟩
    rw [show RingHom.ker π = I.map q from Ideal.ker_quotient_lift _ _, ← Ideal.map_pow]
    change Ideal.map (Ideal.Quotient.mk J) (I ^ 2) = ⊥
    rw [
      Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_right
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin 1) R) S := he
  let a := (algebraMap R S).comp f.toRingHom
  have ha : (q.comp a).comp g = q.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change q (algebraMap R S (f ((g.comp C) x))) = q ((g.comp C) x)
      rw [hg, f.commutes]; rfl
    · intro i
      rw [Subsingleton.elim i 0]
      apply Eq.symm
      exact Ideal.Quotient.eq.mpr (show t ∈ J from (show Ideal.span {t} ≤ J from le_sup_left) (Ideal.subset_span (Set.mem_singleton t)))
  let b : S →ₐ[MvPolynomial (Fin 1) R] S ⧸ J :=
    { q.comp a with commutes' := fun x => DFunLike.congr_fun ha x }
  have eq := Algebra.FormallyUnramified.ext' π hn (Ideal.Quotient.mkₐ _ J) b
    (fun x => show f x = f (algebraMap R S (f x)) from (f.commutes _).symm)
  intro x hx
  have e : q x = q (algebraMap R S (f x)) := DFunLike.congr_fun eq x
  rw [show f x = 0 from hx,map_zero,map_zero] at e
  have h : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp e
  rw [show J = Ideal.span {t} ⊔ I * I by unfold J; rw [pow_two]] at h
  exact h

omit [Algebra R S] in
lemma regularCoordinate (g : MvPolynomial (Fin 1) R →+* S)
    (he : g.Etale) (a : R) : g (X 0 - C a) ∈ nonZeroDivisors S := by
  have h : X (0 : Fin 1) - C a ∈ nonZeroDivisors (MvPolynomial (Fin 1) R) := by
    let e := uniqueAlgEquiv R (Fin 1)
    have hx : e (X 0) = Polynomial.X := eval₂_X _ _ _
    have hc : e (C a) = Polynomial.C a := eval₂_C _ _ _
    apply mem_nonZeroDivisors_iff_left.mpr
    intro b hb
    apply e.injective
    rw [map_zero]
    apply mem_nonZeroDivisors_iff_left.mp (Polynomial.monic_X_sub_C a).mem_nonZeroDivisors
    rw [← hx, ← hc, ← map_sub, ← map_mul, hb, map_zero]
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin 1) R) S := he
  apply mem_nonZeroDivisors_iff_left.mpr
  intro b hb
  apply (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) h).right_eq_zero_of_smul
  rwa [Algebra.smul_def]

lemma smoothSectionEquation [Algebra.FinitePresentation R S]
    (h : (algebraMap R S).IsStandardSmoothOfRelativeDimension 1)
    (f : S →ₐ[R] R) :
    let I := RingHom.ker f.toRingHom
    ∃ t : S, t ∈ nonZeroDivisors S ∧ t ∈ I ∧
      ∃ r : S, r - 1 ∈ I ∧ r • I ≤ Ideal.span {t} := by
  obtain ⟨g,hg,he⟩ := h.exists_etale_mvPolynomial
  refine ⟨_,?_,principalNearSection f g hg he⟩
  have hh := regularCoordinate g he (f (g (X 0)))
  rw [map_sub, show g (C _) = _ from DFunLike.congr_fun hg (f (g (X 0)))] at hh
  exact hh
end GeoVolumeTwo.EllipticPoles

namespace GeoVolumeTwo.EllipticPoles
open scoped Pointwise
variable {B X : Scheme.{u}} (p : X ⟶ B) (o : B ⟶ X) (ho : o ≫ p = 𝟙 B)
include ho in
lemma sectionChart [hp : SmoothOfRelativeDimension 1 p] (b : B) :
    ∃ (W : X.affineOpens) (_ : o b ∈ W.1) (e : W.1 ≤ p ⁻¹ᵁ (o ⁻¹ᵁ W.1)),
      (p.appLE _ _ e).hom.IsStandardSmoothOfRelativeDimension 1 := by
  obtain ⟨U,hU,V,hV,hb,e,hs⟩ := hp.exists_isStandardSmoothOfRelativeDimension (o b)
  have hpo : p (o b) = b := by change (o ≫ p) b = b; rw [ho]; rfl
  obtain ⟨r,hr,hbr⟩ := hU.exists_basicOpen_le (V := o ⁻¹ᵁ V) ⟨b,hb⟩
    (show b ∈ U from hpo ▸ (show p (o b) ∈ U from e hb))
  let W := X.basicOpen (p.appLE U V e r)
  have hw : W = V ⊓ p ⁻¹ᵁ B.basicOpen r := Scheme.basicOpen_appLE _ _ _ _ _
  have he : o ⁻¹ᵁ W = B.basicOpen r := by
    rw [hw, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ho,
      Scheme.Hom.id_preimage, inf_eq_right.mpr hr]
  have hb' : o b ∈ W := by rw [hw]; exact ⟨hb, show p (o b) ∈ B.basicOpen r by rwa [hpo]⟩
  have ew : W ≤ p ⁻¹ᵁ (o ⁻¹ᵁ W) := by rw [he,hw]; exact inf_le_right
  refine ⟨⟨W,hV.basicOpen _⟩, hb',ew,?_⟩
  rw [p.appLE_congr ew he rfl (fun f => f.hom.IsStandardSmoothOfRelativeDimension 1)]
  unfold W
  rw [hU.appLE_eq_away_map p hV]
  have := hU.isLocalization_basicOpen r
  have := hV.isLocalization_basicOpen (p.appLE U V e r)
  exact (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves 1).away _ _ _ _ hs

include ho in
lemma sectionRetract (V : X.Opens) (e : V ≤ p ⁻¹ᵁ (o ⁻¹ᵁ V)) :
    p.appLE _ _ e ≫ o.app V = 𝟙 _ := by
  rw [o.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have aux (g : B ⟶ B) (hg : g = 𝟙 B) (U : B.Opens) (a : U ≤ g ⁻¹ᵁ U) :
      g.appLE _ _ a = 𝟙 _ := by
        subst g
        exact (Scheme.Hom.appLE_eq_app (𝟙 B) (U := U)).trans (Scheme.Hom.id_app U)
  exact aux _ ho _ _

lemma mapPrincipal {A D : Type u} [CommRing A] [CommRing D] (f : A →+* D)
    {I : Ideal A} {r t : A} (ht : t ∈ I) (hr : r • I ≤ Ideal.span {t})
    (hu : IsUnit (f r)) : I.map f = Ideal.span {f t} := by
  rw [← Set.image_singleton, ← Ideal.map_span]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    (Ideal.map_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)))
  intro x hx
  rw [Ideal.mem_comap]
  apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
  rw [← map_mul]
  exact Ideal.mem_map_of_mem _ (hr (Submodule.smul_mem_pointwise_smul _ _ _ hx))


def AtPoint (I : X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X,U.1)),
    a ∈ nonZeroDivisors Γ(X,U.1) ∧ I.ideal U = Ideal.span {a}

lemma offSupport (I : X.IdealSheafData) (x : X) (hx : x ∉ I.support) : AtPoint I x := by
  rw [Scheme.IdealSheafData.mem_support_iff] at hx
  simp only [Scheme.mem_zeroLocus_iff, SetLike.mem_coe] at hx
  push Not at hx
  obtain ⟨V,r,hr,hx⟩ := hx
  let W : X.affineOpens := ⟨_,V.2.basicOpen r⟩
  have h : W ≤ V := X.basicOpen_le r
  have := V.2.isLocalization_basicOpen r
  refine ⟨W,hx,1,one_mem _,?_⟩
  rw [Ideal.span_singleton_one, ← I.map_ideal h]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr)
    (IsLocalization.Away.algebraMap_isUnit (S := Γ(X,X.basicOpen r)) r)

lemma atGenerator (I : X.IdealSheafData) (x : X) (V : X.affineOpens)
    (r t : Γ(X,V.1)) (hx : x ∈ X.basicOpen r)
    (ht : t ∈ nonZeroDivisors Γ(X,V.1)) (hi : t ∈ I.ideal V)
    (hr : r • I.ideal V ≤ Ideal.span {t}) : AtPoint I x := by
  let W : X.affineOpens := ⟨_,V.2.basicOpen r⟩
  have h : W ≤ V := X.basicOpen_le r
  have := V.2.isLocalization_basicOpen r
  let ρ := algebraMap Γ(X,V.1) Γ(X,X.basicOpen r)
  refine ⟨W,hx,ρ t,mem_nonZeroDivisors_iff_left.mpr ?_,?_⟩
  · intro b hb
    have := IsLocalization.flat Γ(X,X.basicOpen r) (Submonoid.powers r)
    apply (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X,X.basicOpen r)) ht).right_eq_zero_of_smul
    rwa [Algebra.smul_def]
  · rw [← I.map_ideal h]
    exact mapPrincipal ρ hi hr (IsLocalization.Away.algebraMap_isUnit r)

include ho in
lemma onSection [IsSeparated p] [SmoothOfRelativeDimension 1 p] (b : B) :
    AtPoint o.ker (o b) := by
  have := closedSection p o ho
  obtain ⟨V,hb,e,hs⟩ := sectionChart p o ho b
  let R := Γ(B,o ⁻¹ᵁ V.1)
  let S := Γ(X,V.1)
  let := (p.appLE _ _ e).hom.toAlgebra
  have : Algebra.FinitePresentation R S := hs.isStandardSmooth.smooth.finitePresentation
  let f : S →ₐ[R] R :=
    { (o.app V.1).hom with
      commutes' := fun x => DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom (sectionRetract p o ho _ e)) x }
  obtain ⟨t,ht,hi,r,hr,hr'⟩ := smoothSectionEquation (R := R) (S := S) hs f
  refine atGenerator o.ker (o b) V r t ?_ ht ?_ ?_
  · change b ∈ o ⁻¹ᵁ X.basicOpen r
    have h1 : o.app V.1 r = 1 := by
      change (o.app V.1).hom (r - 1) = 0 at hr
      rwa [map_sub,map_one,sub_eq_zero] at hr
    rw [Scheme.preimage_basicOpen,h1,Scheme.basicOpen_one]
    exact hb
  · rw [o.ker_apply]; exact hi
  · rw [o.ker_apply]; exact hr'

theorem cartier : Specs.GeoVolumeTwo.EllipticPoles.cartier.{u} := by
  apply cartierOfSections
  intro B X p _ _ o h x
  have := closedSection p o h
  by_cases hx : x ∈ Set.range o
  · obtain ⟨b,rfl⟩ := hx
    exact onSection p o h b
  · apply offSupport
    change x ∉ (o.ker.support : Set X)
    rwa [Scheme.Hom.support_ker, o.isClosedEmbedding.isClosed_range.closure_eq]

end GeoVolumeTwo.EllipticPoles

namespace GeoVolumeTwo.EllipticPoles
open SchemeFoundations.LineBundleSpecs (sectionMap restrictSection)
open SchemeFoundations.LineBundles (sectionEquiv pullbackUnitIso)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open private SchemeFoundations.LineBundles.isIso_sectionMap_iff
  SchemeFoundations.LineBundles.pullbackSection_map
  SchemeFoundations.LineBundles.pullbackUnitIso_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private SchemeFoundations.RepresentableProjectivePoints.pullSection_frame
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private SchemeFoundations.ProjTwistingLine.restrictModule_comp
  SchemeFoundations.ProjTwistingLine.restrictModule_refl
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
set_option backward.isDefEq.respectTransparency false
variable {Y X : Scheme.{u}}

lemma affineFrame (L : LineBundle Y) (y : Y) :
    ∃ (U : Y.affineOpens) (_ : y ∈ U.1) (m : Γ(L.val,U.1)), IsIso (sectionMap m) := by
  obtain ⟨W,hy,⟨e⟩⟩ := L.property y
  obtain ⟨V,hV,hv,le⟩ := exists_isAffineOpen_mem_and_subset hy
  let b := sectionEquiv L.val W
  have hi : IsIso (sectionMap (b.symm e.inv)) := by
    change IsIso (b (b.symm e.inv))
    rw [Equiv.apply_symm_apply]
    infer_instance
  refine ⟨⟨V,hV⟩,hv,restrictModule le (b.symm e.inv),(SchemeFoundations.LineBundles.isIso_sectionMap_iff _).mpr ?_⟩
  intro A h
  change Function.Bijective (fun r : Γ(Y,A) => r • restrictModule h (restrictModule le _))
  rw [SchemeFoundations.ProjTwistingLine.restrictModule_comp]
  exact (SchemeFoundations.LineBundles.isIso_sectionMap_iff _).mp hi _ _

lemma frameImage (M : X.Modules) (e : M ⟶ unit X) (V : X.Opens) (m : Γ(M,V))
    (hm : Function.Bijective (fun r : Γ(X,V) => r • m)) (a : Γ(X,V)) :
    a ∈ Ideal.span (α := Γ(X,V)) {(e.app V m : Γ(X,V))} ↔ ∃ w, e.app V w = a := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨b • m,?_⟩
    rw [e.app_smul]
    exact mul_comm b (e.app V m : Γ(X,V))
  · rintro ⟨w,rfl⟩
    obtain ⟨b,rfl⟩ := hm.2 w
    exact ⟨b, (e.app_smul b m).trans (mul_comm b (e.app V m : Γ(X,V)))⟩

def pullEval (g : X ⟶ Y) (s : RegularSection Y) :
    (Scheme.Modules.pullback g).obj s.M.val ⟶ unit X :=
  (Scheme.Modules.pullback g).map s.eval ≫ (pullbackUnitIso g).hom

lemma pullEval_frame (g : X ⟶ Y) (s : RegularSection Y)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ U) (m : Γ(s.M.val,U)) :
    (pullEval g s).app V (restrictModule h (pullSection g m)) =
      g.appLE U V h (s.eval.app U m) := by
  have a : (pullEval g s).app (g ⁻¹ᵁ U) (pullSection g m) = g.app U (s.eval.app U m) := by
    exact (congrArg ((pullbackUnitIso g).hom.app _) (SchemeFoundations.LineBundles.pullbackSection_map g s.eval U m)).trans
      (SchemeFoundations.LineBundles.pullbackUnitIso_section g U _)
  have hnat : (pullEval g s).app V (restrictModule h (pullSection g m)) =
      X.presheaf.map (homOfLE h).op ((pullEval g s).app _ (pullSection g m)) :=
    ConcreteCategory.congr_hom ((pullEval g s).mapPresheaf.naturality (homOfLE h).op) (pullSection g m)
  rw [hnat,a]; rfl

lemma localPull (g : X ⟶ Y) (s : RegularSection Y) (D : EffectiveCartier Y)
    (hs : Defines s D) (W : X.Opens) (x : X) (hx : x ∈ W) :
    ∃ (V : X.affineOpens) (_ : V.1 ≤ W) (_ : x ∈ V.1)
      (m : Γ((Scheme.Modules.pullback g).obj s.M.val,V.1)),
      Function.Bijective (fun r : Γ(X,V.1) => r • m) ∧
      (D.val.comap g).ideal V = Ideal.span (α := Γ(X,V.1)) {(pullEval g s).app V.1 m} := by
  obtain ⟨U,hu,m,hm⟩ := affineFrame s.M (g x)
  obtain ⟨V,hV,hv,le⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ g ⁻¹ᵁ U.1 from ⟨hx,hu⟩)
  have h := le.trans inf_le_right
  have hmu : Function.Bijective (fun r : Γ(Y,U.1) => r • m) := by
    have a := (SchemeFoundations.LineBundles.isIso_sectionMap_iff _).mp hm U.1 le_rfl
    change Function.Bijective (fun r : Γ(Y,U.1) => r • restrictModule le_rfl m) at a
    rwa [SchemeFoundations.ProjTwistingLine.restrictModule_refl] at a
  have hi : D.val.ideal U = Ideal.span (α := Γ(Y,U.1)) {s.eval.app U.1 m} := by
    ext a
    exact (hs U a).trans (frameImage _ s.eval _ m hmu a).symm
  refine ⟨⟨V,hV⟩,le.trans inf_le_left,hv,restrictModule h (pullSection g m),
    (SchemeFoundations.LineBundles.isIso_sectionMap_iff _).mp (SchemeFoundations.RepresentableProjectivePoints.pullSection_frame g m hm) V h,?_⟩
  refine (SchemeFoundations.BlowupOfIdeal.imageIdealSections D.val g U ⟨V,hV⟩ h).trans ?_
  rw [hi,Ideal.map_span,Set.image_singleton,pullEval_frame]


lemma pullEval_inj (g : X ⟶ Y) (s : RegularSection Y) (D : EffectiveCartier Y)
    (hs : Defines s D) (hd : IsEffectiveCartier (D.val.comap g)) (W : X.Opens) :
    Function.Injective ((pullEval g s).app W) := by
  intro a b hab
  let M := (Scheme.Modules.pullback g).obj s.M.val
  apply M.isSheaf.section_ext
  intro x hx
  obtain ⟨V,hv,hx',m,hm,hi⟩ := localPull g s D hs W x hx
  have he := DivFamilies.regular_generator hd V _ hi
  refine ⟨V.1,hv,hx',?_⟩
  let r := M.presheaf.map (homOfLE hv).op
  have eq : (pullEval g s).app V.1 (r a) = (pullEval g s).app V.1 (r b) := by
    have h (w : Γ(M,W)) : (pullEval g s).app V.1 (r w) =
        X.presheaf.map (homOfLE hv).op ((pullEval g s).app W w) :=
      ConcreteCategory.congr_hom ((pullEval g s).mapPresheaf.naturality (homOfLE hv).op) w
    rw [h,h,hab]
  obtain ⟨c,hc⟩ := hm.2 (r a)
  obtain ⟨d,hd'⟩ := hm.2 (r b)
  change r a = r b
  rw [← hc,← hd'] at eq ⊢
  rw [Scheme.Modules.Hom.app_smul,Scheme.Modules.Hom.app_smul] at eq
  have hcd : c = d := by
    apply sub_eq_zero.mp
    apply mem_nonZeroDivisors_iff_right.mp he
    rw [sub_mul,sub_eq_zero]
    exact eq
  rw [hcd]

lemma pullPresentation (g : X ⟶ Y) (s : RegularSection Y) (D : EffectiveCartier Y)
    (hs : Defines s D) (hd : IsEffectiveCartier (D.val.comap g)) :
    ∃ t : RegularSection X, Defines t ⟨_,hd⟩ ∧
      t.M.val = (Scheme.Modules.pullback g).obj s.M.val := by
  let t : RegularSection X := ⟨⟨_,LineMaps.operations.2.2.2.2.1 g _ s.M.property⟩,
    pullEval g s,pullEval_inj g s D hs hd⟩
  obtain ⟨E,hE,_⟩ := (LineMaps.cartier X).1 t
  suffices he : E = ⟨_,hd⟩ from ⟨t,he ▸ hE,rfl⟩
  apply Subtype.ext
  choose V _ hx m hm hi using fun x : X => localPull g s D hs ⊤ x trivial
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V ?_ ?_
  · apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩
  · intro x
    change E.val.ideal (V x) = (D.val.comap g).ideal (V x)
    rw [hi]
    ext a
    exact (hE _ a).trans (frameImage _ (pullEval g s) _ (m x) (hm x) a).symm

lemma degreeIso {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (L M : LineBundle X) (e : L.val ≅ M.val) :
    lineBundleDegree p L = lineBundleDegree p M := by
  unfold lineBundleDegree Specs.SchemeFoundations.VeryAmpleDegreeOnCurves.lineBundleDegree
  congr 1
  apply finsum_congr
  intro i
  have hi := ((baseCohomology p ⊤ i).mapIso e).toLinearEquiv.finrank_eq
  exact congrArg (fun n : ℕ => (-1 : ℤ) ^ i * (n : ℤ)) hi

lemma degreePullOrigin {k : Type u} [Field k] [IsAlgClosed k]
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (hc : IsIntegralCurve p)
    (o : Spec (.of k) ⟶ X) (ho : o ≫ p = 𝟙 _)
    (g : X ⟶ Y) (s : RegularSection Y) (D : EffectiveCartier Y)
    (hs : Defines s D) (hd : IsEffectiveCartier (D.val.comap g))
    (he : D.val.comap g = o.ker)
    (hL : IsLineBundle ((modulePullback g).obj (dual s.M.val))) :
    lineBundleDegree p ⟨_,hL⟩ = 1 := by
  obtain ⟨t,ht,et⟩ := pullPresentation g s D hs hd
  have ho' : IsEffectiveCartier o.ker := he ▸ hd
  have ht' : Defines t ⟨_,ho'⟩ := by
    convert ht using 1
    exact Subtype.ext he.symm
  have h := LineMaps.operations.2.2.1 _ _ t.M.property
  refine (degreeIso p ⟨_,hL⟩ ⟨_,h⟩ ?_).trans (originDegree p hc o ho ho' t ht' h)
  change (modulePullback g).obj (dual s.M.val) ≅ dual t.M.val
  rw [et]
  exact (LineMaps.powers g s.M 1).2.some

lemma degreePullPower {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    [IsProper p] (hc : IsIntegralCurve p) (g : X ⟶ Y) (L : LineBundle Y)
    (hl : IsLineBundle ((modulePullback g).obj L.val))
    (h : lineBundleDegree p ⟨_,hl⟩ = 1) (m : ℕ)
    (hm : IsLineBundle ((modulePullback g).obj (tensorPower L.val m))) :
    lineBundleDegree p ⟨_,hm⟩ = m := by
  have ht : IsLineBundle (tensorPower ((modulePullback g).obj L.val) m) :=
    LineMaps.operations.2.2.2.1 X _ hl (.ofNat m)
  exact (degreeIso p ⟨_,hm⟩ ⟨_,ht⟩ (LineMaps.powers g L (.ofNat m)).1.some).trans
    ((degreePower p hc ⟨_,hl⟩ m ht).trans (by rw [h,mul_one]))

theorem geometricPoles {B : Scheme.{u}} (b : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D) (m : ℕ) (hm : 1 ≤ m)
    (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ B) :
    let p := pullback.snd F.π g
    let M := (modulePullback (pullback.fst F.π g)).obj (tensorPower (dual s.M.val) m)
    ∃ h : IsLineBundle M, lineBundleDegree p ⟨_,h⟩ = m ∧
      cohomologyDimension p M 0 = m ∧ Subsingleton ((baseCohomology p ⊤ 1).obj M) ∧
      (3 ≤ m → Specs.SchemeFoundations.VeryAmpleDegreeOnCurves.IsVeryAmple p ⟨_,h⟩) := by
  intro p M
  have := F.proper
  have := F.smooth
  have : IsProper p := inferInstanceAs (IsProper (pullback.snd F.π g))
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 (pullback.snd F.π g)
  obtain ⟨hi,hd,hp⟩ := geometric B b F K g
  have hc : IsIntegralCurve p := ⟨hi,inferInstance,inferInstance,hd⟩
  let a := pullback.fst F.π g
  let o : Spec (.of K) ⟶ pullback F.π g :=
    pullback.lift (g ≫ F.origin) (𝟙 _) (by simp [F.section_eq])
  have he : D.val.comap a = o.ker := by rw [hD]; exact sectionIdeal F.π _ F.section_eq g
  have ht : IsEffectiveCartier (D.val.comap a) := by rw [hD]; exact (cartier B b F).2.2 _ g
  let L : LineBundle F.E := ⟨dual s.M.val,LineMaps.operations.2.2.1 _ _ s.M.property⟩
  have hl := LineMaps.operations.2.2.2.2.1 a L.val L.property
  have h1 := degreePullOrigin p hc o (pullback.lift_snd _ _ _) a s D hs ht he hl
  have hM : IsLineBundle M := LineMaps.operations.2.2.2.2.1 a _
    (LineMaps.operations.2.2.2.1 _ _ L.property (.ofNat m))
  have deg := degreePullPower p hc a L hl h1 m hM
  have hg : genus p = 1 := (F.geometric K g).2
  obtain ⟨h0,hz⟩ := poleCohomology p hp hd hg ⟨_,hM⟩ m hm deg
  refine ⟨hM,deg,h0,hz,fun h => CurveRR.veryAmple K _ p hp hd ⟨_,hM⟩ ?_⟩
  change 2 * (genus p : ℤ) + 1 ≤ lineBundleDegree p ⟨_,hM⟩
  rw [hg,deg]
  omega

end GeoVolumeTwo.EllipticPoles

namespace GeoVolumeTwo.EllipticPoles
open SchemeFoundations.PerfectComplex (Cochain BoundedFiniteProjective fiberDimension)
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open private SchemeFoundations.LineBundles.frameStalkEquiv
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private SchemeFoundations.SurfaceRiemannRoch.line_coherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
open private SchemeFoundations.CoherentBaseChange.cohomologyIsoOfTensor
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentBaseChange
open private SchemeFoundations.CurveRiemannRoch.normalCurve
  SchemeFoundations.CurveRiemannRoch.higherCohomologyZero
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveRiemannRoch
open private SchemeFoundations.AmplePowerGlobalGeneration.lineBundle_quasicoherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
open private GeoVolumeTwo.ModPerfect.dim_out GeoVolumeTwo.ModPerfect.projects from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModPerfect
variable {A : CommRingCat.{u}} {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

lemma flatLine (p : X ⟶ Spec A) [Flat p] (L : LineBundle X) : RelativelyFlat p L.val := by
  intro x
  obtain ⟨U,hx,e,he⟩ := affineFrame L x
  let R := (Spec A).presheaf.stalk (p x)
  let S := X.presheaf.stalk x
  let := (p.stalkMap x).hom.toAlgebra
  have : Module.Flat R S := Flat.stalkMap p x
  let := Specs.SchemeFoundations.RelativeFlatLocus.stalkModule L.val x
  let : Module R (L.val.presheaf.stalk x) := Module.compHom _ (p.stalkMap x).hom
  let E := SchemeFoundations.LineBundles.frameStalkEquiv e he x hx
  let E' : S ≃ₗ[R] L.val.presheaf.stalk x :=
    { E.toAddEquiv with map_smul' := fun r s => E.map_smul (p.stalkMap x r) s }
  exact Module.Flat.of_linearEquiv E'.symm

local notation "bc" => SchemeFoundations.PerfectComplex.baseChange
def Models (p : X ⟶ Spec A) (M : X.Modules) (K : Cochain (↑A)) :=
  ∀ {B : CommRingCat.{u}} (φ : A ⟶ B) (T : BaseExtension p φ) (n : ℕ),
    Nonempty ((bc φ.hom K).homology (n : ℤ) ≅ (baseCohomology T.structureMap ⊤ n).obj
      (T.coefficient M))

lemma lineModel [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p] [Flat p]
    (L : LineBundle X) :
    ∃ K : Cochain (↑A), BoundedFiniteProjective K ∧
      (∀ i : ℤ, i < 0 → IsZero (K.X i)) ∧
      Specs.SchemeFoundations.CoherentBaseChange.HasPerfectModel p L.val K ∧ Models p L.val K := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨m,U,hu,ha,K,l,hb,hp,hq,hl,r,s,c,ht,hn⟩ :=
    SchemeFoundations.ProperPerfectCohomologyModel.perfectCohomologyModel p L.val
      (SchemeFoundations.SurfaceRiemannRoch.line_coherent L.property) (flatLine p L)
  refine ⟨K,⟨⟨0,m,hb⟩,hp⟩,fun i hi => hb i (.inl hi),
    ⟨m,U,hu,ha,l,hq,hl,r,s,c,ht,hn⟩,?_⟩
  intro B φ T n
  exact ⟨SchemeFoundations.CoherentBaseChange.cohomologyIsoOfTensor p L.val
    (U := U) (K := K) (f := l) T (s T) (c T) (hl φ) n⟩

lemma modelDimension {p : X ⟶ Spec A} {M : X.Modules} {K : Cochain (↑A)}
    (hc : Models p M K) {k : Type u} [Field k] (g : Spec (.of k) ⟶ Spec A) (n : ℕ) :
    fiberDimension K n (g (⊥ : PrimeSpectrum k)) =
      cohomologyDimension (pullback.snd p g) ((modulePullback (pullback.fst p g)).obj M) n := by
  let x : PrimeSpectrum A := g (⊥ : PrimeSpectrum k)
  let r := CommRingCat.ofHom (algebraMap A x.asIdeal.ResidueField)
  obtain ⟨f,he⟩ := EllipticSpread.residueFactor g
  let T : BaseExtension p (r ≫ f) := ⟨_,pullback.fst p g,pullback.snd p g,
    by rw [he]; exact .of_hasPullback _ _⟩
  let d := (hc (r ≫ f) T n).some
  let e := (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
      ((extendComplexComp r f).symm.app K) ≪≫ d
  exact (EllipticSpread.fieldRank f.hom (bc r.hom K) n).symm.trans e.toLinearEquiv.finrank_eq


lemma poleConcentrated (b : Spec A ⟶ base) (F : Family (Spec A))
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D) (m : ℕ) (hm : 1 ≤ m)
    {K : Cochain (↑A)} (hc : Models F.π (tensorPower (dual s.M.val) m) K)
    (hn : ∀ i : ℤ, i < 0 → IsZero (K.X i)) (x : PrimeSpectrum A) :
    Specs.GeoVolumeTwo.ModPerfect.concentrated K m x := by
  let k := AlgebraicClosure ((Spec A).residueField x)
  let t : Spec (CommRingCat.of k) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap ((Spec A).residueField x) k)) ≫
      (Spec A).fromSpecResidueField x
  let p := pullback.snd F.π t
  let M := (modulePullback (pullback.fst F.π t)).obj (tensorPower (dual s.M.val) m)
  have dim (n : ℕ) : fiberDimension K n x = cohomologyDimension p M n := by
    have e : t (⊥ : PrimeSpectrum k) = x := (Spec A).fromSpecResidueField_apply x _
    exact (congrArg (fiberDimension K n) e.symm).trans (modelDimension hc t n)
  obtain ⟨hM,_,h0,h1,_⟩ := geometricPoles b F D hD s hs m hm k t
  refine ⟨(dim 0).trans h0,?_⟩
  intro i hi
  by_cases h : i < 0
  · exact GeoVolumeTwo.ModPerfect.dim_out K i (hn i h) x
  lift i to ℕ using le_of_not_gt h
  rw [dim]
  by_cases h' : i = 1
  · subst i
    exact Module.finrank_zero_of_subsingleton
  have := F.proper
  have := F.smooth
  have : IsProper p := inferInstanceAs (IsProper (pullback.snd F.π t))
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 (pullback.snd F.π t)
  obtain ⟨hi',hd,_⟩ := geometric _ b F k t
  have : IsLocallyNoetherian (pullback F.π t) := LocallyOfFiniteType.isLocallyNoetherian p
  have hz : IsZero ((baseCohomology p ⊤ i).obj M) :=
    SchemeFoundations.CurveRiemannRoch.higherCohomologyZero
      (SchemeFoundations.CurveRiemannRoch.normalCurve p hd) M
      (SchemeFoundations.AmplePowerGlobalGeneration.lineBundle_quasicoherent hM) i (by omega)
  have := ModuleCat.isZero_iff_subsingleton.mp hz
  exact Module.finrank_zero_of_subsingleton

open private SchemeFoundations.PerfectComplex.comparison_of_flat
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions
open private SchemeFoundations.CoherentBaseChange.glueFreeOpen
  SchemeFoundations.CoherentBaseChange.affineComparisonOfPerfectModel
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentBaseChange
open SchemeFoundations.PerfectComplex (extend comparison)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (comparisonValueOnSquare)
open scoped TensorProduct

lemma freeExtend {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : ModuleCat.{u} R) (h : Module.Free S ((extend (algebraMap R S)).obj M)) :
    Module.Free S (S ⊗[R] M) := by
  exact (congrArg (fun alg : Algebra R S =>
    letI := alg
    Module.Free S (S ⊗[R] M)) (toAlgebra_algebraMap (R := R) (S := S))).mp h

lemma freeAt (K : Cochain (↑A)) (hK : BoundedFiniteProjective K) (x : PrimeSpectrum A)
    (h : ∀ i : ℤ, i ≠ 0 → fiberDimension K i x = 0) (i : ℤ) :
    x ∈ Module.freeLocus A (K.homology i) := by
  obtain ⟨c,hc,H⟩ := GeoVolumeTwo.ModPerfect.projects K hK x h
  let R := Localization.AtPrime x.asIdeal
  let f := algebraMap A R
  have hf : f.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ x.asIdeal.primeCompl)
  have hu : IsUnit (f c) := IsLocalization.map_units R (⟨c,hc⟩ : x.asIdeal.primeCompl)
  obtain ⟨hf',hp',_⟩ := H f hu i
  have : Module.Free R ((bc f K).homology i) := Module.free_of_flat_of_isLocalRing
  have := SchemeFoundations.PerfectComplex.comparison_of_flat f hf (K.sc i)
  rw [Module.mem_freeLocus_iff_tensor x R]
  apply freeExtend
  have : Module.Free R (((K.sc i).map (extend f)).homology) := ‹Module.Free R ((bc f K).homology i)›
  exact Module.Free.of_equiv (asIso (comparison f (K.sc i))).symm.toLinearEquiv

lemma modelBaseChange [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p]
    (L : LineBundle X) (K : Cochain (↑A)) (hK : BoundedFiniteProjective K)
    (hm : Specs.SchemeFoundations.CoherentBaseChange.HasPerfectModel p L.val K)
    (h : ∀ x : PrimeSpectrum A, ∀ i : ℤ, i ≠ 0 → fiberDimension K i x = 0)
    {Y T : Scheme.{u}} {a : Y ⟶ X} {b : Y ⟶ T} {g : T ⟶ Spec A}
    (sq : IsPullback a b p g) (q : ℕ) : IsIso (comparisonValueOnSquare sq q L.val) := by
  have hf : Specs.SchemeFoundations.CoherentBaseChange.BaseChangeOnFreeOpen p L.val K := by
    apply SchemeFoundations.CoherentBaseChange.glueFreeOpen p L.val K hK
    obtain ⟨k,U,hu,ha,f,hf,ht,r,s,c,hc,_⟩ := hm
    intro B φ T n hQ
    exact SchemeFoundations.CoherentBaseChange.affineComparisonOfPerfectModel U p L.val
      (SchemeFoundations.AmplePowerGlobalGeneration.lineBundle_quasicoherent L.property)
      hu ha f hf T (ht φ) r (s T) (c T) (hc T) n hQ
  exact hf ⊤ (fun i x _ => freeAt K hK x (h x) i) sq (fun _ _ => trivial) q


open private SchemeFoundations.PerfectComplex.finite_homology
  SchemeFoundations.PerfectComplex.finrank_extend_algebraMap
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions

lemma projectiveModel [IsNoetherianRing A] (K : Cochain (↑A))
    (hK : BoundedFiniteProjective K)
    (h : ∀ x : PrimeSpectrum A, ∀ i : ℤ, i ≠ 0 → fiberDimension K i x = 0) :
    ∀ i, Module.Finite A (K.homology i) ∧ Module.Projective A (K.homology i) ∧
      (∀ x : PrimeSpectrum A, Module.rankAtStalk (K.homology i) x = fiberDimension K i x) ∧
      (i ≠ 0 → IsZero (K.homology i)) := by
  have hf (i) : Module.Finite A (K.homology i) := by
    have : Module.Finite A (K.sc i).X₂ := (hK.2 i).1
    exact SchemeFoundations.PerfectComplex.finite_homology (K.sc i)
  have hp (i) : Module.Projective A (K.homology i) := by
    have := hf i
    have := Module.finitePresentation_of_finite A (K.homology i)
    exact Module.freeLocus_eq_univ_iff.mp
      (Set.eq_univ_iff_forall.mpr fun x => freeAt K hK x (h x) i)
  intro i
  have := hf i
  have := hp i
  have hr (x : PrimeSpectrum A) :
      Module.rankAtStalk (K.homology i) x = fiberDimension K i x := by
    let k := x.asIdeal.ResidueField
    let f := algebraMap A k
    have := SchemeFoundations.PerfectComplex.isIso_cohomology_comparison_of_projective f K hK hp i
    rw [Module.rankAtStalk_eq]
    exact (SchemeFoundations.PerfectComplex.finrank_extend_algebraMap
      (B := k) (K.homology i)).symm.trans (asIso (comparison f (K.sc i))).toLinearEquiv.finrank_eq
  refine ⟨hf i,hp i,hr,fun hi => ModuleCat.isZero_iff_subsingleton.mpr ?_⟩
  apply (Module.rankAtStalk_eq_zero_iff_subsingleton (R := A)).mp
  exact funext fun x => (hr x).trans (h x i hi)

theorem noetherianPoles [IsNoetherianRing A] (b : Spec A ⟶ base) (F : Family (Spec A))
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D) (m : ℕ) (hm : 1 ≤ m) :
    let M := tensorPower (dual s.M.val) m
    ∃ K : Cochain (↑A), BoundedFiniteProjective K ∧
      Specs.SchemeFoundations.CoherentBaseChange.HasPerfectModel F.π M K ∧
      Models F.π M K ∧ Module.Finite A (K.homology 0) ∧ Module.Projective A (K.homology 0) ∧
      (∀ x : PrimeSpectrum A, Module.rankAtStalk (K.homology 0) x = m) ∧
      (∀ i : ℤ, i ≠ 0 → IsZero (K.homology i)) ∧
      ∀ {Y T : Scheme.{u}} {a : Y ⟶ F.E} {p : Y ⟶ T} {g : T ⟶ Spec A}
        (sq : IsPullback a p F.π g) (q : ℕ), IsIso (comparisonValueOnSquare sq q M) := by
  intro M
  have := F.proper
  have : Smooth F.π := by
    have := F.smooth
    exact SmoothOfRelativeDimension.smooth 1 F.π
  let L : LineBundle F.E := ⟨M,LineMaps.operations.2.2.2.1 _ _
    (LineMaps.operations.2.2.1 _ _ s.M.property) (.ofNat m)⟩
  obtain ⟨K,hK,hn,hM,hc⟩ := lineModel F.π L
  have dim := poleConcentrated b F D hD s hs m hm hc hn
  have hz := fun x => (dim x).2
  have hp := projectiveModel K hK hz
  exact ⟨K,hK,hM,hc,(hp 0).1,(hp 0).2.1,
    fun x => ((hp 0).2.2.1 x).trans (dim x).1,fun i => (hp i).2.2.2,
    fun sq q => modelBaseChange F.π L K hK hM hz sq q⟩

open private SchemeFoundations.CoherentBaseChange.cohomologyIsoOfCech
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentBaseChange

lemma modelSheaf [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p]
    (L : LineBundle X) (K : Cochain (↑A))
    (hm : Specs.SchemeFoundations.CoherentBaseChange.HasPerfectModel p L.val K) (i : ℕ) :
    Nonempty (tilde (K.homology (i : ℤ)) ≅ (higherDirectImage p i).obj L.val) := by
  obtain ⟨_,U,_,_,f,hf,_,r,_⟩ := hm
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨_,⟨e⟩⟩ := SchemeFoundations.ProperCohomologyFiniteness.affineFiniteness p L.val
    (SchemeFoundations.SurfaceRiemannRoch.line_coherent L.property) i
  let a := asIso (HomologicalComplex.homologyMap f (i : ℤ)) ≪≫
    SchemeFoundations.CoherentBaseChange.cohomologyIsoOfCech p L.val (U := U) r i
  exact ⟨(tilde.functor A).mapIso a ≪≫ e⟩

lemma rankIso {B : Scheme.{u}} {M N : B.Modules} (e : M ≅ N) {m : ℕ}
    (h : IsLocallyFreeOfRank M m) : IsLocallyFreeOfRank N m := by
  intro x
  obtain ⟨U,hx,⟨a⟩⟩ := h x
  exact ⟨U,hx,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ a⟩⟩

theorem noetherianImages [IsNoetherianRing A] (b : Spec A ⟶ base) (F : Family (Spec A))
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D) (m : ℕ) (hm : 1 ≤ m) :
    let M := tensorPower (dual s.M.val) m
    IsLocallyFreeOfRank ((Scheme.Modules.pushforward F.π).obj M) m ∧
    IsZero ((higherDirectImage F.π 1).obj M) ∧
    ∀ {Y T : Scheme.{u}} {a : Y ⟶ F.E} {p : Y ⟶ T} {g : T ⟶ Spec A}
      (sq : IsPullback a p F.π g) (q : ℕ), IsIso (comparisonValueOnSquare sq q M) := by
  intro M
  have := F.proper
  let L : LineBundle F.E := ⟨M,LineMaps.operations.2.2.2.1 _ _
    (LineMaps.operations.2.2.1 _ _ s.M.property) (.ofNat m)⟩
  obtain ⟨K,_,hK,_,hf,hp,hr,hz,hbc⟩ := noetherianPoles b F D hD s hs m hm
  obtain ⟨e⟩ := modelSheaf F.π L K hK 0
  obtain ⟨e'⟩ := modelSheaf F.π L K hK 1
  obtain ⟨u,_⟩ := SchemeFoundations.DerivedSchemeSections.degreeZero.2 F.π
  refine ⟨rankIso (e ≪≫ u.app M) ?_,?_,hbc⟩
  · apply (QCoh.rank A (K.homology 0) m).mpr
    refine ⟨hf,hp,fun x => ?_⟩
    simpa only [Module.rankAtStalk_eq] using hr x
  · exact ((tilde.functor A).map_isZero (hz 1 one_ne_zero)).of_iso e'.symm

end GeoVolumeTwo.EllipticPoles

namespace GeoVolumeTwo.EllipticPoles
open Specs.SchemeFoundations.HigherImageBaseChangeMap (comparisonValueOnSquare)
open private SchemeFoundations.CartierRestrictionOfCycles.unitPushforwardIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
open private SchemeFoundations.ProperCohomologyFiniteness.closedCohomologyIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
open private SchemeFoundations.FlatHigherImageBaseChange.comparisonPaste
  SchemeFoundations.FlatHigherImageBaseChange.isIsoOfOpenPullbacks
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatHigherImageBaseChange
open SchemeFoundations.HigherImageBaseChangeMap (openRestriction transitivity)
set_option backward.isDefEq.respectTransparency false
variable {X Y B T : Scheme.{u}}

lemma genusIso {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (e : Y ≅ X) : genus (e.hom ≫ p) = genus p := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (e.hom ≫ p)
  obtain ⟨a⟩ := SchemeFoundations.ProperCohomologyFiniteness.closedCohomologyIso
    e.hom p (unit Y) (SchemeFoundations.CoherentModules.coherent_structure_sheaf Y) 1
  let u := SchemeFoundations.CartierRestrictionOfCycles.unitPushforwardIso e.hom
  exact (((baseCohomology p ⊤ 1).mapIso u ≪≫ a).toLinearEquiv.finrank_eq).symm

def change (F : Family B) (g : T ⟶ B) : Family T where
  E := pullback F.π g
  π := pullback.snd _ _
  proper := by have := F.proper; infer_instance
  smooth := by have := F.smooth; infer_instance
  origin := pullback.lift (g ≫ F.origin) (𝟙 T) (by simp [F.section_eq])
  section_eq := pullback.lift_snd _ _ _
  geometric := by
    intro k _ _ t
    have := F.proper
    let sq := (IsPullback.of_hasPullback (pullback.snd F.π g) t).paste_horiz
      (IsPullback.of_hasPullback F.π g)
    obtain ⟨hc,he⟩ := F.geometric k (t ≫ g)
    let i := sq.isoPullback
    have : ConnectedSpace (pullback F.π (t ≫ g) : Scheme.{u}) := hc
    refine ⟨i.inv.homeomorph.surjective.connectedSpace i.inv.homeomorph.continuous,?_⟩
    exact (congrArg (fun p => genus (k := k) p) sq.isoPullback_hom_snd.symm).trans
      ((genusIso (pullback.snd F.π (t ≫ g)) i).trans he)

lemma powerIso (L M : LineBundle X) (e : L.val ≅ M.val) (m : ℕ) :
    Nonempty (tensorPower L.val m ≅ tensorPower M.val m) := by
  open SchemeFoundations.LineBundles SchemeFoundations.LineBundleSpecs in
    have h : SchemeFoundations.LineBundleSpecs.picClass L =
        SchemeFoundations.LineBundleSpecs.picClass M := Quotient.sound ⟨e⟩
    have h' := (LineMaps.powerClass L (.ofNat m)).trans
      ((congrArg (fun c : Pic X => c ^ (Int.ofNat m)) h).trans
      (LineMaps.powerClass M (.ofNat m)).symm)
    exact Quotient.exact h'

lemma pullPole (a : Y ⟶ X) (s : RegularSection X) (D : EffectiveCartier X)
    (hs : Defines s D) (hd : IsEffectiveCartier (D.val.comap a)) (m : ℕ) :
    ∃ t : RegularSection Y, Defines t ⟨_,hd⟩ ∧
      Nonempty ((modulePullback a).obj (tensorPower (dual s.M.val) m) ≅
        tensorPower (dual t.M.val) m) := by
  obtain ⟨t,ht,et⟩ := pullPresentation a s D hs hd
  let L : LineBundle X := ⟨_,LineMaps.operations.2.2.1 _ _ s.M.property⟩
  let M : LineBundle Y := ⟨_,LineMaps.operations.2.2.1 _ _ t.M.property⟩
  let N : LineBundle Y := ⟨_,LineMaps.operations.2.2.2.2.1 a _ L.property⟩
  have e : Nonempty (N.val ≅ M.val) := by
    change Nonempty ((modulePullback a).obj (dual s.M.val) ≅ dual t.M.val)
    rw [et]; exact (LineMaps.powers a s.M 1).2
  exact ⟨t,ht,⟨(LineMaps.powers a L (.ofNat m)).1.some ≪≫ (powerIso N M e.some m).some⟩⟩

def Images (p : X ⟶ B) (M : X.Modules) (m : ℕ) : Prop :=
  IsLocallyFreeOfRank ((Scheme.Modules.pushforward p).obj M) m ∧
    IsZero ((higherDirectImage p 1).obj M) ∧
    ∀ {Y T : Scheme.{u}} {a : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ B}
      (sq : IsPullback a q p g) (i : ℕ), IsIso (comparisonValueOnSquare sq i M)

lemma Images.iso {p : X ⟶ B} {M N : X.Modules} {m : ℕ} (h : Images p M m) (e : M ≅ N) :
    Images p N m := by
  refine ⟨rankIso ((Scheme.Modules.pushforward p).mapIso e) h.1,
    h.2.1.of_iso ((higherDirectImage p 1).mapIso e.symm),?_⟩
  intro Y T a q g sq i
  have := h.2.2 sq i
  have w := SchemeFoundations.HigherImageBaseChangeMap.naturality sq i e.hom
  unfold SchemeFoundations.HigherImageBaseChangeMap.comparison at w
  rw [← isIso_comp_left_iff ((Scheme.Modules.pullback g).map ((higherDirectImage p i).map e.hom)),w]
  infer_instance

open Scheme.Modules in
lemma rankPull (g : T ⟶ B) (M : B.Modules) {m : ℕ} (h : IsLocallyFreeOfRank M m) :
    IsLocallyFreeOfRank ((modulePullback g).obj M) m := by
  intro t
  obtain ⟨U,ht,⟨e⟩⟩ := h (g t)
  let V := g ⁻¹ᵁ U
  let k := g.resLE U V le_rfl
  have eq : V.ι ≫ g = k ≫ U.ι := (g.resLE_comp_ι (U := U) le_rfl).symm
  let c := (pullbackComp V.ι g).app M ≪≫ (pullbackCongr eq).app M ≪≫
    ((pullbackComp k U.ι).app M).symm
  let d := ((restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e
  exact ⟨V,ht,⟨(restrictFunctorIsoPullback V.ι).app _ ≪≫ c ≪≫ (modulePullback k).mapIso d ≪≫
    SheafOfModules.pullbackObjFreeIso k.toRingCatSheafHom _⟩⟩

lemma Images.pull {p : X ⟶ B} {M : X.Modules} {m : ℕ} (h : Images p M m)
    {a : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ B} (sq : IsPullback a q p g) :
    Images q ((modulePullback a).obj M) m := by
  have h0 := h.2.2 sq 0
  have h1 := h.2.2 sq 1
  let u := (SchemeFoundations.DerivedSchemeSections.degreeZero.2 p).choose
  let v := (SchemeFoundations.DerivedSchemeSections.degreeZero.2 q).choose
  refine ⟨rankIso ((modulePullback g).mapIso (u.symm.app M) ≪≫ asIso (comparisonValueOnSquare sq 0 M)
    ≪≫ v.app _) (rankPull g _ h.1), ((modulePullback g).map_isZero h.2.1).of_iso
    (asIso (comparisonValueOnSquare sq 1 M)).symm,?_⟩
  intro Z S l r j t i
  have := h.2.2 sq i
  have hh := h.2.2 (t.paste_horiz sq) i
  rw [SchemeFoundations.FlatHigherImageBaseChange.comparisonPaste transitivity sq t,
    isIso_comp_left_iff,isIso_comp_left_iff,isIso_comp_right_iff] at hh
  exact hh

open private GeoVolumeTwo.QCoh.shrink from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
open private SchemeFoundations.FlatHigherImageBaseChange.comparisonCongrSource
  SchemeFoundations.FlatHigherImageBaseChange.isIsoComparisonCongrBase
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatHigherImageBaseChange

lemma rankLocal (M : B.Modules) (m : ℕ)
    (h : ∀ x : B, ∃ (T : Scheme.{u}) (g : T ⟶ B), IsOpenImmersion g ∧
      x ∈ Set.range g ∧ IsLocallyFreeOfRank ((modulePullback g).obj M) m) :
    IsLocallyFreeOfRank M m := by
  intro x
  obtain ⟨T,g,hg,⟨t,rfl⟩,ht⟩ := h x
  obtain ⟨U,hu,⟨e⟩⟩ := ht t
  let i := U.ι ≫ g
  let z := (Scheme.Modules.restrictFunctorComp U.ι g).app M ≪≫
    (Scheme.Modules.restrictFunctor U.ι).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback g).app M) ≪≫ e
  refine ⟨i.opensRange, ⟨⟨t,hu⟩,rfl⟩,?_⟩
  exact GeoVolumeTwo.QCoh.shrink (E := M) (i := i) (j := i.opensRange.ι)
    (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl) ⟨z⟩

lemma Images.localize {p : X ⟶ B} {M : X.Modules} {m : ℕ}
    (h : ∀ x : B, ∃ (T : Scheme.{u}) (g : T ⟶ B), IsOpenImmersion g ∧
      x ∈ Set.range g ∧ Images (pullback.snd p g) ((modulePullback (pullback.fst p g)).obj M) m) :
    Images p M m := by
  refine ⟨rankLocal _ _ ?_,?_,?_⟩
  · intro x
    obtain ⟨T,g,hg,hx,H⟩ := h x
    let sq := IsPullback.of_hasPullback p g
    have := openRestriction sq 0 M
    let u := (SchemeFoundations.DerivedSchemeSections.degreeZero.2 p).choose
    let v := (SchemeFoundations.DerivedSchemeSections.degreeZero.2 (pullback.snd p g)).choose
    exact ⟨T,g,hg,hx,rankIso ((v.symm.app _) ≪≫ (asIso (comparisonValueOnSquare sq 0 M)).symm ≪≫
      (modulePullback g).mapIso (u.app M)) H.1⟩
  · let N := (higherDirectImage p 1).obj M
    have h0 : IsIso (0 : N ⟶ N) := by
      apply SchemeFoundations.FlatHigherImageBaseChange.isIsoOfOpenPullbacks
      intro x
      obtain ⟨T,g,hg,hx,H⟩ := h x
      let sq := IsPullback.of_hasPullback p g
      have := openRestriction sq 1 M
      have z := H.2.1.of_iso (asIso (comparisonValueOnSquare sq 1 M))
      exact ⟨T,g,hg,hx,z.isIso z _⟩
    exact (IsZero.iff_id_eq_zero N).mpr (by rw [← IsIso.hom_inv_id (0 : N ⟶ N),zero_comp])
  · intro Y T a q g sq n
    apply SchemeFoundations.FlatHigherImageBaseChange.isIsoOfOpenPullbacks
    intro t
    obtain ⟨W,j,hj,hx,H⟩ := h (g t)
    let V := g ⁻¹ᵁ j.opensRange
    let i := V.ι
    let k := IsOpenImmersion.lift j (i ≫ g) (fun _ ⟨v,hv⟩ => hv ▸ v.property)
    have hk : k ≫ j = i ≫ g := IsOpenImmersion.lift_fac _ _ _
    let u := IsPullback.of_hasPullback p j
    let v := IsPullback.of_hasPullback q i
    have big : IsPullback (pullback.fst q i ≫ a) (pullback.snd q i) p (k ≫ j) := by
      rw [hk]; exact v.paste_horiz sq
    let z := u.lift (pullback.fst q i ≫ a) (pullback.snd q i ≫ k) (by rw [Category.assoc]; exact big.w)
    have hz : z ≫ pullback.fst p j = pullback.fst q i ≫ a := u.lift_fst _ _ _
    have inner : IsPullback z (pullback.snd q i) (pullback.snd p j) k :=
      big.of_right' u
    have hv := openRestriction v n ((modulePullback a).obj M)
    have hu := openRestriction u n M
    have hc := H.2.2 inner n
    have hb : IsIso (comparisonValueOnSquare big n M) := by
      rw [SchemeFoundations.FlatHigherImageBaseChange.comparisonCongrSource hz (inner.paste_horiz u),
        SchemeFoundations.FlatHigherImageBaseChange.comparisonPaste transitivity u inner]
      infer_instance
    have he := SchemeFoundations.FlatHigherImageBaseChange.isIsoComparisonCongrBase hk big
      (v.paste_horiz sq) n M hb
    rw [SchemeFoundations.FlatHigherImageBaseChange.comparisonPaste transitivity sq v,
      isIso_comp_left_iff,isIso_comp_right_iff] at he
    exact ⟨_,i,inferInstance,⟨⟨t,hx⟩,rfl⟩,he⟩

def AllImages (F : Family B) :=
  ∀ (D : EffectiveCartier F.E), D.val = F.origin.ker →
    ∀ s : RegularSection F.E, Defines s D → ∀ m : ℕ, 1 ≤ m →
      Images F.π (tensorPower (dual s.M.val) m) m

lemma allLocal (F : Family B) (b : B ⟶ base)
    (h : ∀ x : B, ∃ (T : Scheme.{u}) (g : T ⟶ B), IsOpenImmersion g ∧
      x ∈ Set.range g ∧ AllImages (change F g)) : AllImages F := by
  intro D hD s hs m hm
  apply Images.localize
  intro x
  obtain ⟨T,g,hg,hx,H⟩ := h x
  have := F.proper
  let a := pullback.fst F.π g
  have he : D.val.comap a = (change F g).origin.ker := by
    rw [hD]; exact sectionIdeal F.π _ F.section_eq g
  have hd : IsEffectiveCartier (D.val.comap a) := by
    rw [hD]; exact (cartier _ b F).2.2 _ g
  obtain ⟨t,ht,⟨e⟩⟩ := pullPole a s D hs hd m
  exact ⟨T,g,hg,hx,(H _ he t ht m hm).iso e.symm⟩

lemma originSquare {F : Family B} {G : Family T} {a : F.E ⟶ G.E} {g : B ⟶ T}
    (sq : IsPullback a F.π G.π g) (w : F.origin ≫ a = g ≫ G.origin) :
    IsPullback g F.origin G.origin a := by
  have big : IsPullback g (F.origin ≫ F.π) (G.origin ≫ G.π) g := by
    rw [F.section_eq,G.section_eq]
    exact .of_id_snd
  exact big.of_bot w.symm sq

lemma allPull {F : Family B} {G : Family T} {a : F.E ⟶ G.E} {g : B ⟶ T}
    (sq : IsPullback a F.π G.π g) (w : F.origin ≫ a = g ≫ G.origin)
    (b : T ⟶ base) (H : AllImages G) : AllImages F := by
  intro D hD s hs m hm
  obtain ⟨hclosed,heff,_⟩ := cartier _ b G
  let E : EffectiveCartier G.E := ⟨_,heff⟩
  obtain ⟨u,hu⟩ := (LineMaps.cartier _).2.1 E
  have he : E.val.comap a = D.val := (pullIdeal (originSquare sq w)).trans hD.symm
  have hd : IsEffectiveCartier (E.val.comap a) := he.symm ▸ D.property
  obtain ⟨t,ht,⟨e⟩⟩ := pullPole a u E hu hd m
  have et : (⟨_,hd⟩ : EffectiveCartier F.E) = D := Subtype.ext he
  obtain ⟨v,_⟩ := ((LineMaps.cartier _).2.2 t s _ _ ht hs).mp et
  let L : LineBundle F.E := ⟨_,LineMaps.operations.2.2.1 _ _ t.M.property⟩
  let N : LineBundle F.E := ⟨_,LineMaps.operations.2.2.1 _ _ s.M.property⟩
  have hdual : Nonempty (L.val ≅ N.val) := by
    have hpic : SchemeFoundations.LineBundleSpecs.picClass t.M =
        SchemeFoundations.LineBundleSpecs.picClass s.M := Quotient.sound ⟨v⟩
    exact Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso F.E)
      (a := L) (b := N) (congrArg (fun c : Pic F.E => c⁻¹) hpic)
  exact ((H E rfl u hu m hm).pull sq).iso (e ≪≫ (powerIso L N hdual.some m).some)

theorem allImages (F : Family B) (b : B ⟶ base) : AllImages F := by
  apply allLocal F b
  intro x
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : B.Opens) from trivial)
  refine ⟨_,U.ι,inferInstance,⟨⟨x,hx⟩,rfl⟩,?_⟩
  have : IsAffine U.toScheme := hU
  obtain ⟨S,hS,c,g,G,a,_,sq,w⟩ := EllipticSpread.spread U.toScheme (U.ι ≫ b) (change F U.ι)
  apply allPull sq w c
  apply allLocal G c
  intro y
  obtain ⟨V,hV,hy,_⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : S.Opens) from trivial)
  let j := hV.fromSpec
  have : IsLocallyNoetherian (Spec Γ(S,V)) := LocallyOfFiniteType.isLocallyNoetherian j
  have := isLocallyNoetherian_Spec.mp this
  refine ⟨_,j,inferInstance,by rw [show Set.range j = _ from hV.range_fromSpec]; exact hy,?_⟩
  exact fun D hD s hs m hm => noetherianImages (j ≫ c) (change G j) D hD s hs m hm
end GeoVolumeTwo.EllipticPoles

theorem GeoVolumeTwo.EllipticPoles.sections : Specs.GeoVolumeTwo.EllipticPoles.sections.{u} :=
  fun _ b F => GeoVolumeTwo.EllipticPoles.allImages F b
namespace GeoVolumeTwo.EllipticPoles
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
/-- A proper image in a finite module would lie in a maximal submodule.
The simple quotient gives a nonzero functional into an algebraic closure
which vanishes on the image, contradicting surjectivity on that fibre. -/
lemma surjFieldTests {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Surjective (algebraMap K (K ⊗[R] S))) :
    Function.Surjective (algebraMap R S) := by
  change Function.Surjective (Algebra.linearMap R S)
  apply LinearMap.range_eq_top.mp
  by_contra hn
  obtain ⟨N,hN,hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hn
  obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hN)
  let := Ideal.Quotient.field I
  let K := AlgebraicClosure (R ⧸ I)
  let f := e.toLinearMap.comp N.mkQ
  have hf : f 1 = 0 := by
    change e (N.mkQ 1) = 0
    rw [show N.mkQ 1 = 0 from (Submodule.Quotient.mk_eq_zero N).mpr (hle ⟨1,map_one (algebraMap R S)⟩), map_zero]
  obtain ⟨s,hs⟩ : ∃ s, f s = 1 := (e.surjective.comp N.mkQ_surjective) 1
  let l : S →ₗ[R] K := (IsScalarTower.toAlgHom R (R ⧸ I) K).toLinearMap.comp f
  let d := LinearMap.liftBaseChange K l
  obtain ⟨a,ha⟩ := h K (1 ⊗ₜ[R] s)
  have hh := congrArg d ha
  change d (a ⊗ₜ[R] (1 : S)) = d (1 ⊗ₜ[R] s) at hh
  simp [d,l,hs,hf] at hh

def ClosedTests {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ Y),
    IsClosedImmersion (pullback.fst g f)

lemma specClosedTest {R S : CommRingCat.{u}} (φ : R ⟶ S)
    [IsFinite (Spec.map φ)] (h : ClosedTests (Spec.map φ)) : IsClosedImmersion (Spec.map φ) := by
  let := φ.hom.toAlgebra
  have : Module.Finite R S := (IsFinite.SpecMap_iff φ).mp inferInstance
  apply IsClosedImmersion.spec_of_surjective
  apply surjFieldTests (R := R) (S := S)
  intro K _ _ _
  let ψ := CommRingCat.ofHom (algebraMap R K)
  have := h K (Spec.map ψ)
  let i := CommRingCat.ofHom (algebraMap K (K ⊗[R] S))
  have hc : IsClosedImmersion (Spec.map i) := by
    unfold i
    rw [← pullbackSpecIso_inv_fst' R K S]
    exact inferInstanceAs (IsClosedImmersion ((pullbackSpecIso R K S).inv ≫
      pullback.fst (Spec.map ψ) (Spec.map φ)))
  rw [HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion),
    and_iff_right (by infer_instance)] at hc
  exact (RingHom.surjective_respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine i)).mpr hc

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
lemma ClosedTests.pull (h : ClosedTests f) {a : X' ⟶ X} {q : X' ⟶ Y'} {j : Y' ⟶ Y}
    (sq : IsPullback a q f j) : ClosedTests q := by
  intro K _ _ g
  have t := ((IsPullback.of_hasPullback g q).flip.paste_horiz sq).flip
  rw [← t.isoPullback_hom_fst]
  have := h K (g ≫ j)
  infer_instance

lemma closedFinite (f : X ⟶ Y) [IsFinite f] (h : ClosedTests f) : IsClosedImmersion f := by
  wlog hy : IsAffine Y
  · rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) Y.affineCover]
    intro i
    let g := Y.affineCover.f i
    exact this (pullback.snd f g) (h.pull (.of_hasPullback _ _)) (by infer_instance)
  have : IsAffine X := isAffine_of_isAffineHom f
  have sq : IsPullback X.isoSpec.inv (Spec.map f.appTop) f Y.isoSpec.inv :=
    .of_horiz_isIso ⟨(Scheme.isoSpec_inv_naturality f).symm⟩
  have : IsFinite (Spec.map f.appTop) :=
    MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  have := specClosedTest f.appTop (h.pull sq)
  have e : f = X.isoSpec.hom ≫ Spec.map f.appTop ≫ Y.isoSpec.inv := by rw [Scheme.isoSpec_inv_naturality,Iso.hom_inv_id_assoc]
  rw [e]
  infer_instance

lemma closedProper (f : X ⟶ Y) [IsProper f] (h : ClosedTests f) :
    IsClosedImmersion f := by
  have : LocallyQuasiFinite f := by
    apply (ZMT.iffFiniteGeometricFibers f).mpr
    intro K _ _ g
    have := h K g
    have : Finite (pullback g f : Scheme.{u}) :=
      Finite.of_injective (pullback.fst g f) (pullback.fst g f).isClosedEmbedding.injective
    exact Finite.of_injective _ (pullbackSymmetry f g).hom.homeomorph.injective
  have := ZMT.properQuasiFiniteIsFinite f
  exact closedFinite f h

lemma closedOver {B : Scheme.{u}} {E P : Over B} [IsProper E.hom] [IsSeparated P.hom]
    (i : E ⟶ P)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ B),
      IsClosedImmersion ((baseChange g).map i).left) : IsClosedImmersion i.left := by
  have : IsProper (i.left ≫ P.hom) := by rw [Over.w]; infer_instance
  have : IsProper i.left := IsProper.of_comp i.left P.hom
  apply closedProper
  intro K _ _ g
  let b := g ≫ P.hom
  let j : Spec (.of K) ⟶ pullback P.hom b := pullback.lift g (𝟙 _) (by simp [b])
  let q := ((baseChange b).map i).left
  have : IsClosedImmersion q := h K b
  have sq := (IsPullback.of_hasPullback j q).paste_vert (GeoVolumeTwo.Limits.mapSquare b i)
  have w : j ≫ projection P b = g := pullback.lift_fst _ _ _
  rw [w] at sq
  rw [← sq.isoPullback_inv_fst]
  infer_instance

end GeoVolumeTwo.EllipticPoles
namespace GeoVolumeTwo.EllipticPoles
set_option backward.isDefEq.respectTransparency false
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.LineBundles (tensorMap tensorAssociator tensorPowerAddIso tensorMap_section restrictSection_tensorSection)
open Specs.GeoVolumeTwo.EllipticPoles
open private SchemeFoundations.LineBundles.tensorSection_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private SchemeFoundations.CartierDivisorRestrictionSequences.tensorUnitRight_section
  SchemeFoundations.CartierDivisorRestrictionSequences.tensorAssociator_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
open SchemeFoundations.CartierDivisorRestrictionSequences
variable {X : Scheme.{u}} {L : X.Modules} {V : X.Opens}

def mulSec (a b : ℕ) (s : Γ(tensorPower L a,V)) (t : Γ(tensorPower L b,V)) :=
  (tensorPowerAddIso L a b).hom.app V (tensorSection _ _ V s t)

lemma powerMul (e : Γ(L,V)) (a b : ℕ) :
    mulSec a b (powerSection e a) (powerSection e b) = powerSection e (a+b) := by
  induction b with
  | zero => exact (SchemeFoundations.CartierDivisorRestrictionSequences.tensorUnitRight_section _ V _ 1).trans (one_smul _ _)
  | succ n ih =>
    let A := tensorPower L a
    let N := tensorPower L n
    let f := tensorAssociator A N L
    let g := (tensorPowerAddIso L a n).hom
    change (tensorMap g (𝟙 L)).app V (f.inv.app V
      (tensorSection A (tensor N L) V (powerSection e a)
       (tensorSection N L V (powerSection e n) e))) = _
    rw [← SchemeFoundations.CartierDivisorRestrictionSequences.tensorAssociator_section]
    have cancel (s : Γ(tensor (tensor A N) L,V)) : f.inv.app V (f.hom.app V s) = s := by
      change (f.hom ≫ f.inv).app V s = _
      rw [f.hom_inv_id]
      rfl
    rw [cancel, tensorMap_section]
    exact congrArg (fun t => tensorSection _ L V t e) ih

open private GeoVolumeTwo.PoleFiltrationBases.powerFrame GeoVolumeTwo.PoleFiltrationBases.coeff
  from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PoleFiltrationBases
lemma powerFrame (e : Γ(L,V)) (h : IsIso (sectionMap e)) (a : ℕ) :
    IsIso (sectionMap (powerSection e a)) :=
  GeoVolumeTwo.PoleFiltrationBases.powerFrame (fun _ t => powerSection t)
    (fun _ _ => rfl) (fun _ _ _ => rfl) e h a

lemma powerCoeff (e : Γ(L,V)) (h : IsIso (sectionMap e)) (a : ℕ)
    (s : Γ(tensorPower L a,V)) : ∃ r : Γ(X,V), s = r • powerSection e a :=
  GeoVolumeTwo.PoleFiltrationBases.coeff s _ (powerFrame e h a)

lemma resPower (V : X.Opens) (z : Γ(L,⊤)) (a : ℕ) :
    res V (powerSection z a) = powerSection (res V z) a := by
  induction a with
  | zero => exact map_one (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom
  | succ n ih =>
    unfold res at *
    exact (restrictSection_tensorSection (homOfLE (show V ≤ ⊤ from le_top)) (powerSection z n) z).trans (congrArg (fun t => tensorSection _ L V t (res V z)) ih)

lemma resMul (a b : ℕ) (s : Γ(tensorPower L a,⊤)) (t : Γ(tensorPower L b,⊤))
    (e : Γ(L,V)) (r q : Γ(X,V)) (hs : res V s = r • powerSection e a)
    (ht : res V t = q • powerSection e b) :
    res V (mulSec a b s t) = (r*q) • powerSection e (a+b) := by
  have heq : res V (mulSec a b s t) = mulSec a b (res V s) (res V t) := by
    unfold res mulSec
    refine Eq.trans ?_ (congrArg ((tensorPowerAddIso L a b).hom.app V) (restrictSection_tensorSection (homOfLE (show V ≤ ⊤ from le_top)) s t))
    exact (ConcreteCategory.congr_hom ((tensorPowerAddIso L a b).hom.mapPresheaf.naturality
      (homOfLE (show V ≤ ⊤ from le_top)).op) (tensorSection _ _ ⊤ s t)).symm
  rw [heq,hs,ht,← powerMul]
  unfold mulSec
  refine Eq.trans (congrArg ((tensorPowerAddIso L a b).hom.app V) (SchemeFoundations.LineBundles.tensorSection_smul V r q (powerSection e a) (powerSection e b))) ?_
  exact ((tensorPowerAddIso L a b).hom.val.app (.op V)).hom.map_smul _ _

end GeoVolumeTwo.EllipticPoles

namespace GeoVolumeTwo.EllipticPoles
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo.Elliptic
open Specs.GeoVolumeTwo.LineMaps (RegularSection Defines asSection)
open SchemeFoundations.LineBundleSpecs
open Specs.GeoVolumeTwo.EllipticPoles (res powerSection)
open SchemeFoundations.LineBundles (sectionEquiv restrictFrame commonFrame dualEvaluation dualIsLineBundle)
open private SchemeFoundations.LineBundles.tensor_frame SchemeFoundations.LineBundles.tensorSection_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private SchemeFoundations.CartierDivisorRestrictionSequences.frame_bijective
  SchemeFoundations.CartierDivisorRestrictionSequences.multiplyBySection
  SchemeFoundations.CartierDivisorRestrictionSequences.multiplyBySection_app
  SchemeFoundations.CartierDivisorRestrictionSequences.shortExact_of_basis
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
set_option backward.isDefEq.respectTransparency false
variable {X B : Scheme.{u}}

lemma dualEvalRes (M : X.Modules) (f : M ⟶ unit X)
    (d : tensor (dual M) M ⟶ unit X) (hd : IsEvaluation M (unit X) d)
    (U : X.Opens) (m : Γ(M,U)) :
    d.app U (tensorSection _ _ U (res U (asSection M f)) m) = f.app U m := by
  let a : HomOn M (unit X) ⊤ :=
    ⟨Functor.whiskerLeft (Over.forget (⊤ : X.Opens)).op f.mapPresheaf,
        fun _ r s => f.app_smul r s⟩
  let i := (homOfLE (show U ≤ ⊤ from le_top)).op
  have h : res U (asSection M f) =
      (homToSheaf M (unit X)).app (op U) ((homPresheaf M (unit X)).map i a) :=
    (ConcreteCategory.congr_hom ((homToSheaf M (unit X)).naturality i) a).symm
  rw [h]
  exact hd U _ m

lemma poleIdeal (s : RegularSection X) (D : EffectiveCartier X) (hs : Defines s D)
    (U : X.affineOpens) (m : Γ(s.M.val,U.1)) (hm : IsIso (sectionMap m))
    (e : Γ(dual s.M.val,U.1)) (he : IsIso (sectionMap e)) (a : Γ(X,U.1))
    (ha : res U.1 (asSection _ s.eval) = a • e) :
    D.val.ideal U = Ideal.span {a} := by
  obtain ⟨d,hd,hi⟩ := dualEvaluation X _ s.M.property
  let t := tensorSection _ _ U.1 e m
  have ht : IsIso (sectionMap t) := SchemeFoundations.LineBundles.tensor_frame he hm
  have hsurj := (SchemeFoundations.CartierDivisorRestrictionSequences.frame_bijective t ht).2
  obtain ⟨r,hr⟩ := hsurj ((inv d).app U.1 (1 : Γ(X,U.1)))
  dsimp only at hr
  have hr' : r * (show Γ(X,U.1) from d.app U.1 t) = 1 := by
    change r • d.app U.1 t = _
    rw [← d.app_smul,hr]
    change (inv d ≫ d).app U.1 (1 : Γ(X,U.1)) = _
    rw [IsIso.inv_hom_id]
    rfl
  have hmul : (s.eval.app U.1 m : Γ(X,U.1)) = a * (show Γ(X,U.1) from d.app U.1 t) := by
    rw [← dualEvalRes _ _ d hd,ha]
    have eq := SchemeFoundations.LineBundles.tensorSection_smul U.1 a 1 e m
    rw [one_smul,mul_one] at eq
    exact (congrArg (d.app U.1) eq).trans (d.app_smul a t)
  have hI : D.val.ideal U = Ideal.span (α := Γ(X,U.1)) {(s.eval.app U.1 m : Γ(X,U.1))} := by
    ext b
    exact (hs U b).trans (frameImage _ s.eval _ m
      (SchemeFoundations.CartierDivisorRestrictionSequences.frame_bijective m hm) b).symm
  rw [hI,hmul]
  apply Ideal.span_singleton_mul_right_unit
  exact isUnit_of_mul_isUnit_right (hr'.symm ▸ isUnit_one : IsUnit (r * (show Γ(X,U.1) from d.app U.1 t)))

lemma pairFrame (M L : X.Modules) (hM : IsLineBundle M) (hL : IsLineBundle L)
    (W : X.Opens) (x : X) (hx : x ∈ W) :
    ∃ (U : X.affineOpens) (_ : U.1 ≤ W) (_ : x ∈ U.1)
      (m : Γ(M,U.1)) (_ : IsIso (sectionMap m)) (e : Γ(L,U.1)), IsIso (sectionMap e) := by
  obtain ⟨V,hv,⟨f⟩,⟨g⟩⟩ := commonFrame hM hL x
  obtain ⟨U,hu,hx',le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ W ⊓ V from ⟨hx,hv⟩)
  have i := le.trans inf_le_right
  let m := (sectionEquiv M U).symm (restrictFrame i f).inv
  let e := (sectionEquiv L U).symm (restrictFrame i g).inv
  have hm : IsIso (sectionMap m) := by
    change IsIso (sectionEquiv M U ((sectionEquiv M U).symm _))
    rw [Equiv.apply_symm_apply]
    infer_instance
  have he : IsIso (sectionMap e) := by
    change IsIso (sectionEquiv L U ((sectionEquiv L U).symm _))
    rw [Equiv.apply_symm_apply]
    infer_instance
  exact ⟨⟨U,hu⟩,le.trans inf_le_left,hx',m,hm,e,he⟩

lemma poleFrame (s : RegularSection X) (D : EffectiveCartier X) (hs : Defines s D)
    (W : X.Opens) (x : X) (hx : x ∈ W) :
    ∃ (U : X.affineOpens) (_ : U.1 ≤ W) (_ : x ∈ U.1)
      (e : Γ(dual s.M.val,U.1)) (_ : IsIso (sectionMap e)) (a : Γ(X,U.1)),
      res U.1 (asSection _ s.eval) = a • e ∧ D.val.ideal U = Ideal.span {a} := by
  obtain ⟨U,le,hx',m,hm,e,he⟩ := pairFrame _ _ s.M.property (dualIsLineBundle X _ s.M.property) W x hx
  obtain ⟨a,ha⟩ := (SchemeFoundations.CartierDivisorRestrictionSequences.frame_bijective e he).2
    (res U.1 (asSection _ s.eval))
  exact ⟨U,le,hx',e,he,a,ha.symm,poleIdeal s D hs U m hm e he a ha.symm⟩

def poleStep {L : X.Modules} (z : Γ(L,⊤)) (n : ℕ) :
    tensorPower L n ⟶ tensorPower L (n+1) :=
  SchemeFoundations.CartierDivisorRestrictionSequences.multiplyBySection _ z

lemma poleStep_app {L : X.Modules} (z : Γ(L,⊤)) (n : ℕ) (U : X.Opens)
    (t : Γ(tensorPower L n,U)) :
    (poleStep z n).app U t = tensorSection _ _ U t (res U z) :=
  SchemeFoundations.CartierDivisorRestrictionSequences.multiplyBySection_app _ z U t

open TopologicalSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)

set_option maxHeartbeats 600000 in
lemma poleSequence (o : B ⟶ X) [IsClosedImmersion o] (s : RegularSection X)
    (D : EffectiveCartier X) (ho : D.val = o.ker) (hs : Defines s D) (n : ℕ) :
    let f := poleStep (asSection _ s.eval) n
    let g := (Scheme.Modules.pullbackPushforwardAdjunction o).unit.app
      (tensorPower (dual s.M.val) (n+1))
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact := by
  intro f g
  let basis : Set X.Opens := {U | Function.Injective (f.app U) ∧
    Function.Exact (f.app U) (g.app U) ∧ Function.Surjective (g.app U)}
  refine SchemeFoundations.CartierDivisorRestrictionSequences.shortExact_of_basis f g
    (basis := basis) ?_ (fun _ h => h)
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  obtain ⟨U,le,hu,e,he,a,ha,hI⟩ := poleFrame s D hs W x hx
  have hr := DivFamilies.regular_generator D.property U a hI
  rw [ho] at hI
  obtain ⟨hinj,hker,hsur⟩ := SchemeFoundations.CartierDivisorRestrictionSequences.affineRestriction_exact
    o U a hr hI (powerSection e (n+1)) (powerFrame e he _)
  have coord (b : Γ(X,U.1)) :
      f.app U.1 (b • powerSection e n) = (a*b) • powerSection e (n+1) := by
    unfold f
    rw [poleStep_app,ha,mul_comm]
    exact SchemeFoundations.LineBundles.tensorSection_smul _ b a _ e
  refine ⟨U.1,⟨?_,?_,hsur⟩,hu,le⟩
  · intro y z hyz
    obtain ⟨b,rfl⟩ := powerCoeff e he n y
    obtain ⟨c,rfl⟩ := powerCoeff e he n z
    exact congrArg (fun r : Γ(X,U.1) => r • powerSection e n)
      (hinj ((coord b).symm.trans (hyz.trans (coord c))))
  · intro y
    change pullSection o y = 0 ↔ y ∈ Set.range (f.app U.1)
    refine (hker y).trans ⟨?_,?_⟩
    · rintro ⟨b,rfl⟩
      exact ⟨_,coord b⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨b,rfl⟩ := powerCoeff e he n z
      exact ⟨b,(coord b).symm⟩
end GeoVolumeTwo.EllipticPoles

namespace GeoVolumeTwo.EllipticPoles
open Specs.AdvancedHomologicalAlgebra.ClassicalDerivedValues
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open Specs.SchemeFoundations.DerivedSchemeSections
open SchemeFoundations.DerivedSchemeSections (cohomologyLongExact)
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard
variable {X B : Scheme.{u}}

lemma pushExact (p : X ⟶ B) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h : IsZero ((higherDirectImage p 1).obj S.X₁)) :
    (S.map (Scheme.Modules.pushforward p)).ShortExact := by
  let F := Scheme.Modules.pushforward p
  obtain ⟨c,hc⟩ := cohomologyLongExact.2.1 p
  let T := transportSystem (rightSystem F) (higherDirectImageValue p) c
  have hδ : T.δ hS 0 = 0 := h.eq_of_tgt _ _
  have hEpi : Epi ((F.rightDerived 0).map S.g) :=
    (ShortComplex.exact_iff_epi _ hδ).mp (hc.exact₃ hS 0).exact
  have := hS.mono_f
  exact {exact := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
         mono_f := inferInstanceAs (Mono (F.map S.f))
         epi_g := epi_of_epi_fac (F.rightDerivedZeroIsoSelf.hom.naturality S.g).symm}

lemma affineLift [IsAffine B] {S : ShortComplex B.Modules} (hS : S.ShortExact)
    {n : ℕ} (hr : IsLocallyFreeOfRank S.X₁ n) :
    Function.Surjective (S.g.app ⊤) := by
  have : S.X₁.IsQuasicoherent := by
    apply SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent
    intro x
    obtain ⟨U,hu,e⟩ := hr x
    exact ⟨U,hu,n,e⟩
  have h := SchemeFoundations.AffineAcyclicity.affineAcyclicity B S.X₁ 1 one_pos
  let F := SchemeFoundations.DerivedSchemeSections.sections (⊤ : B.Opens)
  obtain ⟨c,hc⟩ := cohomologyLongExact.1 (⊤ : B.Opens)
  let T := transportSystem (rightSystem F) (cohomologyValue (⊤ : B.Opens)) c
  have hδ : T.δ hS 0 = 0 := h.eq_of_tgt _ _
  have hEpi : Epi ((F.rightDerived 0).map S.g) :=
    (ShortComplex.exact_iff_epi _ hδ).mp (hc.exact₃ hS 0).exact
  have he : Epi (F.map S.g) := epi_of_epi_fac (F.rightDerivedZeroIsoSelf.hom.naturality S.g).symm
  exact (ModuleCat.epi_iff_surjective _).mp he

open SchemeFoundations.LineBundleSpecs (sectionMap tensorPower dual)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.GeoVolumeTwo.EllipticPoles (res powerSection Normalized)
open private SchemeFoundations.RepresentableProjectivePoints.pullSection_restrict
  SchemeFoundations.RepresentableProjectivePoints.pullSection_restrict_smul
  SchemeFoundations.RepresentableProjectivePoints.pullSection_frame
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private SchemeFoundations.ProjTwistingLine.restrictModule_refl
  SchemeFoundations.ProjTwistingLine.restrictModule_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private SchemeFoundations.LineBundles.isIso_sectionMap_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

lemma frameIso {L N : X.Modules} (i : L ≅ N) {V : X.Opens} (e : Γ(L,V))
    (h : IsIso (sectionMap e)) : ∃ t : Γ(N,V), IsIso (sectionMap t) := by
  let a := SchemeFoundations.LineBundles.sectionEquiv N V
  let f := sectionMap e ≫ (Scheme.Modules.restrictFunctor V.ι).map i.hom
  refine ⟨a.symm f,?_⟩
  change IsIso (a (a.symm f))
  rw [Equiv.apply_symm_apply]
  unfold f
  infer_instance

lemma leadingOne (o : B ⟶ X) {M : X.Modules} {V : X.Opens} (e : Γ(M,V))
    (he : IsIso (sectionMap e)) (h : ⊤ ≤ o ⁻¹ᵁ V)
    (sur : Function.Surjective (fun t : Γ(M,⊤) => pullSection o t)) :
    ∃ (t : Γ(M,⊤)) (a : Γ(X,V)), res V t = a • e ∧ o.appLE V ⊤ h a = 1 := by
  obtain ⟨t,ht⟩ := sur (restrictModule h (pullSection o e))
  have b := (SchemeFoundations.LineBundles.isIso_sectionMap_iff _).mp he V le_rfl
  change Function.Bijective (fun r : Γ(X,V) => r • restrictModule le_rfl e) at b
  rw [SchemeFoundations.ProjTwistingLine.restrictModule_refl] at b
  obtain ⟨a,ha⟩ := b.2 (res V t)
  refine ⟨t,a,ha.symm,?_⟩
  apply ((SchemeFoundations.LineBundles.isIso_sectionMap_iff _).mp
    (SchemeFoundations.RepresentableProjectivePoints.pullSection_frame o e he) ⊤ h).1
  change o.appLE V ⊤ h a • restrictModule h (pullSection o e) =
    (1 : Γ(B,⊤)) • restrictModule h (pullSection o e)
  rw [one_smul,← SchemeFoundations.RepresentableProjectivePoints.pullSection_restrict_smul]
  change a • e = restrictModule le_top t at ha
  rw [ha,SchemeFoundations.RepresentableProjectivePoints.pullSection_restrict,
    SchemeFoundations.ProjTwistingLine.restrictModule_comp]
  exact (SchemeFoundations.ProjTwistingLine.restrictModule_refl _).trans ht

open GeoVolumeTwo.Elliptic
open Specs.GeoVolumeTwo.LineMaps (RegularSection Defines asSection)

lemma liftPole [IsAffine B] (b : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D) (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (fun t : Γ(tensorPower (dual s.M.val) (n+1),⊤) => pullSection F.origin t) := by
  have := (cartier _ b F).1
  obtain ⟨w,hS⟩ := poleSequence F.origin s D hD hs n
  obtain ⟨hr,hz,_⟩ := allImages F b D hD s hs n hn
  exact affineLift (pushExact F.π hS hz) hr

lemma normalizedPair [IsAffine B] (b : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D)
    {V : F.E.Opens} (e : Γ(dual s.M.val,V)) (he : IsIso (sectionMap e))
    (h : ⊤ ≤ F.origin ⁻¹ᵁ V) :
    ∃ (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤)),
      Normalized F.origin x y := by
  obtain ⟨x,a,hx,ha⟩ := leadingOne F.origin _ (powerFrame e he 2) h
    (liftPole b F D hD s hs 1 le_rfl)
  obtain ⟨y,c,hy,hc⟩ := leadingOne F.origin _ (powerFrame e he 3) h
    (liftPole b F D hD s hs 2 (by decide))
  exact ⟨x,y,V,e,he,a,c,hx,hy,h,ha,hc⟩

def HasPair (F : Family B) :=
  ∃ (D : EffectiveCartier F.E) (_ : D.val = F.origin.ker) (s : RegularSection F.E) (_ : Defines s D)
    (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤)),
    Normalized F.origin x y

lemma localPair (b : B ⟶ base) (F : Family B) (q : B) :
    ∃ V : B.affineOpens, q ∈ V.1 ∧ HasPair (change F V.1.ι) := by
  obtain ⟨_,hc,hb⟩ := cartier B b F
  let D : EffectiveCartier F.E := ⟨_,hc⟩
  obtain ⟨s,hs⟩ := (LineMaps.cartier _).2.1 D
  obtain ⟨U,_,hu,e,he,_⟩ := poleFrame s D hs ⊤ (F.origin q) trivial
  obtain ⟨V,hV,hq,hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show q ∈ F.origin ⁻¹ᵁ U.1 from hu)
  let G := change F V.ι
  let a : G.E ⟶ F.E := pullback.fst F.π V.ι
  have w : G.origin ≫ a = V.ι ≫ F.origin := pullback.lift_fst _ _ _
  have hi : D.val.comap a = G.origin.ker :=
    pullIdeal (originSquare (F := G) (G := F) (IsPullback.of_hasPullback F.π V.ι) w)
  have hd : IsEffectiveCartier (D.val.comap a) := hb _ V.ι
  obtain ⟨t,ht,et⟩ := pullPresentation a s D hs hd
  have iso : Nonempty ((Scheme.Modules.pullback a).obj (dual s.M.val) ≅ dual t.M.val) := by
    rw [et]
    exact (LineMaps.powers a s.M 1).2
  obtain ⟨f,hf⟩ := frameIso iso.some (pullSection a e)
    (SchemeFoundations.RepresentableProjectivePoints.pullSection_frame a e he)
  have : IsAffine V.toScheme := hV
  refine ⟨⟨V,hV⟩,hq,⟨_,hd⟩,hi,t,ht,normalizedPair (V.ι ≫ b) G _ hi t ht f hf ?_⟩
  change ⊤ ≤ (G.origin ≫ a) ⁻¹ᵁ U.1
  rw [w]
  exact fun x _ => hVU x.property

open SchemeFoundations.LineBundleSpecs (nonvanishing Generates IsLineBundle)
open private SchemeFoundations.LineBundles.nonvanishing_of_frame_coefficient
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private SchemeFoundations.RepresentableProjectivePoints.nonvanishing_frame
  SchemeFoundations.RepresentableProjectivePoints.frame_le_nonvanishing
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

lemma coeffOpen {M : X.Modules} (s : Γ(M,⊤)) {V : X.Opens} (e : Γ(M,V))
    (he : IsIso (sectionMap e)) (a : Γ(X,V)) (ha : res V s = a • e) :
    X.basicOpen a ≤ nonvanishing s := by
  apply SchemeFoundations.LineBundles.nonvanishing_of_frame_coefficient s e he le_top le_rfl a
  change res V s = a • restrictModule le_rfl e
  rwa [SchemeFoundations.ProjTwistingLine.restrictModule_refl]

lemma canonicalOpen (s : RegularSection X) (D : EffectiveCartier X) (hs : Defines s D)
    (q : X) (hq : q ∉ D.val.support) :
    q ∈ nonvanishing (asSection _ s.eval) := by
  obtain ⟨U,_,hu,e,he,a,ha,hI⟩ := poleFrame s D hs ⊤ q trivial
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hu,hI,
    Scheme.zeroLocus_span,Scheme.zeroLocus_singleton,Set.notMem_compl_iff] at hq
  exact coeffOpen _ _ he _ ha hq

lemma tripleGenerates (o : B ⟶ X) [IsClosedImmersion o] (s : RegularSection X)
    (D : EffectiveCartier X) (ho : D.val = o.ker) (hs : Defines s D)
    (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤))
    (hn : Normalized o x y) (v : Fin 3 → Γ(tensorPower (dual s.M.val) 3,⊤))
    (v₀ : v 0 = powerSection (asSection _ s.eval) 3) (v₂ : v 2 = y) :
    Generates (tensorPower (dual s.M.val) 3)
      (fun j : ULift.{u} (Fin 3) => v j.down) := by
  let z := asSection _ s.eval
  have hL := LineMaps.operations.2.2.2.1 _ _ (LineMaps.operations.2.2.1 _ _ s.M.property) (.ofNat 3)
  apply (SchemeFoundations.LineBundles.generationCover X ⟨_,hL⟩ _ _).mpr
  apply top_unique
  intro q _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  by_cases hq : q ∈ D.val.support
  · change q ∈ (D.val.support : Set X) at hq
    rw [ho,Scheme.Hom.support_ker,o.isClosedEmbedding.isClosed_range.closure_eq] at hq
    obtain ⟨p,rfl⟩ := hq
    obtain ⟨V,e,he,a,b,_,hy,h,_,hb⟩ := hn
    refine ⟨⟨2⟩,?_⟩
    change o p ∈ nonvanishing (v 2)
    rw [v₂]
    refine coeffOpen y _ (powerFrame e he 3) b hy ?_
    have htop : ⊤ ≤ o ⁻¹ᵁ X.basicOpen b := by
      have hw := Scheme.basicOpen_appLE o ⊤ V h b
      rw [hb,Scheme.basicOpen_one,top_inf_eq] at hw
      exact hw.le
    exact htop (show p ∈ (⊤ : B.Opens) from trivial)
  · have hz := SchemeFoundations.RepresentableProjectivePoints.nonvanishing_frame z
    have hv : IsIso (sectionMap (res (nonvanishing z) (powerSection z 3))) := by
      rw [resPower]
      exact powerFrame _ hz _
    refine ⟨⟨0⟩,?_⟩
    change q ∈ nonvanishing (v 0)
    rw [v₀]
    exact SchemeFoundations.RepresentableProjectivePoints.frame_le_nonvanishing
      le_top (powerSection z 3) hv (canonicalOpen s D hs q hq)

end GeoVolumeTwo.EllipticPoles

namespace GeoVolumeTwo.EllipticPoles
open SchemeFoundations.LineBundleSpecs (sectionMap nonvanishing)
open Specs.GeoVolumeTwo.EllipticPoles (powerSection res)
open Specs.GeoVolumeTwo.LineMaps (asSection)
open private SchemeFoundations.CartierDivisorRestrictionSequences.frame_bijective
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
open private SchemeFoundations.LineBundles.isIso_sectionMap_iff SchemeFoundations.LineBundles.nonvanishing_criterion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private SchemeFoundations.RepresentableProjectivePoints.nonvanishing_frame
  SchemeFoundations.RepresentableProjectivePoints.frame_le_nonvanishing
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
set_option backward.isDefEq.respectTransparency false
variable {X B : Scheme.{u}}

lemma properSupport {I : X.IdealSheafData} (h : IsEffectiveCartier I) (x : X) :
    ∃ q : X, q ∉ I.support := by
  obtain ⟨V,hx,a,ha,hI⟩ := h x
  have : Nonempty V.1 := ⟨⟨x,hx⟩⟩
  have hne : X.basicOpen a ≠ ⊥ := by
    intro he
    obtain ⟨n,hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact V.2.isCompact a).mpr he
    exact nonZeroDivisors.ne_zero (pow_mem ha n) hn
  have hex : ∃ q : X, q ∈ X.basicOpen a := by
    by_contra! hn
    exact hne (bot_unique (fun q hq => False.elim (hn q hq)))
  obtain ⟨q,hq⟩ := hex
  refine ⟨q,?_⟩
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) (X.basicOpen_le a hq),hI,
    Scheme.zeroLocus_span,Scheme.zeroLocus_singleton,Set.notMem_compl_iff]
  exact hq

lemma fibreAway (b : B ⟶ base) (F : Family B) (t : B) :
    ∃ q : F.E, F.π q = t ∧ q ∉ F.origin.ker.support := by
  let g := B.fromSpecResidueField t
  obtain ⟨x,hx⟩ := properSupport ((cartier B b F).2.2 _ g)
    ((change F g).origin (IsLocalRing.closedPoint _))
  rw [Scheme.IdealSheafData.support_comap] at hx
  exact ⟨F.π.fiberι t x, (F.π.range_fiberι t).le ⟨x,rfl⟩, hx⟩

lemma rankOneLine {M : B.Modules} (h : IsLocallyFreeOfRank M 1) : IsLineBundle M := by
  intro t
  obtain ⟨V,hv,⟨e⟩⟩ := h t
  exact ⟨V,hv,⟨e ≪≫ coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => unit V.toScheme)⟩⟩

lemma basicOfFactor {M : X.Modules} (hM : IsLineBundle M) (s : Γ(M,⊤))
    {V : X.Opens} (t : Γ(M,V)) (a : Γ(X,V)) (e : res V s = a • t)
    (x : X) (hx : x ∈ V) (hs : x ∈ nonvanishing s) : x ∈ X.basicOpen a := by
  obtain ⟨U,hu,m,hm⟩ := affineFrame ⟨M,hM⟩ x
  let W := V ⊓ U.1
  have i : W ≤ V := inf_le_left
  have j : W ≤ U.1 := inf_le_right
  let r := X.presheaf.map (homOfLE i).op
  obtain ⟨c,hc⟩ := ((SchemeFoundations.LineBundles.isIso_sectionMap_iff _).mp hm W j).2
    (M.presheaf.map (homOfLE i).op t)
  have eq : res W s = (r a * c) • SchemeFoundations.LineBundleSpecs.restrictSection (homOfLE j) m := by
    rw [← smul_smul]
    refine Eq.trans ?_ (congrArg (fun b : Γ(M,W) => r a • b) hc.symm)
    have h := congrArg (M.presheaf.map (homOfLE i).op) e
    rw [M.map_smul] at h
    refine Eq.trans ?_ h
    exact (M.presheaf.map_comp_apply (homOfLE (show V ≤ ⊤ from le_top)).op (homOfLE i).op s)
  have hh := (SchemeFoundations.LineBundles.nonvanishing_criterion hM s m hm le_top j
    _ eq x ⟨hx,hu⟩).mp hs
  rw [Scheme.basicOpen_mul] at hh
  have ha : x ∈ X.basicOpen (X.presheaf.map (homOfLE i).op a) := hh.1
  rw [Scheme.basicOpen_res] at ha
  exact ha.2

lemma singleBasis (p : X ⟶ B) {M : X.Modules} (hM : IsLineBundle M)
    (hr : IsLocallyFreeOfRank ((Scheme.Modules.pushforward p).obj M) 1)
    (s : Γ(M,⊤)) (h : ∀ t : B, ∃ x : X, p x = t ∧ x ∈ nonvanishing s) :
    Function.Bijective (fun a : Γ(B,⊤) => p.appTop a • s) := by
  let N := (Scheme.Modules.pushforward p).obj M
  let z : Γ(N,⊤) := s
  have hz : nonvanishing z = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨x,rfl,hx⟩ := h t
    obtain ⟨U,hu,m,hm⟩ := affineFrame ⟨N,rankOneLine hr⟩ (p x)
    obtain ⟨a,ha⟩ := (SchemeFoundations.CartierDivisorRestrictionSequences.frame_bijective m hm).2 (res U.1 z)
    apply coeffOpen z m hm a ha.symm
    change x ∈ p ⁻¹ᵁ B.basicOpen a
    rw [Scheme.preimage_basicOpen]
    exact basicOfFactor hM s (V := p ⁻¹ᵁ U.1) m (p.app U.1 a) ha.symm x hu hx
  have hi : IsIso (sectionMap z) := by
    have hv := SchemeFoundations.RepresentableProjectivePoints.nonvanishing_frame z
    change IsIso (sectionMap (res (nonvanishing z) z)) at hv
    rw [hz] at hv
    exact (congrArg (fun t : Γ(N,⊤) => IsIso (sectionMap t)) (SchemeFoundations.LineBundles.restrictSection_self z)).mp hv
  exact SchemeFoundations.CartierDivisorRestrictionSequences.frame_bijective z hi

lemma firstBasis (b : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D) :
    Function.Bijective (fun a : Γ(B,⊤) => F.π.appTop a • powerSection (asSection _ s.eval) 1) := by
  let z := asSection _ s.eval
  have hl := LineMaps.operations.2.2.2.1 _ _ (LineMaps.operations.2.2.1 _ _ s.M.property) (.ofNat 1)
  have hr := (allImages F b D hD s hs 1 le_rfl).1
  exact singleBasis F.π hl hr (powerSection z 1) (by
    intro t
    obtain ⟨x,hx,ha⟩ := fibreAway b F t
    rw [← hD] at ha
    refine ⟨x,hx,?_⟩
    have hv : IsIso (sectionMap (res (nonvanishing z) (powerSection z 1))) := by
      rw [resPower]
      exact powerFrame _ (SchemeFoundations.RepresentableProjectivePoints.nonvanishing_frame z) _
    exact SchemeFoundations.RepresentableProjectivePoints.frame_le_nonvanishing
      le_top (powerSection z 1) hv (canonicalOpen s D hs x ha))
end GeoVolumeTwo.EllipticPoles

namespace GeoVolumeTwo.EllipticPoles
open Specs.GeoVolumeTwo.EllipticPoles
  (powerSection res Normalized Monomials BasisOver UniversalBasis Chart)
open Specs.GeoVolumeTwo.LineMaps (asSection)
open Specs.GeoVolumeTwo.PoleFiltrationBases (step)
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection Tuple HasChartCoordinates)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open SchemeFoundations.LineBundleSpecs (Generates)
set_option backward.isDefEq.respectTransparency false
variable {B X : Scheme.{u}}

/-- Only left exactness is needed to identify the preceding step of the
pole filtration with the sections vanishing along the origin. -/
lemma leftSections {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    Function.Injective (S.f.app ⊤) ∧ Function.Exact (S.f.app ⊤) (S.g.app ⊤) := by
  let F := SchemeFoundations.DerivedSchemeSections.sections (⊤ : X.Opens)
  have := hS.mono_f
  have he := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
  exact ⟨(ModuleCat.mono_iff_injective (F.map S.f)).mp inferInstance,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mp he⟩

lemma poleStepExact (o : B ⟶ X) [IsClosedImmersion o] (s : RegularSection X)
    (D : EffectiveCartier X) (ho : D.val = o.ker) (hs : Defines s D) (n : ℕ) :
    let z := asSection _ s.eval
    Function.Injective (step z n) ∧ ∀ t, (∃ r, step z n r = t) ↔ pullSection o t = 0 := by
  intro z
  obtain ⟨w,hS⟩ := poleSequence o s D ho hs n
  obtain ⟨hi,he⟩ := leftSections hS
  have h : step z n = fun t => (poleStep z n).app ⊤ t := by
    funext t
    rw [poleStep_app, show res ⊤ z = z from SchemeFoundations.LineBundles.restrictSection_self z]
  rw [h]
  exact ⟨hi, fun t => (he t).symm⟩

/-- Apply the filtration argument to the actual tensor powers and the
normalized sections of the pole line. -/
lemma poleBases (b : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D)
    (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤))
    (hn : Normalized F.origin x y) :
    let z := asSection _ s.eval
    ∃ (v : Fin 3 → Γ(tensorPower (dual s.M.val) 3,⊤))
      (w : Fin 6 → Γ(tensorPower (dual s.M.val) 6,⊤)),
      v 0 = powerSection z 3 ∧ v 2 = y ∧ BasisOver F.π v ∧ BasisOver F.π w ∧
      Monomials z x y v w := by
  intro z
  obtain ⟨V,e,he,a,c,hx,hy,h,ha,hc⟩ := hn
  have := (cartier _ b F).1
  have hL := LineMaps.operations.2.2.1 _ _ s.M.property
  exact PoleFiltrationBases.orderedBases F.π F.origin F.section_eq _ hL z
    (fun _ e => powerSection e) (fun i j r t => mulSec i j r t)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun U t n => resPower U t n)
    (fun i j r t _ f _ => resMul i j r t f)
    (firstBasis b F D hD s hs) (fun n _ _ => poleStepExact F.origin s D hD hs n)
    x y V e he a c hx hy h ha hc

/-- The direct image comparison carries each ordered basis to the tuple
of pulled sections, including over non-flat affine test schemes. -/
lemma universalPoleBasis [IsAffine B] (b : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D) (m : ℕ) (hm : 1 ≤ m)
    (v : Fin m → Γ(tensorPower (dual s.M.val) m,⊤)) (hv : BasisOver F.π v) :
    UniversalBasis F.π v := by
  have := F.proper
  have : Smooth F.π := by
    have := F.smooth
    exact SmoothOfRelativeDimension.smooth 1 F.π
  have hL := LineMaps.operations.2.2.2.1 _ _ (LineMaps.operations.2.2.1 _ _ s.M.property) (.ofNat m)
  obtain ⟨hr,_,hc⟩ := allImages F b D hD s hs m hm
  refine ⟨hv,?_⟩
  intro T _ g
  have sq := IsPullback.of_hasPullback F.π g
  exact PoleBasisChange.transport F.π _ hL m hm v hr hv sq (hc sq 0)

/-- The degree-three line is very ample on each geometric fibre. Its
complete basis gives the specified map on that fibre. -/
lemma closedPoleMap (b : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D)
    (v : Fin 3 → Γ(tensorPower (dual s.M.val) 3,⊤)) (hv : UniversalBasis F.π v)
    (C : StandardCharts B 2) (i : Over.mk F.π ⟶ projectiveSpace B 2)
    (h : IsLineBundle (tensorPower (dual s.M.val) 3))
    (gen : Generates (tensorPower (dual s.M.val) 3) (fun j : ULift.{u} (Fin 3) => v j.down))
    (hi : HasChartCoordinates C (T := Over.mk F.π) (⟨⟨_,h⟩,v,gen⟩ : Tuple F.E 2) i) :
    IsClosedImmersion i.left := by
  have := F.proper
  have : IsProper (Over.mk F.π).hom := F.proper
  have : IsProper (projectiveSpace B 2).hom :=
    SchemeFoundations.ProperProjectiveSpace.isProper B 2
  apply closedOver i
  intro K _ _ g
  obtain ⟨hM,_,_,_,ha⟩ := geometricPoles b F D hD s hs 3 (by decide) K g
  exact PoleFibreEmbedding.closedOnFibre F.π C ⟨⟨_,h⟩,v,gen⟩ i hi g hM (ha le_rfl) (hv.2 _ g)

lemma chartOfPair [IsAffine B] (b : B ⟶ base) (F : Family B) (pair : HasPair F) :
    Chart F.π F.origin := by
  obtain ⟨D,hD,s,hs,x,y,hn⟩ := pair
  obtain ⟨v,w,h₀,h₂,hv,hw,hm⟩ := poleBases b F D hD s hs x y hn
  have uv := universalPoleBasis b F D hD s hs 3 (by decide) v hv
  have uw := universalPoleBasis b F D hD s hs 6 (by decide) w hw
  have := (cartier _ b F).1
  have gen := tripleGenerates F.origin s D hD hs x y hn v h₀ h₂
  have h := LineMaps.operations.2.2.2.1 _ _ (LineMaps.operations.2.2.1 _ _ s.M.property) (.ofNat 3)
  let t : Tuple F.E 2 := ⟨⟨_,h⟩,v,gen⟩
  obtain ⟨C⟩ := LineMaps.projective.1 B 2
  obtain ⟨i,hi,_⟩ := LineMaps.projective.2.2.2.1 C (Over.mk F.π) t
  exact ⟨D,hD,s,hs,x,y,v,w,hn,hm,uv,uw,C,i,h,gen,
    closedPoleMap b F D hD s hs v uv C i h gen hi,hi⟩

theorem charts : Specs.GeoVolumeTwo.EllipticPoles.charts.{u} := by
  intro B b F q
  obtain ⟨V,hq,pair⟩ := localPair b F q
  have : IsAffine V.1.toScheme := V.2
  exact ⟨V,hq,chartOfPair (V.1.ι ≫ b) (change F V.1.ι) pair⟩

end GeoVolumeTwo.EllipticPoles
