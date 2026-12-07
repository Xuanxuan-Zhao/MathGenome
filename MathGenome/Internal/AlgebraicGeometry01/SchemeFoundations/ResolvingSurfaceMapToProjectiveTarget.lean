import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Resolution of a map to a relative projective target by closed-point blowups. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry Classical

universe u v

namespace SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget

open Specs.SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget
open Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open Specs.SchemeFoundations.BlowupOfIdeal (blowup imageIdeal)
open Specs.SchemeFoundations.ClosedSubschemes (idealStalk)
open Specs.SchemeFoundations.RelativeProjectiveSpace
open SchemeFoundations.PrincipalizingRegularSurfaceIdeals

noncomputable section

set_option backward.isDefEq.respectTransparency false

open private pointIdeal_support from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private absoluteComparison integerRing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

private theorem restrict_isIso_of_le {X Y : Scheme.{u}} (f : Y ⟶ X)
    {U V : X.Opens} (h : U ≤ V) [IsIso (f ∣_ V)] : IsIso (f ∣_ U) := by
  have hp : IsPullback (f ∣_ U) (Y.homOfLE (f.preimage_mono h)) (X.homOfLE h) (f ∣_ V) := by
    apply IsOpenImmersion.isPullback
    · exact (morphismRestrict_homOfLE f U V h).symm
    · rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE,
        ← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
  exact hp.isIso_fst_of_isIso

private theorem sequence_restrict_isIso {X W : Scheme.{u}} {U : X.Opens}
    {f : W ⟶ X} {n : ℕ} (h : PointBlowupSequence X (U : Set X)ᶜ W f n) :
    IsIso (f ∣_ U) := by
  induction h with
  | nil => rw [morphismRestrict_id]; infer_instance
  | @snoc T g m seq p hp hpu _ _ _ _ ih =>
    let b := blowup T (pointIdeal T p)
    have hle : g ⁻¹ᵁ U ≤ (pointIdeal T p).support.compl := by
      intro y hy
      change y ∉ ((pointIdeal T p).support : Set T)
      rw [pointIdeal_support hp]
      rintro (rfl : y = p)
      exact hpu hy
    haveI : IsIso (b.hom ∣_ (pointIdeal T p).support.compl) :=
      SchemeFoundations.BlowupUniversalProperty.offCenter T _
    haveI : IsIso (b.hom ∣_ g ⁻¹ᵁ U) := restrict_isIso_of_le b.hom hle
    rw [morphismRestrict_comp]
    infer_instance

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem projective_isSeparated {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n) :
    IsSeparated (projectiveSpace S n).hom := by
  obtain ⟨g, hg, _⟩ := absoluteComparison S n C.pieces C.gluing
  haveI : IsSeparated (affineProj integerRing n).hom := by
    let A : CommRingCat.{u} := integerRing
    let G := grading A n
    change IsSeparated (Proj.toSpecZero G ≫ Spec.map
      (CommRingCat.ofHom (Specs.SchemeFoundations.ProjAffineBaseChange.scalarToZero G)))
    infer_instance
  exact MorphismProperty.of_isPullback hg inferInstance

section Denominators

variable {R A K : Type u} [CommRing R] [CommRing A] [Field K]

/-- Elements whose product with the given fraction is regular. -/
private def denominator (f : R →+* K) (a : K) : Ideal R where
  carrier := {r | ∃ b, f b = f r * a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨b + c, by simp [hb, hc, add_mul]⟩
  smul_mem' := by
    rintro r x ⟨b, hb⟩
    exact ⟨r * b, by simp [hb, mul_assoc, smul_eq_mul]⟩

private theorem map_denominator [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    (f : A →+* K) (a : K) :
    (denominator (f.comp (algebraMap R A)) a).map (algebraMap R A) = denominator f a := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    rintro r ⟨b, hb⟩
    exact ⟨algebraMap R A b, hb⟩
  · rintro x ⟨y, hy⟩
    obtain ⟨r, s, hr⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨b, t, hb⟩ := IsLocalization.exists_mk'_eq M y
    have hr' : x * algebraMap R A (s : R) = algebraMap R A r := by
      rw [← hr, IsLocalization.mk'_spec]
    have hb' : y * algebraMap R A (t : R) = algebraMap R A b := by
      rw [← hb, IsLocalization.mk'_spec]
    rw [← hr, IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨t, t.2, b * s, ?_⟩
    change f (algebraMap R A (b * s)) = f (algebraMap R A (t * r)) * a
    simp only [map_mul, ← hr', ← hb', hy]
    ring

private theorem map_iInf_ideal [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    {ι : Type*} [Finite ι] (I : ι → Ideal R) :
    (⨅ i, I i).map (algebraMap R A) = ⨅ i, (I i).map (algebraMap R A) := by
  classical
  letI := Fintype.ofFinite ι
  simpa only [Finset.inf_univ_eq_iInf, IsLocalization.mapFrameHom_apply, Function.comp_def] using
    map_finset_inf (IsLocalization.mapFrameHom M A) Finset.univ I

end Denominators


/-- The ideal sheaf of denominators of a rational function. -/
private def denominatorSheaf {X : Scheme.{u}} [IsIntegral X]
    (a : X.functionField) : X.IdealSheafData where
  ideal U := if h : Nonempty U.1 then denominator (X.germToFunctionField U.1).hom a else ⊤
  map_ideal_basicOpen U r := by
    classical
    simp only [Scheme.affineBasicOpen_coe]
    by_cases hv : Nonempty (X.basicOpen r)
    · letI := hv
      letI : Nonempty U.1 := hv.map (fun z ↦ ⟨z.1, X.basicOpen_le r z.2⟩)
      simp only [dite_eq_left hv, dite_eq_left (show Nonempty U.1 from inferInstance)]
      letI : IsLocalization.Away r Γ(X, X.basicOpen r) := U.2.isLocalization_basicOpen r
      have e : (X.germToFunctionField (X.basicOpen r)).hom.comp
          (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r)) = (X.germToFunctionField U.1).hom := by
        change ((X.presheaf.map (homOfLE (X.basicOpen_le r)).op) ≫
          X.germToFunctionField (X.basicOpen r)).hom = _
        unfold Scheme.germToFunctionField
        rw [X.presheaf.germ_res]
      change (denominator (X.germToFunctionField U.1).hom a).map
        (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r)) =
          denominator (X.germToFunctionField (X.basicOpen r)).hom a
      rw [← e]
      exact map_denominator (Submonoid.powers r) (X.germToFunctionField (X.basicOpen r)).hom a
    · have he : X.basicOpen r = ⊥ := by
        apply SetLike.ext
        intro z
        exact ⟨fun hz ↦ (hv ⟨⟨z, hz⟩⟩).elim, fun hz ↦ hz.elim⟩
      haveI : Subsingleton Γ(X, X.basicOpen r) := by rw [he]; infer_instance
      exact Subsingleton.elim _ _

set_option maxHeartbeats 800000 in
private theorem denominatorSheaf_stalk {X : Scheme.{u}} [IsIntegral X]
    (a : X.functionField) (x : X) :
    idealStalk (denominatorSheaf a) x =
      denominator (algebraMap (X.presheaf.stalk x) X.functionField) a := by
  obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  let y : U := ⟨x, hx⟩
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk y
  haveI := hU.isLocalization_stalk y
  have e : (algebraMap (X.presheaf.stalk x) X.functionField).comp
      (algebraMap Γ(X, U) (X.presheaf.stalk x)) = (X.germToFunctionField U).hom := by
    exact RingHom.ext fun z ↦ X.algebraMap_germ_eq_germToFunctionField hx z
  have hden : (denominatorSheaf a).ideal ⟨U, hU⟩ =
      denominator (X.germToFunctionField U).hom a := by
    simp only [denominatorSheaf, dite_eq_left (show Nonempty U from inferInstance)]
  rw [idealStalk_eq_map _ ⟨U, hU⟩ hx, hden]
  change (denominator (X.germToFunctionField U).hom a).map
    (algebraMap Γ(X, U) (X.presheaf.stalk x)) = _
  rw [← e]
  exact map_denominator (hU.primeIdealOf y).asIdeal.primeCompl _ a

section Coordinates

variable {R K : Type u} [CommRing R] [Field K] {ι : Type v}

private def coordinateIdeal (f : R →+* K) (a : ι → K) (i : ι) : Ideal R :=
  if a i = 0 then ⊥ else ⨅ k, denominator f (a k / a i)

private theorem mem_coordinateIdeal {f : R →+* K} {a : ι → K} {i : ι} {r : R}
    (hi : a i ≠ 0) :
    r ∈ coordinateIdeal f a i ↔ ∀ j, ∃ b : R, f b = f r * (a j / a i) := by
  rw [coordinateIdeal, ite_eq_right hi, Submodule.mem_iInf]
  rfl

private def coordinateIdealSheaf {X : Scheme.{u}} [IsIntegral X]
    (a : ι → X.functionField) (i : ι) : X.IdealSheafData :=
  if a i = 0 then ⊥ else ⨅ k, denominatorSheaf (a k / a i)

/-- The product of the fractional ideal generated by the coordinates and
its inverse. The summands multiply that inverse by each coordinate.
In factorial stalks, this divides out the common codimension-one factor. -/
private def baseIdeal {X : Scheme.{u}} [IsIntegral X]
    (a : ι → X.functionField) : X.IdealSheafData :=
  ⨆ i, coordinateIdealSheaf a i

private theorem baseIdeal_stalk {X : Scheme.{u}} [IsIntegral X] [Finite ι]
    (a : ι → X.functionField) (x : X) :
    idealStalk (baseIdeal a) x =
      ⨆ i, coordinateIdeal (algebraMap (X.presheaf.stalk x) X.functionField) a i := by
  obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let y : U := ⟨x, hx⟩
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk y
  haveI := hU.isLocalization_stalk y
  rw [idealStalk_eq_map _ ⟨U, hU⟩ hx]
  simp only [baseIdeal, Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.map_iSup]
  apply iSup_congr
  intro i
  by_cases hi : a i = 0
  · simp [coordinateIdealSheaf, coordinateIdeal, hi]
  · simp only [coordinateIdealSheaf, coordinateIdeal, ite_eq_right hi, Scheme.IdealSheafData.ideal_iInf,
      iInf_apply]
    change (⨅ k, (denominatorSheaf (a k / a i)).ideal ⟨U, hU⟩).map
      (algebraMap Γ(X, U) (X.presheaf.stalk x)) = _
    rw [map_iInf_ideal (hU.primeIdealOf y).asIdeal.primeCompl]
    apply iInf_congr
    intro k
    exact (idealStalk_eq_map (denominatorSheaf (a k / a i)) ⟨U, hU⟩ hx).symm.trans
      (denominatorSheaf_stalk (a k / a i) x)

private theorem coordinateIdeal_mul_ratio {f : R →+* K} {a : ι → K} {i : ι} {r : R}
    (hi : a i ≠ 0) (hr : r ∈ coordinateIdeal f a i) (j : ι) :
    ∃ b ∈ coordinateIdeal f a j, f b = f r * (a j / a i) := by
  by_cases hj : a j = 0
  · exact ⟨0, zero_mem _, by simp [hj]⟩
  · obtain ⟨b, hb⟩ := (mem_coordinateIdeal hi).mp hr j
    refine ⟨b, (mem_coordinateIdeal hj).mpr (fun k ↦ ?_), hb⟩
    obtain ⟨c, hc⟩ := (mem_coordinateIdeal hi).mp hr k
    refine ⟨c, ?_⟩
    rw [hc, hb]
    field_simp

private theorem exists_generator_of_iSup_map {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] (g : R →+* A) (I : ι → Ideal R) {c : A} (hc : c ≠ 0)
    (h : (⨆ i, (I i).map g) = Ideal.span {c}) :
    ∃ i r, r ∈ I i ∧ g r ≠ 0 ∧ Ideal.span {g r} = Ideal.span {c} := by
  by_contra! hn
  have hle : (⨆ i, (I i).map g) ≤ Ideal.span {c} * IsLocalRing.maximalIdeal A := by
    refine iSup_le fun i ↦ Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    have hm : g r ∈ Ideal.span ({c} : Set A) :=
      h ▸ le_iSup (fun i ↦ (I i).map g) i (Ideal.mem_map_of_mem g hr)
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hm
    change g r ∈ Ideal.span {c} * IsLocalRing.maximalIdeal A
    refine Ideal.mem_span_singleton_mul.mpr ⟨v, ?_, hv.symm⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have he : Ideal.span {g r} = Ideal.span {c} :=
      hv.symm ▸ Ideal.span_singleton_mul_right_unit hu c
    exact hn i r hr (hv ▸ mul_ne_zero hc hu.ne_zero) he
  rw [h] at hle
  obtain ⟨v, hv, he⟩ := Ideal.mem_span_singleton_mul.mp
    (hle (Ideal.mem_span_singleton_self c))
  have hv' : v = 1 := mul_left_cancel₀ hc (he.trans (mul_one c).symm)
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr (hv' ▸ hv))

/-- Once the extended base ideal has a nonzero generator, one of the
coordinate charts has all its ratios in the extension ring. -/
private theorem ratios_of_principal_baseIdeal {A L : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [Field L] {f : R →+* K} (g : R →+* A) (j : K →+* L) (k : A →+* L)
    (e : j.comp f = k.comp g) (hk : Function.Injective k) (a : ι → K)
    {c : A} (hc : c ≠ 0)
    (h : (⨆ i, (coordinateIdeal f a i).map g) = Ideal.span {c}) :
    ∃ i, a i ≠ 0 ∧ ∀ t, ∃ b : A, k b = j (a t / a i) := by
  obtain ⟨i, r, hr, hrg, hgen⟩ := exists_generator_of_iSup_map g _ hc h
  have hi : a i ≠ 0 := by
    intro hz
    have hr0 : r = 0 := by simpa [coordinateIdeal, hz] using hr
    exact hrg (by simp [hr0])
  refine ⟨i, hi, fun t ↦ ?_⟩
  obtain ⟨v, hv, he⟩ := coordinateIdeal_mul_ratio hi hr t
  have hm : g v ∈ Ideal.span ({g r} : Set A) := by
    rw [hgen, ← h]
    exact le_iSup (fun t ↦ (coordinateIdeal f a t).map g) t (Ideal.mem_map_of_mem g hv)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨b, mul_left_cancel₀ (show k (g r) ≠ 0 from fun hz ↦ hrg (hk (hz.trans k.map_zero.symm))) ?_⟩
  have compat (w : R) : j (f w) = k (g w) := DFunLike.congr_fun e w
  rw [← map_mul, ← hb, ← compat, he, map_mul, compat]

end Coordinates

section ProjectiveCoordinates

variable {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
local notation "Pₛ" => Over.left (projectiveSpace S n)

/-- The value of a standard affine coordinate on a local test scheme. -/
private def chartValue {R : CommRingCat.{u}} [IsLocalRing R] (g : Spec R ⟶ Pₛ)
    {i : Fin (n + 1)} (hi : g (IsLocalRing.closedPoint R) ∈ C.opens i) (j : Fin (n + 1)) : R :=
  (Scheme.stalkClosedPointTo g) ((Pₛ).presheaf.germ (C.opens i) _ hi (C.coord i j))

private theorem chartValue_appLE {R : CommRingCat.{u}} [IsLocalRing R] (g : Spec R ⟶ Pₛ)
    {i : Fin (n + 1)} (hi : g (IsLocalRing.closedPoint R) ∈ C.opens i)
    (h : ⊤ ≤ g ⁻¹ᵁ C.opens i) (j : Fin (n + 1)) :
    chartValue C g hi j = (Scheme.ΓSpecIso R).hom (g.appLE (C.opens i) ⊤ h (C.coord i j)) := by
  unfold chartValue
  rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo]
  rfl

private theorem chartValue_comp {R A : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing A]
    (φ : R ⟶ A) (g : Spec R ⟶ Pₛ) {i : Fin (n + 1)}
    (hi : g (IsLocalRing.closedPoint R) ∈ C.opens i) (j : Fin (n + 1)) :
    ∃ h : (Spec.map φ ≫ g) (IsLocalRing.closedPoint A) ∈ C.opens i,
      chartValue C (Spec.map φ ≫ g) h j = φ (chartValue C g hi j) := by
  have hr := Scheme.preimage_eq_top_of_closedPoint_mem g hi
  have hq : ⊤ ≤ (Spec.map φ ≫ g) ⁻¹ᵁ C.opens i := by
    rw [Scheme.Hom.comp_preimage, hr, TopologicalSpace.Opens.map_top]
  refine ⟨hq trivial, ?_⟩
  rw [chartValue_appLE C _ _ hq, chartValue_appLE C _ hi hr.ge]
  have eq := Scheme.Hom.appLE_comp_appLE (Spec.map φ) g (C.opens i) ⊤ ⊤ hr.ge
    (by simp : ⊤ ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec R).Opens))
  rw [← eq]
  simp only [CommRingCat.comp_apply]
  change (Scheme.ΓSpecIso A).hom ((Spec.map φ).appTop _) = _
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]

private theorem chartValue_isUnit_iff {R : CommRingCat.{u}} [IsLocalRing R]
    (g : Spec R ⟶ Pₛ) {i : Fin (n + 1)}
    (hi : g (IsLocalRing.closedPoint R) ∈ C.opens i) (j : Fin (n + 1)) :
    IsUnit (chartValue C g hi j) ↔ g (IsLocalRing.closedPoint R) ∈ C.opens j := by
  unfold chartValue
  let f := Scheme.stalkClosedPointTo g
  change IsUnit (f.hom _) ↔ _
  rw [show IsUnit (f.hom ((Pₛ).presheaf.germ _ _ hi (C.coord i j))) ↔
      IsUnit ((Pₛ).presheaf.germ _ _ hi (C.coord i j)) from
    ⟨isUnit_of_map_unit f.hom _, IsUnit.map f.hom⟩]
  rw [← Scheme.mem_basicOpen Pₛ (C.coord i j) _ hi,
    SchemeFoundations.RelativeProjectiveSpace.standardCharts_overlapOpen C i j]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hi, h⟩⟩

private theorem chartValue_overlap {R : CommRingCat.{u}} [IsLocalRing R]
    (g : Spec R ⟶ Pₛ) {i j : Fin (n + 1)}
    (hi : g (IsLocalRing.closedPoint R) ∈ C.opens i)
    (hj : g (IsLocalRing.closedPoint R) ∈ C.opens j) (k : Fin (n + 1)) :
    chartValue C g hj k * chartValue C g hi j = chartValue C g hi k := by
  have hh := congrArg ((Pₛ).presheaf.germ (C.opens i ⊓ C.opens j) _
    (show g (IsLocalRing.closedPoint R) ∈ C.opens i ⊓ C.opens j from ⟨hi, hj⟩)) (C.overlap i j k)
  simp only [map_mul, TopCat.Presheaf.germ_res_apply] at hh
  exact (map_mul (Scheme.stalkClosedPointTo g).hom _ _).symm.trans
    (congrArg (Scheme.stalkClosedPointTo g) hh)

private theorem generic_coordinates {K : Type u} [Field K]
    (g : Spec (CommRingCat.of K) ⟶ Pₛ) :
    ∃ (a : Fin (n + 1) → K) (i₀ : Fin (n + 1)), a i₀ = 1 ∧
      (∀ i, a i ≠ 0 ↔ g (IsLocalRing.closedPoint K) ∈ C.opens i) ∧
      ∀ i (hi : g (IsLocalRing.closedPoint K) ∈ C.opens i) j,
        chartValue C g hi j = a j / a i := by
  obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (C.cover.ge (show g (IsLocalRing.closedPoint K) ∈ (⊤ : (Pₛ).Opens) from trivial))
  let a := chartValue C g hi₀
  have ha (i) := (isUnit_iff_ne_zero.symm.trans (chartValue_isUnit_iff C g hi₀ i))
  refine ⟨a, i₀, ?_, ha, fun i hi j ↦ ?_⟩
  · simp [a, chartValue, C.self]
  · exact (eq_div_iff ((ha i).mpr hi)).2 (chartValue_overlap C g hi₀ hi j)

end ProjectiveCoordinates

section GenericPoint

variable {X : Scheme.{u}} [IsIntegral X]

private def toStalk (x : X) : Spec X.functionField ⟶ Spec (X.presheaf.stalk x) :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))

@[reassoc]
private theorem toStalk_fromSpecStalk (x : X) :
    toStalk x ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
  X.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)

private theorem generic_mem {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  (genericPoint_specializes x).mem_open U.isOpen hx

private theorem generic_stalk_dominant :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨(show Dense {genericPoint X} from dense_iff_closure_eq.mpr (genericPoint_closure X)).mono ?_⟩
  rw [Set.singleton_subset_iff]
  exact ⟨IsLocalRing.closedPoint X.functionField, X.fromSpecStalk_closedPoint⟩

private theorem restrict_toStalk {U : X.Opens} {x : X} (hx : x ∈ U) :
    toStalk x ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem (genericPoint X) (generic_mem hx) := by
  rw [← cancel_mono U.ι]
  simp [toStalk_fromSpecStalk]

private theorem generic_appTop {U : X.Opens} (hη : genericPoint X ∈ U) :
    (U.fromSpecStalkOfMem (genericPoint X) hη).appTop ≫ (Scheme.ΓSpecIso X.functionField).hom =
      U.topIso.hom ≫ X.presheaf.germ U (genericPoint X) hη := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom, ← Scheme.toSpecΓ_naturality]
  rw [← cancel_mono (Spec.map U.topIso.inv), Category.assoc, Category.assoc,
    ← Scheme.Opens.toSpecΓ, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  exact U.fromSpecStalkOfMem_toSpecΓ _ _

omit [IsIntegral X] in
private theorem exists_common_germs {ι : Type v} [Finite ι] {x : X}
    (b : ι → X.presheaf.stalk x) :
    ∃ (V : X.Opens) (hxV : x ∈ V) (s : ι → Γ(X, V)),
      ∀ i, X.presheaf.germ V x hxV (s i) = b i := by
  choose U hU s hs using fun i ↦ X.presheaf.exists_germ_eq (b i)
  let V := ⨅ i, U i
  have hV : x ∈ V := by change x ∈ (V : Set X); rw [Opens.coe_iInf]; exact Set.mem_iInter.mpr hU
  refine ⟨V, hV, fun i ↦ X.presheaf.map (homOfLE (iInf_le U i)).op (s i), fun i ↦ ?_⟩
  rw [X.presheaf.germ_res_apply, hs]

end GenericPoint

section LocalMaps

variable {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
local notation "Pₛ" => Over.left (projectiveSpace S n)

private theorem chartValue_factor {R : CommRingCat.{u}} [IsLocalRing R]
    {i : Fin (n + 1)} (v : Spec R ⟶ (C.opens i).toScheme)
    (h : (v ≫ (C.opens i).ι) (IsLocalRing.closedPoint R) ∈ C.opens i)
    (j : Fin (n + 1)) :
    chartValue C _ h j = (Scheme.ΓSpecIso R).hom
      (v.appTop ((C.opens i).topIso.inv (C.coord i j))) := by
  have hv : ⊤ ≤ (v ≫ (C.opens i).ι) ⁻¹ᵁ C.opens i := by
    rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, TopologicalSpace.Opens.map_top]
  rw [chartValue_appLE C _ _ hv]
  let U := C.opens i
  have he : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    simp only [Scheme.Opens.ι, Scheme.ofRestrict_appLE]
    rfl
  have eq := Scheme.Hom.appLE_comp_appLE v U.ι U ⊤ ⊤ U.ι_preimage_self.ge
    (by simp : ⊤ ≤ v ⁻¹ᵁ (⊤ : U.toScheme.Opens))
  rw [← eq, he]
  rfl

private theorem local_map_of_ratios {X : Scheme.{u}} [IsIntegral X] (x : X)
    (p : X ⟶ S) (g : Spec X.functionField ⟶ Pₛ)
    (hg : g ≫ (projectiveSpace S n).hom = X.fromSpecStalk (genericPoint X) ≫ p)
    {i : Fin (n + 1)} (hi : g (IsLocalRing.closedPoint X.functionField) ∈ C.opens i)
    (b : Fin (n + 1) → X.presheaf.stalk x)
    (hb : ∀ j, algebraMap (X.presheaf.stalk x) X.functionField (b j) = chartValue C g hi j) :
    ∃ (V : X.Opens) (hx : x ∈ V) (k : V.toScheme ⟶ Pₛ),
      k ≫ (projectiveSpace S n).hom = V.ι ≫ p ∧
        V.fromSpecStalkOfMem (genericPoint X) (generic_mem hx) ≫ k = g := by
  obtain ⟨V, hx, s, hs⟩ := exists_common_germs (X := X) (x := x) (ι := Fin (n + 1)) b
  obtain ⟨e, he, hcoords⟩ := C.affineCoordinates i
  let α := C.affineIso i ≪≫ e
  let v := AffineSpace.homOfVector (V.ι ≫ p)
    (fun j : ULift.{u} (CoordinateIndices i) ↦ V.topIso.inv (s j.down.1))
  let k₀ := v ≫ α.inv
  let l := V.fromSpecStalkOfMem (genericPoint X) (generic_mem hx)
  have hα : α.hom ≫ AffineSpace (ULift.{u} (CoordinateIndices i)) S ↘ S =
      (C.opens i).ι ≫ (projectiveSpace S n).hom := by
    simpa only [α, Iso.trans_hom, Category.assoc, he] using C.over i
  have hk₀ : k₀ ≫ (C.opens i).ι ≫ (projectiveSpace S n).hom = V.ι ≫ p := by
    rw [← hα]
    simp [k₀, v, Category.assoc]
  refine ⟨V, hx, k₀ ≫ (C.opens i).ι, by simpa using hk₀, ?_⟩
  have hg₀ : ⊤ ≤ g ⁻¹ᵁ C.opens i := (Scheme.preimage_eq_top_of_closedPoint_mem g hi).ge
  let g₀ := IsOpenImmersion.lift (C.opens i).ι g (by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨g z, hg₀ trivial⟩, rfl⟩)
  have hfac : g₀ ≫ (C.opens i).ι = g := IsOpenImmersion.lift_fac _ _ _
  have eq : l ≫ k₀ = g₀ := by
    rw [← cancel_mono α.hom]
    apply AffineSpace.hom_ext
    · simp only [Category.assoc, hα, hk₀, Scheme.Opens.fromSpecStalkOfMem_ι_assoc, l]
      rw [← Category.assoc, hfac, hg]
    · intro j
      have hc : α.hom.appTop (AffineSpace.coord S j) =
          (C.opens i).topIso.inv (C.coord i j.down.1) := by
        apply (C.opens i).topIso.commRingCatIsoToRingEquiv.injective
        change (C.opens i).topIso.hom (α.hom.appTop _) =
          (C.opens i).topIso.hom ((C.opens i).topIso.inv _)
        have hInv : (C.opens i).topIso.hom ((C.opens i).topIso.inv (C.coord i j.down.1)) =
            C.coord i j.down.1 :=
          congrArg (fun m : Γ(Pₛ, C.opens i) ⟶ Γ(Pₛ, C.opens i) ↦ m (C.coord i j.down.1))
            (C.opens i).topIso.inv_hom_id
        rw [hInv]
        exact hcoords j.down
      have hval (g' : Spec X.functionField ⟶ Pₛ) (e : g₀ ≫ (C.opens i).ι = g')
          (h' : g' (IsLocalRing.closedPoint X.functionField) ∈ C.opens i) :
          chartValue C g' h' j.down.1 = (Scheme.ΓSpecIso X.functionField).hom
            (g₀.appTop ((C.opens i).topIso.inv (C.coord i j.down.1))) := by
        subst g'
        exact chartValue_factor C g₀ h' j.down.1
      apply (Scheme.ΓSpecIso X.functionField).commRingCatIsoToRingEquiv.injective
      change (Scheme.ΓSpecIso X.functionField).hom
        (((l ≫ k₀) ≫ α.hom).appTop (AffineSpace.coord S j)) =
        (Scheme.ΓSpecIso X.functionField).hom ((g₀ ≫ α.hom).appTop (AffineSpace.coord S j))
      rw [Category.assoc, show k₀ ≫ α.hom = v by simp [k₀], Scheme.Hom.comp_appTop,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
        AffineSpace.homOfVector_appTop_coord, hc, ← hval g hfac hi]
      change (l.appTop ≫ (Scheme.ΓSpecIso X.functionField).hom) (V.topIso.inv (s j.down.1)) = _
      have hInv : V.topIso.hom (V.topIso.inv (s j.down.1)) = s j.down.1 :=
        congrArg (fun m : Γ(X, V) ⟶ Γ(X, V) ↦ m (s j.down.1)) V.topIso.inv_hom_id
      rw [generic_appTop, CommRingCat.comp_apply, hInv]
      letI : Nonempty V := ⟨⟨x, hx⟩⟩
      change X.germToFunctionField V (s j.down.1) = _
      rw [← X.algebraMap_germ_eq_germToFunctionField hx, hs, hb]
  rw [← Category.assoc, eq, hfac]

end LocalMaps

private theorem glue_generic_extensions {X S Y : Scheme.{u}} [IsIntegral X]
    (x : X ⟶ S) (y : Y ⟶ S) [IsSeparated y]
    (q : Spec X.functionField ⟶ Y)
    (H : ∀ z : X, ∃ (V : X.Opens) (hz : z ∈ V) (g : V.toScheme ⟶ Y),
      g ≫ y = V.ι ≫ x ∧
      V.fromSpecStalkOfMem (genericPoint X) (generic_mem hz) ≫ g = q) :
    ∃ g : X ⟶ Y, g ≫ y = x ∧ X.fromSpecStalk (genericPoint X) ≫ g = q := by
  choose V hz g hover hgen using H
  let l (z : X) := (V z).fromSpecStalkOfMem (genericPoint X) (generic_mem (hz z))
  have hl (z : X) : l z ≫ (V z).ι = X.fromSpecStalk (genericPoint X) := by simp [l]
  have hc : IsOpenCover V := by
    rw [show IsOpenCover V ↔ ⨆ z, V z = ⊤ from Iff.rfl]
    exact top_unique (fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hz z⟩)
  let A := X.openCoverOfIsOpenCover V hc
  have hglue (z w : X) :
      pullback.fst ((V z).ι) ((V w).ι) ≫ g z =
      pullback.snd ((V z).ι) ((V w).ι) ≫ g w := by
    let j := pullback.lift (l z) (l w) ((hl z).trans (hl w).symm)
    let f₁ := pullback.fst ((V z).ι) ((V w).ι)
    let f₂ := pullback.snd ((V z).ι) ((V w).ι)
    haveI : IsReduced (pullback ((V z).ι) ((V w).ι)) :=
      isReduced_of_isOpenImmersion (f₁ ≫ (V z).ι)
    haveI : IsDominant (j ≫ (f₁ ≫ (V z).ι)) := by
      rw [← Category.assoc, show j ≫ f₁ = l z from pullback.lift_fst _ _ _, hl]
      exact generic_stalk_dominant
    haveI : IsDominant j := IsDominant.of_comp_of_isOpenImmersion j (f₁ ≫ (V z).ι)
    refine ext_of_isDominant_of_isSeparated y ?_ j ?_
    · simp only [Category.assoc, hover, pullback.condition_assoc]
    · simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd, j, l] using
        (hgen z).trans (hgen w).symm
  let F := A.glueMorphisms g hglue
  have hF (z : X) : (V z).ι ≫ F = g z := A.ι_glueMorphisms g hglue z
  refine ⟨F, A.hom_ext _ _ (fun z ↦ ?_), ?_⟩
  · change X at z
    change (V z).ι ≫ F ≫ y = (V z).ι ≫ x
    rw [← Category.assoc, hF, hover]
  · rw [← hl (genericPoint X), Category.assoc, hF]
    exact hgen _

private theorem factors_through_closedImmersion {X T Y : Scheme.{u}} [IsReduced X]
    (h : X ⟶ T) (i : Y ⟶ T) [IsClosedImmersion i]
    {Z : Scheme.{u}} (j : Z ⟶ X) [IsDominant j] (g : Z ⟶ Y)
    (e : j ≫ h = g ≫ i) :
    ∃ h' : X ⟶ Y, h' ≫ i = h := by
  let ρ := pullback.fst h i
  haveI : IsDominant (pullback.lift j g e ≫ ρ) := by
    change IsDominant (pullback.lift j g e ≫ pullback.fst h i)
    rw [pullback.lift_fst]
    infer_instance
  haveI : IsDominant ρ := IsDominant.of_comp (pullback.lift j g e) ρ
  haveI : Surjective ρ := surjective_of_isDominant_of_isClosed_range ρ
    ρ.isClosedEmbedding.isClosed_range
  haveI : IsIso ρ := isIso_of_isClosedImmersion_of_surjective ρ
  exact ⟨inv ρ ≫ pullback.snd h i, by rw [Category.assoc, ← pullback.condition, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp]⟩

private theorem sequence_mono {X W : Scheme.{u}} {A B : Set X} (hAB : A ⊆ B)
    {f : W ⟶ X} {n : ℕ} (h : PointBlowupSequence X A W f n) :
    PointBlowupSequence X B W f n := by
  induction h with
  | nil => exact .nil
  | snoc _ p hp hpa hint hnoeth hreg hdim ih =>
    exact .snoc ih p hp (hAB hpa) hint hnoeth hreg hdim

private theorem sequence_isIntegral {X W : Scheme.{u}} [IsIntegral X] {A : Set X}
    {f : W ⟶ X} {n : ℕ} (h : PointBlowupSequence X A W f n) : IsIntegral W := by
  cases h with
  | nil => infer_instance
  | snoc _ _ _ _ hint _ _ _ => exact hint

open SchemeFoundations.DivisorSpecs (functionFieldPullback generic_image)

private theorem functionFieldPullback_fromSpecStalk {X W : Scheme.{u}}
    [IsIntegral X] [IsIntegral W] (f : W ⟶ X) [IsDominant f] :
    Spec.map (CommRingCat.ofHom (functionFieldPullback f)) ≫ X.fromSpecStalk (genericPoint X) =
      W.fromSpecStalk (genericPoint W) ≫ f := by
  change Spec.map (((X.presheaf.stalkCongr (Inseparable.of_eq (generic_image f).symm)).hom) ≫
    f.stalkMap (genericPoint W)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, TopCat.Presheaf.stalkCongr_hom,
    X.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

private theorem functionFieldPullback_comp_stalk {X W : Scheme.{u}}
    [IsIntegral X] [IsIntegral W] (f : W ⟶ X) [IsDominant f] (w : W) :
    (functionFieldPullback f).comp (algebraMap (X.presheaf.stalk (f w)) X.functionField) =
      (algebraMap (W.presheaf.stalk w) W.functionField).comp (f.stalkMap w).hom := by
  ext a
  let h := genericPoint_specializes w
  let hf : f (genericPoint W) ⤳ genericPoint X := specializes_of_eq (generic_image f)
  change f.stalkMap (genericPoint W)
    (X.presheaf.stalkSpecializes hf
      (X.presheaf.stalkSpecializes (genericPoint_specializes (f w)) a)) =
      W.presheaf.stalkSpecializes h (f.stalkMap w a)
  rw [X.presheaf.stalkSpecializes_comp_apply]
  exact f.stalkSpecializes_stalkMap_apply _ _ h a

private theorem baseIdeal_stalk_top_of_local_map {S X : Scheme.{u}} [IsIntegral X]
    {n : ℕ} (C : StandardCharts S n) (x : X)
    (q : Spec X.functionField ⟶ (projectiveSpace S n).left) (a : Fin (n + 1) → X.functionField)
    (ha : ∀ i, a i ≠ 0 ↔ q (IsLocalRing.closedPoint X.functionField) ∈ C.opens i)
    (hv : ∀ i (hi : q (IsLocalRing.closedPoint X.functionField) ∈ C.opens i) j,
      chartValue C q hi j = a j / a i)
    (k : Spec (X.presheaf.stalk x) ⟶ (projectiveSpace S n).left) (hk : toStalk x ≫ k = q) :
    idealStalk (baseIdeal a) x = ⊤ := by
  subst q
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    (C.cover.ge (show k (IsLocalRing.closedPoint (X.presheaf.stalk x)) ∈ _ from trivial))
  obtain ⟨hi', _⟩ := chartValue_comp C
    (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) k hi i
  rw [baseIdeal_stalk]
  apply (Ideal.eq_top_iff_one _).mpr
  apply le_iSup (fun i ↦ coordinateIdeal
    (algebraMap (X.presheaf.stalk x) X.functionField) a i) i
  apply (mem_coordinateIdeal ((ha i).mpr hi')).mpr
  intro j
  obtain ⟨h, hval⟩ := chartValue_comp C
    (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) k hi j
  refine ⟨chartValue C k hi j, ?_⟩
  rw [map_one, one_mul]
  exact hval.symm.trans (hv i h j)

private theorem agree_on_open {X W S T : Scheme.{u}} [IsIntegral X] [IsIntegral W]
    (f : W ⟶ X) [IsDominant f] (U : X.Opens) (hU : genericPoint X ∈ U)
    (t : T ⟶ S) [IsSeparated t] (x : X ⟶ S)
    (g : U.toScheme ⟶ T) (h : W ⟶ T)
    (hg : g ≫ t = U.ι ≫ x) (hh : h ≫ t = f ≫ x)
    (he : W.fromSpecStalk (genericPoint W) ≫ h =
      Spec.map (CommRingCat.ofHom (functionFieldPullback f)) ≫
        U.fromSpecStalkOfMem (genericPoint X) hU ≫ g) :
    pullback.fst f U.ι ≫ h = pullback.snd f U.ι ≫ g := by
  let a := W.fromSpecStalk (genericPoint W)
  let b := Spec.map (CommRingCat.ofHom (functionFieldPullback f)) ≫
    U.fromSpecStalkOfMem (genericPoint X) hU
  have hab : a ≫ f = b ≫ U.ι := by
    simp only [a, b, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact (functionFieldPullback_fromSpecStalk f).symm
  let l := pullback.lift a b hab
  haveI : IsReduced (pullback f U.ι) := isReduced_of_isOpenImmersion (pullback.fst f U.ι)
  haveI : IsDominant (l ≫ pullback.fst f U.ι) := by
    change IsDominant (pullback.lift a b hab ≫ pullback.fst f U.ι)
    rw [pullback.lift_fst]
    exact generic_stalk_dominant
  haveI : IsDominant l := IsDominant.of_comp_of_isOpenImmersion l (pullback.fst f U.ι)
  refine ext_of_isDominant_of_isSeparated t ?_ l ?_
  · simp [hg, hh, pullback.condition_assoc]
  · rw [← Category.assoc, ← Category.assoc]
    simpa only [l, pullback.lift_fst, pullback.lift_snd, a, b, Category.assoc] using he

/-- Resolve the given map by point blowups supported over the complement of its domain. -/
theorem resolve : ResolutionStatement.{u} := by
  intro S X _ _ x hreg hdim N Y i _ U hU g hg
  let P := projectiveSpace S N
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S N
  haveI : IsSeparated P.hom := projective_isSeparated C
  have hη : genericPoint X ∈ U := by
    obtain ⟨z, hz⟩ := hU.nonempty
    exact generic_mem hz
  let qY := U.fromSpecStalkOfMem (genericPoint X) hη ≫ g
  let q := qY ≫ i
  obtain ⟨a, _, _, ha, hav⟩ := generic_coordinates C q
  let I := baseIdeal a
  have htop (z : X) (hz : z ∈ U) : idealStalk I z = ⊤ := by
    apply baseIdeal_stalk_top_of_local_map C z q a ha hav
      (U.fromSpecStalkOfMem z hz ≫ g ≫ i)
    simp [q, qY, ← Category.assoc, restrict_toStalk]
  have hallowed : noninvertibilityLocus I ⊆ (U : Set X)ᶜ := by
    intro z hz hzU
    apply hz
    exact ⟨1, one_mem _, by rw [htop z hzU, Ideal.span_singleton_one]⟩
  have hI : I ≠ ⊥ := by
    intro e
    have eq := htop (genericPoint X) hη
    rw [e] at eq
    obtain ⟨A, hA, hηA, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
    rw [idealStalk_eq_map _ ⟨A, hA⟩ hηA] at eq
    simp at eq
  have hcoh : IsCoherentIdeal I := (coherentIdeal_iff_finite_affine_generators X I).mpr (by
    intro A
    letI := IsLocallyNoetherian.component_noetherian A
    obtain ⟨t, ht⟩ := IsNoetherian.noetherian (I.ideal A)
    exact ⟨t, ht.symm⟩)
  obtain ⟨W, f, m, hs, hCartier⟩ := principalize X hreg hdim I hI hcoh
  haveI : IsIntegral W := sequence_isIntegral hs
  have hseq := sequence_mono hallowed hs
  haveI : IsIso (f ∣_ U) := sequence_restrict_isIso hseq
  haveI : IsIso (pullback.snd f U.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]
    infer_instance
  haveI : IsDominant U.ι := Opens.isDominant_ι hU
  haveI : IsDominant ((f ⁻¹ᵁ U).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  haveI : IsDominant f := IsDominant.of_comp (f ⁻¹ᵁ U).ι f
  let j := CommRingCat.ofHom (functionFieldPullback f)
  let qW := Spec.map j ≫ q
  have hqW : qW ≫ P.hom = W.fromSpecStalk (genericPoint W) ≫ f ≫ x := by
    have h := congrArg (fun v ↦ U.fromSpecStalkOfMem (genericPoint X) hη ≫ v) hg
    simp only [Scheme.Opens.fromSpecStalkOfMem_ι_assoc] at h
    simp only [qW, q, qY, Category.assoc, P, h]
    exact (functionFieldPullback_fromSpecStalk f =≫ x)
  have hlocal (w : W) : ∃ (V : W.Opens) (hw : w ∈ V)
      (k : V.toScheme ⟶ P.left), k ≫ P.hom = V.ι ≫ f ≫ x ∧
        V.fromSpecStalkOfMem (genericPoint W) (generic_mem hw) ≫ k = qW := by
    obtain ⟨A, hw, c, hc, he⟩ := hCartier w
    have he' := idealStalk_eq_map (imageIdeal I f) A hw
    rw [he, Ideal.map_span, Set.image_singleton, idealStalk_image, baseIdeal_stalk,
      Ideal.map_iSup] at he'
    have : Nonempty A.1 := ⟨⟨w, hw⟩⟩
    have hcn : W.presheaf.germ A.1 w hw c ≠ 0 :=
      fun hn ↦ nonZeroDivisors.ne_zero hc
        ((germ_injective_of_isIntegral W w hw) (hn.trans (map_zero _).symm))
    obtain ⟨k, hk, hb⟩ := ratios_of_principal_baseIdeal (f.stalkMap w).hom j.hom
      (algebraMap (W.presheaf.stalk w) W.functionField)
      (functionFieldPullback_comp_stalk f w)
      (IsFractionRing.injective _ _) a hcn he'
    have hqk := (ha k).mp hk
    choose b hb using hb
    have hval (t : Fin (N + 1)) : ∃ hwk : qW (IsLocalRing.closedPoint W.functionField) ∈ C.opens k,
        chartValue C qW hwk t = j (a t / a k) := by
      obtain ⟨h, hv⟩ := chartValue_comp C j q hqk t
      exact ⟨h, hv.trans (congrArg j (hav k hqk t))⟩
    obtain ⟨hwk, _⟩ := hval k
    exact local_map_of_ratios C w (f ≫ x) qW hqW hwk b (fun t ↦ (hb t).trans (hval t).choose_spec.symm)
  obtain ⟨h, hover, hgen⟩ := glue_generic_extensions (f ≫ x) P.hom qW hlocal
  haveI : IsDominant (W.fromSpecStalk (genericPoint W)) := generic_stalk_dominant
  obtain ⟨hY, hhY⟩ := factors_through_closedImmersion h i
    (W.fromSpecStalk (genericPoint W)) (Spec.map j ≫ qY) (by simpa [qW, q] using hgen)
  have he := agree_on_open f U hη P.hom x (g ≫ i) h (by simpa using hg) hover
    (by simpa [qW, q, qY] using hgen)
  refine ⟨W, f, m, hY, hseq, inferInstance, ?_, ?_⟩
  · rw [← Category.assoc, hhY, hover]
  · rw [← cancel_mono i, Category.assoc, Category.assoc, hhY]
    exact he

end

end SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget
