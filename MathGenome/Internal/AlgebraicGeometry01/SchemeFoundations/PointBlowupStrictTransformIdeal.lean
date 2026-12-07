import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointBlowupStrictTransformIdeal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.AlgebraCore.P103.Ch07.RegularDomain
import Mathlib.RingTheory.Flat.TorsionFree
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.PointBlowupStrictTransformIdeal
open Specs.SchemeFoundations.SmoothSurfaceComponents (pointBlowup pointIdeal exceptional)
open SchemeFoundations.DivisorSpecs (EffectiveCartier IsEffectiveCartier)
open Specs.SchemeFoundations.BlowupOfIdeal (chartAlgebra imageIdeal)

universe u

namespace SchemeFoundations.PointBlowupStrictTransformIdeal

set_option linter.style.haveILetI false

noncomputable section

variable {X : Scheme.{u}}

/-- The order of a nonzero ideal in the maximal-ideal filtration of a
Noetherian local ring exists. For a principal ideal it is the order of any
generator, including order zero for a unit. -/
private lemma exists_maximalIdeal_order {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (J : Ideal R) (hJ : J ≠ ⊥) :
    ∃ m : ℕ, J ≤ IsLocalRing.maximalIdeal R ^ m ∧
      ¬ J ≤ IsLocalRing.maximalIdeal R ^ (m + 1) := by
  classical
  let M := IsLocalRing.maximalIdeal R
  have h : ∃ n : ℕ, ¬ J ≤ M ^ n := by
    by_contra hn
    push Not at hn
    have hle : J ≤ ⨅ n : ℕ, M ^ n := le_iInf hn
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing M (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hle
    exact hJ (le_bot_iff.mp hle)
  have hn0 : Nat.find h ≠ 0 := by
    intro he
    have hbad := Nat.find_spec h
    rw [he, pow_zero, Ideal.one_eq_top] at hbad
    exact hbad le_top
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨m, ?_, ?_⟩
  · by_contra hbad
    have hlt : m < Nat.find h := by omega
    exact Nat.find_min h hlt hbad
  · change ¬ J ≤ M ^ m.succ
    rw [← hm]
    exact Nat.find_spec h

/-- A residual equation that is nonzero modulo the prime exceptional equation
has a saturated principal ideal. This is the local closure calculation. -/
private lemma mem_span_of_mul_pow_mem_span {R : Type u} [CommRing R] [IsDomain R]
    {a g r : R} (ha : a ≠ 0) (hp : (Ideal.span {a}).IsPrime)
    (hg : g ∉ Ideal.span {a}) (n : ℕ)
    (hr : a ^ n * r ∈ Ideal.span {g}) : r ∈ Ideal.span {g} := by
  induction n generalizing r with
  | zero => simpa using hr
  | succ n ih =>
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hr
    have hmem : g * c ∈ Ideal.span {a} := by
      rw [← hc, pow_succ', mul_assoc]
      exact Ideal.mem_span_singleton.mpr ⟨a ^ n * r, rfl⟩
    have hca := (hp.mem_or_mem hmem).resolve_left hg
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hca
    have he : a * (a ^ n * r) = a * (g * d) := by
      simpa only [pow_succ', mul_assoc, mul_left_comm g a] using hc
    exact ih (Ideal.mem_span_singleton.mpr ⟨d, mul_left_cancel₀ ha he⟩)

/-- On an affine chart the inverse image of the localized total-transform
ideal is the principal ideal of the residual equation. -/
private lemma localized_total_ideal {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] {a g : R} [IsLocalization.Away a S]
    (ha : a ≠ 0) (hp : (Ideal.span {a}).IsPrime) (hg : g ∉ Ideal.span {a}) (m : ℕ) :
    Ideal.comap (algebraMap R S)
      ((Ideal.span {a ^ m * g}).map (algebraMap R S)) = Ideal.span {g} := by
  have hj : Ideal.span {a ^ m * g} ≤ Ideal.span {g} :=
    (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr ⟨a ^ m, mul_comm _ _⟩)
  ext r
  rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers a)]
  constructor
  · rintro ⟨s, ⟨n, rfl⟩, hr⟩
    exact mem_span_of_mul_pow_mem_span ha hp hg n (hj hr)
  · intro hr
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hr
    refine ⟨a ^ m, ⟨m, rfl⟩, Ideal.mem_span_singleton.mpr ⟨b, ?_⟩⟩
    rw [hb, mul_assoc]

/-- A nonzero Cartier equation has finite maximal-ideal order at every point
of a locally Noetherian scheme. -/
private lemma hasPointMultiplicity_of_effective [IsLocallyNoetherian X]
    (p : X) (I : EffectiveCartier X) :
    ∃ m, HasPointMultiplicity p I.val m := by
  obtain ⟨U, hU, a, ha, hI⟩ := I.property p
  let x : U.1 := ⟨p, hU⟩
  let R := Γ(X, U.1)
  let S := X.presheaf.stalk p
  letI : Algebra R S := X.presheaf.algebra_section_stalk x
  let q := (U.2.primeIdealOf x).asIdeal
  letI : q.IsPrime := (U.2.primeIdealOf x).isPrime
  haveI : IsLocalization.AtPrime S q := U.2.isLocalization_stalk x
  have hn : algebraMap R S a ∈ nonZeroDivisors S :=
    IsLocalization.nonZeroDivisors_le_comap q.primeCompl S ha
  have hn0 : (algebraMap R S a) ≠ 0 := fun hz ↦ zero_notMem_nonZeroDivisors (hz ▸ hn)
  let J := Specs.SchemeFoundations.ClosedSubschemes.idealStalk I.val p
  have hm : algebraMap R S a ∈ J := by
    apply le_iSup
      (fun W : { W : X.affineOpens // p ∈ W.1 } ↦
        (I.val.ideal W.1).map (X.presheaf.germ W.1.1 p W.2).hom) ⟨U, hU⟩
    apply Ideal.mem_map_of_mem
    rw [hI]
    exact Ideal.mem_span_singleton_self a
  have hj : J ≠ ⊥ := fun he ↦ hn0 ((Ideal.mem_bot.mp (he ▸ hm)))
  exact exists_maximalIdeal_order J hj

open P103.Rees (AssociatedRing ringClass ringClass_eq_zero_iff ringClass_mul)

private lemma order_mul_of_graded_domain {R : Type u} [CommRing R] {I : Ideal R}
    [IsDomain (AssociatedRing I)] {a b : R} {m n : ℕ}
    (ha : a ∈ I ^ m) (ha' : a ∉ I ^ (m + 1)) (hb : b ∈ I ^ n)
    (hb' : b ∉ I ^ (n + 1)) : a * b ∉ I ^ (m + n + 1) := by
  intro hz
  have h₁ : ringClass I m ⟨a, ha⟩ ≠ 0 := fun h ↦ ha' ((ringClass_eq_zero_iff I m _).mp h)
  have h₂ : ringClass I n ⟨b, hb⟩ ≠ 0 := fun h ↦ hb' ((ringClass_eq_zero_iff I n _).mp h)
  apply mul_ne_zero h₁ h₂
  rw [ringClass_mul, ringClass_eq_zero_iff]
  exact hz

/-- The maximal-ideal order is additive in a regular local ring. On an
affine neighborhood of a closed point, localization reflects all powers
of the corresponding maximal ideal. -/
private def ExactOrderMul {R : Type u} [CommRing R] (I : Ideal R) : Prop :=
  ∀ {a b : R} {m n : ℕ}, a ∈ I ^ m → a ∉ I ^ (m + 1) →
    b ∈ I ^ n → b ∉ I ^ (n + 1) → a * b ∉ I ^ (m + n + 1)

private lemma exactOrderMul_of_regular {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} [I.IsMaximal] [Algebra R S] [IsLocalization.AtPrime S I]
    [IsRegularLocalRing S] : ExactOrderMul I := by
  have hreg : P103.Specs.Ch07.EmbeddingDimension.regularLocalValue S :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance
  letI := P103.RegularDomain.associated_isDomain hreg
  have hmem (b : R) (n : ℕ) :
      algebraMap R S b ∈ IsLocalRing.maximalIdeal S ^ n ↔ b ∈ I ^ n := by
    change b ∈ (IsLocalRing.maximalIdeal S ^ n).under R ↔ _
    rw [IsLocalization.AtPrime.under_maximalIdeal_pow I S]
  intro a b m n ha ha' hb hb' h
  apply order_mul_of_graded_domain ((hmem a m).mpr ha)
    (fun h => ha' ((hmem a _).mp h)) ((hmem b n).mpr hb)
    (fun h => hb' ((hmem b _).mp h))
  rw [← map_mul]
  exact (hmem _ _).mpr h

private lemma parameter_pow_order {R : Type u} [CommRing R] {I : Ideal R}
    (hmul : ExactOrderMul I) (hI : I ≠ ⊤)
    {a : R} (ha : a ∈ I) (ha₂ : a ∉ I ^ 2) (m : ℕ) : a ^ m ∉ I ^ (m + 1) := by
  induction m with
  | zero => simpa [Ideal.eq_top_iff_one] using hI
  | succ n ih =>
    have hm := hmul (Ideal.pow_mem_pow ha n) ih
      (show a ∈ I ^ 1 from by rwa [pow_one]) ha₂
    simpa only [← pow_succ] using hm

open Specs.SchemeFoundations.BlowupOfIdeal
open private chartFraction chartFraction_surjective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal

private lemma chart_fraction_representation {X : Scheme.{u}} {I : X.IdealSheafData}
    {M : ReesModel I} {U : X.affineOpens} {a : I.ideal U}
    {e : ChartRingEquiv M U a} (he : ChartFractionFormula M U a e)
    (q : chartAlgebra (I.ideal U) a.val) :
    ∃ (n : ℕ) (b : Γ(X, U.1)), b ∈ I.ideal U ^ n ∧
      q.val = IsLocalization.mk' (Localization.Away a.val) b (Submonoid.pow a.val n) := by
  obtain ⟨n, b, h⟩ := chartFraction_surjective M U a (e.symm q)
  have hq := congrArg e h
  rw [e.apply_symm_apply] at hq
  exact ⟨n, b.val, b.property, (congrArg Subtype.val hq).symm.trans (he n b)⟩

private lemma clear_chart_fraction {R : Type u} [CommRing R] {I : Ideal R}
    {a b : R} {n : ℕ} {q : chartAlgebra I a}
    (hq : q.val = IsLocalization.mk' (Localization.Away a) b (Submonoid.pow a n)) :
    (algebraMap R (chartAlgebra I a) a) ^ n * q = algebraMap R (chartAlgebra I a) b := by
  apply Subtype.ext
  change (algebraMap R (Localization.Away a) a) ^ n * q.val =
    algebraMap R (Localization.Away a) b
  rw [hq, mul_comm]
  simpa only [Submonoid.pow_coe, map_pow] using
    IsLocalization.mk'_spec (Localization.Away a) b (Submonoid.pow a n)

private lemma chart_denominator_mem_iff {R : Type u} [CommRing R] [IsDomain R]
    {I : Ideal R} (hmul : ExactOrderMul I) (hI : I ≠ ⊤) {a : I}
    (ha₂ : a.val ∉ I ^ 2) {n : ℕ} {b : R} (hb : b ∈ I ^ n)
    {q : chartAlgebra I a.val}
    (hq : (algebraMap R (chartAlgebra I a.val) a.val) ^ n * q =
      algebraMap R (chartAlgebra I a.val) b)
    (hchart : ∀ z : chartAlgebra I a.val, ∃ (j : ℕ) (c : R), c ∈ I ^ j ∧
      z.val = IsLocalization.mk' (Localization.Away a.val) c (Submonoid.pow a.val j)) :
    q ∈ Ideal.span {algebraMap R (chartAlgebra I a.val) a.val} ↔ b ∈ I ^ (n + 1) := by
  let A := chartAlgebra I a.val
  let t := algebraMap R A a.val
  have ha0 : a.val ≠ 0 := fun h ↦ ha₂ (h.symm ▸ Ideal.zero_mem _)
  letI := Localization.Away.isDomain ha0
  haveI : IsDomain A := inferInstance
  have hinj : Function.Injective (algebraMap R A) := by
    intro x y h
    exact IsLocalization.injective (Localization.Away a.val)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr ha0)) (congrArg Subtype.val h)
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
    obtain ⟨j, c, hc, hcz⟩ := hchart z
    have hclear := clear_chart_fraction hcz
    have he : a.val ^ j * b = a.val ^ (n + 1) * c := by
      apply hinj
      simp only [map_mul, map_pow]
      change t ^ j * algebraMap R A b = t ^ (n + 1) * algebraMap R A c
      rw [← hq, ← hclear, hz, pow_succ]
      ring
    by_contra hn
    apply hmul (Ideal.pow_mem_pow a.property j)
      (parameter_pow_order hmul hI a.property ha₂ j) hb hn
    rw [he, show j + n + 1 = (n + 1) + j by omega, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow a.property _) hc
  · intro h
    have hm := Ideal.mem_map_of_mem (algebraMap R A) h
    have hIA : I.map (algebraMap R A) = Ideal.span {t} :=
      (SchemeFoundations.BlowupOfIdeal.chart_imageIdeal I a).1
    rw [Ideal.map_pow, hIA, Ideal.span_singleton_pow] at hm
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hm
    have hn : t ^ n ≠ 0 := pow_ne_zero n (fun ht ↦ ha0 (hinj (ht.trans (map_zero _).symm)))
    apply Ideal.mem_span_singleton.mpr
    refine ⟨z, mul_left_cancel₀ hn ?_⟩
    change t ^ n * q = t ^ n * (t * z)
    rw [hq, hz, pow_succ, mul_assoc]

private lemma chart_exceptional_prime {X : Scheme.{u}} {I : X.IdealSheafData}
    {M : ReesModel I} {U : X.affineOpens} [IsDomain Γ(X, U.1)]
    (hmul : ExactOrderMul (I.ideal U)) (hI : I.ideal U ≠ ⊤)
    {a : I.ideal U} (ha₂ : a.val ∉ I.ideal U ^ 2)
    {e : ChartRingEquiv M U a} (he : ChartFractionFormula M U a e) :
    (Ideal.span {algebraMap Γ(X, U.1) (chartAlgebra (I.ideal U) a.val) a.val}).IsPrime := by
  let R := Γ(X, U.1)
  let A := chartAlgebra (I.ideal U) a.val
  let t := algebraMap R A a.val
  have hmem := fun {n : ℕ} {b : R} (hb : b ∈ I.ideal U ^ n) {q : A} hq =>
    chart_denominator_mem_iff hmul hI ha₂ hb (q := q) hq (chart_fraction_representation he)
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : A) ∈ Ideal.span {t} := h.symm ▸ Submodule.mem_top
    have H := hmem (n := 0) (b := 1) (q := 1) (by simp) (by simp)
    exact hI ((Ideal.eq_top_iff_one _).mpr (by simpa using H.mp h1))
  · intro x y hxy
    by_contra! h
    obtain ⟨n, b, hb, hx'⟩ := chart_fraction_representation he x
    obtain ⟨j, c, hc, hy'⟩ := chart_fraction_representation he y
    have hx := clear_chart_fraction hx'
    have hy := clear_chart_fraction hy'
    have hprod : t ^ (n + j) * (x * y) = algebraMap R A (b * c) := by
      rw [pow_add, map_mul, ← hx, ← hy]
      ring
    have hbc : b * c ∈ I.ideal U ^ (n + j) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul hb hc
    exact hmul hb (fun hn ↦ h.1 ((hmem hb hx).mpr hn))
      hc (fun hj ↦ h.2 ((hmem hc hy).mpr hj)) ((hmem hbc hprod).mp hxy)

private theorem reesChart_residual_equation {X : Scheme.{u}} {I : X.IdealSheafData}
    {M : ReesModel I} {U : X.affineOpens} [IsDomain Γ(X, U.1)]
    (hmul : ExactOrderMul (I.ideal U)) (hI : I.ideal U ≠ ⊤)
    {a : I.ideal U} (ha : a.val ∉ I.ideal U ^ 2)
    {e : ChartRingEquiv M U a} (he : ChartFractionFormula M U a e)
    (m : ℕ) (f : (I.ideal U ^ m : Ideal Γ(X, U.1))) (hf : f.val ∉ I.ideal U ^ (m + 1)) :
    let A := chartAlgebra (I.ideal U) a.val
    ∃ g : A, algebraMap Γ(X, U.1) A f.val =
      (algebraMap Γ(X, U.1) A a.val) ^ m * g ∧
      g ∉ Ideal.span {algebraMap Γ(X, U.1) A a.val} := by
  let g := e (chartFraction M U a m f)
  have h := clear_chart_fraction (q := g) (he m f)
  exact ⟨g, h.symm, fun hg => hf ((chart_denominator_mem_iff hmul hI ha f.property h
    (chart_fraction_representation he)).mp hg)⟩


private lemma idealStalk_eq_map (I : X.IdealSheafData) (U : X.affineOpens)
    {p : X} (hp : p ∈ U.1) :
    Specs.SchemeFoundations.ClosedSubschemes.idealStalk I p =
      (I.ideal U).map (X.presheaf.germ U.1 p hp).hom := by
  refine le_antisymm (iSup_le fun V ↦ ?_)
    (le_iSup (fun V : {V : X.affineOpens // p ∈ V.1} ↦
      (I.ideal V.1).map (X.presheaf.germ V.1.1 p V.2).hom) ⟨U, hp⟩)
  obtain ⟨W, hW, hpW, hsub⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show p ∈ U.1 ⊓ V.1.1 from ⟨hp, V.2⟩)
  let W' : X.affineOpens := ⟨W, hW⟩
  have hWU : W' ≤ U := hsub.trans inf_le_left
  have hWV : W' ≤ V.1 := hsub.trans inf_le_right
  have eq (Z : X.affineOpens) (hWZ : W' ≤ Z) :
      (I.ideal Z).map (X.presheaf.germ Z.1 p (hWZ hpW)).hom =
        (I.ideal W').map (X.presheaf.germ W p hpW).hom := by
    rw [← I.map_ideal hWZ, Ideal.map_map, ← CommRingCat.hom_comp]
    apply congrArg (fun r : Γ(X, Z.1) →+* X.presheaf.stalk p ↦ (I.ideal Z).map r)
    exact (congrArg CommRingCat.Hom.hom
      (X.presheaf.germ_res (homOfLE (show W ≤ Z.1 from hWZ)) p hpW)).symm
  exact ((eq V.1 hWV).trans (eq U hWU).symm).le

open private pointIdeal_support from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents

private lemma pointIdeal_eq_primeIdealOf (p : X) (hp : IsClosed ({p} : Set X))
    (U : X.affineOpens) (hpU : p ∈ U.1) :
    (pointIdeal p).ideal U = (U.2.primeIdealOf ⟨p, hpU⟩).asIdeal := by
  let f := X.fromSpecResidueField p
  haveI : IsClosedImmersion f := isClosed_singleton_iff_isClosedImmersion.mp hp
  haveI : Nonempty (f ⁻¹ᵁ U.1 : (Spec (X.residueField p)).Opens) :=
    by
      let z : Spec (X.residueField p) := IsLocalRing.closedPoint _
      have hz : f z ∈ U.1 := by
        have he : f z = p := X.fromSpecResidueField_apply p z
        rw [he]
        exact hpU
      exact ⟨⟨z, hz⟩⟩
  letI : IsIntegral (Spec (X.residueField p)) := inferInstance
  have hP : ((pointIdeal p).ideal U).IsPrime := by
    change (f.ker.ideal U).IsPrime
    rw [f.ker_apply]
    exact RingHom.ker_isPrime _
  let q : PrimeSpectrum Γ(X, U.1) := ⟨_, hP⟩
  have hq : q ∈ PrimeSpectrum.zeroLocus (↑((pointIdeal p).ideal U) : Set Γ(X, U.1)) :=
    fun _ h ↦ h
  have hmem : U.2.fromSpec q ∈ (pointIdeal p).support := by
    apply (Scheme.IdealSheafData.mem_support_iff_of_mem
      (I := pointIdeal p) (U := U) (U.2.range_fromSpec.le (Set.mem_range_self q))).mpr
    have H := Set.mem_image_of_mem U.2.fromSpec hq
    rw [U.2.fromSpec_image_zeroLocus] at H
    exact H.1
  have hq' : U.2.fromSpec q = p := by
    rw [show U.2.fromSpec q ∈ (pointIdeal p).support ↔
      U.2.fromSpec q ∈ ({p} : Set X) by
        change U.2.fromSpec q ∈ ((pointIdeal p).support : Set X) ↔ _
        rw [pointIdeal_support p hp]] at hmem
    exact hmem
  letI := U.2.isOpenImmersion_fromSpec
  exact congrArg PrimeSpectrum.asIdeal (U.2.fromSpec.isOpenEmbedding.injective
    (hq'.trans (U.2.fromSpec_primeIdealOf ⟨p, hpU⟩).symm))

private lemma complement_inf_eq_basicOpen {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (U : Y.affineOpens) (t : Γ(Y, U.1)) (ht : J.ideal U = Ideal.span {t}) :
    (J.support.compl : Y.Opens) ⊓ U.1 = Y.basicOpen t := by
  ext x
  change (x ∉ J.support ∧ x ∈ U.1) ↔ x ∈ Y.basicOpen t
  constructor
  · rintro ⟨hx, hxU⟩
    have hz := (J.mem_support_iff_of_mem hxU).not.mp hx
    rw [ht, Y.zeroLocus_span, Y.zeroLocus_singleton] at hz
    simpa using hz
  · intro hx
    have hU := Y.basicOpen_le t hx
    refine ⟨(J.mem_support_iff_of_mem hU).not.mpr ?_, hU⟩
    rw [ht, Y.zeroLocus_span, Y.zeroLocus_singleton]
    simpa using hx

private lemma affine_complement {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (hJ : IsEffectiveCartier J) :
    IsAffineHom (Scheme.Opens.ι (J.support.compl : Y.Opens)) := by
  let W : Y.Opens := J.support.compl
  change IsAffineHom W.ι
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  obtain ⟨U, hy, t, ht, he⟩ := hJ y
  refine ⟨U.1, hy, U.2, (W.ι.isAffineOpen_iff_of_isOpenImmersion (U := W.ι ⁻¹ᵁ U.1)).mp ?_⟩
  rw [W.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    complement_inf_eq_basicOpen J U t he]
  exact U.2.basicOpen t

set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, taking scheme-theoretic closure from the complement
of an effective Cartier ideal contracts the localized ideal. -/
private lemma closure_ideal {Y : Scheme.{u}} (T J : Y.IdealSheafData)
    (hJ : IsEffectiveCartier J) (U : Y.affineOpens) (t : Γ(Y, U.1))
    (ht : J.ideal U = Ideal.span {t}) :
    let W : Y.Opens := J.support.compl
    let r := (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom
    ((T.comap W.ι).map W.ι).ideal U = ((T.ideal U).map r).comap r := by
  let W : Y.Opens := J.support.compl
  letI := affine_complement J hJ
  let V : W.toScheme.affineOpens := ⟨W.ι ⁻¹ᵁ U.1, U.2.preimage W.ι⟩
  let r := (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom
  have he : W.ι ''ᵁ V.1 = Y.basicOpen t := by
    rw [show V.1 = W.ι ⁻¹ᵁ U.1 from rfl, W.ι.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, complement_inf_eq_basicOpen J U t ht]
  have hl : (W.ι ''ᵁ V.1) ≤ U.1 := he.trans_le (Y.basicOpen_le t)
  have hcomp : (W.ι.app U.1) ≫ (W.ι.appIso V.1).inv =
      Y.presheaf.map (homOfLE hl).op := by
    exact W.ι.app_appIso_inv U.1
  change ((T.comap W.ι).map W.ι).ideal U = _
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Ideal.comap_comap, ← CommRingCat.hom_comp]
  change (T.ideal ⟨W.ι ''ᵁ V.1, _⟩).comap
    ((W.ι.app U.1) ≫ (W.ι.appIso V.1).inv).hom = _
  rw [hcomp, ← T.map_ideal (U := ⟨W.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion W.ι⟩) hl]
  have compare (D D' : Y.Opens) (h : D = D') (l : D ≤ U.1) (l' : D' ≤ U.1) :
      let r := (Y.presheaf.map (homOfLE l).op).hom
      let r' := (Y.presheaf.map (homOfLE l').op).hom
      ((T.ideal U).map r).comap r = ((T.ideal U).map r').comap r' := by
    subst D'
    rfl
  exact compare _ _ he hl (Y.basicOpen_le t)



open private chartSectionsIso chartSectionsIso_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
open private irrelevant_le_generatorSpan range_chartImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal

/-- The Rees charts indexed by elements of the center on a fixed affine
open cover the inverse image of that affine open. -/
private lemma chart_cover_over_affine {I : X.IdealSheafData}
    {M : ReesModel I}
    (G : Specs.SchemeFoundations.RelativeProj.Gluing M.algebra (blowup X I))
    (U : X.affineOpens) (e : ∀ a : I.ideal U, ChartRingEquiv M U a)
    {y : (blowup X I).left} (hy : (blowup X I).hom y ∈ U.1) :
    ∃ a : I.ideal U, y ∈ Set.range (chartImmersion M U a (e a) ≫ G.ι.app U) := by
  have hp : y ∈ Set.range (pullback.snd U.1.ι (blowup X I).hom) := by
    rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
    exact hy
  obtain ⟨z, hz⟩ := hp
  let v := (G.isPullback U).isoPullback.inv z
  have hv : G.ι.app U v = y := by
    change ((G.isPullback U).isoPullback.inv ≫ G.ι.app U) z = y
    rw [(G.isPullback U).isoPullback_inv_snd]
    exact hz
  have hcov := Proj.iSup_basicOpen_eq_top (M.algebra.grading U.1)
    (fun a : I.ideal U => (M.generator U a : M.algebra.ring U.1))
    (irrelevant_le_generatorSpan M U)
  have hm : v ∈ (⨆ a : I.ideal U, Proj.basicOpen (M.algebra.grading U.1)
      (M.generator U a : M.algebra.ring U.1)) := by rw [hcov]; trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hm
  have hr : v ∈ Set.range (chartImmersion M U a (e a)) := by
    rw [range_chartImmersion]
    exact ha
  obtain ⟨w, hw⟩ := hr
  refine ⟨a, w, ?_⟩
  change G.ι.app U (chartImmersion M U a (e a) w) = y
  exact (congrArg (G.ι.app U) hw).trans hv

private lemma chart_carries_ideal {I : X.IdealSheafData} (U : X.affineOpens)
    (a : I.ideal U) (j : Spec (CommRingCat.of (chartAlgebra (I.ideal U) a.val)) ⟶
      (blowup X I).left) [IsOpenImmersion j]
    (w : j ≫ (blowup X I).hom =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (chartAlgebra (I.ideal U) a.val))) ≫
        U.2.fromSpec) :
    let V : (blowup X I).left.affineOpens := ⟨j.opensRange, isAffineOpen_opensRange j⟩
    let E := (chartSectionsIso j).commRingCatIsoToRingEquiv
    ∀ F : X.IdealSheafData,
      ((F.comap (blowup X I).hom).ideal V).map E.toRingHom =
        (F.ideal U).map (algebraMap Γ(X, U.1) (chartAlgebra (I.ideal U) a.val)) := by
  let A := chartAlgebra (I.ideal U) a.val
  let π := (blowup X I).hom
  have hv : j.opensRange ≤ π ⁻¹ᵁ U.1 := by
    rintro z ⟨v, rfl⟩
    have h := congrArg (fun k : Spec (CommRingCat.of A) ⟶ X => k v) w
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
    change π (j v) ∈ U.1
    rw [h]
    exact U.2.range_fromSpec.le (Set.mem_range_self _)
  have hce : (chartSectionsIso j).commRingCatIsoToRingEquiv.toRingHom.comp
      (π.appLE U.1 j.opensRange hv).hom = algebraMap Γ(X, U.1) A :=
    congrArg CommRingCat.Hom.hom (chartSectionsIso_comp U j _ w hv)
  intro V E F
  change ((imageIdeal F π).ideal V).map E.toRingHom = _
  rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections F π U V hv, Ideal.map_map]
  exact congrArg (Ideal.map · (F.ideal U)) hce

private lemma ideal_eq_top_of_disjoint_support {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (V : Y.affineOpens) (hV : V.1 ≤ (J.support.compl : Y.Opens)) : J.ideal V = ⊤ := by
  have h : V.2.fromSpec '' PrimeSpectrum.zeroLocus (J.ideal V : Set Γ(Y, V.1)) = ∅ := by
    rw [V.2.fromSpec_image_zeroLocus, ← J.coe_support_inter V]
    exact Set.eq_empty_iff_forall_notMem.mpr (fun y hy ↦ hV hy.2 hy.1)
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp (Set.image_eq_empty.mp h)

private lemma closure_eq_original_off_support {Y : Scheme.{u}} (T J : Y.IdealSheafData)
    (hJ : IsEffectiveCartier J) (V : Y.affineOpens)
    (hV : V.1 ≤ (J.support.compl : Y.Opens)) :
    let W : Y.Opens := J.support.compl
    ((T.comap W.ι).map W.ι).ideal V = T.ideal V := by
  have h := ideal_eq_top_of_disjoint_support J V hV
  have h1 : J.ideal V = Ideal.span {(1 : Γ(Y, V.1))} := by simpa using h
  dsimp only
  rw [closure_ideal T J hJ V 1 h1]
  letI := V.2.isLocalization_basicOpen (1 : Γ(Y, V.1))
  ext r
  rw [Ideal.mem_comap]
  change algebraMap Γ(Y, V.1) Γ(Y, Y.basicOpen (1 : Γ(Y, V.1))) r ∈
    (T.ideal V).map (algebraMap _ _) ↔ _
  simpa using (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (1 : Γ(Y, V.1))) Γ(Y, Y.basicOpen (1 : Γ(Y, V.1))) (T.ideal V) r)

private lemma effective_comap_flat {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    (I : EffectiveCartier X) : IsEffectiveCartier (I.val.comap f) := by
  intro y
  obtain ⟨U, hy, a, ha, he⟩ := I.property (f y)
  obtain ⟨V, hV, hyV, hVU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ f ⁻¹ᵁ U.1 from hy)
  let ρ := f.appLE U.1 V hVU
  letI : Algebra Γ(X, U.1) Γ(Y, V) := ρ.hom.toAlgebra
  letI : Module.Flat Γ(X, U.1) Γ(Y, V) := f.flat_appLE U.2 hV hVU
  refine ⟨⟨V, hV⟩, hyV, ρ a, ?_, ?_⟩
  · exact mem_nonZeroDivisors_iff_left.mpr fun b hb =>
      (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(Y, V)) ha)
        (show ρ a * b = ρ a * 0 by simpa using hb)
  · change (imageIdeal I.val f).ideal ⟨V, hV⟩ = _
    rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections I.val f U ⟨V, hV⟩ hVU,
      he, Ideal.map_span, Set.image_singleton]


private lemma map_span_singleton_eq_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (L : Ideal R) (b : S) (h : L.map e.toRingHom = Ideal.span {b}) :
    L = Ideal.span {e.symm b} := by
  apply e.idealComapOrderIso.symm.injective
  change L.map e.toRingHom = (Ideal.span {e.symm b}).map e.toRingHom
  simpa [Ideal.map_span] using h

private lemma unit_denominator_of_mem_sq {R : Type u} [CommRing R]
    (I : Ideal R) (a : I) (ha : a.val ∈ I ^ 2) :
    IsUnit (algebraMap R (chartAlgebra I a.val) a.val) := by
  let A := chartAlgebra I a.val
  let t := algebraMap R A a.val
  obtain ⟨hI, ht⟩ := SchemeFoundations.BlowupOfIdeal.chart_imageIdeal I a
  change I.map (algebraMap R A) = Ideal.span {t} at hI
  change t ∈ nonZeroDivisors A at ht
  have hm := Ideal.mem_map_of_mem (algebraMap R A) ha
  rw [Ideal.map_pow, hI, Ideal.span_singleton_pow] at hm
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm
  have hx : t * 1 = t * (t * b) := by
    simpa only [pow_two, mul_assoc, mul_one] using hb
  have hz : t * (1 - t * b) = 0 := by rw [mul_sub, hx, sub_self]
  exact isUnit_iff_exists_inv.mpr
    ⟨b, (sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp ht _ hz)).symm⟩

private lemma off_exceptional_equations (p : X) (I : EffectiveCartier X) (m : ℕ)
    (y : (pointBlowup p).left) (hy : y ∉ (exceptional p).support) :
    ∃ (V : (pointBlowup p).left.affineOpens) (_ : y ∈ V.1)
      (g : Γ((pointBlowup p).left, V.1)), g ∈ nonZeroDivisors _ ∧
      (strictTransformIdeal p I.val).ideal V = Ideal.span {g} ∧
      (I.val.comap (pointBlowup p).hom).ideal V =
        (strictTransformIdeal p I.val).ideal V * (exceptional p).ideal V ^ m := by
  let Y := (pointBlowup p).left
  let π := (pointBlowup p).hom
  let J := exceptional p
  let W : Y.Opens := J.support.compl
  let B : X.Opens := (pointIdeal p).support.compl
  have hW : W = π ⁻¹ᵁ B := by
    change ((imageIdeal (pointIdeal p) π).support.compl : Y.Opens) = _
    rw [imageIdeal, Scheme.IdealSheafData.support_comap]
    rfl
  haveI : IsOpenImmersion (W.ι ≫ π) := by
    haveI : IsIso (π ∣_ B) := SchemeFoundations.BlowupUniversalProperty.offCenter X (pointIdeal p)
    haveI : IsOpenImmersion (π ∣_ B) := inferInstance
    rw [hW, ← morphismRestrict_ι]
    exact IsOpenImmersion.comp _ _
  let T := I.val.comap π
  have hpull : IsEffectiveCartier (T.comap W.ι) := by
    rw [← Scheme.IdealSheafData.comap_comp]
    let f := W.ι ≫ π
    haveI : IsOpenImmersion f := ‹IsOpenImmersion (W.ι ≫ π)›
    exact effective_comap_flat f I
  obtain ⟨V, hyV, a, ha, he⟩ := hpull ⟨y, hy⟩
  let V' : Y.affineOpens := ⟨W.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion W.ι⟩
  let E := (W.ι.appIso V.1).commRingCatIsoToRingEquiv
  have hT : (T.ideal V').map E.toRingHom = Ideal.span {a} := by
    rw [← he, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (f := W.ι)]
    change (T.ideal V').map E = (T.ideal V').comap E.symm
    exact (Ideal.comap_symm E).symm
  have hV' : V'.1 ≤ W := by
    rintro z ⟨x, hx, rfl⟩
    exact x.2
  have hK := closure_eq_original_off_support T J
    (SchemeFoundations.BlowupUniversalProperty.exceptionalCartier X (pointIdeal p)) V' hV'
  have hJtop := ideal_eq_top_of_disjoint_support J V' hV'
  refine ⟨V', ⟨⟨y, hy⟩, hyV, rfl⟩, E.symm a, ?_, ?_, ?_⟩
  · apply mem_nonZeroDivisors_of_injective E.injective
    simpa using ha
  · change ((T.comap W.ι).map W.ι).ideal V' = _
    rw [hK]
    exact map_span_singleton_eq_of_ringEquiv E _ a hT
  · change T.ideal V' = ((T.comap W.ι).map W.ι).ideal V' * J.ideal V' ^ m
    change ((T.comap W.ι).map W.ι).ideal V' = T.ideal V' at hK
    rw [hK, hJtop, Ideal.top_pow, Ideal.mul_top]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 80000 in
private lemma on_exceptional_equations (p : X) (I : EffectiveCartier X)
    (U : X.affineOpens) [IsDomain Γ(X, U.1)] {m : ℕ} (f : Γ(X, U.1))
    (hIU : I.val.ideal U = Ideal.span {f})
    (hmul : ExactOrderMul ((pointIdeal p).ideal U)) (hP : (pointIdeal p).ideal U ≠ ⊤)
    (hf : f ∈ (pointIdeal p).ideal U ^ m) (hf' : f ∉ (pointIdeal p).ideal U ^ (m + 1))
    (y : (pointBlowup p).left) (hy : y ∈ (exceptional p).support)
    (hyU : (pointBlowup p).hom y ∈ U.1) :
    ∃ (V : (pointBlowup p).left.affineOpens) (_ : y ∈ V.1)
      (g : Γ((pointBlowup p).left, V.1)), g ∈ nonZeroDivisors _ ∧
      (strictTransformIdeal p I.val).ideal V = Ideal.span {g} ∧
      (I.val.comap (pointBlowup p).hom).ideal V =
        (strictTransformIdeal p I.val).ideal V * (exceptional p).ideal V ^ m := by
  let P := pointIdeal p
  let J := exceptional p
  let Y := (pointBlowup p).left
  let π := (pointBlowup p).hom
  let T := I.val.comap π
  let W : Y.Opens := J.support.compl
  obtain ⟨M, G, e, he, charts, _⟩ := SchemeFoundations.BlowupOfIdeal.charts X P
  obtain ⟨a, z, hz⟩ := chart_cover_over_affine G U (e U) hyU
  let R := Γ(X, U.1)
  let A := chartAlgebra (P.ideal U) a.val
  let tA := algebraMap R A a.val
  let j : Spec (CommRingCat.of A) ⟶ Y := chartImmersion M U a (e U a) ≫ G.ι.app U
  letI : IsOpenImmersion j := (charts U a).1
  let V : Y.affineOpens := ⟨j.opensRange, isAffineOpen_opensRange j⟩
  have hyV : y ∈ V.1 := ⟨z, hz⟩
  let E := (chartSectionsIso j).commRingCatIsoToRingEquiv
  let t := E.symm tA
  have hmap := chart_carries_ideal U a j (charts U a).2
  have hJ : J.ideal V = Ideal.span {t} := by
    apply map_span_singleton_eq_of_ringEquiv E
    exact (hmap P).trans (SchemeFoundations.BlowupOfIdeal.chart_imageIdeal (P.ideal U) a).1
  have ha : a.val ∉ P.ideal U ^ 2 := by
    intro ha
    have hunit := unit_denominator_of_mem_sq (P.ideal U) a ha
    have htop : J.ideal V = ⊤ := by
      rw [hJ, Ideal.span_singleton_eq_top]
      exact hunit.map E.symm.toRingHom
    have H := (J.mem_support_iff_of_mem hyV).mp hy
    rw [htop] at H
    have H' : y ∈ V.2.fromSpec '' PrimeSpectrum.zeroLocus (⊤ : Ideal Γ(Y, V.1)) := by
      rw [V.2.fromSpec_image_zeroLocus]
      exact ⟨H, hyV⟩
    have h0 := PrimeSpectrum.zeroLocus_empty_iff_eq_top.mpr
      (rfl : (⊤ : Ideal Γ(Y, V.1)) = ⊤)
    rw [h0] at H'
    obtain ⟨z, hz, _⟩ := H'
    exact hz
  have ha0 : a.val ≠ 0 := fun h ↦ ha (h.symm ▸ Ideal.zero_mem _)
  letI := Localization.Away.isDomain ha0
  haveI : IsDomain A := inferInstance
  haveI : IsDomain Γ(Y, V.1) := E.toMulEquiv.isDomain A
  obtain ⟨gA, hgA, hnot⟩ := reesChart_residual_equation hmul hP ha (he U a) m ⟨f, hf⟩ hf'
  let g := E.symm gA
  have hgn : g ≠ 0 := by
    intro h
    have hz : gA = 0 := by simpa only [g, E.apply_symm_apply, map_zero] using congrArg E h
    exact hnot (hz.symm ▸ Ideal.zero_mem _)
  have htA : tA ∈ nonZeroDivisors A :=
    (SchemeFoundations.BlowupOfIdeal.chart_imageIdeal (P.ideal U) a).2
  have htn : t ≠ 0 := by
    intro h
    apply mem_nonZeroDivisors_iff_ne_zero.mp htA
    simpa only [t, E.apply_symm_apply, map_zero] using congrArg E h
  have hJK : (Ideal.span {t}).IsPrime := by
    haveI := chart_exceptional_prime hmul hP ha (he U a)
    have h : ((Ideal.span {tA}).map E.symm).IsPrime := inferInstance
    simpa [Ideal.map_span, t] using h
  have hgt : g ∉ Ideal.span {t} := by
    intro hg
    have hh := Ideal.mem_map_of_mem E.toRingHom hg
    exact hnot (by simpa [Ideal.map_span, g, t] using hh)
  have hT' : (T.ideal V).map E.toRingHom = Ideal.span {tA ^ m * gA} := by
    rw [hmap I.val, hIU, Ideal.map_span, Set.image_singleton, hgA]
  have hT : T.ideal V = Ideal.span {t ^ m * g} := by
    simpa only [map_mul, map_pow, t, g] using
      map_span_singleton_eq_of_ringEquiv E (T.ideal V) (tA ^ m * gA) hT'
  have hCl := closure_ideal T J
    (SchemeFoundations.BlowupUniversalProperty.exceptionalCartier X P) V t hJ
  letI := V.2.isLocalization_basicOpen t
  have hK : (strictTransformIdeal p I.val).ideal V = Ideal.span {g} := by
    change ((T.comap W.ι).map W.ι).ideal V = _
    rw [hCl, hT]
    exact localized_total_ideal (S := Γ(Y, Y.basicOpen t)) htn hJK hgt m
  refine ⟨V, hyV, g, mem_nonZeroDivisors_iff_ne_zero.mpr hgn, hK, ?_⟩
  change T.ideal V = _ * J.ideal V ^ m
  rw [hT, hK, hJ, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, mul_comm g]


open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

private lemma center_affine_equation {k : Type u} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) [Smooth s]
    (hX : ∀ C : irreducibleComponents X, topologicalKrullDim ↥C.1 = 2)
    (p : X) (I : EffectiveCartier X) :
    ∃ (U : X.affineOpens) (_ : p ∈ U.1) (f : Γ(X, U.1)),
      IsDomain Γ(X, U.1) ∧ I.val.ideal U = Ideal.span {f} := by
  obtain ⟨C, _, hC, _, _⟩ := SchemeFoundations.SmoothSurfaceComponents.smoothComponents s hX
  obtain ⟨i, hi⟩ : ∃ i, p ∈ C i := Opens.mem_iSup.mp (hC.cover.ge (Set.mem_univ p))
  obtain ⟨V, hpV, a, _, ha⟩ := I.property p
  obtain ⟨U, hU, hpU, hUV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show p ∈ V.1 ⊓ C i from ⟨hpV, hi⟩)
  let D : (C i).toScheme.Opens := (C i).ι ⁻¹ᵁ U
  have hDU : (C i).ι ''ᵁ D = U := by
    rw [show D = (C i).ι ⁻¹ᵁ U from rfl, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr (hUV.trans inf_le_right)]
  letI : IsIntegral (C i).toScheme := hC.integral i
  haveI : Nonempty D := ⟨⟨⟨p, hi⟩, hpU⟩⟩
  letI : IsDomain Γ((C i).toScheme, D) := IsIntegral.component_integral D
  have hdom : IsDomain Γ(X, (C i).ι ''ᵁ D) :=
    ((C i).ι.appIso D).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  let V' : X.affineOpens := ⟨U, hU⟩
  have hle : V' ≤ V := hUV.trans inf_le_left
  let r := (X.presheaf.map (homOfLE (show U ≤ V.1 from hle)).op).hom
  have hdom' : IsDomain Γ(X, U) := hDU ▸ hdom
  refine ⟨V', hpU, r a, hdom', ?_⟩
  have he := I.val.map_ideal hle
  rw [ha, Ideal.map_span, Set.image_singleton] at he
  exact he.symm

set_option maxHeartbeats 1000000 in
theorem totalTransform : totalTransformType.{u} := by
  intro k _ _ X s _ hX p hp I
  classical
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨m, hm⟩ := hasPointMultiplicity_of_effective p I
  obtain ⟨U, hpU, f, hdom, hIU⟩ := center_affine_equation s hX p I
  letI := hdom
  let R := Γ(X, U.1)
  let S := X.presheaf.stalk p
  let x : U.1 := ⟨p, hpU⟩
  let q := (U.2.primeIdealOf x).asIdeal
  haveI : q.IsMaximal := U.2.primeIdealOf_isMaximal_of_isClosed x hp
  letI : Algebra R S := X.presheaf.algebra_section_stalk x
  haveI : IsLocalization.AtPrime S q := U.2.isLocalization_stalk x
  haveI : IsRegularLocalRing S := regularStalks_of_smooth s p
  have hP : (pointIdeal p).ideal U = q := pointIdeal_eq_primeIdealOf p hp U hpU
  have hmul : ExactOrderMul ((pointIdeal p).ideal U) :=
    hP.symm ▸ exactOrderMul_of_regular (I := q) (S := S)
  have hq : (pointIdeal p).ideal U ≠ ⊤ := by
    rw [hP]
    exact (show q.IsMaximal from inferInstance).ne_top
  have hm' := hm
  change Specs.SchemeFoundations.ClosedSubschemes.idealStalk I.val p ≤
      IsLocalRing.maximalIdeal S ^ m ∧
    ¬ Specs.SchemeFoundations.ClosedSubschemes.idealStalk I.val p ≤
      IsLocalRing.maximalIdeal S ^ (m + 1) at hm'
  rw [idealStalk_eq_map I.val U hpU, hIU, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem] at hm'
  have hmem (n : ℕ) : X.presheaf.germ U.1 p hpU f ∈ IsLocalRing.maximalIdeal S ^ n ↔
      f ∈ (pointIdeal p).ideal U ^ n := by
    change f ∈ (IsLocalRing.maximalIdeal S ^ n).under R ↔ _
    rw [IsLocalization.AtPrime.under_maximalIdeal_pow q S, hP]
  have hf := (hmem m).mp hm'.1
  have hf' : f ∉ (pointIdeal p).ideal U ^ (m + 1) := fun h ↦ hm'.2 ((hmem _).mpr h)
  let Y := (pointBlowup p).left
  let π := (pointBlowup p).hom
  let T := I.val.comap π
  let J := exceptional p
  let K := strictTransformIdeal p I.val
  have heq (y : Y) :
      ∃ (V : Y.affineOpens) (_ : y ∈ V.1) (g : Γ(Y, V.1)),
        g ∈ nonZeroDivisors _ ∧ K.ideal V = Ideal.span {g} ∧
          T.ideal V = K.ideal V * J.ideal V ^ m := by
    by_cases hy : y ∈ J.support
    · have h : π y = p := by
        change y ∈ ((pointIdeal p).comap π).support at hy
        rw [Scheme.IdealSheafData.support_comap] at hy
        change π y ∈ ((pointIdeal p).support : Set X) at hy
        rw [pointIdeal_support p hp] at hy
        exact hy
      exact on_exceptional_equations p I U f hIU hmul hq hf hf' y hy (h.symm ▸ hpU)
    · exact off_exceptional_equations p I m y hy
  choose V hy g hreg hK hT using heq
  have hTK : T = K * J ^ m := by
    apply Scheme.IdealSheafData.ext_of_iSup_eq_top V
    · exact top_unique fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hy y⟩
    · intro y
      exact hT y
  exact ⟨m, hm, fun y ↦ ⟨V y, hy y, g y, hreg y, hK y⟩,
    fun U ↦ congrArg (fun L : Y.IdealSheafData ↦ L.ideal U) hTK⟩

end

end SchemeFoundations.PointBlowupStrictTransformIdeal
