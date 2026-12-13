import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiBranchParameters
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DedekindDomain.Dvr

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open GeoVolumeTwo.Analytification GeoVolumeTwo.Betti.Fundamental
namespace GeoVolumeTwo.Betti.BranchParameters
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open scoped TensorProduct
open Algebra
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

-- Local flatness suffices in the étale criterion (Stacks, Tag 00U6).
-- Adapt the localization argument of Algebra.IsSmoothAt.of_formallySmooth_fiber
-- in Mathlib.RingTheory.Smooth.Fiber to the unramified local algebra.
attribute [local instance] FormallyEtale.of_formallyUnramified_of_field in
lemma etaleAt_of_local_flat [FinitePresentation R B]
    (p : Ideal R) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))]
    [Module.Flat (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsUnramifiedAt R q] : IsEtaleAt R q := by
  let Rp := Localization.AtPrime p
  let Bp := Localization (algebraMapSubmonoid B p.primeCompl)
  let Bq := Localization.AtPrime q
  let f : Bp →ₐ[B] Bq := IsLocalization.liftAlgHom (M := algebraMapSubmonoid B p.primeCompl)
    (f := Algebra.ofId _ _) (by
      rintro ⟨_, x, hx, rfl⟩
      simpa using! IsLocalization.map_units (M := q.primeCompl) Bq ⟨algebraMap _ _ x,
        by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Bp Bq := .to₁₃₄ _ B _ _
  have : IsScalarTower Rp Bp Bq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (algebraMapSubmonoid Bp q.primeCompl) Bq :=
    .isLocalization_of_submonoid_le _ _ (algebraMapSubmonoid B p.primeCompl) _
      (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : FinitePresentation Rp Bp := by
    have : Algebra.IsPushout R Rp B Bp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv R Rp B Bp)
  have : FormallyUnramified R Bq := ‹IsUnramifiedAt R q›
  have : FormallyUnramified Rp Bq := .of_restrictScalars R _ _
  have : EssFiniteType R Bq := .comp R B Bq
  have : EssFiniteType Rp Bq := .of_comp R _ _
  have : FormallySmooth (ResidueField Rp) (ResidueField Rp ⊗[Rp] Bq) := inferInstance
  have := FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Bq) (P := Bp) (algebraMapSubmonoid _ q.primeCompl)
  exact FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr
    ⟨‹FormallyUnramified R Bq›, .comp R Rp Bq⟩

section
variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsDomain B]
lemma etaleAt_of_height_le_one [FinitePresentation R B]
    (p : Ideal R) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    (hp : p.height ≤ 1)
    (hinj : Function.Injective (algebraMap R B))
    (hm : p.map (algebraMap R (Localization.AtPrime q)) = maximalIdeal _)
    (hs : let := Localization.AtPrime.algebraOfLiesOver p q
          Algebra.IsSeparable p.ResidueField q.ResidueField) :
    IsEtaleAt R q := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  let Rp := Localization.AtPrime p
  let Bq := Localization.AtPrime q
  have hd : Ring.KrullDimLE 1 Rp := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact WithBot.coe_le_coe.mpr hp)
  have : Ring.DimensionLEOne Rp :=
    ⟨fun hP hP' ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hd _ hP hP'⟩
  have : IsIntegrallyClosed Rp := isIntegrallyClosed_of_isLocalization Rp p.primeCompl p.primeCompl_le_nonZeroDivisors
  have : IsDedekindRing Rp := ⟨⟩
  have hi : Function.Injective (algebraMap R Bq) := by
    rw [IsScalarTower.algebraMap_eq R B Bq]
    exact (IsLocalization.injective Bq q.primeCompl_le_nonZeroDivisors).comp hinj
  have : Module.IsTorsionFree Rp Bq := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    apply (IsLocalization.injective_iff_map_algebraMap_eq p.primeCompl _).mpr
    intro x y
    refine ⟨fun e => congrArg _ e, fun h => ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
    rw [hi h]
  have : IsUnramifiedAt R q := (isUnramifiedAt_iff_map_eq R p q).mpr ⟨hs,hm⟩
  exact etaleAt_of_local_flat p q
end

open SchemeFoundations.AffineDimensionHeight
open MvPolynomial

lemma separable_of_trdeg (k L K : Type) [Field k] [CharZero k] [Field L] [Field K]
    [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
    {d : ℕ} (h : (d : Cardinal) ≤ trdeg k L) (he : trdeg k K = d) :
    Algebra.IsSeparable L K := by
  have h0 : trdeg L K = 0 := by
    by_contra hn
    have hl : (d : Cardinal) + 1 ≤ trdeg k K :=
      (add_le_add h (Cardinal.one_le_iff_ne_zero.mpr hn)).trans_eq (trdeg_add_eq k L (A := K))
    rw [he] at hl
    exact Nat.not_succ_le_self d (by exact_mod_cast hl)
  have : Algebra.IsAlgebraic L K := trdeg_eq_zero_iff.mp h0
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  infer_instance

/-- The d independent residual parameters force the contraction to have
height at most one. In the extra-variable case the transverse parameter
ensures that the kernel lies strictly below this contraction. -/
lemma polynomial_etaleAt {k : Type} [Field k] [CharZero k] {n d : ℕ}
    [IsDomain B] [Algebra k B] [FiniteType k B]
    [Algebra (MvPolynomial (Fin n) k) B] [IsScalarTower k (MvPolynomial (Fin n) k) B]
    (q : Ideal B) [q.IsPrime] (hn : n ≤ d+1)
    (ht : trdeg k q.ResidueField = d)
    (hl : (d : Cardinal) ≤ trdeg k (q.under (MvPolynomial (Fin n) k)).ResidueField)
    (hm : let P := MvPolynomial (Fin n) k
          (q.under P).map (algebraMap P (Localization.AtPrime q)) = maximalIdeal _)
    (hne : d < n → ∃ a ∈ q.under (MvPolynomial (Fin n) k),
      algebraMap (MvPolynomial (Fin n) k) B a ≠ 0) :
    IsEtaleAt (MvPolynomial (Fin n) k) q := by
  let P := MvPolynomial (Fin n) k
  let p := q.under P
  have : FiniteType P B := .of_restrictScalars_finiteType k P B
  have : FinitePresentation P B := FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨m,h,r,hd,_,hh,hr,hsum⟩ := affine_height k P p
  have hd' : m = n := by
    have e : ringKrullDim P = ↑n := by
      simp [P,ringKrullDim_of_isNoetherianRing_of_finite]
    exact_mod_cast hd.symm.trans e
  change ↑d ≤ trdeg k p.ResidueField at hl
  have hdr : d ≤ r := by exact_mod_cast hl.trans_eq hr
  have hp : p.height ≤ 1 := by rw [hh]; exact_mod_cast (show h ≤ 1 by omega)
  have hi : Function.Injective (algebraMap P B) := by
    rw [RingHom.injective_iff_ker_eq_bot, ← Ideal.height_eq_zero_iff_eq_bot]
    let J := RingHom.ker (algebraMap P B)
    have : J.IsPrime := RingHom.ker_isPrime _
    have hj : J ≤ p := fun x hx => show algebraMap P B x ∈ q from
      (RingHom.mem_ker.mp hx).symm ▸ q.zero_mem
    by_cases e : d < n
    · obtain ⟨x,hx,hx'⟩ := hne e
      have hlt : J < p := lt_of_le_of_ne hj fun eq => hx' (show x ∈ J from eq.symm ▸ hx)
      exact Order.lt_one_iff.mp ((Ideal.height_strict_mono_of_isPrime hlt).trans_le hp)
    · exact le_zero_iff.mp ((Ideal.height_mono hj).trans (by rw [hh]; simp [show h = 0 by omega]))
  apply etaleAt_of_height_le_one p q hp hi hm
  let := Localization.AtPrime.algebraOfLiesOver p q
  exact separable_of_trdeg k _ _ hl ht

section
variable {k : Type} [Field k] [CharZero k] [IsDomain B] [Algebra k B] [FiniteType k B]
    {d n : ℕ}

lemma affine_trdeg (k : Type) [Field k] [Algebra k B] [FiniteType k B]
    (q : Ideal B) [q.IsPrime] (c : ℕ) (hd : ringKrullDim B = ↑(c+d))
    (hq : q.height = c) : trdeg k q.ResidueField = d := by
  obtain ⟨m,h,r,h1,_,h2,h3,h4⟩ := affine_height k B q
  have : m = c+d := by exact_mod_cast h1.symm.trans hd
  have : h = c := by exact_mod_cast h2.symm.trans hq
  rw [h3, show r = d by omega]

lemma independent_coordinates (k : Type) [Field k] [Algebra k B] [FiniteType k B]
    (hd : ringKrullDim B = ↑d) : ∃ v : Fin d → B, AlgebraicIndependent k v := by
  obtain ⟨m,_,_,h1,h2,_⟩ := affine_height k B ⊥
  have : m = d := by exact_mod_cast h1.symm.trans hd
  subst m
  have ht : trdeg k B = d := by
    rw [← trdeg_add_eq k B, trdeg_eq_zero_iff.mpr
      (IsLocalization.isAlgebraic (FractionRing B) (nonZeroDivisors B)), add_zero] at h2
    exact h2
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' k B
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_fin d).trans
    (hx.cardinalMk_eq_trdeg.trans ht).symm)
  exact ⟨x ∘ e, hx.1.comp e e.injective⟩

lemma etale_evaluation (k : Type) [Field k] [CharZero k] [Algebra k B] [FiniteType k B]
    (v : Fin n → B) (q : Ideal B) [q.IsPrime] (hn : n ≤ d+1)
    (ht : trdeg k q.ResidueField = d)
    (e : Fin d → Fin n)
    (hind : ∀ z : MvPolynomial (Fin d) k, aeval (v ∘ e) z ∈ q → z = 0)
    (hgen : d < n → ∃ i, v i ≠ 0 ∧ v i ∈ q ∧
      maximalIdeal (Localization.AtPrime q) =
        Ideal.span {algebraMap B (Localization.AtPrime q) (v i)})
    (hzero : n ≤ d → q = ⊥) :
    let := (aeval (R := k) v).toRingHom.toAlgebra
    IsEtaleAt (MvPolynomial (Fin n) k) q := by
  let P := MvPolynomial (Fin n) k
  let f : P →ₐ[k] B := aeval v
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k P B := .of_algebraMap_eq' f.comp_algebraMap.symm
  let p := q.under P
  have hx (i) : algebraMap P B (X i) = v i := aeval_X v i
  apply polynomial_etaleAt q hn ht
  · let g := (IsScalarTower.toAlgHom k P p.ResidueField).comp (rename e)
    have hi : Function.Injective g := by
      apply (injective_iff_map_eq_zero g).mpr
      intro z hz
      change algebraMap P p.ResidueField (rename e z) = 0 at hz
      apply hind
      rw [← aeval_rename]
      exact (show rename e z ∈ p from Ideal.algebraMap_residueField_eq_zero.mp hz)
    simpa [MvPolynomial.trdeg_of_isDomain] using trdeg_le_of_injective g hi
  · let S := Localization.AtPrime q
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
    · intro x h
      change algebraMap P S x ∈ maximalIdeal S
      rw [IsScalarTower.algebraMap_apply P B S, IsLocalization.AtPrime.to_map_mem_maximal_iff S q]
      exact h
    · by_cases h : d < n
      · obtain ⟨i,_,hm,he⟩ := hgen h
        rw [he,Ideal.span_singleton_le_iff_mem,← hx i,← IsScalarTower.algebraMap_apply]
        exact Ideal.mem_map_of_mem _ (show algebraMap P B (X i) ∈ q by rwa [hx])
      · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q]
        exact (show q.map (algebraMap B S) = ⊥ from (congrArg (Ideal.map (algebraMap B S)) (hzero (le_of_not_gt h))).trans Ideal.map_bot).le.trans bot_le
  · intro h
    obtain ⟨i,hi,hm,_⟩ := hgen h
    exact ⟨X i,show algebraMap P B (X i) ∈ q by rwa [hx],by rwa [hx]⟩
end


abbrev structureMap (Y : Variety) (O : Y.left.Opens) : CommRingCat.of ℂ ⟶ Γ(Y.left,O) :=
  (Scheme.ΓSpecIso (.of ℂ)).inv ≫ Y.hom.appLE ⊤ O le_top

lemma finite_type {Y : Variety} [LocallyOfFiniteType Y.hom] {O : Y.left.Opens}
    (ho : IsAffineOpen O) :
    let := (structureMap Y O).hom.toAlgebra
    Algebra.FiniteType ℂ Γ(Y.left,O) :=
  (Y.hom.finiteType_appLE (isAffineOpen_top base) ho le_top).comp
    (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.symm.surjective)

lemma fromSpec_over {Y : Variety} {O : Y.left.Opens} (ho : IsAffineOpen O) :
    ho.fromSpec ≫ Y.hom = Spec.map (structureMap Y O) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec Y.hom (isAffineOpen_top base) ho le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, structureMap, Spec.map_comp]

lemma appLE_fromSpec {X : Scheme} {O : X.Opens} (ho : IsAffineOpen O)
    (h : ⊤ ≤ ho.fromSpec ⁻¹ᵁ O) :
    ho.fromSpec.appLE O ⊤ h = (Scheme.ΓSpecIso _).inv := by
  simp [Scheme.Hom.appLE,ho.fromSpec_app_self, ← Functor.map_comp]

lemma good_open {Y : Variety} (hy : good Y) {T : Scheme} (j : T ⟶ Y.left)
    [IsOpenImmersion j] : good (Over.mk (j ≫ Y.hom)) := by
  obtain ⟨_,_,_⟩ := hy
  have : IsNoetherian Y.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian Y.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace Y.hom }
  exact ⟨inferInstanceAs (LocallyOfFiniteType (j ≫ Y.hom)),
    inferInstanceAs (QuasiCompact (j ≫ Y.hom)),inferInstanceAs (IsSeparated (j ≫ Y.hom))⟩

lemma chart {Y : Variety} (hy : good Y) {O : Y.left.Opens} (ho : IsAffineOpen O)
    (x : O) {n : ℕ} (v : Fin n → Γ(Y.left,O))
    (he : let := (structureMap Y O).hom.toAlgebra
          let := (aeval (R := ℂ) v).toRingHom.toAlgebra
          IsEtaleAt (MvPolynomial (Fin n) ℂ) (ho.primeIdealOf x).asIdeal) :
    ∃ (U : Variety) (j : U ⟶ Y) (f : U ⟶ A n) (h : ⊤ ≤ j.left ⁻¹ᵁ O),
      good U ∧ IsOpenImmersion j.left ∧ x.val ∈ Set.range j.left ∧
      AlgebraicGeometry.Etale f.left ∧ ∀ a, f.left.appTop (AffineSpace.coord base a) =
        j.left.appLE O ⊤ h (v a) := by
  let B := Γ(Y.left,O)
  let P := MvPolynomial (Fin n) ℂ
  let := (structureMap Y O).hom.toAlgebra
  let g : P →ₐ[ℂ] B := aeval v
  let := g.toRingHom.toAlgebra
  have : IsScalarTower ℂ P B := .of_algebraMap_eq' g.comp_algebraMap.symm
  have := hy.1
  have : Algebra.FiniteType ℂ B := finite_type ho
  have : Algebra.FiniteType P B := .of_restrictScalars_finiteType ℂ P B
  have : FinitePresentation P B := FinitePresentation.of_finiteType.mp ‹_›
  have : IsEtaleAt P (ho.primeIdealOf x).asIdeal := he
  obtain ⟨t,ht,het⟩ := exists_etale_of_isEtaleAt (R := P) (ho.primeIdealOf x).asIdeal
  let S := Localization.Away t
  let l : B ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap B S)
  let j := Spec.map l ≫ ho.fromSpec
  let U : Variety := Over.mk (j ≫ Y.hom)
  let a : CommRingCat.of P ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap P S)
  let f := Spec.map a ≫ (AffineSpace.SpecIso (Fin n) (.of ℂ)).inv
  have hf : f ≫ (A n).hom = j ≫ Y.hom := by
    change f ≫ AffineSpace (Fin n) base ↘ base = _
    unfold f j
    rw [Category.assoc,AffineSpace.SpecIso_inv_over,Category.assoc,fromSpec_over,
      ← Spec.map_comp,← Spec.map_comp]
    congr 1
    exact congrArg CommRingCat.ofHom ((IsScalarTower.algebraMap_eq ℂ P S).symm.trans
      (IsScalarTower.algebraMap_eq ℂ B S))
  have hej : AlgebraicGeometry.Etale (Spec.map a) := by
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)]
    exact RingHom.etale_algebraMap.mpr het
  have h : ⊤ ≤ ho.fromSpec ⁻¹ᵁ O := ho.fromSpec_preimage_self.ge
  have hj : ⊤ ≤ j ⁻¹ᵁ O := fun y _ => h (show Spec.map l y ∈ ⊤ from trivial)
  refine ⟨U,Over.homMk j rfl,Over.homMk f hf,hj,good_open hy j,
    inferInstanceAs (IsOpenImmersion j),?_,inferInstanceAs (AlgebraicGeometry.Etale f),?_⟩
  · have hr : ho.primeIdealOf x ∈ Set.range (Spec.map l) := by
      change ho.primeIdealOf x ∈ Set.range (PrimeSpectrum.comap (algebraMap B S))
      rw [PrimeSpectrum.localization_away_comap_range S t]
      exact ht
    obtain ⟨y,hy'⟩ := hr
    exact ⟨y, (congrArg ho.fromSpec hy').trans (ho.fromSpec_primeIdealOf x)⟩
  · intro i
    change f.appTop (AffineSpace.coord base i) = j.appLE O ⊤ hj (v i)
    have eq : j.appLE O ⊤ hj = (Scheme.ΓSpecIso B).inv ≫ (Spec.map l).appTop := by
      rw [← appLE_fromSpec ho h]
      rw [Scheme.Hom.appTop, (Spec.map l).app_eq_appLE]
      exact
        ((Spec.map l).appLE_comp_appLE ho.fromSpec O ⊤ ⊤ h le_top).symm
    rw [eq,← Scheme.ΓSpecIso_inv_naturality,Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,AffineSpace.SpecIso_inv_appTop_coord,← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality,CommRingCat.comp_apply,CommRingCat.comp_apply]
    exact congrArg (Scheme.ΓSpecIso _).inv (congrArg l (aeval_X (R := ℂ) v i))

lemma dim_sections {Y : Variety} {d : ℕ} [IsIntegral Y.left] (hy : IntegralDim Y d)
    {O : Y.left.Opens} [Nonempty O] (ho : IsAffineOpen O) :
    ringKrullDim Γ(Y.left,O) = d := by
  obtain ⟨⟨_,_,_⟩,_,hd⟩ := hy
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (IsHomeomorph.topologicalKrullDim_eq _ ho.isoSpec.hom.homeomorph.isHomeomorph).symm.trans
    ((SchemeFoundations.IntegralSchemeDimension.open_dimension ℂ Y.left Y.hom O).trans hd)

lemma generic_prime {X : Scheme} [IsIntegral X] {O : X.Opens} (ho : IsAffineOpen O)
    (hx : genericPoint X ∈ O) :
    (ho.primeIdealOf ⟨genericPoint X,hx⟩).asIdeal = ⊥ := by
  let x : O := ⟨genericPoint X,hx⟩
  let q := (ho.primeIdealOf x).asIdeal
  have : Nonempty O := ⟨x⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q := ho.isLocalization_stalk x
  apply Ideal.height_eq_zero_iff_eq_bot.mp
  apply WithBot.coe_injective
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q (X.presheaf.stalk x)]
  exact ringKrullDim_eq_zero_of_isField (Field.toIsField X.functionField)

lemma uniformizer {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (hn : X.IsNormal) {O : X.Opens} (ho : IsAffineOpen O) (x : O)
    (hc : Order.coheight x.val = 1) (p : Γ(X,O))
    (hp : Irreducible (X.presheaf.germ O x x.property p)) :
    let q := (ho.primeIdealOf x).asIdeal
    q.height = 1 ∧ p ≠ 0 ∧ p ∈ q ∧ maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap Γ(X,O) (Localization.AtPrime q) p} := by
  let q := (ho.primeIdealOf x).asIdeal
  let S := Localization.AtPrime q
  let T := X.presheaf.stalk x
  have : Nonempty O := ⟨x⟩
  have : IsLocalization.AtPrime T q := ho.isLocalization_stalk x
  let e := IsLocalization.algEquiv q.primeCompl S T
  have hd : ringKrullDim T = 1 := by rw [ringKrullDim_stalk_eq_coheight, hc]; rfl
  have hh : q.height = 1 := by
    apply WithBot.coe_injective
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q T]
    exact hd
  have : IsNoetherianRing Γ(X,O) := IsLocallyNoetherian.component_noetherian ⟨O,ho⟩
  have : IsIntegrallyClosed T := (hn x).2
  have : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  have hs : ringKrullDim S = 1 := e.toRingEquiv.ringKrullDim.trans hd
  have hr : Ring.KrullDimLE 1 S := Ring.krullDimLE_iff.mpr hs.le
  have : Ring.DimensionLEOne S :=
    ⟨fun hP hP' ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hr _ hP hP'⟩
  have : IsDedekindRing S := ⟨⟩
  have hfield : ¬IsField S := fun h ↦ zero_ne_one ((ringKrullDim_eq_zero_of_isField h).symm.trans hs)
  have : IsDiscreteValuationRing S :=
    ((IsDiscreteValuationRing.TFAE S hfield).out 3 1).mp (inferInstance : IsDedekindDomain S)
  have hpi : Irreducible (algebraMap Γ(X,O) S p) := by
    rw [← MulEquiv.irreducible_iff e, e.commutes]
    exact hp
  exact ⟨hh,fun h => hpi.ne_zero (by rw [h,map_zero]),
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S q p).mp hpi.not_isUnit,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hpi⟩


/-- Lift a transcendence basis of the branch and prepend the chosen
uniformizer. Both polynomial maps are étale at the specified primes. -/
lemma parameters {C : Type} [CommRing C] [IsDomain B] [IsDomain C]
    [Algebra ℂ B] [Algebra ℂ C] [FiniteType ℂ B] [FiniteType ℂ C]
    (ρ : B →ₐ[ℂ] C) (hs : Function.Surjective ρ)
    {d : ℕ} (hb : ringKrullDim B = ↑(d+1)) (hc : ringKrullDim C = ↑d)
    (q : Ideal B) [q.IsPrime] (he : q = RingHom.ker ρ.toRingHom)
    (h1 : q.height = 1) (p : B) (hp : p ≠ 0) (hm : p ∈ q)
    (hu : maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap B (Localization.AtPrime q) p}) :
    ∃ w : Fin d → B, ρ p = 0 ∧
      (let := (aeval (R := ℂ) (Fin.append (fun _ : Fin 1 => p) w)).toRingHom.toAlgebra
       IsEtaleAt (MvPolynomial (Fin (1+d)) ℂ) q) ∧
      (let := (aeval (R := ℂ) (ρ ∘ w)).toRingHom.toAlgebra
       IsEtaleAt (MvPolynomial (Fin d) ℂ) (⊥ : Ideal C)) := by
  obtain ⟨v,hv⟩ := independent_coordinates ℂ hc
  choose w hw using fun i => hs (v i)
  have hi : Function.Injective (aeval (R := ℂ) (ρ ∘ w)) := by
    rw [show ρ ∘ w = v from funext hw]
    exact hv
  refine ⟨w,show p ∈ RingHom.ker ρ.toRingHom by rwa [← he],?_,?_⟩
  · apply etale_evaluation ℂ _ q (by omega : 1+d ≤ d+1)
      (affine_trdeg ℂ q 1 (by rw [Nat.add_comm]; exact hb) h1) (Fin.natAdd 1)
    · intro z hz
      rw [show Fin.append (fun _ : Fin 1 => p) w ∘ Fin.natAdd 1 = w from
        funext (Fin.append_right _ _),he] at hz
      apply hi
      rw [map_zero]
      change aeval (fun i => ρ (w i)) z = 0
      rw [← comp_aeval]
      exact hz
    · exact fun _ => ⟨Fin.castAdd d 0,by rwa [Fin.append_left],by rwa [Fin.append_left],
        by rwa [Fin.append_left]⟩
    · omega
  · apply etale_evaluation ℂ _ ⊥ (Nat.le_succ d)
      (affine_trdeg ℂ ⊥ 0 (by simpa using hc) Ideal.height_bot) id
    · intro z hz
      exact hi (hz.trans (map_zero _).symm)
    · omega
    · exact fun _ => rfl

lemma appLE_top {X Y : Scheme} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ le_top = f.appTop := by
  rw [Scheme.Hom.appTop, f.app_eq_appLE]
  rfl

/-- Cut down the branch chart over the ambient chart, retaining its center. -/
lemma shrink {Y Z U T : Variety} {d : ℕ} (i : Z ⟶ Y) (j : U ⟶ Y)
    [IsOpenImmersion j.left] (k : T ⟶ Z) [IsOpenImmersion k.left]
    (g : T ⟶ A d) [AlgebraicGeometry.Etale g.left] (ht : good T)
    (z : Z.left) (hj : i.left z ∈ Set.range j.left) (hk : z ∈ Set.range k.left)
    (V : Z.left.Opens) (hv : ⊤ ≤ k.left ⁻¹ᵁ V)
    (u : Fin d → Γ(Z.left,V))
    (hg : ∀ a, g.left.appTop (AffineSpace.coord base a) = k.left.appLE V ⊤ hv (u a)) :
    ∃ (W : Variety) (b : W ⟶ Z) (h : W ⟶ U) (r : W ⟶ A d) (hv' : ⊤ ≤ b.left ⁻¹ᵁ V),
      good W ∧ IsOpenImmersion b.left ∧ Nonempty W.left ∧ h ≫ j = b ≫ i ∧
      AlgebraicGeometry.Etale r.left ∧
      ∀ a, r.left.appTop (AffineSpace.coord base a) = b.left.appLE V ⊤ hv' (u a) := by
  let D := (k.left ≫ i.left) ⁻¹ᵁ j.left.opensRange
  let W : Variety := Over.mk (D.ι ≫ T.hom)
  let l : W ⟶ T := Over.homMk D.ι rfl
  have hl : IsOpenImmersion l.left := inferInstanceAs (IsOpenImmersion D.ι)
  have hr : Set.range (l.left ≫ k.left ≫ i.left) ⊆ Set.range j.left := by
    rintro _ ⟨y,rfl⟩
    exact (show (y : D).val ∈ D from y.property)
  let a := IsOpenImmersion.lift j.left (l.left ≫ k.left ≫ i.left) hr
  have ha : a ≫ j.left = l.left ≫ k.left ≫ i.left := IsOpenImmersion.lift_fac _ _ _
  have hw : a ≫ U.hom = W.hom := by
    rw [← Over.w j,← Category.assoc,ha,Category.assoc,Category.assoc,Over.w,Over.w,Over.w]
  have hv' : ⊤ ≤ (l ≫ k).left ⁻¹ᵁ V := fun y _ => hv (show l.left y ∈ ⊤ from trivial)
  refine ⟨W,l ≫ k,Over.homMk a hw,l ≫ g,hv',good_open ht D.ι,
    inferInstanceAs (IsOpenImmersion (l.left ≫ k.left)),?_,?_,
    inferInstanceAs (AlgebraicGeometry.Etale (l.left ≫ g.left)),?_⟩
  · obtain ⟨y,rfl⟩ := hk
    exact ⟨⟨y,hj⟩⟩
  · apply Over.OverMorphism.ext
    exact ha.trans (Category.assoc _ _ _).symm
  · intro m
    change (l.left ≫ g.left).appTop _ = _
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,hg,← CommRingCat.comp_apply,
      ← appLE_top,Scheme.Hom.appLE_comp_appLE]
    rfl

lemma pull_square {Y Z U W : Scheme} (i : Z ⟶ Y) (j : U ⟶ Y) (b : W ⟶ Z) (h : W ⟶ U)
    (e : h ≫ j = b ≫ i) (O : Y.Opens) (hj : ⊤ ≤ j ⁻¹ᵁ O) (hb : ⊤ ≤ b ⁻¹ᵁ (i ⁻¹ᵁ O)) :
    j.appLE O ⊤ hj ≫ h.appTop = i.app O ≫ b.appLE _ ⊤ hb := by
  rw [← appLE_top,Scheme.Hom.appLE_comp_appLE,← Scheme.Hom.comp_appLE]
  congr 1

lemma coord_push {X : Variety} {n : ℕ} (f : X ⟶ A n) (x : Points X) (a : Fin n) :
    coords n (Analytification.push f x) a = value (X := X) (f.left.appTop (AffineSpace.coord base a)) x := by
  unfold coords value Analytification.push
  rw [Over.comp_left, Scheme.Hom.comp_appTop,CommRingCat.comp_apply]

lemma restriction_algebra {Y Z : Variety} (i : Z ⟶ Y) (O : Y.left.Opens) :
    structureMap Y O ≫ i.left.app O = structureMap Z (i.left ⁻¹ᵁ O) := by
  unfold structureMap
  rw [Category.assoc, i.left.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Over.w]

theorem simultaneous : Specs.GeoVolumeTwo.Betti.BranchParameters.simultaneous := by
  intro Y Z d i iz hy hn hz hi ξ hξ p hp F hF hmiss
  let z := genericPoint Z.left
  have iy := hy.2.1
  have fy := hy.1.1
  have fz := hz.1.1
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  obtain ⟨O,ho,hx,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show ξ ∈ (⟨Fᶜ,hF.isOpen_compl⟩ : Y.left.Opens) from hmiss)
  let V := i.left ⁻¹ᵁ O
  have hv : IsAffineOpen V := ho.preimage i.left
  let y : O := ⟨ξ,hx⟩
  let w : V := ⟨z,hx⟩
  have : Nonempty O := ⟨y⟩
  have : Nonempty V := ⟨w⟩
  let B := Γ(Y.left,O)
  let C := Γ(Z.left,V)
  let := (structureMap Y O).hom.toAlgebra
  let := (structureMap Z V).hom.toAlgebra
  have : FiniteType ℂ B := finite_type ho
  have : FiniteType ℂ C := finite_type hv
  let ρ : B →ₐ[ℂ] C := { (i.left.app O).hom with
    commutes' := fun c => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (restriction_algebra i O)) c }
  have hs : Function.Surjective ρ := i.left.app_surjective O ho
  let q := (ho.primeIdealOf y).asIdeal
  have hzero : (hv.primeIdealOf w).asIdeal = ⊥ := generic_prime hv hx
  have he : q = RingHom.ker ρ.toRingHom := by
    have e := IsAffineOpen.comap_primeIdealOf_appLE (f := i.left) (x := z)
      O ho V hv le_rfl (show z ∈ V from hx)
    have e' : q = (hv.primeIdealOf w).asIdeal.comap ρ.toRingHom := by
      rw [Scheme.Hom.appLE_eq_app] at e
      exact congrArg PrimeSpectrum.asIdeal e.symm
    rw [e',hzero]
    rfl
  let r := Y.left.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op p
  have hr : Irreducible (Y.left.presheaf.germ O y y.property r) := by
    unfold r
    rw [TopCat.Presheaf.germ_res_apply]
    exact hp
  obtain ⟨h1,hne,hm,hu⟩ := uniformizer hn ho y hξ r hr
  obtain ⟨v,hr0,het,het'⟩ := parameters ρ hs (dim_sections hy ho) (dim_sections hz hv)
    q he h1 r hne hm hu
  obtain ⟨U,j,f,hj,gu,oj,xj,ef,cf⟩ :=
    chart hy.1 ho y (Fin.append (fun _ : Fin 1 => r) v) het
  have ht : let := (aeval (R := ℂ) (ρ ∘ v)).toRingHom.toAlgebra
            IsEtaleAt (MvPolynomial (Fin d) ℂ) (hv.primeIdealOf w).asIdeal := by
    have eq : hv.primeIdealOf w = ⟨⊥,inferInstance⟩ := PrimeSpectrum.ext hzero
    rw [eq]
    exact het'
  obtain ⟨T,k,g,hk,gt,ok,xk,eg,cg⟩ := chart hz.1 hv w (ρ ∘ v) ht
  obtain ⟨W,b,h,a,hb,gw,ob,nw,sq,ea,ca⟩ :=
    shrink i j k g gt z xj xk V hk (ρ ∘ v) cg
  have eq : h.left ≫ j.left = b.left ≫ i.left := congrArg (fun m => m.left) sq
  have pull := pull_square i.left j.left b.left h.left eq O hj hb
  have first : f.left.appTop (AffineSpace.coord base (Fin.castAdd d (0 : Fin 1))) =
      j.left.appTop p := by
    rw [cf,Fin.append_left]
    unfold r
    rw [← CommRingCat.comp_apply,Scheme.Hom.map_appLE,appLE_top]
  have zero : (h ≫ f).left.appTop (AffineSpace.coord base (Fin.castAdd d (0 : Fin 1))) = 0 := by
    rw [Over.comp_left,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,cf,Fin.append_left,
      ← CommRingCat.comp_apply,pull,CommRingCat.comp_apply]
    change b.left.appLE V ⊤ hb (ρ r) = 0
    rw [hr0,map_zero]
  have tail (m : Fin d) : (h ≫ f).left.appTop (AffineSpace.coord base (Fin.natAdd 1 m)) =
      a.left.appTop (AffineSpace.coord base m) := by
    rw [Over.comp_left,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,cf,Fin.append_right,
      ← CommRingCat.comp_apply,pull,CommRingCat.comp_apply,ca]
    rfl
  refine ⟨U,W,j,b,h,f,a,gu,gw,oj,ob,xj,?_,nw,sq,ef,ea,first,zero,tail,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩
    exact hsub (hj (show u ∈ ⊤ from trivial))
  · intro u
    rw [coord_push,first]
    unfold value Analytification.push
    rw [Over.comp_left,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
  · intro u
    have ep : Analytification.push f (Analytification.push h u) =
        Analytification.push (h ≫ f) u := Category.assoc _ _ _
    rw [ep]
    funext m
    refine Fin.addCases ?_ ?_ m
    · intro t
      rw [Subsingleton.elim t 0,Fin.append_left,coord_push,zero]
      exact map_zero (((u : origin ⟶ W).left.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom)
    · intro t
      rw [Fin.append_right,coord_push,tail,coord_push]

end GeoVolumeTwo.Betti.BranchParameters
