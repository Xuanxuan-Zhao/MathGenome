import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceHyperplaneSectionIdeal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjHomogeneousQuotients
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.KrullDimension.Field

/-! Local equations and nonemptiness for projective hyperplane sections. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomogeneousLocalization

universe u

namespace SchemeFoundations.SurfaceHyperplaneSectionIdeal

open Specs.SchemeFoundations.SurfaceHyperplaneSectionIdeal
  (Base baseOpen projectiveOver HyperplaneIdealType AffineIdealComparison
    HyperplaneSubschemeNonempty homogeneousHyperplaneIdeal ambientHyperplaneImmersion)
open Specs.SchemeFoundations.RelativeProjectiveSpace (PolynomialPieces)
open Specs.SchemeFoundations.RelativeProj (Gluing)
open Specs.SchemeFoundations.ProjTwistingLine (LocalDegreeOne standardOpen chartRatio ratio)
open Specs.SchemeFoundations.ProjHomogeneousQuotients
  (localizedIdeal quotientMapValue quotientHom quotientPiece irrelevant_le_map)

noncomputable section

/-- The defining ideal of the pullback of the ambient homogeneous quotient. -/
def hyperplaneIdeal : HyperplaneIdealType.{u} :=
  @Specs.SchemeFoundations.SurfaceHyperplaneSectionIdeal.hyperplaneIdeal

/-- Contracting the localized principal ideal to degree zero gives the ideal of the ratio. -/
private theorem localizedPrincipalIdeal
    {R σ : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    {A : ℕ → σ} [GradedRing A] {f g : R}
    (hf : f ∈ A 1) (hg : g ∈ A 1) (I : HomogeneousIdeal A)
    (hI : I.toIdeal = Ideal.span {g}) :
    localizedIdeal I f = Ideal.span {ratio A hf hg} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective A hf z
    change (Away.mk A hf m a ha).val ∈
      I.toIdeal.map (algebraMap R (Localization.Away f)) at hz
    rw [Away.val_mk, Localization.mk_eq_mk',
      IsLocalization.mk'_mem_map_algebraMap_iff] at hz
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hz
    -- The extra factor of f keeps the numerator degree positive, even when m = t = 0.
    have ht' : f ^ (t + 1) * a ∈ I.toIdeal := by
      simpa only [pow_succ', mul_assoc] using I.toIdeal.mul_mem_left f ht
    rw [hI, Ideal.mem_span_singleton] at ht'
    obtain ⟨c, hc⟩ := ht'
    have hp : f ^ (t + 1) ∈ A (t + 1) := by
      simpa using SetLike.pow_mem_graded (t + 1) hf
    have ha' : a ∈ A m := by simpa using ha
    have hprod : f ^ (t + 1) * a ∈ A (1 + (m + t)) := by
      simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        SetLike.mul_mem_graded hp ha'
    let c₀ := DirectSum.decompose A c (m + t)
    have hnum : f ^ (t + 1) * a = g * (c₀ : R) := by
      have h := congrArg (fun x : R => (DirectSum.decompose A x (1 + (m + t)) : R)) hc
      rwa [DirectSum.decompose_of_mem_same A hprod,
        DirectSum.coe_decompose_mul_add_of_left_mem A hg] at h
    apply Ideal.mem_span_singleton.mpr
    refine ⟨Away.mk A hf (m + t) c₀ (by simp), ?_⟩
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, ratio, Away.val_mk, Away.val_mk, Away.val_mk,
      Localization.mk_mul]
    let s (j : ℕ) : Submonoid.powers f := ⟨f ^ j, j, rfl⟩
    change Localization.mk a (s m) = Localization.mk (g * c₀) (s 1 * s (m + t))
    have hd : s 1 * s (m + t) = s m * s (t + 1) := by
      apply Subtype.ext
      change f ^ 1 * f ^ (m + t) = f ^ m * f ^ (t + 1)
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hd, ← hnum, mul_comm (f ^ (t + 1)), Localization.mk_eq_mk']
    exact (IsLocalization.mk'_cancel (S := Localization.Away f) a (s m) (s (t + 1))).symm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change (ratio A hf hg).val ∈ I.toIdeal.map (algebraMap R (Localization.Away f))
    rw [ratio, Away.val_mk, Localization.mk_eq_mk',
      IsLocalization.mk'_mem_map_algebraMap_iff]
    exact ⟨1, by simp [hI]⟩

variable {k : Type u} [Field k] {n : ℕ} {P : PolynomialPieces (Base k) n}

private instance topChart_isIso (G : Gluing P.algebra (projectiveOver P)) :
    IsIso (G.ι.app (baseOpen k)) := by
  have : IsIso (baseOpen k).1.ι := inferInstanceAs (IsIso (Scheme.topIso (Base k)).hom)
  exact (G.isPullback (baseOpen k)).isIso_snd_of_isIso

set_option backward.isDefEq.respectTransparency false in
private instance ambientHyperplane_isClosedImmersion
    (G : Gluing P.algebra (projectiveOver P))
    (g : LocalDegreeOne P.algebra (baseOpen k)) :
    IsClosedImmersion (ambientHyperplaneImmersion G g) := by
  have : IsClosedImmersion (quotientMapValue (homogeneousHyperplaneIdeal g)) :=
    ProjHomogeneousQuotients.closedImmersion _
  have : IsIso (G.ι.app (baseOpen k)) := topChart_isIso G
  have : IsClosedImmersion (G.ι.app (baseOpen k)) :=
    MorphismProperty.of_isIso @IsClosedImmersion _
  exact IsClosedImmersion.comp _ _

private theorem standardOpen_isAffine (G : Gluing P.algebra (projectiveOver P))
    (g : LocalDegreeOne P.algebra (baseOpen k)) : IsAffineOpen (standardOpen G (baseOpen k) g) := by
  apply (G.ι.app (baseOpen k)).isAffineOpen_iff_of_isOpenImmersion.mpr
  exact Proj.isAffineOpen_basicOpen _ _ g.property Nat.one_pos

set_option backward.isDefEq.respectTransparency false in
private theorem ambientHyperplane_support (G : Gluing P.algebra (projectiveOver P))
    (g : LocalDegreeOne P.algebra (baseOpen k)) :
    ((ambientHyperplaneImmersion G g).ker.support : Set (projectiveOver P).left) =
      (standardOpen G (baseOpen k) g : Set (projectiveOver P).left)ᶜ := by
  let U := baseOpen k
  let q := quotientMapValue (homogeneousHyperplaneIdeal g)
  let d := G.ι.app U
  rw [Scheme.Hom.support_ker,
    (ambientHyperplaneImmersion G g).isClosedEmbedding.isClosed_range.closure_eq]
  ext x
  obtain ⟨y, rfl⟩ := d.homeomorph.surjective x
  change d y ∈ Set.range (q ≫ d) ↔
    d y ∉ d ''ᵁ Proj.basicOpen (P.algebra.grading U.1) (g : P.algebra.ring U.1)
  have hleft : d y ∈ Set.range (q ≫ d) ↔ y ∈ Set.range q := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, d.homeomorph.injective hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  have hright : d y ∈ d ''ᵁ Proj.basicOpen (P.algebra.grading U.1) (g : P.algebra.ring U.1) ↔
      y ∈ Proj.basicOpen (P.algebra.grading U.1) (g : P.algebra.ring U.1) := by
    constructor
    · rintro ⟨z, hz, h⟩
      exact (d.homeomorph.injective h) ▸ hz
    · exact fun h ↦ ⟨y, h, rfl⟩
  rw [hleft, hright]
  change y ∈ Set.range (quotientMapValue (homogeneousHyperplaneIdeal g)) ↔ _
  rw [ProjHomogeneousQuotients.image (homogeneousHyperplaneIdeal g)]
  change (Ideal.span {(g : P.algebra.ring U.1)} ≤ y.asHomogeneousIdeal.toIdeal) ↔
    ¬ ¬ ((g : P.algebra.ring U.1) ∈ y.asHomogeneousIdeal)
  rw [Ideal.span_le, Set.singleton_subset_iff, not_not]
  rfl

private theorem projectiveOver_isProper (G : Gluing P.algebra (projectiveOver P)) :
    IsProper (projectiveOver P).hom := by
  let U := baseOpen k
  have : IsIso U.1.ι := inferInstanceAs (IsIso (Scheme.topIso (Base k)).hom)
  have : IsIso (G.ι.app U) := topChart_isIso G
  let A := P.algebra.ring U.1
  let 𝒜 := P.algebra.grading U.1
  let c := Specs.SchemeFoundations.ProjAffineBaseChange.scalarToZero 𝒜
  have hc : Function.Bijective c := P.algebra.zero_bijective U
  have : IsIso (CommRingCat.ofHom c) := (RingEquiv.ofBijective c hc).toCommRingCatIso.isIso_hom
  have : Algebra.FiniteType (𝒜 0) A := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := c)
    change (MvPolynomial.C : Γ(Base k, ⊤) →+*
      MvPolynomial (Fin (n + 1)) Γ(Base k, ⊤)).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) (G.ι.app U) _).mp
  have hproper : IsProper (P.algebra.chartBase U ≫ U.1.ι) := by
    change IsProper (((Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom c)) ≫ U.2.isoSpec.inv) ≫ U.1.ι)
    infer_instance
  exact (congrArg IsProper (G.isPullback U).w).mp hproper

private theorem not_isAffine_of_positive_dimension
    {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Base k)
    [UniversallyClosed f] (hd : 0 < topologicalKrullDim Y) : ¬ IsAffine Y := by
  intro hY
  let := (isField_of_universallyClosed k f).toField
  have hzero : topologicalKrullDim Y = 0 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ Y.isoSpec.hom.homeomorph.isHomeomorph]
    change topologicalKrullDim (PrimeSpectrum Γ(Y, ⊤)) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ringKrullDim_eq_zero_of_field Γ(Y, ⊤)
  exact (ne_of_gt hd) hzero

/-- Every degree-one equation has a nonempty zero subscheme on the embedded source. -/
theorem hyperplaneSubscheme_nonempty : HyperplaneSubschemeNonempty.{u} := by
  intro k _ n P G Y _ i _ hd g
  have := projectiveOver_isProper G
  have hmeet : ∃ y : Y, i y ∉ standardOpen G (baseOpen k) g := by
    by_contra! hall
    have hpre : i ⁻¹ᵁ standardOpen G (baseOpen k) g = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ hall y
    have ha := (standardOpen_isAffine G g).preimage i
    rw [hpre] at ha
    have : IsAffine Y := (IsAffine.iff_of_isIso Y.topIso.hom).mp ha
    exact not_isAffine_of_positive_dimension (i ≫ (projectiveOver P).hom) hd this
  obtain ⟨y, hy⟩ := hmeet
  have h : y ∈ (hyperplaneIdeal G i g).support := by
    unfold hyperplaneIdeal Specs.SchemeFoundations.SurfaceHyperplaneSectionIdeal.hyperplaneIdeal
    rw [Scheme.IdealSheafData.support_comap]
    change i y ∈ ((ambientHyperplaneImmersion G g).ker.support : Set (projectiveOver P).left)
    rw [ambientHyperplane_support]
    exact hy
  change y ∈ ((hyperplaneIdeal G i g).support : Set Y) at h
  rw [← Scheme.IdealSheafData.range_subschemeι] at h
  obtain ⟨z, _⟩ := h
  exact ⟨z⟩

/-- Extending a quotient along a ring map extends its defining ideal. -/
private theorem ker_of_pushout_of_surjective
    {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {l : B ⟶ D} {r : C ⟶ D} (H : IsPushout f g l r)
    (hg : Function.Surjective g.hom) :
    RingHom.ker l.hom = (RingHom.ker g.hom).map f.hom := by
  let J := (RingHom.ker g.hom).map f.hom
  have hJ : J ≤ RingHom.ker l.hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change l (f a) = 0
    have hw := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H.w) a
    change l (f a) = r (g a) at hw
    rw [hw, show g a = 0 from ha, map_zero]
  let π : B ⟶ CommRingCat.of (B ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let e := RingHom.quotientKerEquivOfSurjective hg
  let lift := Ideal.Quotient.lift (RingHom.ker g.hom) (π.hom.comp f.hom) (by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f.hom ha))
  let φ : C ⟶ CommRingCat.of (B ⧸ J) := CommRingCat.ofHom (lift.comp e.symm.toRingHom)
  have hφ : f ≫ π = g ≫ φ := by
    ext a
    change π (f a) = lift (e.symm (g a))
    rw [show g a = e (Ideal.Quotient.mk (RingHom.ker g.hom) a) from rfl,
      RingEquiv.symm_apply_apply]
    rfl
  let ψ := H.desc π φ hφ
  have hψ : l ≫ ψ = π := H.inl_desc π φ hφ
  refine le_antisymm (fun b hb ↦ ?_) hJ
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π b = 0
  rw [← hψ, CommRingCat.comp_apply, show l b = 0 from hb, map_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem ideal_comap_on_affines
    {Z H Y : Scheme.{u}} (j : H ⟶ Z) [IsClosedImmersion j]
    (i : Y ⟶ Z) (V : Z.affineOpens) (W : Y.affineOpens) (h : W.1 ≤ i ⁻¹ᵁ V.1) :
    (j.ker.comap i).ideal W = (RingHom.ker (j.app V.1).hom).map (i.appLE V.1 W.1 h).hom := by
  let p := pullback.fst i j
  let q := pullback.snd i j
  let U := j ⁻¹ᵁ V.1
  let T := p ⁻¹ᵁ W.1
  have hp : IsPullback p q i j := IsPullback.of_hasPullback i j
  have hT : T = p ⁻¹ᵁ W.1 ⊓ q ⁻¹ᵁ U := by
    apply (inf_eq_left.mpr ?_).symm
    change p ⁻¹ᵁ W.1 ≤ q ⁻¹ᵁ (j ⁻¹ᵁ V.1)
    rw [← Scheme.Hom.comp_preimage, ← hp.w, Scheme.Hom.comp_preimage]
    exact p.preimage_mono h
  have hs := Scheme.Hom.isPullback_resLE hp (UT := U) (UY := T) le_rfl h hT
  have : IsAffine V.1.toScheme := V.2
  have : IsAffine W.1.toScheme := W.2
  have : IsAffine U.toScheme := V.2.preimage j
  have ht := isPushout_appTop_of_isPullback hs
  have ht' : IsPushout (i.appLE V.1 W.1 h) (j.appLE V.1 U le_rfl)
      (p.appLE W.1 T le_rfl) (q.appLE U T (hT.trans_le inf_le_right)) := by
    apply ht.of_iso V.1.topIso W.1.topIso U.topIso T.topIso
    all_goals simp [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
  have hpqc : QuasiCompact p := MorphismProperty.pullback_fst _ _ (inferInstance : QuasiCompact j)
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j i, p.ker_apply W]
  have hker := ker_of_pushout_of_surjective ht' (by
    rw [Scheme.Hom.appLE_eq_app]
    exact j.app_surjective V.1 V.2)
  simpa only [T, U, Scheme.Hom.appLE_eq_app] using hker

private theorem ker_comp_ring_iso {A B C : CommRingCat.{u}}
    (f : A ⟶ B) (e : B ≅ C) : RingHom.ker (f ≫ e.hom).hom = RingHom.ker f.hom := by
  rw [CommRingCat.hom_comp]
  exact RingHom.ker_comp_of_injective f.hom (ConcreteCategory.bijective_of_isIso e.hom).1

set_option backward.isDefEq.respectTransparency false in
private theorem quotient_chart_kernel
    {R σ : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    {A : ℕ → σ} [GradedRing A] (I : HomogeneousIdeal A) {f : R} (hf : f ∈ A 1) :
    RingHom.ker ((quotientMapValue I).app (Proj.basicOpen A f)).hom =
      (localizedIdeal I f).map (Proj.awayToSection A f).hom := by
  let q := quotientMapValue I
  let D := Proj.basicOpen A f
  let s := Proj.basicOpenIsoAway A f hf Nat.one_pos
  let t := Proj.basicOpenIsoAway (quotientPiece I) (quotientHom I f)
    ((quotientHom I).2 hf) Nat.one_pos
  let m := CommRingCat.ofHom (Away.map (quotientHom I) f)
  have he : s.hom ≫ q.app D = m ≫ t.hom := by
    rw [← q.appLE_eq_app (U := D)]
    rw [show s.hom = Proj.awayToSection A f from rfl,
      show t.hom = Proj.awayToSection (quotientPiece I) (quotientHom I f) from rfl]
    unfold q quotientMapValue D m
    exact Proj.awayToSection_comp_appLE (quotientHom I) (irrelevant_le_map I) hf
  have hk : RingHom.ker m.hom = localizedIdeal I f := by
    obtain ⟨e, he⟩ := ProjHomogeneousQuotients.chartRingQuotient I hf
    change RingHom.ker (Away.map (quotientHom I) f) = _
    rw [← he, RingHom.ker_equiv_comp, Ideal.mk_ker]
  have hs : (RingHom.ker (q.app D).hom).comap s.hom.hom = localizedIdeal I f := by
    rw [RingHom.comap_ker, ← CommRingCat.hom_comp, he, ker_comp_ring_iso, hk]
  change RingHom.ker (q.app D).hom = (localizedIdeal I f).map s.hom.hom
  rw [← hs, Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso s.hom).2]

set_option backward.isDefEq.respectTransparency false in
private theorem ker_ideal_comp_iso {X Y Z : Scheme.{u}} (q : X ⟶ Y) [QuasiCompact q]
    (d : Y ⟶ Z) [IsIso d] (D : Y.affineOpens) :
    (q ≫ d).ker.ideal ⟨d ''ᵁ D.1, D.2.image_of_isOpenImmersion d⟩ =
      (q.ker.ideal D).map (d.appIso D.1).inv.hom := by
  have hp : IsPullback q (𝟙 X) d (q ≫ d) :=
    (IsPullback.of_horiz_isIso (show CommSq (𝟙 X) q (q ≫ d) d from ⟨by simp⟩)).flip
  rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (q ≫ d) q (𝟙 X) d hp D,
    Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso (d.appIso D.1).inv).2]

set_option backward.isDefEq.respectTransparency false in
private theorem ambientHyperplane_chart_kernel
    (G : Gluing P.algebra (projectiveOver P))
    (b g : LocalDegreeOne P.algebra (baseOpen k)) :
    RingHom.ker ((ambientHyperplaneImmersion G g).app (standardOpen G (baseOpen k) b)).hom =
      Ideal.span {chartRatio G (baseOpen k) b g} := by
  let U := baseOpen k
  let A := P.algebra.grading U.1
  let f : P.algebra.ring U.1 := b
  let I := homogeneousHyperplaneIdeal g
  let q := quotientMapValue I
  let d := G.ι.app U
  let D : (Proj A).affineOpens :=
    ⟨Proj.basicOpen A f, Proj.isAffineOpen_basicOpen A f b.property Nat.one_pos⟩
  let V : (projectiveOver P).left.affineOpens :=
    ⟨standardOpen G U b, standardOpen_isAffine G b⟩
  have : IsClosedImmersion q := ProjHomogeneousQuotients.closedImmersion I
  have : IsIso d := topChart_isIso G
  change RingHom.ker ((q ≫ d).app V.1).hom = _
  rw [← (q ≫ d).ker_apply V]
  have hker : (q ≫ d).ker.ideal V = (q.ker.ideal D).map (d.appIso D.1).inv.hom :=
    ker_ideal_comp_iso q d D
  rw [hker, q.ker_apply D]
  change (RingHom.ker (q.app (Proj.basicOpen A f)).hom).map (d.appIso D.1).inv.hom = _
  rw [quotient_chart_kernel I b.property, localizedPrincipalIdeal b.property g.property I rfl,
    Ideal.map_map, Ideal.map_span, Set.image_singleton]
  rfl

/-- On an affine subopen of a frame chart, the pulled-back ratio generates the ideal. -/
theorem affineIdealComparison : AffineIdealComparison.{u} := by
  intro k _ n P G Y i b g W h
  let V : (projectiveOver P).left.affineOpens :=
    ⟨standardOpen G (baseOpen k) b, standardOpen_isAffine G b⟩
  change ((ambientHyperplaneImmersion G g).ker.comap i).ideal W = _
  rw [ideal_comap_on_affines (ambientHyperplaneImmersion G g) i V W h,
    ambientHyperplane_chart_kernel G b g, Ideal.map_span, Set.image_singleton]

end

end SchemeFoundations.SurfaceHyperplaneSectionIdeal
