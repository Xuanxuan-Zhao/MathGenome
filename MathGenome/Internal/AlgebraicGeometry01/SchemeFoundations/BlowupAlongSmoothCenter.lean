import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupAlongSmoothCenter
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupStrata
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterExceptionalDivisor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
import Batteries.Tactic.OpenPrivate

/-! Assembly of the smooth-center blowup formula on the original schemes. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.BlowupOfIdeal (ReesModel blowup)
open Specs.SchemeFoundations.BlowupAlongSmoothCenter
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal conormalSection pullSection)
open Specs.SchemeFoundations.ExceptionalConormalSymmetricModel (IsSymmetricModel sectionLinearMap)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (IsLocallyFreeOfRank)
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra relativeProj SectionMap)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
  (B π exceptionalIdeal E e Z i p idealModule affineIdealEquation)
open Specs.SchemeFoundations.SmoothCenterBlowupStrata (blowupOpen centerOpen exceptionalOpen openIdeal)
open Specs.SchemeFoundations.SmoothDimensionStrata (dimensionStratum dimensionRank ConstantCodimension)
open Specs.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly (canonicalForms pullbackRestrict)
open Specs.SchemeFoundations.ProjTwistingLine (twisting)
open SchemeFoundations.DivisorSpecs (IsEffectiveCartier)

namespace SchemeFoundations.BlowupAlongSmoothCenter

universe u

theorem smoothBlowup : SmoothBlowupStatement.{u} :=
  SmoothCenterBlowupStrata.smoothStrata

theorem exceptionalPullback : ExceptionalPullbackStatement.{u} :=
  SmoothCenterBlowupCharts.exceptionalPullback

theorem stratumRestrictions : StratumRestrictionsStatement.{u} := by
  refine ⟨SmoothCenterBlowupStrata.openRestriction, SmoothCenterBlowupStrata.stratumCovers,
    SmoothCenterBlowupStrata.stratumCenter, ?_⟩
  intro X S s _ I d
  have h := (SmoothDimensionStrata.strata s d).2.1
  exact ⟨h, h.preimage (π I).continuous, h.preimage (i I).continuous,
    (h.preimage (π I).continuous).preimage (e I).continuous⟩

theorem emptyCenter : EmptyCenterStatement.{u} :=
  SmoothCenterBlowupStrata.emptyCenter

theorem canonicalBundle : CanonicalBundleStatement.{u} :=
  SmoothCenterBlowupCanonicalAssembly.canonicalDivisor

private lemma effectiveCartier_top (X : Scheme.{u}) :
    IsEffectiveCartier (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨⟨U, hU⟩, hx, 1, one_mem _, ?_⟩
  exact (Ideal.span_singleton_eq_top.mpr isUnit_one).symm

set_option backward.isDefEq.respectTransparency false in
private lemma effectiveCartier_of_openCover {X : Scheme.{u}} (I : X.IdealSheafData)
    {D : Type*} (U : D → X.Opens) (hU : ⨆ d, U d = ⊤)
    (h : ∀ d, IsEffectiveCartier (I.comap (U d).ι)) :
    IsEffectiveCartier I := by
  intro x
  have hx : x ∈ ⨆ d, U d := hU.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨d, hxd⟩ := Opens.mem_iSup.mp hx
  let j := (U d).ι
  obtain ⟨V, hyV, a, ha, hgen⟩ := h d ⟨x, hxd⟩
  let W : X.affineOpens := ⟨j ''ᵁ V.1, V.2.image_of_isOpenImmersion j⟩
  let q := (j.appIso V.1).symm.commRingCatIsoToRingEquiv
  refine ⟨W, ⟨⟨x, hxd⟩, hyV, rfl⟩, q a, ?_, ?_⟩
  · rw [← MulEquivClass.map_nonZeroDivisors q]
    exact ⟨a, ha, rfl⟩
  · have hW : (I.comap j).ideal V = (I.ideal W).comap q.toRingHom :=
      I.ideal_comap_of_isOpenImmersion j V
    rw [hgen] at hW
    calc
      I.ideal W = ((I.ideal W).comap q.toRingHom).map q.toRingHom :=
        (Ideal.map_comap_of_surjective q.toRingHom q.surjective (I.ideal W)).symm
      _ = Ideal.span {q a} := by
        rw [← hW, Ideal.map_span, Set.image_singleton]
        rfl

theorem divisorCenter : DivisorCenterStatement.{u} := by
  intro k _ _ X s I _ _ _ _ hcodim
  have hI : IsEffectiveCartier I := by
    apply effectiveCartier_of_openCover I (dimensionStratum s)
      (SmoothDimensionStrata.strataCover s).1
    intro d
    let U := dimensionStratum s d
    change IsEffectiveCartier (openIdeal I U)
    cases isEmpty_or_nonempty (centerOpen I U) with
    | inl h =>
        rw [(SmoothCenterBlowupStrata.emptyCenter I U h).2.1]
        exact effectiveCartier_top U.toScheme
    | inr h =>
        have hcenter := (SmoothCenterBlowupStrata.stratumCenter s I 1 d Nat.one_pos hcodim).1 h
        exact (SmoothCenterBlowupCharts.divisorCenter (U.ι ≫ s) (openIdeal I U) d hcenter).1
  exact ⟨hI, SmoothCenterBlowupCharts.isIso_of_effectiveCartier I hI⟩

private theorem isIso_restrict_of_le {X : Scheme.{u}} {V W : X.Opens} (hVW : V ≤ W)
    {M N : X.Modules} (g : M ⟶ N) (hg : IsIso ((Scheme.Modules.restrictFunctor W.ι).map g)) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map g) := by
  let j := X.homOfLE hVW
  let a := (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι hVW)).symm ≪≫
    Scheme.Modules.restrictFunctorComp j W.ι
  exact (NatIso.isIso_map_iff a g).mpr
    (inferInstanceAs (IsIso ((Scheme.Modules.restrictFunctor j).map
      ((Scheme.Modules.restrictFunctor W.ι).map g))))

theorem centerFreeDeterminant : CenterFreeDeterminantStatement.{u} := by
  intro X S s I c C U hU
  let V := blowupOpen I U
  let J := exceptionalIdeal I
  have hV : V ≤ J.support.compl := by
    change π I ⁻¹ᵁ U ≤ (I.comap (π I)).support.compl
    rw [Scheme.IdealSheafData.support_comap]
    exact fun y hy ↦ hU hy
  let _ : Mono C.determinant := C.mono_determinant
  have hIso := SchemeFoundations.SmoothCenterBlowupCanonical.isIso_offExceptional
    J (c - 1) C.determinant C.affine_image
  let _ := isIso_restrict_of_le hV C.determinant hIso
  change IsIso ((pullbackRestrict (π I) U (canonicalForms s)).hom ≫
    (Scheme.Modules.restrictFunctor V.ι).map C.determinant)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem sectionAlgebraOnImage {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (D : X.Opens) (U : D.toScheme.Opens) :
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (D.ι ≫ s).appLE ⊤ U le_top) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ (D.ι ''ᵁ U) le_top) := by
  rw [Scheme.Hom.comp_appLE, Scheme.Opens.ι_appLE]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Adapted étale coordinates on the original scheme, using the dimension at the center point. -/
theorem adaptedCoordinates : AdaptedCoordinatesStatement.{u} := by
  intro k _ _ X s I _ _ _ _ c hc hcodim z
  let d := dimensionRank s (i I z)
  let D := dimensionStratum s d
  have hz : z ∈ centerOpen I D := by
    change i I z ∈ (D : Set X)
    rw [show (D : Set X) = {y | dimensionRank s y = d} from
      (SchemeFoundations.SmoothDimensionStrata.strata s d).1]
    rfl
  let zD : (centerOpen I D).toScheme := ⟨z, hz⟩
  have hcenter := (SchemeFoundations.SmoothCenterBlowupStrata.stratumCenter s I c d hc hcodim).1 ⟨zD⟩
  obtain ⟨R⟩ := SchemeFoundations.SmoothCenterBlowupStrata.openRestriction I D
  let z' := R.centerIso.inv zD
  obtain ⟨U, hzU, x, het, hgen⟩ :=
    SchemeFoundations.SmoothCenterBlowupCharts.adaptedCoordinates (D.ι ≫ s)
      (openIdeal I D) d c hcenter z'
  let V : X.affineOpens := ⟨D.ι ''ᵁ U.1, U.2.image_of_isOpenImmersion D.ι⟩
  have hpoint : D.ι (i (openIdeal I D) z') = i I z := by
    have e := congrArg (fun f : Z (openIdeal I D) ⟶ D.toScheme => f z') R.center_over
    rw [← e]
    change D.ι ((i I ∣_ D) (R.centerIso.hom (R.centerIso.inv zD))) = i I z
    rw [Scheme.inv_hom_apply]
    have h := congrArg (fun g : (centerOpen I D).toScheme ⟶ X => g zD) (morphismRestrict_ι (i I) D)
    exact h
  refine ⟨hcenter.le_dim, V, ?_, x, ?_, ?_⟩
  · rw [← hpoint]
    exact ⟨i (openIdeal I D) z', hzU, rfl⟩
  · let property (f : CommRingCat.of k ⟶ Γ(X, D.ι ''ᵁ U.1)) : Prop :=
      letI : Algebra k Γ(X, D.ι ''ᵁ U.1) := f.hom.toAlgebra
      (MvPolynomial.aeval (R := k) (S₁ := Γ(X, D.ι ''ᵁ U.1)) x).toRingHom.Etale
    exact Eq.mp (congrArg property (sectionAlgebraOnImage s D U.1)) het
  · have hI : (openIdeal I D).ideal U = I.ideal V := by
      change (I.comap D.ι).ideal U = _
      rw [I.ideal_comap_of_isOpenImmersion D.ι U, Scheme.Opens.ι_appIso, Iso.refl_inv]
      apply Ideal.comap_id
    exact hI.symm.trans hgen

section Conormal

open private symmetricOnAdaptedOpen symmetricOnAffineOfBasicOpenCover
  symmetricAlgebraTransport frameOfAffineBasis from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ExceptionalConormalSymmetricModel

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  {s : X ⟶ Spec (.of k)} {I : X.IdealSheafData} {c : ℕ}
  {M : ReesModel I} {A : QCGradedAlgebra (Z I)}

private def conormalSections (b : conormal (i I) ≅ A.degree 1) (V : (Z I).affineOpens) :
    Γ(conormal (i I), V.1) ≃ₗ[Γ(Z I, V.1)] A.grading V.1 1 :=
  (LinearEquiv.ofBijective (sectionLinearMap b.hom V.1)
    (ConcreteCategory.bijective_of_isIso (b.hom.app V.1))) ≪≫ₗ A.degreeSections V.1 1

set_option backward.isDefEq.respectTransparency false in
private theorem conormalAffineModels [Smooth s] [IsSeparated s] [QuasiCompact s]
    [Smooth (i I ≫ s)] (hc : 0 < c) (hcodim : ConstantCodimension (i I) c)
    (a : SectionMap (i I) M.algebra A) (ha : a.IsAffineTensor)
    (b : conormal (i I) ≅ A.degree 1) :
    IsLocallyFreeOfRank (conormal (i I)) c ∧ IsSymmetricModel I A b := by
  have hlocal (z : Z I) :
      ∃ (U : X.affineOpens), i I z ∈ U.1 ∧
        ∀ (V : (Z I).affineOpens), V.1 ≤ i I ⁻¹ᵁ U.1 →
          Nonempty (Module.Basis (Fin c) Γ(Z I, V.1) (A.grading V.1 1)) ∧
            IsSymmetricAlgebra (A.grading V.1 1).subtype := by
    obtain ⟨hcd, U, hz, x, het, heq⟩ := adaptedCoordinates s I c hc hcodim z
    exact ⟨U, hz, symmetricOnAdaptedOpen (s := s) hcd a ha U x het heq⟩
  constructor
  · intro z
    obtain ⟨U, hz, hU⟩ := hlocal z
    let V : (Z I).affineOpens := ⟨i I ⁻¹ᵁ U.1, U.2.preimage (i I)⟩
    obtain ⟨⟨v⟩, _⟩ := hU V le_rfl
    have hqc : (conormal (i I)).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (Z I).ringCatSheaf).prop_of_iso b.symm (A.qc 1)
    exact ⟨V.1, hz, frameOfAffineBasis hqc V (v.map (conormalSections b V).symm)⟩
  · intro V
    let S : Set Γ(Z I, V.1) :=
      {r | IsSymmetricAlgebra (A.grading ((Z I).basicOpen r) 1).subtype}
    have hcover : Ideal.span S = ⊤ := by
      apply V.2.self_le_iSup_basicOpen_iff.mp
      intro z hz
      obtain ⟨U, hzU, hU⟩ := hlocal z
      obtain ⟨r, hr, hzr⟩ := V.2.exists_basicOpen_le
        (V := i I ⁻¹ᵁ U.1) ⟨z, hzU⟩ hz
      exact Opens.mem_iSup.mpr ⟨⟨r, (hU ((Z I).affineBasicOpen r) hr).2⟩, hzr⟩
    have hsym := symmetricOnAffineOfBasicOpenCover A V S hcover Subtype.property
    let v := conormalSections b V
    exact symmetricAlgebraTransport (A.grading V.1 1).subtype
      ((A.grading V.1 1).subtype.comp ((A.degreeSections V.1 1).toLinearMap.comp
        (sectionLinearMap b.hom V.1))) v.symm
      (AlgEquiv.refl : A.ring V.1 ≃ₐ[Γ(Z I, V.1)] A.ring V.1)
      (fun n => congrArg Subtype.val (v.apply_symm_apply n)) hsym

end Conormal

section Exceptional

open SmoothCenterExceptionalDivisor (reesPullbackDegreeOne reesGeneratedInDegreeOne)
open private exceptionalTwistBaseChange exceptionalPositiveComparison exceptionalNegativeLine
  transferTautologicalQuotient epiAndMonoDualMap dualMap dualMap_specification
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterExceptionalDivisor

set_option backward.isDefEq.respectTransparency false in
theorem exceptionalProjectiveBundle : ExceptionalProjectiveBundleStatement.{u} := by
  intro k _ _ X s I _ _ _ _ c hc hcodim
  obtain ⟨M, hM⟩ := BlowupOfIdeal.blowupModel X I
  obtain ⟨A, a, ha, ht⟩ := RelativeProj.existsGradedPullback (i I) M.algebra
  obtain ⟨b, hb⟩ := reesPullbackDegreeOne I ha
  obtain ⟨hRank, hSym⟩ := conormalAffineModels (s := s) hc hcodim a ht b
  obtain ⟨hGen, hL, G, H, T, T', j, hp, τ, hτ⟩ := exceptionalTwistBaseChange a ha ht
  obtain ⟨F, w, δ, η, hg⟩ :=
    exceptionalPositiveComparison hM a b hb (reesGeneratedInDegreeOne M) T T' j hp τ hτ
  obtain ⟨η₀, hη₀⟩ := SmoothCenterBlowupCharts.idealRestrictionIsoConormal (exceptionalIdeal I)
  let δ₀ := (δ ≪≫ η) ≪≫ η₀.symm
  have hδη : (δ₀ ≪≫ η₀).hom = (δ ≪≫ η).hom := by
    simp [δ₀]
  refine ⟨hRank, M, A, a, b, hM, ha, ht, hb, hSym, hGen, H, T', F, w, δ₀, η₀, hη₀, ?_,
    exceptionalNegativeLine F hL δ₀, hL, ?_⟩
  · intro U r
    obtain ⟨hE, _, hs⟩ := hg U r
    rw [hδη]
    exact ⟨hE, hs⟩
  · obtain ⟨q₀, hq₀, hsurj₀⟩ := ProjTautologicalQuotient.tautologicalDegreeOneQuotient hGen H T'
    obtain ⟨q, hq, hsurj⟩ := transferTautologicalQuotient b H T' hq₀ hsurj₀
    obtain ⟨hqEpi, hjMono⟩ := epiAndMonoDualMap q hsurj
    obtain ⟨ν⟩ := FiniteFrameDualPullback.pullbackDualOfFrame
      (relativeProj (Z I) A).hom (conormal (i I)) c hRank
    exact ⟨q, dualMap q, ν, hqEpi, hjMono, dualMap_specification q, hq⟩

end Exceptional

set_option backward.isDefEq.respectTransparency false in
theorem exceptionalRestriction : ExceptionalRestrictionStatement.{u} := by
  intro X I M A r hr b G F w U
  let W := centerOpen I U
  let V := p I ⁻¹ᵁ W
  have hComm : p I ≫ i I = e I ≫ π I :=
    (exceptionalIdeal I).subschemeMap_subschemeι I (π I) (I.le_map_comap (π I))
  have hV : V = exceptionalOpen I U := by
    change p I ⁻¹ᵁ (i I ⁻¹ᵁ U) = e I ⁻¹ᵁ (π I ⁻¹ᵁ U)
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hComm]
  obtain ⟨D, a, ha, ht⟩ := RelativeProj.existsGradedPullback W.ι A
  obtain ⟨b₀, hb₀⟩ := ha 1
  let b' := (Scheme.Modules.pullback W.ι).mapIso b ≪≫ b₀
  obtain ⟨H⟩ := RelativeProj.gluing W.toScheme D
  obtain ⟨j, ⟨hj, hp⟩, _⟩ := RelativeProj.baseChange W.ι A D a ht G H
  have hF : IsPullback F.hom (p I) (relativeProj (Z I) A).hom (𝟙 (Z I)) :=
    IsPullback.of_horiz_isIso ⟨by simpa only [Category.comp_id] using w⟩
  have hE : IsPullback (V.ι ≫ F.hom) (p I ∣_ W) (relativeProj (Z I) A).hom W.ι := by
    simpa only [Category.comp_id] using (isPullback_morphismRestrict (p I) W).flip.paste_horiz hF
  let F' := hE.isoIsPullback _ _ hp
  refine ⟨hV, D, a, b', ha, ht, RelativeProj.gradedPullback_comp r a hr ha, ?_, H, j, F', hj, hp,
    hE.isoIsPullback_hom_fst _ _ hp, hE.isoIsPullback_hom_snd _ _ hp⟩
  intro O m
  let L := Scheme.Modules.pullbackPushforwardAdjunction W.ι
  change (D.degreeSections (W.ι ⁻¹ᵁ O) 1 ((L.homEquiv _ _ b'.hom).app O m) :
    D.ring (W.ι ⁻¹ᵁ O)) = _
  change (D.degreeSections (W.ι ⁻¹ᵁ O) 1
    ((L.homEquiv _ _ ((Scheme.Modules.pullback W.ι).map b.hom ≫ b₀.hom)).app O m) :
      D.ring (W.ι ⁻¹ᵁ O)) = _
  rw [L.homEquiv_naturality_left]
  exact hb₀ O (b.hom.app O m)

end SchemeFoundations.BlowupAlongSmoothCenter
