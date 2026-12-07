import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CastelnuovoContraction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CompletionAtContractedCurve
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CompletionAtContractedCurve
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.CastelnuovoContraction

open Specs.SchemeFoundations.BlowupOfIdeal (blowup imageIdeal)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.CompletionAtContractedCurve (existsCompletedContractionType)
open Specs.SchemeFoundations.ContractingLinearSystem (IsContractionPoint HasSelfIntersection)
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open DivisorSpecs (IsEffectiveCartier)
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
open private isIso_stalkMap_of_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private pointIdeal_support pointIdeal_fromSpecStalk from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private fromSpecStalk_flat topologicalKrullDim_eq_iSup_stalk from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private blowup_isSeparated from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
open private parameters_exist from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

private theorem regular_of_contraction {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p] (i : E ⟶ X)
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y)
    (hy : IsContractionPoint i q g y)
    (hr : IsRegularLocalRing (Y.presheaf.stalk (y (closedPoint k)))) :
    ∀ z : Y, IsRegularLocalRing (Y.presheaf.stalk z) := by
  intro z
  by_cases hz : z = y (closedPoint k)
  · subst z
    exact hr
  · let U : Y.Opens := ⟨({y (closedPoint k)} : Set Y)ᶜ, hy.closed.isOpen_compl⟩
    letI : IsIso (g ∣_ U) := hy.off
    let a : U := ⟨z, hz⟩
    let x := inv (g ∣_ U) a
    have hx : g x.val = z := by
      change ((inv (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι ≫ g) a) = _
      rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      rfl
    have : IsRegularLocalRing (X.presheaf.stalk x.val) := regularStalks_of_smooth p x.val
    have : IsIso (g.stalkMap x.val) := isIso_stalkMap_of_restrict g U x.val x.property
    exact hx ▸ IsRegularLocalRing.of_ringEquiv
      (asIso (g.stalkMap x.val)).commRingCatIsoToRingEquiv.symm

private theorem smooth_of_regular_over_algClosed {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (hr : ∀ z : Y, IsRegularLocalRing (Y.presheaf.stalk z)) : Smooth q := by
  apply (SchemeFoundations.smooth_iff_geometricallyRegularOverField q).mpr
  intro L _ _ _
  let ψ : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : IsIso ψ := isIso_SpecMap_iff.mpr IsAlgClosed.algebraMap_bijective_of_isIntegral
  intro x
  let f : pullback q ψ ⟶ Y := pullback.fst _ _
  have : IsIso f := inferInstanceAs (IsIso (pullback.fst q ψ))
  have := hr (f x)
  exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

private theorem rationalPoint_ker {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (y : Spec (.of k) ⟶ Y)
    (hq : y ≫ q = 𝟙 _) (hc : IsClosed ({y (closedPoint k)} : Set Y)) :
    y.ker = (Y.fromSpecResidueField (y (closedPoint k))).ker := by
  let z := y (closedPoint k)
  let a := Y.fromSpecResidueField z
  let b := Spec.map (Y.descResidueField (Scheme.stalkClosedPointTo y))
  have h : b ≫ a = y := Y.descResidueField_stalkClosedPointTo_fromSpecResidueField k y
  have : IsClosedImmersion a := isClosed_singleton_iff_isClosedImmersion.mp hc
  have : IsClosedImmersion y := isClosedImmersion_of_comp_eq_id q y hq
  have : IsClosedImmersion (b ≫ a) := h.symm ▸ inferInstance
  have : IsClosedImmersion b := IsClosedImmersion.of_comp_isClosedImmersion b a
  have : Surjective b := ⟨Function.surjective_to_subsingleton b⟩
  have : IsIso b := isIso_of_isClosedImmersion_of_surjective b
  change y.ker = a.ker
  calc
    y.ker = (b ≫ a).ker := congrArg Scheme.Hom.ker h.symm
    _ = a.ker := Scheme.Hom.ker_comp_of_isIso b a


private theorem stalk_dim_le {T : Scheme.{u}} (z : T) :
    ringKrullDim (T.presheaf.stalk z) ≤ topologicalKrullDim T := by
  let e := irreducibleSetEquivPoints (α := T)
  have he := Order.coheight_orderIso e (e.symm z)
  rw [e.apply_symm_apply] at he
  change Order.coheight z = _ at he
  rw [ringKrullDim_stalk_eq_coheight, he]
  exact Order.coheight_le_krullDim _

private theorem projective_isProper {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : ClassicallyProjective f) : IsProper f := by
  obtain ⟨n, i, hi, rfl⟩ := hf
  have := ProperProjectiveSpace.isProper S n
  infer_instance

open Specs.SchemeFoundations.RelativeProjectiveSpace
  (projectiveSpace affineProj grading) in
attribute [local instance] MvPolynomial.gradedAlgebra in
set_option maxHeartbeats 800000 in
private theorem projective_line_geometry (k : Type u) [Field k] :
    let P := (projectiveSpace (Spec (.of k)) 1).left
    IrreducibleSpace P ∧ topologicalKrullDim P = 1 := by
  let R := CommRingCat.of k
  let P := (projectiveSpace (Spec R) 1).left
  let G := grading k 1
  obtain ⟨e⟩ := RelativeProjectiveSpace.projectiveSpecialization R 1
  let s : Proj G :=
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := by
        intro h
        have hX : MvPolynomial.X (0 : Fin 2) ∈ HomogeneousIdeal.irrelevant G :=
          HomogeneousIdeal.mem_irrelevant_of_mem G Nat.zero_lt_one
            (MvPolynomial.isHomogeneous_X k 0)
        exact MvPolynomial.X_ne_zero _ (show MvPolynomial.X (0 : Fin 2) = 0 from h hX) }
  have hs : IsGenericPoint s (Set.univ : Set (Proj G)) := by
    apply Set.eq_univ_of_forall
    intro v
    exact (ProjectiveSpectrum.le_iff_mem_closure G s v).mp
      (show s.asHomogeneousIdeal ≤ v.asHomogeneousIdeal from bot_le)
  have hirr : IrreducibleSpace (Proj G) := {
    toPreirreducibleSpace := ⟨hs.isIrreducible.isPreirreducible⟩
    toNonempty := ⟨s⟩ }
  refine ⟨e.hom.left.homeomorph.irreducibleSpace_iff.mpr hirr, ?_⟩
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec R) 1
  obtain ⟨p⟩ := RelativeProjectiveSpace.affineSpecialization R (ULift.{u} (Fin 1))
  have hchart (j : Fin 2) : topologicalKrullDim (C.opens j).toScheme = 1 := by
    obtain ⟨e'⟩ := RelativeProjectiveSpace.standardChartDimension C j
    let d : (C.opens j).toScheme ≅ Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) k)) :=
      (Over.forget _).mapIso (e' ≪≫ p)
    rw [d.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (ULift.{u} (Fin 1)) k)) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    simp [Nat.card_eq_fintype_card]
  apply le_antisymm
  · change topologicalKrullDim P ≤ 1
    rw [topologicalKrullDim_eq_iSup_stalk]
    apply iSup_le
    intro z
    have hz : z ∈ ⨆ j, C.opens j := by rw [C.cover]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hz
    let O : P.Opens := C.opens j
    let v : O.toScheme := ⟨z, hj⟩
    have hv : O.ι v = z := rfl
    have he := coheight_eq_of_isOpenImmersion (x := v) O.ι
    rw [hv] at he
    have hd : ringKrullDim (P.presheaf.stalk z) = ringKrullDim (O.toScheme.presheaf.stalk v) := by
      rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight]
      exact congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞)) he
    exact hd.le.trans ((stalk_dim_le (T := O.toScheme) v).trans (hchart j).le)
  · rw [← hchart 0]
    exact (C.opens 0).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem normal_affine_sections {B : Scheme.{u}} [IsIntegral B] (hB : isNormal B)
    {U : B.Opens} [Nonempty U] (hU : IsAffineOpen U) : IsIntegrallyClosed Γ(B, U) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro m _ hm
  let t : PrimeSpectrum Γ(B, U) := ⟨m, hm.isPrime⟩
  let x := hU.isoSpec.inv t
  letI := B.presheaf.algebra_section_stalk x
  have hloc : IsLocalization.AtPrime (B.presheaf.stalk x.val) m :=
    hU.isLocalization_stalk' t x.property
  have := (hB x.val).2
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv m.primeCompl (B.presheaf.stalk x.val) (Localization.AtPrime m)).toRingEquiv

private theorem exceptional_has_two_points {Y : Scheme.{u}} {p : Y}
    (hc : IsClosed ({p} : Set Y)) [IsRegularLocalRing (Y.presheaf.stalk p)]
    (hd : ringKrullDim (Y.presheaf.stalk p) = 2) :
    let I := (Y.fromSpecResidueField p).ker
    let π := (blowup Y I).hom
    ∃ z z' : (blowup Y I).left, π z = p ∧ π z' = p ∧ z ≠ z' := by
  let I := (Y.fromSpecResidueField p).ker
  let A := Y.presheaf.stalk p
  let s := Y.fromSpecStalk p
  open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints in
  have hcomp : ∃ l : Z A ⟶ (blowup Y I).left, IsPullback l (π A) (blowup Y I).hom s := by
    have : Flat s := fromSpecStalk_flat Y p
    obtain ⟨_, _, _, _, _, _, _, l, hl, _⟩ :=
      SchemeFoundations.BlowupUniversalProperty.flatBaseChange I s
    have he : imageIdeal I s = center A := pointIdeal_fromSpecStalk hc
    have H : ∃ l : (blowup (Spec A) (imageIdeal I s)).left ⟶ (blowup Y I).left,
        IsPullback l (blowup (Spec A) (imageIdeal I s)).hom (blowup Y I).hom s := ⟨l, hl.2⟩
    rw [he] at H
    exact H
  obtain ⟨l, hl⟩ := hcomp
  have : IsPreimmersion l := MorphismProperty.of_isPullback hl.flip
    (show IsPreimmersion s by dsimp [s]; infer_instance)
  open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints in
  have hlocal : ∃ z z' : Z A, π A z = closedPoint A ∧ π A z' = closedPoint A ∧ z ≠ z' := by
    obtain ⟨a, ha⟩ := parameters_exist (R := A) hd
    obtain ⟨C⟩ := SchemeFoundations.BlowingUpRegularSurfacePoints.actualPointCharts ha
    obtain ⟨_, ⟨D⟩⟩ := SchemeFoundations.BlowingUpRegularSurfacePoints.exceptional A hd a ha C
    have hdim : topologicalKrullDim (E A) = 1 :=
      D.iso.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
        (projective_line_geometry (k A)).2
    have hne : ¬ Subsingleton (E A) := by
      intro h
      letI := h
      have hdim' := topologicalKrullDim_zero_of_discreteTopology (E A)
      rw [hdim] at hdim'
      exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) hdim'
    letI : Nontrivial (E A) := not_subsingleton_iff_nontrivial.mp hne
    obtain ⟨x, x', hxx⟩ := exists_pair_ne (E A)
    have him (w : E A) : π A (eι A w) = closedPoint A := by
      have h : π A (eι A w) = residueι A (D.baseMap w) := congr($(D.fiber.w) w)
      have hw : D.baseMap w = (⟨⊥, Ideal.isPrime_bot⟩ : residueBase A) :=
        Subsingleton.elim _ _
      rw [hw] at h
      refine h.trans (PrimeSpectrum.ext ?_)
      change RingHom.ker (Ideal.Quotient.mk (maximalIdeal A)) = maximalIdeal A
      exact Ideal.mk_ker
    exact ⟨eι A x, eι A x', him x, him x', (eι A).isClosedEmbedding.injective.ne hxx⟩
  obtain ⟨z, z', hz, hz', hne⟩ := hlocal
  open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints in
  have him (w : Z A) (hw : π A w = closedPoint A) : (blowup Y I).hom (l w) = p := by
    have h : (blowup Y I).hom (l w) = s (π A w) := congr($(hl.w) w)
    exact h.trans ((congrArg s hw).trans Scheme.fromSpecStalk_closedPoint)
  exact ⟨l z, l z', him z hz, him z' hz', l.isEmbedding.injective.ne hne⟩
private theorem curve_closed_of_ne_generic {C : Scheme.{u}} [IrreducibleSpace C]
    (hd : topologicalKrullDim C = 1) (x : C) (hx : x ≠ genericPoint C) :
    IsClosed ({x} : Set C) := by
  have hd' (z : C) : Order.coheight z ≤ 1 := by
    apply WithBot.coe_le_coe.mp
    exact (ringKrullDim_stalk_eq_coheight z).symm.le.trans ((stalk_dim_le z).trans hd.le)
  have strict_of_ne (a b : C) (hab : a ≤ b) (hne : a ≠ b) : a < b :=
    lt_of_le_not_ge hab (fun hba ↦ hne (Specializes.antisymm hba hab).eq)
  have h₁ : 1 ≤ Order.coheight x := Order.one_le_iff_pos.mpr
    (Order.coheight_pos.mpr fun hm ↦ hx
      ((Specializes.antisymm (hm (genericPoint_specializes x)) (genericPoint_specializes x)).eq))
  apply closure_eq_iff_isClosed.mp
  apply subset_antisymm _ subset_closure
  intro z hz
  change z = x
  by_contra h
  have hzx : z < x := strict_of_ne z x (specializes_iff_mem_closure.mpr hz) h
  have h₂ := (add_le_add_left h₁ 1).trans (Order.coheight_add_one_le hzx)
  exact (by decide : ¬ (1 + 1 : ℕ∞) ≤ 1) (h₂.trans (hd' z))

private theorem finite_fibres_of_curve {C B : Scheme.{u}} [IrreducibleSpace C] [NoetherianSpace C]
    (hd : topologicalKrullDim C = 1) (f : C ⟶ B) (hc : IsClosedMap f)
    (hn : (Set.range f).Nontrivial) (z : B) :
    (f ⁻¹' {z}).Finite := by
  by_cases hz : IsClosed ({z} : Set B)
  · have hS : IsClosed (f ⁻¹' ({z} : Set B)) := hz.preimage f.continuous
    have hη : genericPoint C ∉ f ⁻¹' ({z} : Set B) := by
      intro hx
      have hfull := closure_minimal (Set.singleton_subset_iff.mpr hx) hS
      rw [genericPoint_spec C] at hfull
      obtain ⟨a, ha, b, hb, hab⟩ := hn
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact hab ((hfull (Set.mem_univ x) : f x = z).trans
        (hfull (Set.mem_univ y) : f y = z).symm)
    obtain ⟨S, hSf, hSc, hSi, hS'⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible hS
    rw [hS']
    apply hSf.sUnion
    intro V hV
    let x := (hSi V hV).genericPoint
    have hx : IsGenericPoint x V := (hSi V hV).isGenericPoint_genericPoint (hSc V hV)
    have hxe : x ≠ genericPoint C := by
      intro he
      apply hη
      rw [hS']
      exact Set.mem_sUnion_of_mem (he ▸ hx.mem) hV
    rw [← hx.def, (curve_closed_of_ne_generic hd x hxe).closure_eq]
    exact Set.finite_singleton x
  · apply (Set.finite_singleton (genericPoint C)).subset
    intro x hx
    by_contra h
    have hcl := hc {x} (curve_closed_of_ne_generic hd x h)
    rw [Set.image_singleton, show f x = z from hx] at hcl
    exact hz hcl

private theorem finite_isIso_of_isIso_on_open {X B : Scheme.{u}} [IsIntegral X] [IsIntegral B]
    (f : X ⟶ B) [IsFinite f] [Surjective f] (hB : isNormal B)
    (W : B.Opens) (hW : (W : Set B).Nonempty) [IsIso (f ∣_ W)] : IsIso f := by
  have hη : f (genericPoint X) = genericPoint B := by
    apply IsGenericPoint.eq _ (genericPoint_spec B)
    have h := (genericPoint_spec X).image f.continuous
    simpa only [Set.image_univ, Set.range_eq_univ.mpr f.surjective, closure_univ] using h
  have hηW : f (genericPoint X) ∈ W := hη ▸
    ((genericPoint_spec B).mem_open_set_iff W.isOpen).mpr (by simpa using hW)
  have : IsIso (f.stalkMap (genericPoint X)) :=
    isIso_stalkMap_of_restrict f W _ hηW
  let e : B.functionField ≅ X.functionField :=
    B.presheaf.stalkCongr (.of_eq hη.symm) ≪≫ asIso (f.stalkMap (genericPoint X))
  let U (z : B) := (B.affineCover.f (B.affineCover.idx z)).opensRange
  have hcover : ⨆ z, U z = ⊤ := by
    ext z
    exact ⟨fun _ ↦ trivial, fun _ ↦ Opens.mem_iSup.mpr ⟨z, B.affineCover.covers z⟩⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) U hcover).mpr ?_
  intro z
  have hU : IsAffineOpen (U z) := isAffineOpen_opensRange _
  apply (isIso_morphismRestrict_iff_isIso_app f hU).mpr
  let V := f ⁻¹ᵁ U z
  have : Nonempty (U z) := ⟨⟨z, B.affineCover.covers z⟩⟩
  have : Nonempty V := by
    obtain ⟨x, hx⟩ := f.surjective z
    exact ⟨⟨x, show f x ∈ U z from hx.symm ▸ B.affineCover.covers z⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen B (U z) hU
  have := normal_affine_sections hB hU
  let φ := f.app (U z)
  let ψ := X.germToFunctionField V ≫ e.inv
  have hψ : Function.Injective ψ :=
    e.symm.commRingCatIsoToRingEquiv.injective.comp (X.germToFunctionField_injective V)
  have hφψ : φ ≫ ψ = B.germToFunctionField (U z) := by
    apply (cancel_mono e.hom).mp
    simp only [ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change f.app (U z) ≫ X.germToFunctionField V = B.germToFunctionField (U z) ≫ e.hom
    have hxU : f (genericPoint X) ∈ U z :=
      hη ▸ ((genericPoint_spec B).mem_open_set_iff (U z).isOpen).mpr
        ⟨z, trivial, B.affineCover.covers z⟩
    rw [← f.germ_stalkMap (U z) (genericPoint X) hxU]
    have hgerm {b : B} (h : genericPoint B = b) (hb : b ∈ U z) :
        B.germToFunctionField (U z) ≫ (B.presheaf.stalkCongr (.of_eq h)).hom =
          B.presheaf.germ (U z) b hb := by
      cases h
      simp [TopCat.Presheaf.stalkCongr_hom]
    dsimp only [e, Iso.trans_hom]
    rw [← Category.assoc, hgerm hη.symm hxU]
    rfl
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · have hi : Function.Injective (φ ≫ ψ) :=
      hφψ ▸ B.germToFunctionField_injective (U z)
    exact fun a b h ↦ hi (congrArg ψ h)
  · intro b
    letI : Algebra Γ(B, U z) Γ(X, V) := φ.hom.toAlgebra
    have hb : IsIntegral Γ(B, U z) b := f.isIntegral_app (U z) hU b
    have hb' : IsIntegral Γ(B, U z) (ψ b) := by
      apply IsIntegral.map_of_comp_eq (RingHom.id Γ(B, U z)) ψ.hom _ hb
      exact congrArg CommRingCat.Hom.hom hφψ.symm
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hb'
    refine ⟨a, hψ ?_⟩
    change (φ ≫ ψ) a = ψ b
    rw [hφψ]
    exact ha


/-- The comparison uses the regular point blowup, and its properness prevents
the comparison from contracting the original curve. -/
theorem contraction_conditional
    (completed : existsCompletedContractionType.{u}) :
    Specs.SchemeFoundations.CastelnuovoContraction.contractionType.{u} := by
  intro k _ _ X E _ p _ hp hn i _ eP hself
  obtain ⟨Y, q, g, hgq, hY, _, hdY, hq, hproper, _, y, hy, hcomp⟩ :=
    completed p hp hn i eP hself
  letI := hY
  letI := hproper
  let z := y (closedPoint k)
  obtain ⟨hregz, hdimz, hideal, _⟩ := hcomp
  letI : IsRegularLocalRing (Y.presheaf.stalk z) := hregz
  have hreg := regular_of_contraction p i q g y hy hregz
  have : IsProper q := projective_isProper q hq
  have : IsNoetherian Y := {
    __ := LocallyOfFiniteType.isLocallyNoetherian q
    __ := QuasiCompact.compactSpace_of_compactSpace q }
  have hqs : Smooth q := smooth_of_regular_over_algClosed q hreg
  have hK : y.ker = (Y.fromSpecResidueField z).ker := rationalPoint_ker q y hy.over hy.closed
  let I := (Y.fromSpecResidueField z).ker
  let B := (blowup Y I).left
  let π : B ⟶ Y := (blowup Y I).hom
  have ⟨hB, _, hregB, hdB⟩ :=
    (BlowingUpRegularSurfacePoints.globalSurface Y hreg hdY z hy.closed).1 hdimz
  letI : IsIntegral B := hB
  have hnB : isNormal B := by
    intro v
    letI := hregB v
    have hv : ringKrullDim (B.presheaf.stalk v) ≤ 2 := (stalk_dim_le v).trans hdB.le
    letI := (SchemeFoundations.regularLocal_factorial_of_dim_le_two _ hv).2
    exact ⟨inferInstance, inferInstance⟩
  have hIg : I.comap g = i.ker := by
    change ((Y.fromSpecResidueField z).ker).comap g = i.ker
    rw [← hK]
    exact hideal
  have hcart : IsEffectiveCartier (imageIdeal I g) := by
    obtain ⟨hnX, A, hI, C, _⟩ := hself
    change IsEffectiveCartier (I.comap g)
    rwa [hIg]
  obtain ⟨f, hf, _⟩ := BlowupUniversalProperty.universalProperty I g hcart
  change f ≫ π = g at hf
  have : IsSeparated π := blowup_isSeparated I
  have : IsProper (f ≫ π) := hf ▸ inferInstance
  have : IsProper f := IsProper.of_comp (f := f) (g := π)
  obtain ⟨eP⟩ := eP
  obtain ⟨hP, hdP⟩ := projective_line_geometry k
  let eE : E ≅ (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace
      (Spec (.of k)) 1).left := (Over.forget _).mapIso eP
  have : IrreducibleSpace E := eE.hom.homeomorph.irreducibleSpace_iff.mpr hP
  have hdE : topologicalKrullDim E = 1 :=
    eE.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans hdP
  let U := I.support.compl
  let W := π ⁻¹ᵁ U
  have hU (v : Y) : v ∈ U ↔ v ≠ z := by
    change v ∉ (I.support : Set Y) ↔ _
    rw [pointIdeal_support hy.closed]
    rfl
  have hU' : U = ⟨({z} : Set Y)ᶜ, hy.closed.isOpen_compl⟩ := by
    ext v
    exact hU v
  have : IsIso (g ∣_ U) := hU'.symm ▸ hy.off
  have : IsIso (π ∣_ U) := BlowupUniversalProperty.offCenter Y I
  have hfr : IsIso (f ∣_ W) := by
    have h : IsIso ((f ≫ π) ∣_ U) := hf ▸ inferInstanceAs (IsIso (g ∣_ U))
    rw [morphismRestrict_comp] at h
    exact IsIso.of_isIso_comp_right _ (π ∣_ U)
  have hU₀ : (U : Set Y).Nonempty := by
    by_contra h
    have he (a : Y) : a = z := by
      by_contra hn
      exact h ⟨a, (hU a).mpr hn⟩
    letI : Subsingleton Y := ⟨fun a b ↦ (he a).trans (he b).symm⟩
    have hd := topologicalKrullDim_zero_of_discreteTopology Y
    rw [hdY] at hd
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 0) hd
  have hW : (W : Set B).Nonempty := by
    obtain ⟨v, hv⟩ := hU₀
    exact ⟨(inv (π ∣_ U) ⟨v, hv⟩).val, (inv (π ∣_ U) ⟨v, hv⟩).property⟩
  have fsurj : Surjective f := by
    constructor
    have hsub : (W : Set B) ⊆ Set.range f := by
      intro w hw
      obtain ⟨v, hv⟩ := (f ∣_ W).surjective ⟨w, hw⟩
      exact ⟨v.val, by simpa only [morphismRestrict_base_coe] using congrArg Subtype.val hv⟩
    have hdense : Dense (Set.range f) := (W.isOpen.dense hW).mono hsub
    exact Set.range_eq_univ.mp (f.isClosedMap.isClosed_range.closure_eq ▸ hdense.closure_eq)
  letI := fsurj
  have hrange : (Set.range (i ≫ f)).Nontrivial := by
    obtain ⟨b, b', hb, hb', hne⟩ := exceptional_has_two_points hy.closed hdimz
    have hbmem (v : B) (hv : π v = z) : v ∈ Set.range (i ≫ f) := by
      obtain ⟨x, rfl⟩ := f.surjective v
      have hx : x ∈ Set.range i := by
        rw [← hy.fiber]
        exact (congr($hf x)).symm.trans hv
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a, rfl⟩
    exact ⟨b, hbmem b hb, b', hbmem b' hb', hne⟩
  have : IsProper p := projective_isProper p hp
  have : IsProper (i ≫ p) := inferInstance
  have : IsNoetherian E := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
    __ := QuasiCompact.compactSpace_of_compactSpace (i ≫ p) }
  have : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f (fun v ↦ by
    by_cases hv : π v = z
    · have him : (i '' ((i ≫ f) ⁻¹' ({v} : Set B))) = f ⁻¹' {v} := by
        ext x
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro hx
          have hx' : f x = v := hx
          have hxE : x ∈ Set.range i := by
            rw [← hy.fiber]
            exact (congr($hf x)).symm.trans ((congrArg π hx').trans hv)
          obtain ⟨a, rfl⟩ := hxE
          exact ⟨a, hx, rfl⟩
      rw [← him]
      exact (finite_fibres_of_curve hdE (i ≫ f) (i ≫ f).isClosedMap hrange v).image i
    · have hvW : v ∈ W := (hU _).mpr hv
      have hfin : (f ⁻¹' ({v} : Set B)).Subsingleton := by
        intro a ha b hb
        have haW : a ∈ f ⁻¹ᵁ W := by
          show f a ∈ W
          exact (show f a = v from ha).symm ▸ hvW
        have hbW : b ∈ f ⁻¹ᵁ W := by
          show f b ∈ W
          exact (show f b = v from hb).symm ▸ hvW
        have he : (f ∣_ W) ⟨a, haW⟩ = (f ∣_ W) ⟨b, hbW⟩ := by
          apply Subtype.ext
          simp only [morphismRestrict_base_coe]
          exact (show f a = v from ha).trans (show f b = v from hb).symm
        exact congrArg Subtype.val ((f ∣_ W).homeomorph.injective he)
      exact hfin.finite)
  have : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  have : IsIso f := finite_isIso_of_isIso_on_open f hnB W hW
  have hfinal : ∃ e : X ≅ B, e.hom ≫ π ≫ q = p ∧
      (I.comap π).comap e.hom = i.ker := by
    refine ⟨asIso f, ?_, ?_⟩
    · change f ≫ π ≫ q = p
      rw [← Category.assoc, hf, hgq]
    · change (I.comap π).comap f = i.ker
      rw [← Scheme.IdealSheafData.comap_comp, hf, hIg]
  exact ⟨Y, q, hY, hqs, hq, hdY, y, hy.over, hy.closed, hK.symm ▸ hfinal⟩

end SchemeFoundations.CastelnuovoContraction

universe v8_closure_a5862f1f7b38e86a_u0
theorem _root_.«SchemeFoundations».«CastelnuovoContraction».«contraction» : _root_.«Specs».«SchemeFoundations».«CastelnuovoContraction».«contractionType».{v8_closure_a5862f1f7b38e86a_u0} :=
  @_root_.«SchemeFoundations».«CastelnuovoContraction».«contraction_conditional».{v8_closure_a5862f1f7b38e86a_u0} (@_root_.«SchemeFoundations».«CompletionAtContractedCurve».«existsCompletedContraction».{v8_closure_a5862f1f7b38e86a_u0})
