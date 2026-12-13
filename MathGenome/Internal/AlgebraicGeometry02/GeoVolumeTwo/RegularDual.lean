import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegularDual
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.RegularQuotientDuality
import Batteries.Tactic.OpenPrivate

/-! Regular quotients over arbitrary commutative rings.
We use the finite free comparison maps and the normalized truncation of
MathGenome's KoszulRelativeDual. Its public statements carry a Noetherian
parameter, but the exterior pairing and comparison lemmas are unconditional.
The model and evaluation arguments below adapt KoszulRelativeDual and
RegularQuotientDuality to the unrestricted quantifiers. -/
noncomputable section
namespace GeoVolumeTwo.RegularDual
open DerivedFormalization
open Specs.GeoVolumeTwo.RegularDual
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
open ComplexShape (embeddingDownNat)
open AdvCommAlg.Koszul
open Specs.DerivedFormalization.KoszulRelativeDual hiding relativeDual
open Specs.DerivedFormalization.KoszulCochainResolution (cochainValue termIsoValue augmentationValue)
open Specs.DerivedFormalization.Cochains (compValue stalkValue shiftValue cohomologyShiftIsoValue qValue
  derivedValue derivedCohomologyValue cohomologyFactorsValue derivedStalkValue)
open Specs.DerivedFormalization.CochainModels
  (internalHomValue internalHomMapValue isKInjectiveValue)
open Specs.DerivedFormalization.CoinductionComplex (restrictedRegular coinduceValue evaluationValue)
open Specs.DerivedFormalization.DerivedCoinduction (Coinduction comparison)
open Specs.DerivedFormalization.DerivedRestriction
  (restrictScalarsComplexValue restrictScalarsValue restrictScalarsCohomologyIsoValue
    derivedRestrictScalarsValue derivedRestrictScalarsFactorsValue)
open scoped TensorProduct

universe u v
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {A : Type u} [CommRing A]

open DerivedFormalization.KoszulRelativeDual
open private conormalMap_bijective conormalBasisOfRegular changeKoszul
  changeKoszul_augmentation changeKoszul_f reduceWedge_change quotientAugmentation
  quotientAugmentation_quasiIso liftedKoszul_isKProjective quotientAugmentation_zero
  quotientStalk dualKoszulCohomology_isZero coinducedTopIso coinducedTopIso_identification
  reduceWedge_surj EvaluationRule evaluationRule_compare evaluationRule_iff topIdentification_unique
  relativeObject modelCohomologyIso normalizedTruncation normalizedCohomology_independent
  normalizedTop determinantDualCoordinate conormalOrientation orientation_reduceWedge
  dualKoszulTopIso dualKoszulTopIso_eval
  from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.KoszulRelativeDual

theorem generators : Specs.GeoVolumeTwo.RegularDual.generatorChangeType.{u} := by
  intro A _ J a b ha hb hra hrb
  have hJ : J ≠ ⊤ := by
    intro he
    apply hra.top_ne_smul
    change (⊤ : Submodule A A) = listIdeal a • ⊤
    rw [ha, he, Ideal.smul_eq_mul, Ideal.top_mul]
  let : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have rank_a : Module.finrank (A ⧸ J) J.Cotangent = a.length := by
    simpa using Module.finrank_eq_card_basis (conormalBasisOfRegular J a ha hra).val
  have rank_b : Module.finrank (A ⧸ J) J.Cotangent = b.length := by
    simpa using Module.finrank_eq_card_basis (conormalBasisOfRegular J b hb hrb).val
  refine ⟨rank_a.symm.trans rank_b, redundant_lift a b ?_, ?_⟩
  · intro r hr
    exact ha.symm ▸ hb ▸ Ideal.subset_span hr
  · intro m hm
    exact ⟨changeKoszul m hm, changeKoszul_augmentation J ha hb m hm,
      changeKoszul_f m hm, reduceWedge_change J ha hb m hm⟩

theorem models : Specs.GeoVolumeTwo.RegularDual.modelComparisonType.{u, v} := by
  intro A _ J a h ha I i hi hI
  subst J
  let J := listIdeal a
  let f := Ideal.Quotient.mk J
  let ε := quotientAugmentation.{u, v} a
  obtain ⟨e, he⟩ := Coinduction.stalkComparison.{v, u, u} f I
  let p := internalHomMapValue ε (𝟙 I)
  refine ⟨⟨e.inv ≫ p, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have : QuasiIso p := internalHomMap_quasiIso_of_isKInjective I hI ε
        (quotientAugmentation_quasiIso a ha)
    infer_instance
  · exact internalHomMap_quasiIso_of_isKProjective _ (liftedKoszul_isKProjective a ha) i hi
  · intro n z x
    let S := restrictedRegular.{v, u, u} f
    let e₀ := singleObjXSelf (.up ℤ) 0 S
    have hz : e.hom.f n (e.inv.f n z) = z :=
      ModuleCat.hom_inv_apply ((HomologicalComplex.eval (ModuleCat A) (.up ℤ) n).mapIso e) z
    have hε : ε.f 0 x = e₀.inv (ULift.up (augmentationAtZero J a x)) := by
      apply e₀.toLinearEquiv.injective
      change e₀.hom (ε.f 0 x) = e₀.hom (e₀.inv _)
      rw [ModuleCat.hom_inv_apply]
      exact quotientAugmentation_zero a x
    change ((internalHomMap ε (𝟙 I)).f n (e.inv.f n z)).v 0 n (zero_add n) x =
      (ModuleCat.CoextendScalars.equiv f (I.X n) z) (augmentationAtZero J a x)
    rw [internalHomMap_apply, hε]
    have hEval := he n (e.inv.f n z) (augmentationAtZero J a x)
    change (ModuleCat.CoextendScalars.equiv f (I.X n) (e.hom.f n (e.inv.f n z)))
        (augmentationAtZero J a x) =
      ((e.inv.f n z).v 0 n (zero_add n)) (e₀.inv (ULift.up (augmentationAtZero J a x))) at hEval
    rw [hz] at hEval
    exact hEval.symm
  · intro n j k h hj z
    have hZ : IsZero ((quotientStalk.{u, v} J).X j) :=
      isZero_single_obj_X _ _ _ _ hj
    have h0 := hZ.eq_of_tgt (ε.f j) 0
    apply ModuleCat.hom_ext
    ext x : 1
    change ((internalHomMap ε (𝟙 I)).f n (e.inv.f n z)).v j k h x = 0
    rw [internalHomMap_apply, h0]
    simp
  · intro n r z j k h
    have hz : f r • z = r •
        (show ((restrictScalarsComplexValue f).obj (coinduced J I)).X n from z) := rfl
    rw [hz]
    change (((e.inv ≫ p).f n) (r • _)).v j k h = _
    rw [map_smul, Cochain.smul_v, Linear.smul_comp, Category.id_comp]

theorem vanishing (J : Ideal A)
    (a : List A) (h : listIdeal a = J) (ha : RingTheory.Sequence.IsRegular A a)
    {I : compValue.{max u v} A} (i : scalarStalk.{u, v} (A := A) ⟶ I)
    (hi : QuasiIso i) (hI : isKInjectiveValue I)
    (n : ℤ) (hn : n ≠ (a.length : ℤ)) : IsZero ((coinduced J I).homology n) := by
  obtain ⟨C⟩ := models.{u,v} J a h ha I i hi hI
  have hz := (dualKoszulCohomology_isZero.{u,v} a ha n hn).of_iso
    (modelHomologyIso J C n).symm
  rw [ModuleCat.isZero_iff_subsingleton] at hz ⊢
  exact hz


theorem cohomology : Specs.GeoVolumeTwo.RegularDual.coinducedCohomologyType.{u,v} := by
  intro A _ J a ha hra I i hi hI
  obtain ⟨Ca⟩ := models.{u,v} J a ha hra I i hi hI
  let e := coinducedTopIso J a ha hra Ca
  have he := coinducedTopIso_identification J a ha hra Ca
  refine ⟨vanishing J a ha hra i hi hI, e, ?_, ?_⟩
  · intro b hb hn hrb Cb
    let e' := coinducedTopIso J b hb hrb Cb
    have he' := coinducedTopIso_identification J b hb hrb Cb
    obtain ⟨m, hm⟩ := redundant_lift a b (fun r hr => ha.symm ▸ hb ▸ Ideal.subset_span hr)
    have hsurj (k : ℕ) (hk : b.length = k) : Function.Surjective (reduceWedge J b hb k) := by
      subst k
      exact reduceWedge_surj J b hb hrb
    have castRule (k : ℕ) (hk : b.length = k) : EvaluationRule J Cb k (hk ▸ e') := by
      subst k
      exact he'
    have eq := evaluationRule_compare J Ca Cb m hm a.length (hsurj _ hn)
      (show EvaluationRule J Ca a.length e from he) (castRule _ hn)
    apply (evaluationRule_iff J Cb hn e).1
    rw [eq]
    exact castRule _ hn
  · intro e' he'
    apply topIdentification_unique J hra Ca
    · exact he' a ha rfl hra Ca
    · exact he

theorem dual : Specs.GeoVolumeTwo.RegularDual.relativeDualType.{u,v} := by
  intro A _ J G a ha hra
  obtain ⟨I, i, _, hi, hI, _⟩ := kInjectiveReplacement.{u,v} (scalarStalk.{u,v} (A := A))
  obtain ⟨hvanish, e, he, _⟩ := cohomology.{u,v} J a ha hra I i hi hI
  obtain ⟨C⟩ := models.{u,v} J a ha hra I i hi hI
  let c := a.length
  let Y := relativeObject J G
  let ω := modelCohomologyIso J G i hi hI (c : ℤ) ≪≫ e
  have vanish (n : ℤ) (hn : n ≠ (c : ℤ)) :
      IsZero ((derivedCohomologyValue (A ⧸ J) n).obj Y) :=
    (hvanish n hn).of_iso (modelCohomologyIso J G i hi hI n)
  obtain ⟨E, hE, uniq⟩ := normalizedTruncation J c vanish ω
  refine ⟨vanish, E, ?_, ?_⟩
  · intro b hb hlen hrb I' i' hi' hI' Cb
    obtain ⟨_, e', he', _⟩ := cohomology.{u,v} J a ha hra I' i' hi' hI'
    obtain ⟨C'⟩ := models.{u,v} J a ha hra I' i' hi' hI'
    have h := normalizedCohomology_independent J G hra i i' hi hi' hI hI' C C'
      (he a ha rfl hra C) (he' a ha rfl hra C')
    change TopIdentification J Cb
      (hlen ▸ ((modelCohomologyIso J G i' hi' hI' (c : ℤ)).symm ≪≫ normalizedTop J c E))
    rw [hE]
    change ω = _ at h
    rw [h, Iso.symm_self_id_assoc]
    exact he' b hb hlen hrb Cb
  · intro E' hE'
    apply uniq
    have hp := hE' a ha rfl hra I i hi hI C
    change TopIdentification J C
      ((modelCohomologyIso J G i hi hI (c : ℤ)).symm ≪≫ normalizedTop J c E') at hp
    have h := topIdentification_unique J hra C hp (he a ha rfl hra C)
    have hp' := congrArg (fun p => modelCohomologyIso J G i hi hI (c : ℤ) ≪≫ p) h
    rw [Iso.self_symm_id_assoc] at hp'
    exact hp'

open private quotientPerfect from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.RegularQuotientDuality
open Specs.DerivedFormalization.CochainCoefficientLift (liftDFactors)
open Specs.DerivedFormalization.PerfectRelativeDual
  (source sourceModel targetAugmentation chainComparison)
open Specs.DerivedFormalization.RegularQuotientDuality
  (IdentifiesDeterminant determinantTensorComparison)
/-- Compose the normalized Koszul identification with the perfect-algebra
tensor-evaluation isomorphism for the quotient map. -/
theorem formula : Duality.{u,v} := by
  intro A _ J a h ha A' B' _ _ e d MA MB T L G S
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨(exteriorPower.zeroEquiv (A ⧸ J) J.Cotangent).symm.dualMap.trans
      (LinearMap.ringLmapEquivSelf (A ⧸ J) (A ⧸ J) (A ⧸ J))⟩
  obtain ⟨_, δ, hδ, _⟩ := dual.{u,v} J G a h ha
  let f := Ideal.Quotient.mk J
  have hp := quotientPerfect.{u,v} J a h ha
  obtain ⟨φ, hφ, hmodel⟩ := PerfectRelativeDual.relativeDuality.{u,u,v} f MA T L G S hp
  let ρ := determinantTensorComparison.{u,v} J e T L G δ
  let θ := (asIso φ).symm ≪≫ ρ
  refine ⟨δ, (show IdentifiesDeterminant J G a.length δ from hδ), θ, ?_⟩
  have heq : ρ.hom ≫ θ.inv = φ := by simp [θ]
  rw [heq]
  refine ⟨?_, hmodel⟩
  obtain ⟨_, _, hOriginal⟩ := PerfectRelativeDual.relativeDualityOnOriginal.{u,u,v} f MA T L G S hp
  intro X I i _ hI X' Y
  obtain ⟨P, K, p, q, j, hpQ, hqQ, hP, hK, hj, haug, _⟩ := hOriginal X I i hI
  refine ⟨P, K, p, q, j, hpQ, hqQ, hP, hK, hj, haug, ?_⟩
  let qA := qValue.{max u v} A
  let qB := qValue.{max u v} (A ⧸ J)
  let F := source.{u,u,v} f e d T L G
  have hpIso : IsIso (qA.map p) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{max u v} A) p).2 hpQ
  have hqIso : IsIso (qA.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{max u v} A) q).2 hqQ
  let α := (liftDFactors.{u,v} A).app X ≪≫ (asIso (qA.map p)).symm
  let β := (liftDFactors.{u,v} A).app X ≪≫ asIso (qA.map q)
  let aug := qA.map (targetAugmentation.{u,u,v} e MA i j)
  let c := comparison.{max u v} f G.adjunction K
  have hcIso : IsIso c := G.comparison_isIso K hK
  have hβ : α.hom ≫ aug = β.hom := by
    change ((liftDFactors.{u,v} A).hom.app X ≫ inv (qA.map p)) ≫
      qA.map (targetAugmentation.{u,u,v} e MA i j) =
      (liftDFactors.{u,v} A).hom.app X ≫ qA.map q
    rw [haug, qA.map_comp]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  have hc : (G.modelIso f K β hK).hom ≫ c = G.functor.map β.hom := by
    change (G.functor.map β.hom ≫ inv c) ≫ c = _
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  change φ.app Y ≫ (G.modelIso f K β hK).hom =
    F.map α.hom ≫ (sourceModel f e d T L G i hI P hP).hom ≫
      qB.map (chainComparison.{u,u,v} f d S I P K j)
  apply (cancel_mono c).1
  simp only [Category.assoc, hc]
  rw [← (hmodel I P K i hI hP j hK).2]
  have hnat : F.map α.hom ≫ φ.app (qA.obj P) = φ.app Y ≫ G.functor.map α.hom :=
    φ.naturality α.hom
  change φ.app Y ≫ G.functor.map β.hom =
    F.map α.hom ≫ φ.app (qA.obj P) ≫ G.functor.map aug
  rw [reassoc_of% hnat, ← G.functor.map_comp, hβ]

/-- Construct the derived functor models at the common level of the ring and the
original complexes, then apply the quotient formula. -/
theorem realization : Realization.{u,v} := by
  intro A _ J a h ha f e d
  obtain ⟨MA⟩ := CochainTensorTransport.adequateModel.{u,max u v} e
  obtain ⟨MB⟩ := CochainTensorTransport.adequateModel.{u,max u v} d
  obtain ⟨TA⟩ := DerivedTensor.existsModel.{u,max u v} MA
  obtain ⟨TB⟩ := DerivedTensor.existsModel.{u,max u v} MB
  obtain ⟨NA⟩ := DerivedScalarExtension.ringTensor.{u,max u v} TA.toDescent
  obtain ⟨NB⟩ := DerivedScalarExtension.ringTensor.{u,max u v} TB.toDescent
  obtain ⟨_, _, L, _, _⟩ := DerivedScalarExtension.existsExtension.{u,u,max u v} f NA NB
  obtain ⟨G⟩ := derivedCoinductionExists.{v,u,u} f
  obtain ⟨S⟩ := ScalarExtensionTransport.modelStability d f
  exact ⟨MA, MB, TB, L, G, S, formula.{u,v} J a h ha MA TB L G S⟩

theorem normal : normalType.{u} := by
  intro A _ J a h ha
  let b := (conormalBasisOfRegular J a h ha).val
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  refine ⟨conormalMap_bijective J a h ha, exteriorPower.bijective_pairingDual _ _ _,
    determinantDualCoordinate J a h ha, ?_⟩
  intro φ
  let o := conormalOrientation J a h ha
  change φ (o.symm 1) = φ _
  apply congrArg φ
  apply o.injective
  rw [LinearEquiv.apply_symm_apply]
  unfold volume
  exact (by rw [orientation_reduceWedge, LinearEquiv.apply_symm_apply, map_one])

private theorem chartExists (J : Ideal A) (a : List A) (h : listIdeal a = J)
    (ha : RingTheory.Sequence.IsRegular A a) :
    ∃ E, Chart.{u,v} J a h E := by
  subst J
  let J := listIdeal a
  let K := dualKoszulTopIso.{u,v} a ha
  let d := determinantDualCoordinate J a rfl ha
  let e : restrictedRegular.{v,u,u} (Ideal.Quotient.mk J) ≃ₗ[A] (A ⧸ J) :=
    ULift.moduleEquiv
  let E := K.toLinearEquiv.trans (e.trans (d.symm.restrictScalars A))
  refine ⟨E, ?_, ?_⟩
  · intro z
    have hd : d (E ((dualKoszul.{u,v} a).homologyπ _ z)) =
        (K.hom ((dualKoszul.{u,v} a).homologyπ _ z)).down := d.apply_symm_apply _
    let o := conormalOrientation J a rfl ha
    have hv : volume J a rfl = o.symm 1 := by
      apply o.injective
      rw [LinearEquiv.apply_symm_apply]
      unfold volume o
      rw [orientation_reduceWedge, LinearEquiv.apply_symm_apply, map_one]
    rw [hv]
    refine hd.trans ?_
    have ht := dualKoszulTopIso_eval.{u,v} a ha z ((SelfDuality.orientation a).symm 1)
    rw [LinearEquiv.apply_symm_apply, map_one, one_mul] at ht
    exact ht
  · intro I i C F hF x
    rw [topIdentification_unique J ha C hF (coinducedTopIso_identification J a rfl ha C)]
    let m := modelHomologyIso J C (a.length : ℤ)
    change d.symm (K.hom x).down = d.symm (K.hom (m.inv (m.hom x))).down
    rw [ModuleCat.inv_hom_apply]

theorem localization : localizationType.{u,v} := by
  let E := fun {A : Type u} [CommRing A] (J : Ideal A) (a : List A)
      (h : listIdeal a = J) (ha : RingTheory.Sequence.IsRegular A a) =>
    (chartExists.{u,v} J a h ha).choose
  refine ⟨@E, fun J a h ha => (chartExists J a h ha).choose_spec, ?_⟩
  intro A S _ _ f a ha b hb
  have hl : listIdeal a ≤ Ideal.comap f (listIdeal b) := by
    apply Ideal.span_le.mpr
    intro r hr
    exact Ideal.subset_span (List.mem_map_of_mem (f := f) hr)
  let g := Ideal.Quotient.lift (listIdeal a) ((Ideal.Quotient.mk (listIdeal b)).comp f)
    (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (hl hr))
  refine ⟨g, fun _ => rfl, ?_⟩
  intro z w s
  have H := (chartExists.{u,v} _ b rfl hb).choose_spec.1 w
  have G := (chartExists.{u,v} _ a rfl ha).choose_spec.1 z
  dsimp only [E]
  rw [H, G, map_mul]
  rfl

private theorem quotientLocalization {S : Type u} [CommRing S] [Algebra A S]
    (T : Submonoid A) [IsLocalization T S] (a : List A) :
    let b := a.map (algebraMap A S)
    ∃ q : (A ⧸ listIdeal a) →ₗ[A] (S ⧸ listIdeal b), IsLocalizedModule T q ∧
      ∀ x, q (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap A S x) := by
  intro b
  have h : Submodule.localized' S T (Algebra.linearMap A S) (listIdeal a) = listIdeal b := by
    rw [Ideal.localized'_eq_map]
    unfold listIdeal
    rw [Ideal.map_span]
    congr 1
    ext x
    simp [b, List.mem_map]
  let e := (Submodule.quotEquivOfEq _ _ h).restrictScalars A
  let p := Submodule.toLocalizedQuotient' S T (Algebra.linearMap A S) (listIdeal a)
  exact ⟨e.toLinearMap.comp p, IsLocalizedModule.of_linearEquiv T p e, fun _ => rfl⟩

theorem square : squareType.{u,v} := by
  intro A S _ _ _ T _ a ha b
  by_cases h : listIdeal b = ⊤
  · exact Or.inl h
  have hb : RingTheory.Sequence.IsRegular S b := by
    refine ⟨ha.toIsWeaklyRegular.of_isLocalization S T, ?_⟩
    change (⊤ : Ideal S) ≠ listIdeal b • (⊤ : Ideal S)
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact Ne.symm h
  refine Or.inr ⟨hb, ?_⟩
  let := Module.restrictScalars A S (TopH.{u,v} b)
  let := Module.restrictScalars A S (Line b)
  let := IsScalarTower.restrictScalars A S (TopH.{u,v} b)
  let := IsScalarTower.restrictScalars A S (Line b)
  obtain ⟨E, hE⟩ := chartExists.{u,v} _ a rfl ha
  obtain ⟨F, hF⟩ := chartExists.{u,v} _ b rfl hb
  obtain ⟨_, _, d, hd⟩ := normal _ a rfl ha
  obtain ⟨_, _, e, he⟩ := normal _ b rfl hb
  obtain ⟨q, hq, hmk⟩ := quotientLocalization (S := S) T a
  let d' := d.restrictScalars A
  let e' := (e.restrictScalars S).restrictScalars A
  let D := e'.symm.toLinearMap.comp (q.comp d'.toLinearMap)
  let H := (F.restrictScalars A).symm.toLinearMap.comp (D.comp E.toLinearMap)
  have hD : IsLocalizedModule T D := by
    have := IsLocalizedModule.of_linearEquiv_right T q d'
    exact IsLocalizedModule.of_linearEquiv T _ e'.symm
  have hH : IsLocalizedModule T H := by
    have := IsLocalizedModule.of_linearEquiv_right T D E
    exact IsLocalizedModule.of_linearEquiv T _ (F.restrictScalars A).symm
  have comm (x) : F (H x) = D (E x) := F.apply_symm_apply _
  have coord (φ) : e (D φ) = q (d φ) := e.apply_symm_apply _
  refine ⟨E, F, H, D, hE, hF, hH, hD, comm, ?_, ?_⟩
  · intro φ x hx
    rw [← he, coord, hd, hx, hmk]
  · intro z w
    rw [← F.injective.eq_iff, ← e.injective.eq_iff, comm, coord, hd, he,
      hE.1, hF.1, hmk]

end GeoVolumeTwo.RegularDual
