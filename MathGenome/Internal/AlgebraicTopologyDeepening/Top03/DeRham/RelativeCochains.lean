import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.RelativeCochains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

/-! The ordinary short exact restriction row and its smooth analogue. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SmoothManifolds
open P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison
open P202.DeRhamComparison

namespace Top03.DeRham

universe u

open Top03Specs.DeRham.RelativeCochains

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]

abbrev ordinaryRow : ordinaryRow_type.{u} := @Top03Specs.DeRham.RelativeCochains.ordinaryRow

abbrev smoothOpenRestriction : smoothOpenRestriction_type.{u} :=
  @Top03Specs.DeRham.RelativeCochains.smoothOpenRestriction

abbrev smoothRow : smoothRow_type.{u} := @Top03Specs.DeRham.RelativeCochains.smoothRow

abbrev openSmoothBasis : openSmoothBasis_type.{u} := @Top03Specs.DeRham.RelativeCochains.openSmoothBasis

abbrev ordinaryPullback : ordinaryPullback_type.{u} := @Top03Specs.DeRham.RelativeCochains.ordinaryPullback

abbrev smoothRelativePullback : smoothRelativePullback_type.{u} :=
  @Top03Specs.DeRham.RelativeCochains.smoothRelativePullback

abbrev relativeComparison : relativeComparison_type.{u} := @Top03Specs.DeRham.RelativeCochains.relativeComparison

theorem ordinary_exact : ordinaryExact_type.{u} := by
  intro M _ U
  exact P202.CohomologyPairs.short_exact ℝ ℝ (openPair U)

theorem ordinary_kernel : ordinaryKernel_type.{u} := by
  intro M _ U
  have h := (HomologicalComplex.shortExact_of_degreewise_shortExact
    (ordinaryRow U) (ordinary_exact U)).fIsKernel
  exact ⟨h.conePointUniqueUpToIso (limit.isLimit _),
    h.conePointUniqueUpToIso_hom_comp (limit.isLimit _) WalkingParallelPair.zero⟩

theorem ordinary_vanishing : ordinaryVanishing_type.{u} := by
  intro M _ U q c
  let P := openPair U
  let A := P202Specs.CohomologyPairs.ordinaryCochainsEquiv ℝ ℝ P.space q
  let Q := P202Specs.CohomologyPairs.quotientCochainsEquiv ℝ ℝ P q
  obtain ⟨e, he⟩ := P202.CohomologyPairs.quotient_vanishing ℝ ℝ P q
  have hval (r : (ordinaryRow U).X₁.X (q : ℤ)) :
      (e (Q r)).val = A ((ordinaryRow U).f.f (q : ℤ) r) := by
    apply LinearMap.ext
    intro z
    exact (he (Q r) z).trans (P202.CohomologyPairs.quotient_identification ℝ ℝ P q r z)
  have hv := P202.CohomologyPairs.vanishing_on_simplices ℝ ℝ P q (A c)
  constructor
  · rintro ⟨r, rfl⟩
    exact hv.mp (hval r ▸ (e (Q r)).property)
  · intro hc
    let z : P202Specs.CohomologyPairs.vanishingCochains ℝ ℝ P q := ⟨A c, hv.mpr hc⟩
    obtain ⟨r, hr⟩ := (Q.trans e).surjective z
    refine ⟨r, A.injective ?_⟩
    rw [← hval r]
    exact congrArg Subtype.val hr

theorem smooth_basis : smoothBasis_type.{u} := by
  intro n a M _ S U q σ
  exact openSmoothSimplexEquiv_map S U (openSubmanifold S U)
    (openSubmanifold_restricted_atlas_subset S U) (openSubmanifold_inclusion_smooth S U) σ

theorem smooth_restriction_evaluation :
    smoothRestrictionEvaluation_type.{u} := by
  intro n a M _ S U q c σ
  rw [smooth_basis S U q σ]
  exact evaluateSmoothCochain_pullback (openSubmanifold S U) S Subtype.val
    (openSubmanifold_inclusion_smooth S U) c σ

/-- An arbitrary function on smooth simplices defines a cochain in this degree. -/
private theorem exists_smoothCochain (S : AtlasData.SmoothManifold n a M) (q : ℕ)
    (g : SmoothSimplex S q → ℝ) :
    ∃ c : (smoothCochains S).X (q : ℤ), ∀ σ, evaluateSmoothCochain S c σ = g σ := by
  let E : smoothModule S q ≃ₗ[ℝ] (SmoothSimplex S q →₀ ℝ) :=
    Finsupp.supportedEquivFinsupp _
  let A := (smoothDegreeIso S q).toLinearEquiv.trans E
  let c := ((Finsupp.lift ℝ ℝ (SmoothSimplex S q)) g).comp A.toLinearMap
  refine ⟨c, fun σ => ?_⟩
  have hgen : E (smoothGenerator S σ) = Finsupp.single σ 1 := by
    apply E.symm.injective
    rw [E.symm_apply_apply]
    apply Subtype.ext
    exact (Finsupp.supportedEquivFinsupp_symm_single (R := ℝ) _ σ (1 : ℝ)).symm
  change ((Finsupp.lift ℝ ℝ (SmoothSimplex S q)) g)
    (E ((smoothDegreeIso S q).hom ((smoothDegreeIso S q).inv (smoothGenerator S σ)))) = g σ
  rw [Iso.inv_hom_id_apply, hgen, Finsupp.lift_apply, Finsupp.sum_single_index]
  · exact one_smul ℝ _
  · exact zero_smul ℝ _

private theorem smooth_open_restriction_surjective (S : AtlasData.SmoothManifold n a M)
    (U : TopologicalSpace.Opens M) (q : ℤ) :
    Function.Surjective ((smoothOpenRestriction S U).f q) := by
  classical
  by_cases hq : 0 ≤ q
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    intro c
    let g (σ : SmoothSimplex S k) :=
      if h : Set.range (P202Specs.SingularChains.simplexEquiv (TopCat.of M) k σ.val) ⊆ U
      then evaluateSmoothCochain (openSubmanifold S U) c ((openSmoothBasis S U k).symm ⟨σ, h⟩)
      else 0
    obtain ⟨d, hd⟩ := exists_smoothCochain S k g
    refine ⟨d, smoothCochain_ext (openSubmanifold S U) _ _ fun σ => ?_⟩
    rw [smooth_restriction_evaluation S U k, hd]
    unfold g
    rw [dite_eq_left ((openSmoothBasis S U k σ).property)]
    exact congrArg (evaluateSmoothCochain (openSubmanifold S U) c)
      ((openSmoothBasis S U k).symm_apply_apply σ)
  · have hzero : IsZero ((smoothOrdinaryComplex (openSubmanifold S U)).X q) := by
      apply isZero_extend_X
      intro k hk
      change (0 : ℤ) + k = q at hk
      omega
    have hs : IsZero ((smoothCochains (openSubmanifold S U)).X q) :=
      P202.CohomologyPairs.dual_isZero ℝ ℝ _ hzero
    have := ModuleCat.subsingleton_of_isZero hs
    exact fun c => ⟨0, Subsingleton.elim _ _⟩

theorem restriction_surjective :
    restrictionSurjective_type.{u} := by
  intro n a M _ S U q
  exact ⟨P202.CohomologyPairs.restriction_surjective ℝ ℝ (openPair U) q,
    smooth_open_restriction_surjective S U q⟩

theorem smooth_exact : smoothExact_type.{u} := by
  intro n a M _ S U q
  let F := eval (ModuleCat.{u} ℝ) (ComplexShape.up ℤ) q
  have hex : (smoothRow S U).Exact := ShortComplex.exact_kernel _
  have hm : Mono (smoothRow S U).f := by
    change Mono (kernel.ι (smoothOpenRestriction S U))
    infer_instance
  refine { exact := hex.map F, mono_f := ?_, epi_g := ?_ }
  · change Mono (F.map (smoothRow S U).f)
    infer_instance
  · exact (ModuleCat.epi_iff_surjective _).mpr (smooth_open_restriction_surjective S U q)

theorem smooth_vanishing : smoothVanishing_type.{u} := by
  intro n a M _ S U q c
  let E := (smoothRow S U).map (eval (ModuleCat.{u} ℝ) (ComplexShape.up ℤ) (q : ℤ))
  have h := (smooth_exact S U (q : ℤ)).exact
  change E.Exact at h
  have hv : (∃ r, E.f r = c) ↔ E.g c = 0 :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact E).mp h c |>.symm
  refine hv.trans ⟨fun hc σ => ?_, fun hc => ?_⟩
  · let τ := (openSmoothBasis S U q).symm σ
    have hτ := smooth_restriction_evaluation S U q c τ
    change evaluateSmoothCochain (openSubmanifold S U) (E.g c) τ = _ at hτ
    rw [hc, (openSmoothBasis S U q).apply_symm_apply σ] at hτ
    exact hτ.symm.trans (by rfl)
  · apply smoothCochain_ext (openSubmanifold S U)
    intro τ
    change evaluateSmoothCochain (openSubmanifold S U)
      ((smoothOpenRestriction S U).f (q : ℤ) c) τ = _
    rw [smooth_restriction_evaluation S U q]
    exact (hc (openSmoothBasis S U q τ)).trans (by rfl)

theorem comparison_rows : comparisonRows_type.{u} := by
  intro n a M _ S U
  exact ⟨kernel.lift_ι _ _ _, restrictionSquare S U⟩

theorem comparison_evaluation :
    comparisonEvaluation_type.{u} := by
  intro n a M _ S U q c σ
  have h := congrArg (fun f => f.f (q : ℤ) c) (comparison_rows S U).1
  change (smoothRow S U).f.f (q : ℤ) ((relativeComparison S U).f (q : ℤ) c) =
    (restriction S).f (q : ℤ) ((ordinaryRow U).f.f (q : ℤ) c) at h
  rw [h]
  exact evaluateSmoothCochain_restriction S _ σ

theorem pair_pullback : pairPullback_type.{u} := by
  intro n m a b M N _ _ S T U V f hf hUV
  have hs : smoothRelativePullback S T U V f hf hUV ≫ (smoothRow S U).f =
      (smoothRow T V).f ≫ smoothCochainMap S T f hf := kernel.lift_ι _ _ _
  refine ⟨hs, smoothOpenRestriction_natural S T U V f hf hUV, ?_⟩
  apply (cancel_mono (kernel.ι (smoothOpenRestriction S U))).mp
  change (_ ≫ _) ≫ (smoothRow S U).f = (_ ≫ _) ≫ (smoothRow S U).f
  let p := ordinaryPullback S T U V f hf hUV
  let F := P202Specs.CohomologyPairs.ordinaryCochainFunctor ℝ ℝ
  have ho : p.τ₁ ≫ (ordinaryRow U).f =
      (ordinaryRow V).f ≫ F.map (underlyingMap S T f hf).op := p.comm₁₂
  have hn := P202.SmoothSingularComparison.restriction_natural S T f hf
  calc
    (p.τ₁ ≫ relativeComparison S U) ≫ (smoothRow S U).f =
        (p.τ₁ ≫ (ordinaryRow U).f) ≫ restriction S := by
          rw [Category.assoc, (comparison_rows S U).1, ← Category.assoc]
    _ = (ordinaryRow V).f ≫ restriction T ≫ smoothCochainMap S T f hf := by
          rw [ho, Category.assoc, hn]
    _ = (relativeComparison T V ≫ (smoothRow T V).f) ≫ smoothCochainMap S T f hf :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ smoothCochainMap S T f hf) (comparison_rows T V).1.symm)
    _ = (relativeComparison T V ≫ smoothRelativePullback S T U V f hf hUV) ≫
          (smoothRow S U).f :=
      (Category.assoc _ _ _).trans
        ((congrArg (relativeComparison T V ≫ ·) hs.symm).trans (Category.assoc _ _ _).symm)

theorem nested_restrictions :
    nestedRestrictions_type.{u} := by
  intro n a M _ S W U hWU
  have h := pair_pullback S S W U id (smoothId S) (fun _ hx => hWU hx)
  have hid : smoothCochainMap S S id (smoothId S) = 𝟙 _ := by
    unfold smoothCochainMap
    rw [P202.SmoothSingularComparison.smoothOrdinaryMap_id, op_id]
    exact (P202Specs.CohomologyPairs.dualComplexFunctor ℝ ℝ (ComplexShape.down ℤ)).map_id _
  refine ⟨?_, ?_, ?_, h.2.2⟩
  · have ho := (ordinaryPullback S S W U id (smoothId S) (fun _ hx => hWU hx)).comm₁₂
    change _ = (ordinaryRow U).f ≫
      (P202Specs.CohomologyPairs.ordinaryCochainFunctor ℝ ℝ).map (𝟙 (TopCat.of M)).op at ho
    rw [op_id] at ho
    exact ho.trans ((congrArg ((ordinaryRow U).f ≫ ·)
      ((P202Specs.CohomologyPairs.ordinaryCochainFunctor ℝ ℝ).map_id (op (TopCat.of M)))).trans
      (Category.comp_id _))
  · exact h.1.trans ((congrArg ((smoothRow S U).f ≫ ·) hid).trans (Category.comp_id _))
  · have hn := h.2.1
    change smoothOpenRestriction S U ≫ smoothCochainMap (openSubmanifold S W)
      (openSubmanifold S U) (openInclusionMap U W hWU) (openInclusionMap_smooth S U W hWU) =
      smoothCochainMap S S id (smoothId S) ≫ smoothOpenRestriction S W at hn
    simpa only [hid, Category.id_comp] using hn

end Top03.DeRham
