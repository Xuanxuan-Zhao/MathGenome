import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTypeClosedPoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeMorphisms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrimeSpectrumTopology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.WeakNullstellensatz
import Mathlib.AlgebraicGeometry.Noetherian

/-! Closed points and open restrictions for schemes of finite type over a field. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace SchemeFoundations.FiniteTypeClosedPoints

noncomputable abbrev chartScalarMap {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : CommRingCat.of k ⟶ Γ(X, U) :=
  Specs.SchemeFoundations.FiniteTypeClosedPoints.chartScalarMap f U

noncomputable abbrev residueScalarMap {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (x : X) : CommRingCat.of k ⟶ X.residueField x :=
  Specs.SchemeFoundations.FiniteTypeClosedPoints.residueScalarMap f x

abbrev restrictOpenToClosedPoints (X : Scheme.{u}) (U : X.Opens) : Opens (closedPoints X) :=
  Specs.SchemeFoundations.FiniteTypeClosedPoints.restrictOpenToClosedPoints X U

theorem chart_scalar_finite_type :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.chart_scalar_finite_type := by
  intro k _ X f hf U hU
  let S := Spec (CommRingCat.of k)
  have hFT := SchemeFoundations.finiteType_appLE f hf (⊤ : S.Opens) U
    (isAffineOpen_top S) hU (by simp)
  have hBase := (ConcreteCategory.isIso_iff_bijective
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv).mp inferInstance
  exact RingHom.finiteType_stableUnderComposition _ _
    (RingHom.FiniteType.of_surjective _ hBase.surjective) hFT

private theorem chart_eval_scalar {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : U) :
    chartScalarMap f U ≫ X.evaluation U x x.2 = residueScalarMap f x := by
  rw [residueScalarMap, Specs.SchemeFoundations.FiniteTypeClosedPoints.residueScalarMap,
    f.residueFieldIsoOfField_inv_residueFieldMap]
  let i : U ⟶ (⊤ : X.Opens) := homOfLE le_top
  change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (f.appTop ≫ X.presheaf.map i.op)) ≫
      (X.presheaf.germ U x x.2 ≫ X.residue x) =
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop ≫
      (X.presheaf.Γgerm x ≫ X.residue x)
  simp only [Category.assoc, TopCat.Presheaf.map_germ_eq_Γgerm_assoc]

theorem chart_evaluation_is_quotient :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.chart_evaluation_is_quotient := by
  intro k _ X f U hU x
  let p := hU.primeIdealOf x
  let : p.asIdeal.IsPrime := p.isPrime
  let : Algebra Γ(X, U) (X.presheaf.stalk (x : X)) := X.presheaf.algebra_section_stalk x
  let : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p.asIdeal := hU.isLocalization_stalk x
  let e := IsLocalization.algEquiv p.asIdeal.primeCompl (X.presheaf.stalk (x : X))
    (Localization.AtPrime p.asIdeal)
  let : IsLocalHom e.toRingEquiv.toRingHom := IsLocalHom.of_surjective _ e.surjective
  let eκ : X.residueField x ≃+* p.asIdeal.ResidueField :=
    IsLocalRing.ResidueField.mapEquiv e.toRingEquiv
  have eval_in_residueField (a : Γ(X, U)) :
      eκ (X.evaluation U x x.2 a) = algebraMap Γ(X, U) p.asIdeal.ResidueField a := by
    change IsLocalRing.ResidueField.map e.toRingEquiv.toRingHom
      (IsLocalRing.residue _ (algebraMap Γ(X, U) _ a)) = _
    rw [IsLocalRing.ResidueField.map_residue]
    change IsLocalRing.residue _ (e (algebraMap Γ(X, U) _ a)) = _
    rw [e.commutes]
    rfl
  have kernel : RingHom.ker (X.evaluation U x x.2).hom = p.asIdeal := by
    ext a
    change X.evaluation U x x.2 a = 0 ↔ a ∈ p.asIdeal
    rw [← eκ.map_eq_zero_iff, eval_in_residueField, Ideal.algebraMap_residueField_eq_zero]
  have closed_iff_maximal : IsClosed ({x} : Set U) ↔ p.asIdeal.IsMaximal := by
    rw [← PrimeSpectrumTopology.closed_point_iff_maximal _ p]
    let eU : U ≃ₜ PrimeSpectrum Γ(X, U) := hU.isoSpec.hom.homeomorph
    have h := eU.isClosedEmbedding.isClosed_iff_image_isClosed (s := ({x} : Set U))
    have heq : eU '' ({x} : Set U) = {p} :=
      Set.image_singleton (f := (eU : U → PrimeSpectrum Γ(X, U))) (a := x)
    exact h.trans (Iff.of_eq (congrArg (fun S : Set (PrimeSpectrum Γ(X, U)) => IsClosed S) heq))
  refine ⟨chart_eval_scalar f U x, kernel, ?_⟩
  rw [closed_iff_maximal]
  constructor
  · intro h
    rw [← kernel]
    exact RingHom.ker_isMaximal_of_surjective _ h
  · intro h
    let : p.asIdeal.IsMaximal := h
    intro b
    obtain ⟨a, ha⟩ := p.asIdeal.algebraMap_residueField_surjective (eκ b)
    exact ⟨a, eκ.injective ((eval_in_residueField a).trans ha)⟩

private theorem residue_scalar_bijective_of_closed_in_chart
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hf : LocallyOfFiniteType f)
    (U : X.Opens) (hU : IsAffineOpen U) (x : U) (hx : IsClosed ({x} : Set U)) :
    Function.Bijective (residueScalarMap f x) := by
  obtain ⟨hScalar, _, hQuotient⟩ := chart_evaluation_is_quotient k X f U hU x
  have hSurj := hQuotient.mpr hx
  let : Algebra k Γ(X, U) := (chartScalarMap f U).hom.toAlgebra
  let : Algebra.FiniteType k Γ(X, U) := chart_scalar_finite_type k X f hf U hU
  let φ := (X.evaluation U x x.2).hom
  let e := φ.quotientKerEquivOfSurjective hSurj
  have hBij := WeakNullstellensatz.maximal_quotient_algebraMap_bijective k Γ(X, U)
    (RingHom.ker φ) (RingHom.ker_isMaximal_of_surjective φ hSurj)
  have heq : (⇑(residueScalarMap f (x : X))) =
      (e : _ → _) ∘ algebraMap k (Γ(X, U) ⧸ RingHom.ker φ) := by
    funext a
    calc
      residueScalarMap f x a = X.evaluation U x x.2 (chartScalarMap f U a) :=
        (congrArg (fun t : CommRingCat.of k ⟶ X.residueField x => t a) hScalar).symm
      _ = ((e : _ → _) ∘ algebraMap k (Γ(X, U) ⧸ RingHom.ker φ)) a :=
        (RingHom.quotientKerEquivOfSurjective_apply_mk (f := φ) hSurj
          (chartScalarMap f U a)).symm
  exact heq.symm ▸ e.bijective.comp hBij

private theorem singleton_closed_in_open {X : Scheme.{u}} {U : X.Opens} {x : U}
    (hx : IsClosed ({(x : X)} : Set X)) : IsClosed ({x} : Set U) := by
  have h := hx.preimage (continuous_subtype_val (p := fun y : X => y ∈ U))
  rwa [← Set.image_singleton (f := Subtype.val) (a := x),
    Set.preimage_image_eq _ Subtype.val_injective] at h

private theorem closed_of_residue_scalar_surjective
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (x : X) (hx : Function.Surjective (residueScalarMap f x)) : IsClosed ({x} : Set X) := by
  rw [TopologicalSpace.IsOpenCover.isClosed_iff_coe_preimage (iSup_affineOpens_eq_top X)]
  intro U
  by_cases hxU : x ∈ U.1
  · obtain ⟨hScalar, _, hQuotient⟩ := chart_evaluation_is_quotient k X f U.1 U.2 ⟨x, hxU⟩
    have hEval : Function.Surjective (X.evaluation U.1 x hxU) := by
      intro b
      obtain ⟨a, ha⟩ := hx b
      exact ⟨chartScalarMap f U.1 a,
        (congrArg (fun t : CommRingCat.of k ⟶ X.residueField x => t a) hScalar).trans ha⟩
    have hPreimage : (Subtype.val ⁻¹' {x} : Set U.1) = {⟨x, hxU⟩} := by
      ext y
      change y.val = x ↔ y = ⟨x, hxU⟩
      exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun z : U.1 => z.val) h⟩
    exact hPreimage.symm ▸ hQuotient.mp hEval
  · have hPreimage : (Subtype.val ⁻¹' {x} : Set U.1) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hxU ((Set.mem_singleton_iff.mp hy) ▸ y.2)
    exact hPreimage.symm ▸ isClosed_empty

theorem closed_iff_residue_scalar_bijective :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.closed_iff_residue_scalar_bijective := by
  intro k _ _ X f hf x
  constructor
  · intro hx
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
    exact residue_scalar_bijective_of_closed_in_chart f hf U hU ⟨x, hxU⟩
      (singleton_closed_in_open hx)
  · exact fun hx => closed_of_residue_scalar_surjective f x hx.surjective

theorem closed_iff_closed_in_affine_open :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.closed_iff_closed_in_affine_open := by
  intro k _ _ X f hf x
  constructor
  · intro hx
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
    exact ⟨U, hU, hxU, singleton_closed_in_open hx⟩
  · rintro ⟨U, hU, hxU, hx⟩
    exact (closed_iff_residue_scalar_bijective k X f hf x).mpr
      (residue_scalar_bijective_of_closed_in_chart f hf U hU ⟨x, hxU⟩ hx)

theorem locally_closed_meets_closed_points :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.locally_closed_meets_closed_points := by
  intro k _ X f hf S hS hne
  let : LocallyOfFiniteType f := hf
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  exact nonempty_inter_closedPoints hne hS

theorem closure_locally_closed_points :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.closure_locally_closed_points := by
  intro k _ X f hf S hS
  let : LocallyOfFiniteType f := hf
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  exact JacobsonSpace.closure_inter_closedPoints_eq_closure hS

theorem closed_points_opens_order_iso :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.closed_points_opens_order_iso := by
  classical
  intro k _ X f hf
  let restrict := restrictOpenToClosedPoints X
  have hSurj : Function.Surjective restrict := by
    intro W
    obtain ⟨V, hV, heq⟩ := isOpen_induced_iff.mp W.isOpen
    exact ⟨⟨V, hV⟩, Opens.ext heq⟩
  have hLe (U V : X.Opens) : restrict U ≤ restrict V ↔ U ≤ V := by
    refine ⟨?_, fun h _ hx => h hx⟩
    intro h x hx
    by_contra hxV
    have hUV : IsLocallyClosed ((U : Set X) \ (V : Set X)) :=
      U.isOpen.isLocallyClosed.inter V.isOpen.isClosed_compl.isLocallyClosed
    obtain ⟨y, ⟨hyU, hyV⟩, hy⟩ :=
      locally_closed_meets_closed_points k X f hf _ hUV ⟨x, hx, hxV⟩
    exact hyV (h (x := ⟨y, hy⟩) hyU)
  have hInj : Function.Injective restrict := by
    intro U V heq
    exact le_antisymm ((hLe U V).mp heq.le) ((hLe V U).mp heq.ge)
  let e := Equiv.ofBijective restrict ⟨hInj, hSurj⟩
  exact ⟨{ toEquiv := e, map_rel_iff' := hLe _ _ }, fun _ => rfl⟩

theorem closed_points_open_subscheme :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.closed_points_open_subscheme := by
  intro k _ X f hf U
  let : LocallyOfFiniteType f := hf
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hClosed := U.ι.isOpenEmbedding.preimage_closedPoints
  let i : closedPoints U.toScheme → X := U.ι ∘ Subtype.val
  have hi (x : closedPoints U.toScheme) : i x ∈ closedPoints X :=
    show x.1 ∈ U.ι ⁻¹' closedPoints X from hClosed.symm ▸ x.2
  let j := Set.codRestrict i (closedPoints X) hi
  have hj (x : closedPoints U.toScheme) : j x ∈ restrictOpenToClosedPoints X U := x.1.2
  let g := Set.codRestrict j (restrictOpenToClosedPoints X U : Set (closedPoints X)) hj
  have hg : Topology.IsEmbedding g :=
    ((U.ι.isOpenEmbedding.isEmbedding.comp (Topology.IsEmbedding.subtypeVal
      (p := fun x : U.toScheme => x ∈ closedPoints U.toScheme))).codRestrict _ hi).codRestrict _ hj
  have hSurj : Function.Surjective g := by
    intro y
    let z : U.toScheme := ⟨y.1.1, y.2⟩
    have hz : z ∈ U.ι ⁻¹' closedPoints X := y.1.2
    refine ⟨⟨z, hClosed ▸ hz⟩, ?_⟩
    exact Subtype.ext (Subtype.ext rfl)
  exact ⟨hg.toHomeomorphOfSurjective hSurj, fun _ => rfl⟩

private theorem noetherian_space {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hf : IsOfFiniteType f) : NoetherianSpace X := by
  let : LocallyOfFiniteType f := hf.1
  let : QuasiCompact f := hf.2
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : IsNoetherian X := {}
  infer_instance

theorem open_quasi_compact :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.open_quasi_compact := by
  intro k _ X f hf U
  let := noetherian_space f hf
  exact NoetherianSpace.isCompact _

theorem open_subscheme_finite_type :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.open_subscheme_finite_type := by
  intro k _ X f hf U
  let : LocallyOfFiniteType f := hf.1
  let : NoetherianSpace X := noetherian_space f hf
  let : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set X))
  exact ⟨inferInstance, inferInstance⟩

theorem open_subscheme_reduced :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.open_subscheme_reduced := by
  intro X hX U
  let : AlgebraicGeometry.IsReduced X := hX
  infer_instance

theorem maps_closed_points :
    Specs.SchemeFoundations.FiniteTypeClosedPoints.maps_closed_points := by
  intro k _ _ X Y f g h hh hf _ x hx
  have hComp : residueScalarMap g (h x) ≫ h.residueFieldMap x = residueScalarMap f x := by
    subst f
    simp [residueScalarMap, Specs.SchemeFoundations.FiniteTypeClosedPoints.residueScalarMap,
      Scheme.residueFieldMap_comp]
  have hSurj := ((closed_iff_residue_scalar_bijective k X f hf x).mp hx).surjective
  apply closed_of_residue_scalar_surjective g (h x)
  intro b
  obtain ⟨a, ha⟩ := hSurj (h.residueFieldMap x b)
  refine ⟨a, (RingHom.injective (h.residueFieldMap x).hom) ?_⟩
  exact (congrArg (fun t : CommRingCat.of k ⟶ X.residueField x => t a) hComp).trans ha

end SchemeFoundations.FiniteTypeClosedPoints
