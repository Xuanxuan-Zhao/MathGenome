import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeFoundations.IntegralSchemeDimension

open SchemeFoundations.Specs.IntegralSchemeDimension

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}
variable (f : X ⟶ Spec (.of k))

private noncomputable def sectionMap (U : X.Opens) : CommRingCat.of k ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top

private lemma sectionMap_germ {U : X.Opens} (x : X) (hx : x ∈ U) :
    sectionMap f U ≫ X.presheaf.germ U x hx =
      (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial := by
  simp only [sectionMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res']
  rfl

variable [IsIntegral X]

private lemma affine_dimensions [LocallyOfFiniteType f]
    {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    letI := functionFieldAlgebra f
    letI := residueFieldAlgebra f x
    ∃ d h r : ℕ,
      topologicalKrullDim U = (d : WithBot ℕ∞) ∧
      Algebra.trdeg k X.functionField = (d : Cardinal) ∧
      ringKrullDim (X.presheaf.stalk x) = (h : WithBot ℕ∞) ∧
      Algebra.trdeg k (X.residueField x) = (r : Cardinal) ∧ h + r = d := by
  let := functionFieldAlgebra f
  let := residueFieldAlgebra f (x : X)
  let : Nonempty U := ⟨x⟩
  let : Algebra k Γ(X, U) := (sectionMap f U).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) :=
    (f.finiteType_appLE (isAffineOpen_top (Spec (.of k))) hU le_top).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  let q := (hU.primeIdealOf x).asIdeal
  have : q.IsPrime := (hU.primeIdealOf x).isPrime
  obtain ⟨d, h, r, hd, hfrac, hh, hr, hsum⟩ :=
    AffineDimensionHeight.affine_height k Γ(X, U) q
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsScalarTower k Γ(X, U) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    exact congrArg CommRingCat.Hom.hom
      (sectionMap_germ f (genericPoint X) _).symm
  let eF := (FractionRing.algEquiv Γ(X, U) X.functionField).restrictScalars k
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q := hU.isLocalization_stalk x
  let eLoc := IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime q) (X.presheaf.stalk x)
  let eRes := IsLocalRing.ResidueField.mapAlgEquiv eLoc
  let eκ : q.ResidueField ≃ₐ[k] X.residueField x :=
    AlgEquiv.ofRingEquiv (f := eRes.toRingEquiv) (fun a ↦ by
      rw [IsScalarTower.algebraMap_apply k Γ(X, U) q.ResidueField]
      rw [IsScalarTower.algebraMap_apply Γ(X, U) (Localization.AtPrime q)
        q.ResidueField, IsLocalRing.ResidueField.algebraMap_eq]
      change eRes (IsLocalRing.residue _ _) = _
      rw [IsLocalRing.ResidueField.mapAlgEquiv_residue, eLoc.commutes]
      have eq := congrArg (fun g ↦ g a) (sectionMap_germ f x x.property)
      change IsLocalRing.residue _ ((sectionMap f U ≫ X.presheaf.germ U x x.property) a)
        = IsLocalRing.residue _ (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
          X.presheaf.germ ⊤ x trivial) a)
      rw [eq])
  refine ⟨d, h, r, ?_, eF.trdeg_eq.symm.trans hfrac, ?_, eκ.trdeg_eq.symm.trans hr, hsum⟩
  · rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hd
    exact (IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph).trans hd
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height q, hh]
    exact WithBot.coe_natCast h

omit [IsIntegral X] in
/-- An open containing a point of the smallest closed set in a chain meets
every member of the chain, so the chain restricts to that open. -/
private lemma dimension_le_of_affineOpens {D : WithBot ℕ∞}
    (hD : ∀ (U : X.Opens), IsAffineOpen U → Nonempty U → topologicalKrullDim U ≤ D) :
    topologicalKrullDim X ≤ D := by
  classical
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun C ↦ ?_
  obtain ⟨x, hx⟩ := C.head.isIrreducible.nonempty
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding
    (Subtype.val : U → X) U.isOpenEmbedding'
  have hmeet (i : Fin (C.length + 1)) :
      ((Subtype.val : U → X) ⁻¹' (C i : Set X)).Nonempty :=
    ⟨⟨x, hxU⟩, C.head_le i hx⟩
  let C' := LTSeries.mk C.length (fun i ↦ e.symm ⟨C i, hmeet i⟩)
    (fun i j hij ↦ e.symm.strictMono (C.strictMono hij))
  exact (Order.LTSeries.length_le_krullDim C').trans (hD U hU ⟨⟨x, hxU⟩⟩)

private lemma affine_dimension_eq [LocallyOfFiniteType f]
    {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    letI := functionFieldAlgebra f
    topologicalKrullDim U = ((Algebra.trdeg k X.functionField).toENat : WithBot ℕ∞) := by
  obtain ⟨d, _, _, hd, ht, _, _, _⟩ := affine_dimensions f hU x
  rw [hd, ht, Cardinal.toENat_nat, WithBot.coe_natCast]

private lemma dimension_eq [LocallyOfFiniteType f] :
    letI := functionFieldAlgebra f
    topologicalKrullDim X = ((Algebra.trdeg k X.functionField).toENat : WithBot ℕ∞) := by
  let := functionFieldAlgebra f
  refine le_antisymm (dimension_le_of_affineOpens fun U hU ⟨x⟩ ↦
    (affine_dimension_eq f hU x).le) ?_
  let x : X := genericPoint X
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← affine_dimension_eq f hU ⟨x, hxU⟩]
  exact topologicalKrullDim_subspace_le X U

theorem dimension : dimensionType.{u} := by
  intro k _ X _ f _ _
  let x : X := genericPoint X
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨d, _, _, _, ht, _, _, _⟩ := affine_dimensions f hU ⟨x, hxU⟩
  refine ⟨d, ?_, ht⟩
  rw [dimension_eq f, ht, Cardinal.toENat_nat, WithBot.coe_natCast]

theorem stalk_dimension : stalkDimensionType.{u} := by
  intro k _ X _ f _ _ x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨d, h, r, _, ht, hh, hr, hsum⟩ := affine_dimensions f hU ⟨x, hxU⟩
  refine ⟨d, h, r, ?_, hh, hr, hsum⟩
  rw [dimension_eq f, ht, Cardinal.toENat_nat, WithBot.coe_natCast]

theorem open_dimension : openDimensionType.{u} := by
  intro k _ X _ f _ _ U hU
  refine le_antisymm (topologicalKrullDim_subspace_le X U) ?_
  obtain ⟨x⟩ := hU
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open x.property U.isOpen
  rw [dimension_eq f, ← affine_dimension_eq f hV ⟨x.val, hxV⟩]
  exact (Topology.IsEmbedding.inclusion hVU).isInducing.topologicalKrullDim_le

end SchemeFoundations.IntegralSchemeDimension
