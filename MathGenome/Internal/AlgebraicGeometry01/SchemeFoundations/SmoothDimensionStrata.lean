import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothDimensionStrata
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DimensionAtPointComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeClosedPoints
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Specs.SchemeFoundations.FibreTangentVectors
open Specs.SchemeFoundations.SchemeDimensionAtPoint
open Specs.SchemeFoundations.SmoothDimensionStrata
open scoped TensorProduct

universe u

namespace SchemeFoundations.SmoothDimensionStrata

noncomputable section

set_option linter.style.haveILetI false

abbrev dimensionRank := @Specs.SchemeFoundations.SmoothDimensionStrata.dimensionRank
abbrev dimensionStratum := @Specs.SchemeFoundations.SmoothDimensionStrata.dimensionStratum
abbrev ConstantCodimension := @Specs.SchemeFoundations.SmoothDimensionStrata.ConstantCodimension

open private differentialStalkComparison chartStalkSquare
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials

set_option backward.isDefEq.respectTransparency false in
theorem chartFibreBasis : chartFibreBasisType.{u} := by
  intro X S f U V hU hV h d hstd x hx
  let a := f.appLE U V h
  let g := X.presheaf.germ V x hx
  letI : Algebra Γ(S, U) Γ(X, V) := a.hom.toAlgebra
  letI : Algebra Γ(X, V) (X.presheaf.stalk x) := g.hom.toAlgebra
  letI : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
  haveI : Nontrivial Γ(X, V) := g.hom.domain_nontrivial
  letI hSD : Algebra.IsStandardSmoothOfRelativeDimension d Γ(S, U) Γ(X, V) := hstd
  let M := KaehlerDifferential Γ(S, U) Γ(X, V)
  have hr : Module.rank Γ(X, V) M = (d : Cardinal) :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d
  obtain ⟨ι, σ, hσ, hι, P, _⟩ := hSD.out
  letI := Fintype.ofFinite ((Set.range P.map)ᶜ : Set ι)
  let b := P.basisKaehler
  have hcard : Fintype.card ((Set.range P.map)ᶜ : Set ι) = d :=
    (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_of_rank_eq hr)
  let b' : Module.Basis (Fin d) Γ(X, V) M := b.reindex (Fintype.equivFinOfCardEq hcard)
  let p := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  let q := (hU.primeIdealOf ⟨f x, h hx⟩).asIdeal.primeCompl
  letI : IsLocalization p (X.presheaf.stalk x) := hV.isLocalization_stalk ⟨x, hx⟩
  let square := chartStalkSquare f h x hx
  let m := CommRingCat.KaehlerDifferential.map square
  have hm : IsLocalizedModule p m.hom :=
    SchemeFoundations.QuasiCoherentDifferentials.localization_differentials square q p
      (hU.isLocalization_stalk ⟨f x, h hx⟩) (hV.isLocalization_stalk ⟨x, hx⟩)
  let L := CommRingCat.KaehlerDifferential (f.stalkMap x)
  letI : Module Γ(X, V) L := Module.compHom L g.hom
  letI : IsScalarTower Γ(X, V) (X.presheaf.stalk x) L := IsScalarTower.of_compHom _ _ _
  let mₗ : M →ₗ[Γ(X, V)] L := m.hom
  let em := (isLocalizedModule_iff_isBaseChange p (X.presheaf.stalk x) mₗ).mp hm
  let eb := em.equiv.trans (differentialStalkComparison f x).toLinearEquiv.symm
  exact ⟨((b'.baseChange (X.presheaf.stalk x)).map eb).baseChange (X.residueField x)⟩

private theorem chartRank {X S : Scheme.{u}} (f : X ⟶ S) {U : S.Opens} {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ f ⁻¹ᵁ U) (d : ℕ)
    (hd : (f.appLE U V h).hom.IsStandardSmoothOfRelativeDimension d) (x : X) (hx : x ∈ V) :
    dimensionRank f x = d := by
  obtain ⟨b⟩ := chartFibreBasis f hU hV h d hd x hx
  simpa [dimensionRank, Specs.SchemeFoundations.SmoothDimensionStrata.dimensionRank] using
    Module.finrank_eq_card_basis b

private theorem existsStandardChart {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (x : X) :
    ∃ (U : S.Opens) (_ : IsAffineOpen U) (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V)
      (h : V ≤ f ⁻¹ᵁ U) (d : ℕ), (f.appLE U V h).hom.IsStandardSmoothOfRelativeDimension d := by
  obtain ⟨U, hU, V, hV, hx, h, hstd⟩ := Smooth.exists_isStandardSmooth f x
  let a := f.appLE U V h
  letI : Algebra Γ(S, U) Γ(X, V) := a.hom.toAlgebra
  letI : Algebra.IsStandardSmooth Γ(S, U) Γ(X, V) := hstd
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := (show Algebra.IsStandardSmooth Γ(S, U) Γ(X, V) from hstd).out
  exact ⟨U, hU, V, hV, hx, h, P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

theorem finiteFibre : finiteFibreType.{u} := by
  intro X S f _ x
  obtain ⟨U, hU, V, hV, hx, h, d, hd⟩ := existsStandardChart f x
  obtain ⟨b⟩ := chartFibreBasis f hU hV h d hd x hx
  exact Module.Finite.of_basis b

theorem rankOfRelativeDimension : rankOfRelativeDimensionType.{u} := by
  intro X S f d _ x
  obtain ⟨U, hU, V, hV, hx, h, hd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f) x
  exact chartRank f hU hV h d hd x hx

set_option backward.isDefEq.respectTransparency false in
theorem rankOpenImmersion : rankOpenImmersionType.{u} := by
  intro Y X S j _ f _ y
  obtain ⟨U, hU, V, hV, hy, h, d, hd⟩ := existsStandardChart (j ≫ f) y
  let W := j ''ᵁ V
  have hW : IsAffineOpen W := j.isAffineOpen_iff_of_isOpenImmersion.mpr hV
  have hWy : j y ∈ W := ⟨y, hy, rfl⟩
  have hWle : W ≤ f ⁻¹ᵁ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact h hz
  have heq : f.appLE U W hWle ≫ (j.appIso V).hom = (j ≫ f).appLE U V h := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  have hhom : f.appLE U W hWle = (j ≫ f).appLE U V h ≫ (j.appIso V).inv := by
    rw [← heq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hd' : (f.appLE U W hWle).hom.IsStandardSmoothOfRelativeDimension d := by
    rw [hhom, CommRingCat.hom_comp]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).left _
      (j.appIso V).symm.commRingCatIsoToRingEquiv hd
  exact (chartRank (j ≫ f) hU hV h d hd y hy).trans
    (chartRank f hU hW hWle d hd' (j y) hWy).symm

theorem rankIso : rankIsoType.{u} := by
  intro Y X S e f g _ h y
  subst g
  exact rankOpenImmersion e.hom f y

private theorem rankLocusOpen {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (d : ℕ) :
    IsOpen {x | dimensionRank f x = d} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hU, V, hV, hxV, h, n, hn⟩ := existsStandardChart f x
  refine ⟨V, ?_, V.2, hxV⟩
  intro y hy
  exact (chartRank f hU hV h n hn y hy).trans ((chartRank f hU hV h n hn x hxV).symm.trans hx)

private theorem stratumCoe {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (d : ℕ) :
    (↑(dimensionStratum f d) : Set X) = {x | dimensionRank f x = d} :=
  (rankLocusOpen f d).interior_eq

private theorem smoothOfConstantRank {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (d : ℕ)
    (hr : ∀ x, dimensionRank f x = d) : SmoothOfRelativeDimension d f := by
  constructor
  intro x
  obtain ⟨U, hU, V, hV, hx, h, n, hn⟩ := existsStandardChart f x
  have hnd := (chartRank f hU hV h n hn x hx).symm.trans (hr x)
  exact ⟨U, hU, V, hV, hx, h, hnd ▸ hn⟩

theorem strata : strataType.{u} := by
  intro X S f _ d
  refine ⟨stratumCoe f d, ⟨?_, (dimensionStratum f d).2⟩, ?_⟩
  · rw [stratumCoe, ← isOpen_compl_iff]
    have hc : {x | dimensionRank f x = d}ᶜ = ⋃ (e : ℕ) (_ : e ≠ d),
        {x | dimensionRank f x = e} := by ext x; simp
    rw [hc]
    exact isOpen_iUnion fun e => isOpen_iUnion fun _ => rankLocusOpen f e
  · apply smoothOfConstantRank
    intro x
    have h : x.val ∈ (↑(dimensionStratum f d) : Set X) := x.2
    rw [stratumCoe] at h
    exact (rankOpenImmersion (dimensionStratum f d).ι f x).trans h

theorem strataCover : strataCoverType.{u} := by
  intro X S f _
  constructor
  · apply top_unique
    intro x _
    rw [Opens.mem_iSup]
    refine ⟨dimensionRank f x, ?_⟩
    change x ∈ (↑(dimensionStratum f (dimensionRank f x)) : Set X)
    rw [stratumCoe]
    rfl
  · intro a b hab
    rw [← Opens.coe_disjoint]
    rw [stratumCoe, stratumCoe]
    exact Set.disjoint_left.mpr fun x ha hb => hab (ha.symm.trans hb)

theorem finiteStrata : finiteStrataType.{u} := by
  intro X S _ f _
  classical
  have hc : Set.univ ⊆ ⋃ d : ℕ, (↑(dimensionStratum f d) : Set X) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨dimensionRank f x, by rw [stratumCoe]; rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun d : ℕ => (↑(dimensionStratum f d) : Set X)) (fun d => (dimensionStratum f d).2) hc
  apply t.finite_toSet.subset
  rintro d ⟨x, hx⟩
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  rcases Set.mem_iUnion.mp he with ⟨het, hxe⟩
  rw [stratumCoe] at hx hxe
  exact (hx.symm.trans hxe).symm ▸ het

open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

private theorem uniqueComponent {X : Scheme.{u}}
    (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    ∃ C ∈ irreducibleComponents X, ∀ D ∈ irreducibleComponents X, x ∈ D → D = C := by
  letI := h x
  have hr : IsIrreducible (Set.range (X.fromSpecStalk x)) :=
    by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.fromSpecStalk x).continuous.continuousOn
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hr
  refine ⟨C, hC, ?_⟩
  intro D hD hx
  let g := hD.1.genericPoint
  have hg := hD.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents D hD)
  have hgc : g ∈ C := hsub (by
    rw [Scheme.range_fromSpecStalk]
    exact hg.specializes hx)
  have hDC := (hg.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents C hC)).mp hgc
  exact hDC.antisymm (hD.2 hC.1 hDC)

private theorem disjointComponents {X : Scheme.{u}}
    (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) :
    (irreducibleComponents X).PairwiseDisjoint id := by
  intro C hC D hD hne
  refine Set.disjoint_left.mpr fun x hxC hxD => hne ?_
  obtain ⟨E, _, hE⟩ := uniqueComponent h x
  exact (hE C hC hxC).trans (hE D hD hxD).symm

private theorem componentOpen {X : Scheme.{u}} [NoetherianSpace X]
    (h : (irreducibleComponents X).PairwiseDisjoint id)
    {C : Set X} (hC : C ∈ irreducibleComponents X) : IsOpen C := by
  have he : C = (⋃₀ (irreducibleComponents X \ {C}))ᶜ := by
    ext x
    constructor
    · intro hx hx'
      obtain ⟨D, hD, hxD⟩ := Set.mem_sUnion.mp hx'
      have hne : D ≠ C := hD.2
      exact (Set.disjoint_left.mp (h hD.1 hC hne)) hxD hx
    · intro hx
      by_contra hxc
      have hne : irreducibleComponent x ≠ C := fun he => hxc (he ▸ mem_irreducibleComponent)
      exact hx (Set.mem_sUnion_of_mem mem_irreducibleComponent
        ⟨irreducibleComponent_mem_irreducibleComponents x, hne⟩)
  rw [he, Set.sUnion_eq_biUnion, isOpen_compl_iff]
  exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
    fun _ hD => isClosed_of_mem_irreducibleComponents _ hD.1

private theorem rankSpecializes {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    {x y : X} (h : x ⤳ y) : dimensionRank f x = dimensionRank f y :=
  h.mem_open (rankLocusOpen f (dimensionRank f y)) rfl

set_option backward.isDefEq.respectTransparency false in
private theorem closedPointDimension {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) (hxclosed : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = (dimensionRank f x : WithBot ℕ∞) := by
  obtain ⟨U, hU, V, hV, hx, h, d, hd⟩ := existsStandardChart f x
  have hr := chartRank f hU hV h d hd x hx
  have htop : U = ⊤ := by
    apply top_unique
    intro y _
    have he : y = f x := Subsingleton.elim _ _
    exact he ▸ h hx
  subst U
  let a : CommRingCat.of k ⟶ Γ(X, V) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V h
  letI : Algebra k Γ(X, V) := a.hom.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension d k Γ(X, V) := by
    change a.hom.IsStandardSmoothOfRelativeDimension d
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).right _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hd
  obtain ⟨ι, σ, hσ, hι, P, hP⟩ := hstd.out
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite σ
  let Q := P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm
  have hQ := (AdvCommAlg.Smooth.presentation_standard_smooth_iff_submersive Q.toPresentation).mpr
    ⟨Q, rfl⟩
  let p := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have hp : p.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed ⟨x, hx⟩ hxclosed
  haveI : p.IsPrime := hp.isPrime
  have hm := (AdvCommAlg.Smooth.standard_smooth_closed_point_regularity Q.toPresentation hQ p hp).2
  letI : Algebra Γ(X, V) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) p := hV.isLocalization_stalk ⟨x, hx⟩
  let e := IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x) (Localization.AtPrime p)
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hm, hr]
  have hdim : Q.toPresentation.dimension = d := by simpa [Q] using hP
  simpa only [Algebra.Presentation.dimension, Nat.card_fin] using
    congrArg (fun n : ℕ => (n : WithBot ℕ∞)) hdim

open SchemeFoundations.Specs.IntegralSchemeDimension in
private def residueAlgEquiv {k : Type u} [Field k] {Y X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (j : Y ⟶ X) [IsPreimmersion j] (y : Y) :
    letI := residueFieldAlgebra f (j y)
    letI := residueFieldAlgebra (j ≫ f) y
    X.residueField (j y) ≃ₐ[k] Y.residueField y := by
  letI := residueFieldAlgebra f (j y)
  letI := residueFieldAlgebra (j ≫ f) y
  let φ := j.residueFieldMap y
  have hs : Function.Surjective φ := by
    have he := Scheme.residue_residueFieldMap j y
    have ht : Function.Surjective (j.stalkMap y ≫ Y.residue y) :=
      (IsLocalRing.residue_surjective (R := Y.presheaf.stalk y)).comp (j.stalkMap_surjective y)
    rw [← he] at ht
    intro t
    obtain ⟨r, hr⟩ := ht t
    exact ⟨X.residue (j y) r, hr⟩
  refine { RingEquiv.ofBijective φ.hom ⟨RingHom.injective φ.hom, hs⟩ with commutes' := ?_ }
  intro t
  have hc : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (j y) ≫ φ =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (j ≫ f).appTop ≫ Y.Γevaluation y := by
    dsimp only [φ]
    rw [Scheme.Γevaluation_naturality, Scheme.Hom.comp_appTop]
    simp only [Category.assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) t

private theorem dimensionAtIntegral {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] (x : X) :
    dimensionAtValue X x = topologicalKrullDim X := by
  unfold dimensionAtValue
  refine le_antisymm ?_ (le_iInf fun U => ?_)
  · exact (iInf_le _ ⟨⊤, trivial⟩).trans
      (topologicalKrullDim_subspace_le X (↑(⊤ : X.Opens) : Set X))
  · letI : Nonempty U.1 := ⟨⟨x, U.2⟩⟩
    exact (SchemeFoundations.IntegralSchemeDimension.open_dimension k X f U.1).ge

open SchemeFoundations.Specs.IntegralSchemeDimension in
private theorem closedPointTrdeg {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    letI := residueFieldAlgebra f x
    Algebra.trdeg k (X.residueField x) = 0 := by
  letI := residueFieldAlgebra f x
  have hb := (FiniteTypeClosedPoints.closed_iff_residue_scalar_bijective k X f
    inferInstance x).mp hx
  have h : Function.Surjective (algebraMap k (X.residueField x)) := by
    simpa only [RingHom.algebraMap_toAlgebra, FiniteTypeClosedPoints.residueScalarMap,
      Specs.SchemeFoundations.FiniteTypeClosedPoints.residueScalarMap,
      ← Scheme.Hom.residueFieldIsoOfField_inv_residueFieldMap] using hb.surjective
  letI : Algebra.IsAlgebraic k (X.residueField x) :=
    ⟨fun v => by obtain ⟨t, rfl⟩ := h v; exact isAlgebraic_algebraMap t⟩
  exact trdeg_eq_zero

theorem integralComponents : integralComponentsType.{u} := by
  intro k _ _ X f _ _ _
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have hdom (x : X) : IsDomain (X.presheaf.stalk x) := by
    letI := regularStalks_of_smooth f x
    exact AdvCommAlg.Normality.regularLocal_isDomain _
  letI (x : X) : IsDomain (X.presheaf.stalk x) := hdom x
  letI : IsReduced X := isReduced_of_isReduced_stalk X
  have hd := disjointComponents hdom
  refine ⟨hd, fun C hC => ?_⟩
  let U : X.Opens := ⟨C, componentOpen hd hC⟩
  letI : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hC.1
  letI : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  refine ⟨U, rfl, ⟨isClosed_of_mem_irreducibleComponents C hC, U.2⟩, inferInstance, ?_⟩
  let g := U.ι ≫ f
  letI : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set X))
  letI : QuasiCompact g := inferInstance
  obtain ⟨y, _, hy⟩ := FiniteTypeClosedPoints.locally_closed_meets_closed_points
    k U.toScheme g inferInstance Set.univ (isOpen_univ.isLocallyClosed) Set.univ_nonempty
  obtain ⟨d, n, r, hdim, hheight, htrdeg, heq⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k U.toScheme g y
  have hzero := closedPointTrdeg g y hy
  rw [hzero] at htrdeg
  have hr : r = 0 := by exact_mod_cast htrdeg.symm
  have hn : n = dimensionRank g y := by
    have hh := hheight.symm.trans (closedPointDimension g y hy)
    exact_mod_cast hh
  have hgy := rankOpenImmersion U.ι f y
  have hyC : U.ι y ∈ C := y.2
  have hgeneric := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  intro x hx
  have he : dimensionRank f (U.ι y) = dimensionRank f x :=
    (rankSpecializes f (hgeneric.specializes hyC)).symm.trans
      (rankSpecializes f (hgeneric.specializes hx))
  have hdy : d = dimensionRank g y := by simpa [hr, hn] using heq.symm
  have hdn := hdy.trans (hgy.trans he)
  exact hdim.trans (congrArg (fun a : ℕ => (a : WithBot ℕ∞)) hdn)

theorem neighbourhoodDimension : neighbourhoodDimensionType.{u} := by
  intro k _ _ X f _ _ _ x
  obtain ⟨U, he, _, hU, hdim⟩ :=
    (integralComponents f).2 _ (irreducibleComponent_mem_irreducibleComponents x)
  letI := hU
  have hx : x ∈ U := by
    change x ∈ (↑U : Set X)
    rw [he]
    exact mem_irreducibleComponent
  let y : U := ⟨x, hx⟩
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  letI : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set X))
  exact (SchemeFoundations.DimensionAtPointComponents.dimensionAtOpenImmersion U.ι y).symm.trans
    ((dimensionAtIntegral (U.ι ≫ f) y).trans (hdim x mem_irreducibleComponent))

set_option backward.isDefEq.respectTransparency false in
open SchemeFoundations.Specs.IntegralSchemeDimension in
private theorem heightFormula {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] [IsSeparated f] [QuasiCompact f] (x : X) :
    letI := residueFieldAlgebra f x
    ∃ h r : ℕ, ringKrullDim (X.presheaf.stalk x) = (h : WithBot ℕ∞) ∧
      Algebra.trdeg k (X.residueField x) = (r : Cardinal) ∧ h + r = dimensionRank f x := by
  obtain ⟨U, he, _, hU, hdim⟩ :=
    (integralComponents f).2 _ (irreducibleComponent_mem_irreducibleComponents x)
  letI := hU
  have hx : x ∈ U := by
    change x ∈ (↑U : Set X)
    rw [he]
    exact mem_irreducibleComponent
  let y : U := ⟨x, hx⟩
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  letI : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set X))
  obtain ⟨d, h, r, hd, hh, hr, hsum⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k U.toScheme (U.ι ≫ f) y
  have hn : d = dimensionRank f x := by
    have h := hd.symm.trans (hdim x mem_irreducibleComponent)
    exact_mod_cast h
  letI := residueFieldAlgebra f (U.ι y)
  letI := residueFieldAlgebra (U.ι ≫ f) y
  let e := (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv
  exact ⟨h, r, (ringKrullDim_eq_of_ringEquiv e).trans hh,
    (residueAlgEquiv f U.ι y).trdeg_eq.trans hr, hsum.trans hn⟩

open SchemeFoundations.Specs.IntegralSchemeDimension in
private theorem sameHeightDifference {k : Type u} [Field k] [IsAlgClosed k]
    {Z X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) [IsClosedImmersion i]
    [Smooth f] [IsSeparated f] [QuasiCompact f] [Smooth (i ≫ f)] (c : ℕ) (z : Z) :
    dimensionRank f (i z) = dimensionRank (i ≫ f) z + c ↔
      ringKrullDim (X.presheaf.stalk (i z)) = ringKrullDim (Z.presheaf.stalk z) + (c : WithBot ℕ∞) := by
  obtain ⟨hX, rX, hXheight, hXtr, hXsum⟩ := heightFormula f (i z)
  obtain ⟨hZ, rZ, hZheight, hZtr, hZsum⟩ := heightFormula (i ≫ f) z
  letI := residueFieldAlgebra f (i z)
  letI := residueFieldAlgebra (i ≫ f) z
  have hcast := hXtr.symm.trans ((residueAlgEquiv f i z).trdeg_eq.trans hZtr)
  have hr : rX = rZ := by exact_mod_cast hcast
  rw [hXheight, hZheight, ← Nat.cast_add]
  have hnat : (hX : WithBot ℕ∞) = ((hZ + c : ℕ) : WithBot ℕ∞) ↔ hX = hZ + c := by
    exact_mod_cast Iff.rfl
  rw [hnat]
  omega

set_option backward.isDefEq.respectTransparency false in
private theorem genericHeightZero {X : Scheme.{u}} [IsReduced X]
    {C : Set X} (hC : C ∈ irreducibleComponents X) {x : X} (hx : IsGenericPoint x C) :
    ringKrullDim (X.presheaf.stalk x) = 0 := by
  have hf := isField_stalk_of_closure_mem_irreducibleComponents X x (hx.def.symm ▸ hC)
  letI := hf.toField
  exact ringKrullDim_eq_zero_of_field _

theorem codimension : codimensionType.{u} := by
  intro k _ _ Z X f i _ _ _ _ _ c
  letI : IsReduced Z := by
    letI (x : Z) : IsDomain (Z.presheaf.stalk x) := by
      letI := regularStalks_of_smooth (i ≫ f) x
      exact AdvCommAlg.Normality.regularLocal_isDomain _
    exact isReduced_of_isReduced_stalk Z
  have pointwise (z : Z) := sameHeightDifference f i c z
  have generic (C : irreducibleComponents Z) (z : Z) (hz : IsGenericPoint z (C : Set Z)) :
      @Order.coheight X (specializationOrder X).toPreorder (i z) = (c : ℕ∞) ↔
        dimensionRank f (i z) = dimensionRank (i ≫ f) z + c := by
    rw [pointwise, genericHeightZero C.2 hz, zero_add, ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_eq_coe.symm
  refine ⟨⟨?_, ?_⟩, ⟨fun h z => (pointwise z).mp (h z), fun h z => (pointwise z).mpr (h z)⟩⟩
  · intro h z
    let C : irreducibleComponents Z :=
      ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
    let y := C.2.1.genericPoint
    have hy := C.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ C.2)
    have hyz : y ⤳ z := hy.specializes mem_irreducibleComponent
    have hrank := (generic C y hy).mp (h C y hy)
    exact (rankSpecializes f (hyz.map i.continuous)).symm.trans
      (hrank.trans (congrArg (· + c) (rankSpecializes (i ≫ f) hyz)))
  · intro h C z hz
    exact (generic C z hz).mpr (h z)

theorem centerOnStratum : centerOnStratumType.{u} := by
  intro k _ _ Z X f i _ _ _ _ _ c d hc
  let W := i ⁻¹ᵁ dimensionStratum f d
  have hsum (z : W) : d = dimensionRank (i ≫ f) z.val + c := by
    have hz : i z.val ∈ (↑(dimensionStratum f d) : Set X) := z.2
    rw [stratumCoe] at hz
    exact (show dimensionRank f (i z.val) = d from hz).symm.trans
      ((codimension f i c).1.mp hc z.val)
  refine ⟨smoothOfConstantRank _ _ ?_, fun ⟨z⟩ => ?_⟩
  · intro z
    have he := rankOpenImmersion W.ι (i ≫ f) z
    change dimensionRank (W.ι ≫ i ≫ f) z = dimensionRank (i ≫ f) z.val at he
    have hs := hsum z
    exact he.trans (by omega)
  · have h := hsum z
    omega

end

end SchemeFoundations.SmoothDimensionStrata
