import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothEmbeddingAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatGeometricallyRegularFibers
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.BigOperators.Associated
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularParameters
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalStructure
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.RegularSequence.AssociatedGraded
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalAmbientCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalAffineSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TopExteriorPullback
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.SmoothEmbeddingAdjunction

universe u

namespace SchemeFoundations.SmoothEmbeddingAdjunction

set_option linter.style.haveILetI false

open private independent_generators_of_regular_local_surjection regularStalks_of_smooth
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

/-- Independent classes in the cotangent space of a regular local ring
are represented by the first elements of a regular system of parameters. -/
private theorem regular_of_independent_cotangent
    (R : Type u) [CommRing R] [IsRegularLocalRing R] {c : ℕ}
    (f : Fin c → IsLocalRing.maximalIdeal R)
    (hf : LinearIndependent (IsLocalRing.ResidueField R)
      (fun j ↦ (IsLocalRing.maximalIdeal R).toCotangent (f j))) :
    RingTheory.Sequence.IsRegular R (List.ofFn (fun j ↦ (f j : R))) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let K := IsLocalRing.ResidueField R
  let q := m.toCotangent
  let b := Module.Basis.sumExtend hf
  let J := Module.Basis.sumExtendIndex hf
  let : Fintype (Fin c ⊕ J) := FiniteDimensional.fintypeBasisIndex b
  let : Finite J := Finite.of_injective (Sum.inr : J → Fin c ⊕ J) Sum.inr_injective
  let : Fintype J := Fintype.ofFinite J
  let e := Fintype.equivFin J
  choose g hg using fun j : J ↦ m.toCotangent_surjective (b (Sum.inr j))
  have hb (j : Fin c) : q (f j) = b (Sum.inl j) := by
    simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply,
      Module.Basis.extend_apply_self]
    rfl
  let xs := List.ofFn (fun j ↦ (f j : R))
  let ys := List.ofFn (fun j ↦ (g (e.symm j) : R))
  let z : Fin c ⊕ J → m := Sum.elim f g
  have hz (j) : q (z j) = b j := by
    cases j with
    | inl j => exact hb j
    | inr j => exact hg j
  have hspan : Submodule.span R (Set.range z) = ⊤ := by
    apply IsLocalRing.CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp, show q ∘ z = b from funext hz]
    exact b.span_eq
  have hgen : Ideal.ofList (xs ++ ys) = m := by
    have he : {r | r ∈ xs ++ ys} = ((↑) : m → R) '' Set.range z := by
      ext r
      simp only [Set.mem_ofPred_eq, List.mem_append, xs, ys, List.mem_ofFn, Set.mem_image,
        Set.mem_range, exists_exists_eq_and]
      constructor
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨Sum.inl j, rfl⟩
        · exact ⟨Sum.inr (e.symm j), rfl⟩
      · rintro ⟨j | j, rfl⟩
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr ⟨e j, by simp [z]⟩
    change Submodule.span R {r | r ∈ xs ++ ys} = m
    rw [he]
    change Submodule.span R (m.subtype '' Set.range z) = m
    rw [← Submodule.map_span, hspan, Submodule.map_top, Submodule.range_subtype]
  have hlen : (xs ++ ys).length = m.spanFinrank := by
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      Module.finrank_eq_card_basis b]
    simp only [xs, ys, List.length_append, List.length_ofFn]
    change c + Fintype.card J = Fintype.card (Fin c ⊕ J)
    let e' := (Equiv.sumCongr (Equiv.refl (Fin c)) e).trans finSumFinEquiv
    simpa only [Fintype.card_fin] using (Fintype.card_congr e').symm
  have hreg := AdvCommAlg.CohenMacaulay.regular_generatingList R m.spanFinrank
    (xs ++ ys) IsRegularLocalRing.spanFinrank_maximalIdeal.symm hlen hgen
  refine ⟨(RingTheory.Sequence.isWeaklyRegular_append_iff (M := R) xs ys).mp
    hreg.toIsWeaklyRegular |>.1, ?_⟩
  change (⊤ : Ideal R) ≠ Ideal.ofList xs * ⊤
  rw [Ideal.mul_top]
  have hle : Ideal.ofList xs ≤ m := by rw [← hgen, Ideal.ofList_append]; exact le_sup_left
  intro he
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (he.le.trans hle))

/-- A surjection between regular local rings has kernel generated by a regular
sequence whose length is the difference of their dimensions. -/
theorem regular_generators_of_local_surjection
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [IsRegularLocalRing A] [IsRegularLocalRing B]
    (hs : Function.Surjective (algebraMap A B)) :
    ∃ fs : List A, Ideal.ofList fs = RingHom.ker (algebraMap A B) ∧
      RingTheory.Sequence.IsRegular A fs ∧
      ringKrullDim B + (fs.length : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨c, f, hspan, hm, hlin⟩ := independent_generators_of_regular_local_surjection A B hs
  let fs := List.ofFn (fun j ↦ (f j : A))
  have hfs : Ideal.ofList fs = RingHom.ker (algebraMap A B) := by
    rw [← hspan]
    change Ideal.span {r | r ∈ fs} = Ideal.span _
    congr 1
    ext r
    exact List.mem_ofFn
  have hreg : RingTheory.Sequence.IsRegular A fs :=
    regular_of_independent_cotangent A (fun j ↦ ⟨f j, hm (f j).2⟩) hlin
  let e := RingHom.quotientKerEquivOfSurjective hs
  refine ⟨fs, hfs, hreg, ?_⟩
  have he : ringKrullDim (A ⧸ Ideal.ofList fs) = ringKrullDim B := by
    rw [hfs]
    exact RingEquiv.ringKrullDim e
  rw [← he]
  exact ringKrullDim_add_length_eq_ringKrullDim_of_isRegular fs hreg

/-- On a smooth affine quotient the canonical conormal map is split injective,
and its cokernel is the relative differential module of the quotient. -/
theorem conormal_exact_of_formallySmooth
    (k A B : Type u) [CommRing k] [CommRing A] [CommRing B] [Algebra k A]
    [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k B]
    (h : Function.Surjective (algebraMap A B)) :
    Function.Injective (KaehlerDifferential.kerCotangentToTensor k A B) ∧
      Function.Exact (KaehlerDifferential.kerCotangentToTensor k A B)
        (KaehlerDifferential.mapBaseChange k A B) ∧
      Function.Surjective (KaehlerDifferential.mapBaseChange k A B) := by
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) (P := A) (A := B) h).mp
    (inferInstance : Algebra.FormallySmooth k B)
  refine ⟨?_, KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange k A B h,
    KaehlerDifferential.mapBaseChange_surjective k A B h⟩
  exact Function.LeftInverse.injective (fun x ↦
    congrArg (fun m : _ →ₗ[A] _ ↦ m x) hl)

/-- The structural map of projective space is smooth. -/
theorem projective_smooth (k : Type u) [Field k] (n : ℕ) :
    Smooth (projective k n).hom := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts
    (Spec (CommRingCat.of k)) n
  letI : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth.{u}) C.opens C.cover]
  intro j
  obtain ⟨e, he, _⟩ := C.affineCoordinates j
  rw [← C.over j, ← he, ← Category.assoc]
  infer_instance

private noncomputable abbrev charts (k : Type u) [Field k] (n : ℕ) :
    Specs.SchemeFoundations.RelativeProjectiveSpace.StandardCharts (Spec (CommRingCat.of k)) n :=
  Classical.choice (SchemeFoundations.RelativeProjectiveSpace.standardCharts _ n)

private noncomputable def chartSpecIso (k : Type u) [Field k] (n : ℕ) (j : Fin (n + 1)) :
    ((charts k n).opens j).toScheme ≅
      Spec (CommRingCat.of (MvPolynomial
        (ULift.{u} (Specs.SchemeFoundations.RelativeProjectiveSpace.CoordinateIndices j)) k)) :=
  (charts k n).affineIso j ≪≫
    Classical.choose ((charts k n).affineCoordinates j) ≪≫ AffineSpace.SpecIso _ _

private theorem chartDimension (k : Type u) [Field k] (n : ℕ) (j : Fin (n + 1)) :
    topologicalKrullDim ((charts k n).opens j) = (n : WithBot ℕ∞) := by
  rw [IsHomeomorph.topologicalKrullDim_eq _ (chartSpecIso k n j).hom.homeomorph.isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial
    (ULift.{u} (Specs.SchemeFoundations.RelativeProjectiveSpace.CoordinateIndices j)) k)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have hc : Nat.card (ULift.{u}
      (Specs.SchemeFoundations.RelativeProjectiveSpace.CoordinateIndices j)) = n := by
    rw [Nat.card_congr Equiv.ulift,
      ← Nat.card_congr (SchemeFoundations.RelativeProjectiveSpace.coordinateIndicesEquiv j)]
    simp
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, hc,
    zero_add]

private theorem compact_projective (k : Type u) [Field k] (n : ℕ) :
    CompactSpace (projective k n).left := by
  refine ⟨?_⟩
  have hc (j : Fin (n + 1)) : IsCompact ((charts k n).opens j : Set (projective k n).left) := by
    letI : CompactSpace ((charts k n).opens j).toScheme :=
      (chartSpecIso k n j).hom.homeomorph.symm.compactSpace
    rw [← ((charts k n).opens j).range_ι]
    exact isCompact_range ((charts k n).opens j).ι.continuous
  have h := isCompact_iUnion hc
  rwa [← Opens.coe_iSup, (charts k n).cover, Opens.coe_top] at h

private theorem component_eq_of_mem_of_domain_stalks {X : Scheme.{u}}
    [∀ x : X, IsDomain (X.presheaf.stalk x)] {T W : Set X}
    (hT : T ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X)
    {x : X} (hxT : x ∈ T) (hxW : x ∈ W) : T = W := by
  let A := X.presheaf.stalk x
  let V := Set.range (X.fromSpecStalk x)
  have hV : IsIrreducible (closure V) :=
    ((IrreducibleSpace.isIrreducible_univ (Spec A)).image (X.fromSpecStalk x)
      (X.fromSpecStalk x).continuous.continuousOn |>.closure |> (by
        simpa only [Set.image_univ] using ·))
  have hle (C : Set X) (hC : C ∈ irreducibleComponents X) (hxC : x ∈ C) :
      C ⊆ closure V := by
    let g := hC.1.genericPoint
    have hg : IsGenericPoint g C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
    have hgv : g ∈ V := by
      change g ∈ Set.range (X.fromSpecStalk x)
      rw [X.range_fromSpecStalk]
      exact hg.specializes hxC
    rw [← hg.def]
    exact closure_mono (Set.singleton_subset_iff.mpr hgv)
  exact (Set.Subset.antisymm (hle T hT hxT) (hT.2 hV (hle T hT hxT))).trans
    (Set.Subset.antisymm (hle W hW hxW) (hW.2 hV (hle W hW hxW))).symm

private theorem component_open_of_domain_stalks {X : Scheme.{u}} [IsNoetherian X]
    [∀ x : X, IsDomain (X.presheaf.stalk x)] {T : Set X}
    (hT : T ∈ irreducibleComponents X) : IsOpen T := by
  classical
  have h : T = (⋃₀ (irreducibleComponents X \ {T}))ᶜ := by
    ext x
    constructor
    · intro hx hx'
      obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hx'
      exact hW.2 (Set.mem_singleton_iff.mpr (component_eq_of_mem_of_domain_stalks
        hW.1 hT hxW hx))
    · intro hx
      by_contra hxT
      apply hx
      exact Set.mem_sUnion.mpr ⟨irreducibleComponent x,
        ⟨irreducibleComponent_mem_irreducibleComponents x, by
          intro he
          exact hxT ((Set.mem_singleton_iff.mp he) ▸ mem_irreducibleComponent (x := x))⟩,
        mem_irreducibleComponent⟩
  rw [h, isOpen_compl_iff, Set.sUnion_eq_biUnion]
  exact (finite_irreducibleComponents_of_isNoetherian (X := X)).sdiff.isClosed_biUnion
    (fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1)

open SchemeFoundations.Specs.IntegralSchemeDimension in
private theorem residue_trdeg_eq_of_surjective_stalkMap
    {k : Type u} [Field k] {X Y : Scheme.{u}} (i : X ⟶ Y)
    (p : Y ⟶ Spec (CommRingCat.of k)) (x : X) (hi : Function.Surjective (i.stalkMap x)) :
    letI := residueFieldAlgebra p (i x)
    letI := residueFieldAlgebra (i ≫ p) x
    Algebra.trdeg k (Y.residueField (i x)) = Algebra.trdeg k (X.residueField x) := by
  letI := residueFieldAlgebra p (i x)
  letI := residueFieldAlgebra (i ≫ p) x
  have hs : Function.Surjective (i.residueFieldMap x) := by
    have ht : Function.Surjective (X.residue x) := Ideal.Quotient.mk_surjective
    have h' : Function.Surjective (i.stalkMap x ≫ X.residue x) := ht.comp hi
    rw [← Scheme.residue_residueFieldMap] at h'
    intro b
    obtain ⟨a, ha⟩ := h' b
    exact ⟨Y.residue (i x) a, ha⟩
  let e := RingEquiv.ofBijective (i.residueFieldMap x).hom ⟨RingHom.injective _, hs⟩
  let e' : Y.residueField (i x) ≃ₐ[k] X.residueField x := AlgEquiv.ofRingEquiv (f := e)
    (fun a ↦ by
      change i.residueFieldMap x
        (Y.Γevaluation (i x) (p.appTop ((Scheme.ΓSpecIso (.of k)).inv a))) =
        X.Γevaluation x ((i ≫ p).appTop ((Scheme.ΓSpecIso (.of k)).inv a))
      rw [Scheme.Γevaluation_naturality_apply i, Scheme.Hom.comp_appTop]
      rfl)
  exact e'.trdeg_eq

open SchemeFoundations.Specs.IntegralSchemeDimension in
private theorem dimensions_from_integral_open {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.Opens)
    [IsIntegral U.toScheme] [CompactSpace U.toScheme] (x : U.toScheme)
    {d : ℕ} (hU : topologicalKrullDim U = (d : WithBot ℕ∞)) :
    letI := residueFieldAlgebra p (U.ι x)
    ∃ h r : ℕ, ringKrullDim (X.presheaf.stalk (U.ι x)) = (h : WithBot ℕ∞) ∧
      Algebra.trdeg k (X.residueField (U.ι x)) = (r : Cardinal) ∧ h + r = d := by
  let g := U.ι ≫ p
  letI : QuasiCompact g := quasiCompact_of_compactSpace g
  obtain ⟨d', h, r, hd, hh, hr, hadd⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k U.toScheme g x
  have hdd : d' = d := by exact_mod_cast hd.symm.trans hU
  letI : IsIso (U.ι.stalkMap x) := inferInstanceAs (IsIso ((show U.toScheme ⟶ X from U.ι).stalkMap x))
  have he := residue_trdeg_eq_of_surjective_stalkMap U.ι p x
    (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap x)).2
  have hs := (asIso (U.ι.stalkMap x)).commRingCatIsoToRingEquiv.ringKrullDim
  exact ⟨h, r, hs.trans hh, he.trans hr, hadd.trans hdd⟩

open SchemeFoundations.Specs.IntegralSchemeDimension in
private theorem dimensions_of_pure_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    [CompactSpace X] (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    {d : ℕ} (hp : PureDimension X d) (x : X) :
    letI := residueFieldAlgebra p x
    ∃ h r : ℕ, ringKrullDim (X.presheaf.stalk x) = (h : WithBot ℕ∞) ∧
      Algebra.trdeg k (X.residueField x) = (r : Cardinal) ∧ h + r = d := by
  letI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  letI (z : X) : IsDomain (X.presheaf.stalk z) := by
    letI := regularStalks_of_smooth p z
    exact AdvCommAlg.Normality.regularLocal_isDomain _
  letI : IsReduced X := isReduced_of_isReduced_stalk X
  let T := irreducibleComponent x
  have hT := irreducibleComponent_mem_irreducibleComponents x
  let U : X.Opens := ⟨T, component_open_of_domain_stalks hT⟩
  letI : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hT.1
  letI : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  letI : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp
    (isClosed_of_mem_irreducibleComponents T hT).isCompact
  exact dimensions_from_integral_open p U ⟨x, mem_irreducibleComponent⟩ (hp T hT)

open SchemeFoundations.Specs.IntegralSchemeDimension in
private theorem dimensions_of_projective (k : Type u) [Field k] (n : ℕ)
    (x : (projective k n).left) :
    letI := residueFieldAlgebra (projective k n).hom x
    ∃ h r : ℕ, ringKrullDim ((projective k n).left.presheaf.stalk x) = (h : WithBot ℕ∞) ∧
      Algebra.trdeg k ((projective k n).left.residueField x) = (r : Cardinal) ∧ h + r = n := by
  letI := projective_smooth k n
  have hx : x ∈ ⨆ j, (charts k n).opens j := by simp [(charts k n).cover]
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  let U := (charts k n).opens j
  let e := chartSpecIso k n j
  letI : Nonempty U.toScheme := ⟨⟨x, hj⟩⟩
  letI : CompactSpace U.toScheme := e.hom.homeomorph.symm.compactSpace
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion e.hom
  exact dimensions_from_integral_open (projective k n).hom U ⟨x, hj⟩ (chartDimension k n j)

/-- The kernel on each stalk of a smooth projective embedding has a regular
generating sequence of the predicted codimension. -/
theorem stalk_regular_generators (k : Type u) [Field k] (n d : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)] (hp : PureDimension Z d) (z : Z) :
    d ≤ n ∧ ∃ fs : List ((projective k n).left.presheaf.stalk (i z)),
      fs.length = n - d ∧ Ideal.ofList fs = RingHom.ker (i.stalkMap z).hom ∧
      RingTheory.Sequence.IsRegular ((projective k n).left.presheaf.stalk (i z)) fs := by
  let P := (projective k n).left
  let p := (projective k n).hom
  letI : CompactSpace P := compact_projective k n
  letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace i
  letI : Smooth p := projective_smooth k n
  let A := P.presheaf.stalk (i z)
  let B := Z.presheaf.stalk z
  letI : IsRegularLocalRing A := regularStalks_of_smooth p (i z)
  letI : IsRegularLocalRing B := regularStalks_of_smooth (i ≫ p) z
  letI : Algebra A B := (i.stalkMap z).hom.toAlgebra
  obtain ⟨a, ra, ha, hra, hna⟩ := dimensions_of_projective k n (i z)
  obtain ⟨b, rb, hb, hrb, hdb⟩ := dimensions_of_pure_smooth (i ≫ p) hp z
  have hres := residue_trdeg_eq_of_surjective_stalkMap i p z (i.stalkMap_surjective z)
  have hr : ra = rb := by exact_mod_cast hra.symm.trans (hres.trans hrb)
  obtain ⟨fs, hfs, hreg, hdim⟩ :=
    regular_generators_of_local_surjection A B (i.stalkMap_surjective z)
  change ringKrullDim (Z.presheaf.stalk z) + (fs.length : WithBot ℕ∞) =
    ringKrullDim (P.presheaf.stalk (i z)) at hdim
  rw [ha, hb, ← Nat.cast_add] at hdim
  have hlen : b + fs.length = a := by exact_mod_cast hdim
  exact ⟨by omega, fs, by omega, hfs, hreg⟩

section Localization

open scoped BigOperators

variable {A : Type u} [CommRing A]

/-- If a finite ideal is contained in another ideal after localization, one
denominator clears the inclusion. -/
private theorem clear_ideal_inclusion {B : Type v} [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] {I J : Ideal A} (hI : I.FG)
    (h : I.map (algebraMap A B) ≤ J.map (algebraMap A B)) :
    ∃ s : M, ∀ a ∈ I, (s : A) * a ∈ J := by
  classical
  obtain ⟨F, hF⟩ := hI
  have hz (x : F) : ∃ s : M, (s : A) * (x : A) ∈ J := by
    obtain ⟨s, hs, hmem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M B J x).mp
      (h (Ideal.mem_map_of_mem _ (by rw [← hF]; exact Ideal.subset_span x.2)))
    exact ⟨⟨s, hs⟩, hmem⟩
  choose s hs using hz
  let t := ∏ x : F, s x
  refine ⟨t, fun a ha ↦ ?_⟩
  rw [← hF] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    let x : F := ⟨a, ha⟩
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ x)
    have he : (t : A) = (s x : A) * (b : A) := congrArg Subtype.val hb
    rw [he, mul_comm (s x : A), mul_assoc]
    exact J.mul_mem_left _ (hs x)
  | zero => simp
  | add a b _ _ ha hb =>
    rw [mul_add]
    exact J.add_mem ha hb
  | smul r a _ ha =>
    change (t : A) * (r * a) ∈ J
    rw [mul_left_comm]
    exact J.mul_mem_left r ha

private theorem smulRegular_away_of_multiple_clear {I : Ideal A} {x t s : A}
    {B : Type v} [CommRing B] [Algebra A B] [IsLocalization.Away t B]
    (hs : s ∣ t) (h : ∀ a : A, x * a ∈ I → s * a ∈ I) :
    IsSMulRegular (B ⧸ (I.map (algebraMap A B) : Submodule B B)) (algebraMap A B x) := by
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro z hz
  obtain ⟨y, b, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers t) z
  change algebraMap A B x * IsLocalization.mk' B y b ∈ I.map (algebraMap A B) at hz
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_map_algebraMap_iff] at hz
  obtain ⟨w, hw, hwy⟩ := hz
  rw [IsLocalization.mk'_mem_map_algebraMap_iff]
  obtain ⟨r, hr⟩ := hs
  refine ⟨t * w, (Submonoid.powers t).mul_mem (Submonoid.mem_powers _) hw, ?_⟩
  have hh : x * (w * y) ∈ I := by simpa only [mul_left_comm x w, ← mul_assoc] using hwy
  have hh' := I.mul_mem_left r (h (w * y) hh)
  simpa only [hr, mul_assoc, mul_left_comm r s] using hh'

private theorem clear_regular_element [IsNoetherianRing A] {B : Type v} [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (I : Ideal A) (x : A)
    (h : IsSMulRegular (B ⧸ (I.map (algebraMap A B) : Submodule B B)) (algebraMap A B x)) :
    ∃ s : M, ∀ a : A, x * a ∈ I → (s : A) * a ∈ I := by
  let J : Ideal A := Submodule.comap (LinearMap.lsmul A A x) (I : Submodule A A)
  have hj : J.map (algebraMap A B) ≤ I.map (algebraMap A B) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    apply mem_of_isSMulRegular_quotient_of_smul_mem h
    change algebraMap A B x * algebraMap A B a ∈ I.map (algebraMap A B)
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ ha
  exact clear_ideal_inclusion M J.fg_of_isNoetherianRing hj

/-- Regularity and generation at a prime spread to one principal localization. -/
theorem regular_list_spreads [IsNoetherianRing A] {p J : Ideal A} [p.IsPrime] (hJ : J ≤ p)
    {B : Type v} [CommRing B] [Algebra A B] [IsLocalization.AtPrime B p]
    (fs : List A) (hg : Ideal.ofList fs ≤ J)
    (he : Ideal.ofList (fs.map (algebraMap A B)) = J.map (algebraMap A B))
    (hr : RingTheory.Sequence.IsRegular B (fs.map (algebraMap A B))) :
    ∃ t : p.primeCompl, ∀ (C : Type v) [CommRing C] [Algebra A C] [IsLocalization.Away (t : A) C],
      let gs := fs.map (algebraMap A C)
      Ideal.ofList gs = J.map (algebraMap A C) ∧
        RingTheory.Sequence.IsRegular C gs := by
  classical
  obtain ⟨s₀, hs₀⟩ := clear_ideal_inclusion p.primeCompl J.fg_of_isNoetherianRing
    (show J.map (algebraMap A B) ≤ (Ideal.ofList fs).map (algebraMap A B) by rw [Ideal.map_ofList, he])
  have hstep (j : Fin fs.length) :
      ∃ s : p.primeCompl, ∀ a : A, fs[j] * a ∈ Ideal.ofList (fs.take j) →
        (s : A) * a ∈ Ideal.ofList (fs.take j) := by
    apply clear_regular_element (B := B) p.primeCompl
    have h := (RingTheory.Sequence.isWeaklyRegular_iff (M := B) _).mp hr.toIsWeaklyRegular
      j (by simp)
    rw [← List.map_take, ← Ideal.map_ofList, List.getElem_map] at h
    have hm (I : Ideal B) : I • (⊤ : Submodule B B) = I :=
      show I * ⊤ = I from Ideal.mul_top I
    rwa [hm] at h
  choose s hs using hstep
  let t := s₀ * ∏ j, s j
  have hdiv (j : Fin fs.length) : (s j : A) ∣ (t : A) := by
    obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ j)
    have hprod : t = s j * (s₀ * u) := by
      change s₀ * (∏ j, s j) = _
      rw [hu]
      ac_rfl
    exact ⟨(s₀ * u : p.primeCompl), congrArg Subtype.val hprod⟩
  refine ⟨t, ?_⟩
  intro C _ _ _
  have hgen : Ideal.ofList (fs.map (algebraMap A C)) = J.map (algebraMap A C) := by
    rw [← Ideal.map_ofList]
    refine le_antisymm (Ideal.map_mono hg) ?_
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (t : A)) C _ _).mpr
    have hm : (t : A) * a = (↑(∏ j, s j) : A) * ((s₀ : A) * a) := by
      change (↑s₀ * ↑(∏ j, s j) : A) * a = _
      ac_rfl
    exact ⟨t, Submonoid.mem_powers _, hm.symm ▸ (Ideal.ofList fs).mul_mem_left _ (hs₀ a ha)⟩
  refine ⟨hgen, ⟨?_, ?_⟩⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_iff]
    intro j hj
    have hj' : j < fs.length := by simpa using hj
    have h := smulRegular_away_of_multiple_clear (B := C) (hdiv ⟨j, hj'⟩) (hs ⟨j, hj'⟩)
    rw [← List.map_take, ← Ideal.map_ofList, List.getElem_map]
    have hm (I : Ideal C) : I • (⊤ : Submodule C C) = I :=
      show I * ⊤ = I from Ideal.mul_top I
    rw [hm]
    exact h
  · change (⊤ : Ideal C) ≠ Ideal.ofList (fs.map (algebraMap A C)) * ⊤
    rw [Ideal.mul_top, hgen]
    apply Ne.symm
    apply (IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers (t : A)) C J).mpr
    rw [Set.disjoint_left]
    intro a ha hja
    have hle : Submonoid.powers (t : A) ≤ p.primeCompl := Submonoid.powers_le.mpr t.2
    exact hle ha (hJ hja)

end Localization
section Lifting

open AdvCommAlg.CohenMacaulay

/-- Among lists generating the same proper ideal of a regular local ring,
regularity depends only on the length. -/
private theorem regular_of_same_ideal_and_length
    {R : Type u} [CommRing R] [IsRegularLocalRing R] {f g : List R}
    (hf : RingTheory.Sequence.IsRegular R f) (hgen : Ideal.ofList f = Ideal.ofList g)
    (hlen : f.length = g.length) : RingTheory.Sequence.IsRegular R g := by
  have hproper : Ideal.ofList f ≠ ⊤ := by
    have h := hf.top_ne_smul
    change (⊤ : Ideal R) ≠ Ideal.ofList f * ⊤ at h
    rwa [Ideal.mul_top, ne_comm] at h
  have hmem : ∀ a ∈ g, a ∈ IsLocalRing.maximalIdeal R := by
    intro a ha
    rw [hgen] at hproper
    apply IsLocalRing.le_maximalIdeal hproper
    exact Ideal.subset_span ha
  apply (regular_iff_dimension R (regularLocal_cohenMacaulay R) g hmem).mpr
  rw [← hgen, ← hlen]
  exact Module.supportDim_add_length_eq_supportDim_of_isRegular f hf

/-- A regular sequence generating a localized ideal can be represented by
numerators in the original ideal. -/
theorem regular_generators_lift {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsRegularLocalRing B] (M : Submonoid A) [IsLocalization M B] (J : Ideal A)
    (f : List B) (hf : Ideal.ofList f = J.map (algebraMap A B))
    (hr : RingTheory.Sequence.IsRegular B f) :
    ∃ g : List A, g.length = f.length ∧ Ideal.ofList g ≤ J ∧
      Ideal.ofList (g.map (algebraMap A B)) = J.map (algebraMap A B) ∧
      RingTheory.Sequence.IsRegular B (g.map (algebraMap A B)) := by
  classical
  have H (j : Fin f.length) : ∃ a : J × M,
      f[j] * algebraMap A B a.2 = algebraMap A B a.1 := by
    apply (IsLocalization.mem_map_algebraMap_iff M B).mp
    rw [← hf]
    exact Ideal.subset_span (List.getElem_mem j.isLt)
  choose a ha using H
  let g := List.ofFn (fun j ↦ ((a j).1 : A))
  have hlen : g.length = f.length := List.length_ofFn
  have hle : Ideal.ofList g ≤ J := by
    apply Ideal.span_le.mpr
    intro b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact (a j).1.2
  have hMap : Ideal.ofList (g.map (algebraMap A B)) = Ideal.ofList f := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro b hb
      change b ∈ g.map (algebraMap A B) at hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      change x ∈ List.ofFn _ at hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      rw [← ha j]
      rw [mul_comm]
      exact (Ideal.ofList f).mul_mem_left _ (Ideal.subset_span (List.getElem_mem j.isLt))
    · apply Ideal.span_le.mpr
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      let j' : Fin f.length := ⟨j, hj⟩
      apply ((Ideal.ofList (g.map (algebraMap A B))).unit_mul_mem_iff_mem
        (IsLocalization.map_units B (a j').2)).mp
      change algebraMap A B (a j').2 * f[j'] ∈ _
      rw [mul_comm, ha j']
      exact Ideal.subset_span (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨j', rfl⟩, rfl⟩)
  refine ⟨g, hlen, hle, hMap.trans hf, ?_⟩
  exact regular_of_same_ideal_and_length hr hMap.symm (by rw [List.length_map, hlen])

end Lifting

open scoped AlgebraicGeometry in
private theorem stalk_kernel_of_affine_closed_embedding
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (U : Y.affineOpens) (x : X) (hx : i x ∈ U.1) :
    (RingHom.ker (i.app U.1).hom).map (Y.presheaf.germ U.1 (i x) hx).hom =
      RingHom.ker (i.stalkMap x).hom := by
  let a := (i.app U.1).hom
  let V := i ⁻¹ᵁ U.1
  have hV : IsAffineOpen V := U.2.preimage i
  let p := (U.2.primeIdealOf ⟨i x, hx⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  letI : p.IsPrime := (U.2.primeIdealOf ⟨i x, hx⟩).isPrime
  letI : q.IsPrime := (hV.primeIdealOf ⟨x, hx⟩).isPrime
  letI := Y.presheaf.algebra_section_stalk ⟨i x, hx⟩
  letI := X.presheaf.algebra_section_stalk (U := V) ⟨x, hx⟩
  letI : IsLocalization.AtPrime (Y.presheaf.stalk (i x)) p := U.2.isLocalization_stalk ⟨i x, hx⟩
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x, hx⟩
  have hc : q.comap a = p := by
    change (hV.primeIdealOf ⟨x, hx⟩).asIdeal.comap (i.app U.1).hom = p
    rw [Scheme.Hom.app_eq_appLE]
    exact congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE (f := i) U.1 U.2 V hV le_rfl hx)
  have hs : Function.Surjective a := (SchemeFoundations.ConormalDifferentialSequence.affine_ideal i U).1
  have hprime : p.primeCompl = (q.comap a).primeCompl := by
    ext b
    change (b ∉ p) ↔ (b ∉ q.comap a)
    rw [hc]
  have hM : Submonoid.map a p.primeCompl = q.primeCompl := by
    rw [hprime, Ideal.map_primeCompl_comap_of_surjective a hs]
  have hk := IsLocalization.ker_map (M := p.primeCompl) (S := Y.presheaf.stalk (i x))
    (X.presheaf.stalk x) a hM
  change (RingHom.ker a).map (algebraMap Γ(Y, U.1) (Y.presheaf.stalk (i x))) = _
  rw [← hk]
  congr 1
  apply IsLocalization.ringHom_ext p.primeCompl
  rw [IsLocalization.map_comp]
  ext b
  exact (i.germ_stalkMap_apply U.1 x hx b).symm

open private away_kernel_of_affine_closed_embedding from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalAmbientCharts

/-- A closed immersion of smooth projective schemes has local regular
equations of length equal to its codimension. -/
theorem regularEmbedding : RegularEmbedding.{u} := by
  intro k _ n d Z i _ _ hZ hp
  have hd := (stalk_regular_generators k n d i hp (Classical.choice hZ)).1
  refine ⟨hd, fun z ↦ ?_⟩
  let P := (projective k n).left
  let p := (projective k n).hom
  letI : Smooth p := projective_smooth k n
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨U, hU, hz, _⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (i z)) isOpen_univ
  obtain ⟨U, hU, rfl⟩ := hU
  let J := RingHom.ker (i.app U).hom
  let q := (hU.primeIdealOf ⟨i z, hz⟩).asIdeal
  letI : q.IsPrime := (hU.primeIdealOf ⟨i z, hz⟩).isPrime
  letI := P.presheaf.algebra_section_stalk ⟨i z, hz⟩
  letI := hU.isLocalization_stalk ⟨i z, hz⟩
  letI : IsRegularLocalRing (P.presheaf.stalk (i z)) := regularStalks_of_smooth p (i z)
  letI : IsNoetherianRing Γ(P, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hJ : J ≤ q := by
    intro a ha
    have h : i.app U a = 0 := ha
    have hh := hU.primeIdealOf_eq_map_closedPoint ⟨i z, hz⟩
    rw [show q = _ from congrArg PrimeSpectrum.asIdeal hh]
    change P.presheaf.germ U (i z) hz a ∈ IsLocalRing.maximalIdeal _
    rw [← IsLocalRing.maximalIdeal_comap (i.stalkMap z).hom]
    change i.stalkMap z (P.presheaf.germ U (i z) hz a) ∈
      IsLocalRing.maximalIdeal (Z.presheaf.stalk z)
    rw [i.germ_stalkMap_apply U z hz, h, map_zero]
    exact Ideal.zero_mem _
  have hh := stalk_kernel_of_affine_closed_embedding i ⟨U, hU⟩ z hz
  obtain ⟨_, f, hlen, hf, hr⟩ := stalk_regular_generators k n d i hp z
  have hf' : Ideal.ofList f = J.map (algebraMap Γ(P, U) (P.presheaf.stalk (i z))) :=
    hf.trans hh.symm
  obtain ⟨g, hglen, hg, hg', hgr⟩ := regular_generators_lift q.primeCompl J f hf' hr
  obtain ⟨t, ht⟩ := regular_list_spreads hJ g hg hg' hgr
  letI := hU.isLocalization_basicOpen (t : Γ(P, U))
  obtain ⟨htgen, htreg⟩ := ht Γ(P, P.basicOpen (t : Γ(P, U)))
  refine ⟨⟨P.basicOpen (t : Γ(P, U)), hU.basicOpen _⟩, ?_,
    g.map (algebraMap Γ(P,U) Γ(P, P.basicOpen (t : Γ(P, U)))), ?_, ?_, htreg⟩
  · change i z ∈ P.basicOpen (t : Γ(P, U))
    have ht' : hU.primeIdealOf ⟨i z, hz⟩ ∈ PrimeSpectrum.basicOpen (t : Γ(P, U)) := t.2
    rw [← hU.fromSpec_preimage_basicOpen] at ht'
    change hU.fromSpec (hU.primeIdealOf ⟨i z, hz⟩) ∈ P.basicOpen (t : Γ(P, U)) at ht'
    simpa only [hU.fromSpec_primeIdealOf] using ht'
  · rw [List.length_map, hglen, hlen]
  · exact htgen.trans (away_kernel_of_affine_closed_embedding i ⟨U, hU⟩ _)

open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence
open SchemeFoundations.LineBundleSpecs
open scoped AlgebraicGeometry

private theorem sections_subsingleton_of_empty {X : Scheme.{u}} [IsEmpty X]
    (M : X.Modules) (U : X.Opens) : Subsingleton Γ(M, U) := by
  have hU : U = ⊥ := le_antisymm (fun x _ ↦ isEmptyElim x) bot_le
  have h := (show TopCat.Sheaf Ab.{u} X from ⟨M.presheaf, M.isSheaf⟩).isTerminalOfEqEmpty hU
  let e := h.uniqueUpToIso (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit.{u + 1})).isTerminal
  exact (ConcreteCategory.bijective_of_isIso e.hom).1.subsingleton

private theorem hom_isIso_of_empty {X : Scheme.{u}} [IsEmpty X] {M N : X.Modules}
    (f : M ⟶ N) : IsIso f := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  letI := sections_subsingleton_of_empty M U
  letI := sections_subsingleton_of_empty N U
  exact (ConcreteCategory.isIso_iff_bijective (f.app U)).mpr
    ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩

/-- The conormal sequence on an empty source is short exact. -/
noncomputable def conormalSequenceOfEmpty {Z P S : Scheme.{u}} [IsEmpty Z]
    (i : Z ⟶ P) [IsClosedImmersion i] (p : P ⟶ S) : ConormalSequence i p := by
  let h := SchemeFoundations.ConormalDifferentialSequence.right_exact i p
  let α := h.choose
  let β := h.choose_spec.choose
  let w := h.choose_spec.choose_spec.choose
  have hw := h.choose_spec.choose_spec.choose_spec
  letI : IsIso α := hom_isIso_of_empty α
  exact ⟨α, β, w, ShortComplex.ShortExact.mk' hw.1 inferInstance hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- On an empty source the determinant comparison is the unique isomorphism,
for any nominal dimensions. -/
theorem adjunction_of_empty {Z P S : Scheme.{u}} [IsEmpty Z]
    (i : Z ⟶ P) [IsClosedImmersion i] (p : P ⟶ S) (n d : ℕ) :
    Nonempty (DeterminantComparison i p (conormalSequenceOfEmpty i p) n d) := by
  let a : (Scheme.Modules.pullback i).obj (relativeDifferentialForms p n) ⟶
    exteriorPower (Middle i p) n := 0
  let b : tensor (exteriorPower (Middle i p) n)
    (exteriorPower (dual (conormal i)) (n - d)) ⟶ relativeDifferentialForms (i ≫ p) d := 0
  refine ⟨@asIso _ _ _ _ a (hom_isIso_of_empty a), ?_,
    @asIso _ _ _ _ b (hom_isIso_of_empty b), ?_⟩
  · intro U v
    exact (sections_subsingleton_of_empty _ _).elim _ _
  · intro h U a b ℓ
    exact (sections_subsingleton_of_empty _ _).elim _ _

/-- The affine conormal complex of the actual section algebras of a smooth
closed embedding is short exact. The ring structures use the displayed base. -/
theorem affine_conormal_exact {Z P S : Scheme.{u}}
    (i : Z ⟶ P) [IsClosedImmersion i] (p : P ⟶ S) [Smooth p] [Smooth (i ≫ p)]
    (U : P.affineOpens) (V : S.affineOpens) (h : U.1 ≤ p ⁻¹ᵁ V.1) :
    let R := Γ(S, V.1)
    let A := Γ(P, U.1)
    let B := Γ(Z, i ⁻¹ᵁ U.1)
    let φ := p.appLE V.1 U.1 h
    let ψ := i.app U.1
    letI : Algebra R A := φ.hom.toAlgebra
    letI : Algebra A B := ψ.hom.toAlgebra
    letI : Algebra R B := (φ ≫ ψ).hom.toAlgebra
    letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
    Function.Injective (KaehlerDifferential.kerCotangentToTensor R A B) ∧
      Function.Exact (KaehlerDifferential.kerCotangentToTensor R A B)
        (KaehlerDifferential.mapBaseChange R A B) ∧
      Function.Surjective (KaehlerDifferential.mapBaseChange R A B) := by
  dsimp only
  let R := Γ(S, V.1)
  let A := Γ(P, U.1)
  let B := Γ(Z, i ⁻¹ᵁ U.1)
  let φ := p.appLE V.1 U.1 h
  let ψ := i.app U.1
  letI : Algebra R A := φ.hom.toAlgebra
  letI : Algebra A B := ψ.hom.toAlgebra
  letI : Algebra R B := (φ ≫ ψ).hom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.Smooth R A := RingHom.smooth_algebraMap.mp (p.smooth_appLE V.2 U.2 h)
  have hZ : i ⁻¹ᵁ U.1 ≤ (i ≫ p) ⁻¹ᵁ V.1 := fun _ hx ↦ h hx
  have he : φ ≫ ψ = (i ≫ p).appLE V.1 (i ⁻¹ᵁ U.1) hZ := by
    dsimp [φ, ψ]
    rw [i.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  letI : Algebra.Smooth R B := RingHom.smooth_algebraMap.mp
    (show (φ ≫ ψ).hom.Smooth by
      rw [he]
      exact (i ≫ p).smooth_appLE V.2 (U.2.preimage i) hZ)
  exact conormal_exact_of_formallySmooth R A B (SchemeFoundations.ConormalDifferentialSequence.affine_ideal i U).1

/-- The regular equations on an ambient affine neighbourhood give a basis of
the affine conormal module over the quotient ring. -/
theorem affine_conormal_basis (k : Type u) [Field k] (n d : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i] [Smooth (i ≫ (projective k n).hom)]
    (h : PureDimension Z d) (z : Z) :
    ∃ U : (projective k n).left.affineOpens, i z ∈ U.1 ∧
      let A := Γ((projective k n).left, U.1)
      let J : Ideal A := RingHom.ker (i.app U.1).hom
      Nonempty (Module.Basis (Fin (n - d)) (A ⧸ J) J.Cotangent) := by
  letI : Nonempty Z := ⟨z⟩
  obtain ⟨_, H⟩ := regularEmbedding k n d i h
  obtain ⟨U, hz, fs, hlen, hgen, hreg⟩ := H z
  refine ⟨U, hz, ?_⟩
  dsimp only
  rw [← hgen, ← hlen]
  obtain ⟨b, _⟩ := AdvCommAlg.RegularSequence.AssociatedGraded.conormalBasis fs hreg
  exact ⟨b⟩

/-- The determinant comparisons compose to the adjunction isomorphism with
the pulled-back top form sheaf as its source factor. -/
noncomputable def determinantAdjunctionIso {Z P S : Scheme.{u}}
    {i : Z ⟶ P} [IsClosedImmersion i] {p : P ⟶ S} {q : ConormalSequence i p} {n d : ℕ}
    (C : DeterminantComparison i p q n d) :
    tensor ((Scheme.Modules.pullback i).obj (relativeDifferentialForms p n))
      (exteriorPower (dual (conormal i)) (n - d)) ≅ relativeDifferentialForms (i ≫ p) d := by
  let N := exteriorPower (dual (conormal i)) (n - d)
  let F : Z.Modules ⥤ PresheafOfModulesOfCommRing Z.presheaf :=
    Scheme.Modules.toPresheafOfModules Z
  letI : CategoryTheory.MonoidalCategory (PresheafOfModulesOfCommRing Z.presheaf) := inferInstance
  exact (sheafifyModules Z).mapIso
    (CategoryTheory.MonoidalCategory.tensorIso (C := PresheafOfModulesOfCommRing Z.presheaf)
      (F.mapIso C.pullbackForms) (Iso.refl N.val)) ≪≫
    C.cancelConormal

open private closedAffineBasis closedAffine_isBasis module_hom_ext_of_basis
  conormalDifferential conormal_hom_ext conormalDifferential_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence

/-- To upgrade the conormal sequence to a short exact sequence, injectivity
can be checked on the sections over inverse images of ambient affine opens. -/
theorem shortExactConormal_of_affine_injective
    {Z P S : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (p : P ⟶ S)
    (h : ∀ U : P.affineOpens,
      Function.Injective ((conormalDifferential i p).app (i ⁻¹ᵁ U.1))) :
    Nonempty (ConormalSequence i p) := by
  obtain ⟨α, β, w, hex, hep, ha, hb⟩ := SchemeFoundations.ConormalDifferentialSequence.right_exact i p
  have he : α = conormalDifferential i p := by
    apply conormal_hom_ext i
    intro U r
    exact (ha U r).trans (conormalDifferential_section i p U r).symm
  have hm : Mono α := by
    constructor
    intro M f g hfg
    apply module_hom_ext_of_basis (closedAffineBasis i p)
    intro U
    apply AddCommGrpCat.ext
    intro x
    apply h ⟨U.1, U.2.1⟩
    rw [← he]
    exact congrArg (fun F : M ⟶ Middle i p ↦ F.app (i ⁻¹ᵁ U.1) x) hfg
  exact ⟨⟨α, β, w, ShortComplex.ShortExact.mk' hex hm hep, ha, hb⟩⟩

set_option backward.isDefEq.respectTransparency false in
private noncomputable def affineTrivialization {X : Scheme.{u}} (U : X.affineOpens)
    {M : X.Modules} {N : ModuleCat Γ(X, U.1)} {n : ℕ}
    (e : tilde N ≅ M.restrict U.2.fromSpec) (b : Module.Basis (Fin n) Γ(X, U.1) N) :
    M.restrict U.1.ι ≅ SheafOfModules.free (R := U.1.toScheme.ringCatSheaf) (ULift.{u} (Fin n)) := by
  let R := Γ(X, U.1)
  let I := ULift.{u} (Fin n)
  let b' : Module.Basis I R N := b.reindex Equiv.ulift.symm
  let eF : M.restrict U.2.fromSpec ≅ SheafOfModules.free (R := (Spec R).ringCatSheaf) I :=
    e.symm ≪≫ (tilde.functor R).mapIso b'.repr.toModuleIso ≪≫ tildeFinsupp I
  let j := U.2.isoSpec.hom
  let eR : M.restrict U.1.ι ≅ (M.restrict U.2.fromSpec).restrict j :=
    (Scheme.Modules.restrictFunctorCongr U.2.isoSpec_hom_fromSpec).symm.app M ≪≫
      (Scheme.Modules.restrictFunctorComp j U.2.fromSpec).app M
  exact eR ≪≫ (Scheme.Modules.restrictFunctor j).mapIso eF ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback j).app _ ≪≫
      SheafOfModules.pullbackObjFreeIso j.toRingCatSheafHom I

open private frameOfTrivialization from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

set_option backward.isDefEq.respectTransparency false in
/-- The regular equations give a local frame of the canonical conormal sheaf. -/
theorem conormalRank : ConormalRank.{u} := by
  intro k _ n d Z i _ _ h z
  obtain ⟨U, hz, ⟨b⟩⟩ := affine_conormal_basis k n d i h z
  let V := Specs.SchemeFoundations.ConormalAffineSections.closedChart i U
  let R := Γ(Z, V.1)
  let M := Specs.SchemeFoundations.ConormalAffineSections.conormalModule i U
  let J := RingHom.ker (i.app U.1).hom
  let s := Specs.SchemeFoundations.ConormalAffineSections.quotientRingIso i U
  let b' : Module.Basis (Fin (n - d)) R M :=
    Module.Basis.ofEquivFun
      { toEquiv := b.equivFun.toEquiv.trans (Equiv.piCongrRight (fun _ ↦ s.toEquiv))
        map_add' := by
          intro x y
          funext j
          change s (b.equivFun (x + y) j) = s (b.equivFun x j) + s (b.equivFun y j)
          rw [map_add, Pi.add_apply, map_add]
        map_smul' := by
          intro r x
          funext j
          change s (b.equivFun (s.symm r • (show J.Cotangent from x)) j) =
            r * s (b.equivFun x j)
          rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] }
  let E := SchemeFoundations.ConormalAffineSections.conormalAffineChartIso i U
  exact ⟨V.1, hz, ⟨frameOfTrivialization (affineTrivialization V E b')⟩⟩

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
private theorem conormalDifferential_app_injective {Z P S : Scheme.{u}}
    (i : Z ⟶ P) [IsClosedImmersion i] (p : P ⟶ S) [Smooth p] [Smooth (i ≫ p)]
    (U : P.affineOpens) (V : S.affineOpens) (h : U.1 ≤ p ⁻¹ᵁ V.1) :
    Function.Injective ((conormalDifferential i p).app (i ⁻¹ᵁ U.1)) := by
  let R := Γ(S, V.1)
  let A := Γ(P, U.1)
  let B := Γ(Z, i ⁻¹ᵁ U.1)
  let φ := p.appLE V.1 U.1 h
  let ψ := i.app U.1
  letI : Algebra R A := φ.hom.toAlgebra
  letI : Algebra A B := ψ.hom.toAlgebra
  letI : Algebra R B := (φ ≫ ψ).hom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  let J := RingHom.ker ψ.hom
  let e := SchemeFoundations.ConormalAffineSections.conormalAffineSections i U
  let E := SchemeFoundations.ConormalAffineSections.pullbackDifferentialsAffineSections i p U V h
  have he (r : J) : e.hom (conormalSection i U.1 r) = J.toCotangent r :=
    SchemeFoundations.ConormalAffineSections.conormalAffineSections_quotient i U r
  have hsur : Function.Surjective (conormalSection i U.1) := by
    intro x
    obtain ⟨r, hr⟩ := J.toCotangent_surjective (e.hom x)
    exact ⟨r, (ConcreteCategory.bijective_of_isIso e.hom).1 ((he r).trans hr)⟩
  have hcomp (r : J) :
      E.hom ((conormalDifferential i p).app (i ⁻¹ᵁ U.1) (conormalSection i U.1 r)) =
        KaehlerDifferential.kerCotangentToTensor R A B (J.toCotangent r) := by
    rw [conormalDifferential_section]
    exact SchemeFoundations.ConormalAffineSections.pullbackDifferentialsAffineSections_d
      i p U V h r.1
  intro x y hxy
  obtain ⟨r, rfl⟩ := hsur x
  obtain ⟨s, rfl⟩ := hsur y
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  rw [he, he]
  apply (affine_conormal_exact i p U V h).1
  exact (hcomp r).symm.trans ((congrArg E.hom hxy).trans (hcomp s))

/-- For a smooth closed subscheme of projective space the conormal sequence is short exact. -/
theorem shortExactConormalSequence : ShortExactConormalSequence.{u} := by
  intro k _ n Z i _ _
  let p := (projective k n).hom
  letI : Smooth p := projective_smooth k n
  apply shortExactConormal_of_affine_injective i p
  intro U
  exact conormalDifferential_app_injective i p U ⟨⊤, isAffineOpen_top _⟩ le_top

set_option backward.isDefEq.respectTransparency false in
/-- Smooth morphisms have finite locally free relative differentials. -/
theorem smooth_differentials_finite_locally_free {X S : Scheme.{u}} (p : X ⟶ S) [Smooth p] :
    SchemeFoundations.LineBundleSpecs.IsFiniteLocallyFree
      (Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentials p) := by
  classical
  intro x
  obtain ⟨V, hV, U, hU, hx, h, hs⟩ := Smooth.exists_isStandardSmooth p x
  let A := Γ(S, V)
  let B := Γ(X, U)
  let φ := p.appLE V U h
  letI : Algebra A B := φ.hom.toAlgebra
  letI : Algebra.IsStandardSmooth A B := hs.toAlgebra
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  let K := CommRingCat.KaehlerDifferential φ
  let b := Module.finBasis B (KaehlerDifferential A B)
  obtain ⟨e, _⟩ := SchemeFoundations.QuasiCoherentDifferentials.affine_restriction p U V hU hV h
  exact ⟨U, hx, _, ⟨affineTrivialization ⟨U, hU⟩ e (show Module.Basis _ B K from b)⟩⟩

private def cancellationAtDegree {X : Scheme.{u}} {A : ShortComplex X.Modules}
    {c d n : ℕ} (h : c + d = n)
    (D : Specs.SchemeFoundations.DeterminantExactSequence.Cancellation A c d) :
    tensor (exteriorPower A.X₂ n) (exteriorPower (dual A.X₁) c) ≅
      exteriorPower A.X₃ d := by
  subst n
  exact D.iso

private theorem cancellationAtDegree_section {X : Scheme.{u}} {A : ShortComplex X.Modules}
    {c d n : ℕ} (h : c + d = n)
    (D : Specs.SchemeFoundations.DeterminantExactSequence.Cancellation A c d)
    (U : X.Opens) (a : Fin c → Γ(A.X₁, U)) (b : Fin d → Γ(A.X₂, U))
    (ℓ : Fin c → HomOn A.X₁ (unit X) U) :
    (cancellationAtDegree h D).hom.app U
      (tensorSection _ _ U
        (exteriorProduct A.X₂ n U
          (fun j ↦ Fin.append (fun r ↦ A.f.app U (a r)) b (Fin.cast h.symm j)))
        (exteriorProduct (dual A.X₁) c U
          (fun j ↦ (homToSheaf A.X₁ (unit X)).app (op U) (ℓ j)))) =
      Matrix.det (show Matrix (Fin c) (Fin c) Γ(X, U) from
        fun r s ↦ AdditiveHomOn.apply (ℓ r).val (Over.mk (𝟙 U)) (a s)) •
        (show Γ(exteriorPower A.X₃ d, U) from
          exteriorProduct A.X₃ d U (fun j ↦ A.g.app U (b j))) := by
  subst n
  exact D.section_formula U a b ℓ

set_option backward.isDefEq.respectTransparency false in
/-- Adjunction for a smooth closed embedding in projective space over a field. -/
theorem adjunction : Adjunction.{u} := by
  intro k _ n d Z i _ _ hZ
  let p := (projective k n).hom
  by_cases h : Nonempty Z
  · letI := h
    obtain ⟨q⟩ := shortExactConormalSequence k n i
    let A := ShortComplex.mk q.inclusion q.projection q.zero
    have hd := (regularEmbedding k n d i hZ).1
    have hn : (n - d) + d = n := Nat.sub_add_cancel hd
    have hA : IsLocallyFreeOfRank A.X₁ (n - d) := conormalRank k n d i hZ
    have hp : IsLocallyFreeOfRank (relativeDifferentials p) n :=
      SchemeFoundations.TopExteriorPullback.projectiveDifferentialsRank k n
    have hB : IsLocallyFreeOfRank A.X₂ n := by
      intro z
      obtain ⟨U, hz, ⟨b⟩⟩ := hp (i z)
      obtain ⟨b', _⟩ := SchemeFoundations.TopExteriorPullback.pullbackLocalFrame i b
      exact ⟨i ⁻¹ᵁ U, hz, ⟨b'⟩⟩
    have hB' : IsLocallyFreeOfRank A.X₂ ((n - d) + d) := by
      simpa only [hn] using hB
    have hC := SchemeFoundations.DeterminantExactSequence.quotientRank A q.exact
      (n - d) d hA hB' (smooth_differentials_finite_locally_free (i ≫ p))
    obtain ⟨D⟩ := SchemeFoundations.DeterminantExactSequence.determinantCancelShortExact
      A q.exact (n - d) d hA hB' hC
    obtain ⟨e, he⟩ := SchemeFoundations.TopExteriorPullback.topExteriorPullback i
      (relativeDifferentials p) n hp
    refine ⟨q, ⟨e, he, cancellationAtDegree (A := A) hn D, ?_⟩⟩
    intro h' U a b ℓ
    exact cancellationAtDegree_section (A := A) h' D U a b ℓ
  · letI : IsEmpty Z := not_nonempty_iff.mp h
    exact ⟨conormalSequenceOfEmpty i p, adjunction_of_empty i p n d⟩

end SchemeFoundations.SmoothEmbeddingAdjunction
