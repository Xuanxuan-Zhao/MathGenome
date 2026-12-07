import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RamificationStalkTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open SchemeFoundations.LineBundleSpecs (ModuleStalk StalkRing)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.RelativeDifferentialRamification
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentials)
open scoped TensorProduct

namespace SchemeFoundations.RamificationStalkTransport

universe u

set_option linter.style.haveILetI false

private def differentialMap {k B C : Type*}
    [CommRing k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (e : B ≃ₐ[k] C) : Ω[B⁄k] →ₛₗ[e.toRingEquiv.toRingHom] Ω[C⁄k] := by
  letI : Algebra B C := e.toRingEquiv.toRingHom.toAlgebra
  letI : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  let d := KaehlerDifferential.map k k B C
  exact ⟨d.toAddHom, fun r m ↦ d.map_smul r m⟩

@[simp]
private theorem differentialMap_D {k B C : Type*}
    [CommRing k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (e : B ≃ₐ[k] C) (b : B) :
    differentialMap e (KaehlerDifferential.D k B b) = KaehlerDifferential.D k C (e b) := by
  letI : Algebra B C := e.toRingEquiv.toRingHom.toAlgebra
  letI : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  exact KaehlerDifferential.map_D k k B C b

private theorem differentialMap_leftInv {k B C : Type*}
    [CommRing k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (e : B ≃ₐ[k] C) : Function.LeftInverse (differentialMap e.symm) (differentialMap e) := by
  letI : RingHomInvPair e.toRingEquiv.toRingHom e.symm.toRingEquiv.toRingHom :=
    RingHomInvPair.of_ringEquiv e.toRingEquiv
  have h : (differentialMap e.symm).comp (differentialMap e) = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    ext b
    change differentialMap e.symm (differentialMap e (KaehlerDifferential.D k B b)) =
      KaehlerDifferential.D k B b
    rw [differentialMap_D, differentialMap_D, AlgEquiv.symm_apply_apply]
  intro m
  exact LinearMap.congr_fun h m

private theorem differentialMap_bijective {k B C : Type*}
    [CommRing k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (e : B ≃ₐ[k] C) : Function.Bijective (differentialMap e) :=
  ⟨(differentialMap_leftInv e).injective, (differentialMap_leftInv e.symm).surjective⟩

private theorem quotientLength_map {R S M N : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    {σ : R →+* S} [RingHomSurjective σ]
    (F : M →ₛₗ[σ] N) (hF : Function.Bijective F) (L : Submodule R M) :
    Module.length R (M ⧸ L) = Module.length S (N ⧸ L.map F) := by
  rw [Module.length_quotient, Module.length_quotient]
  exact (Order.coheight_orderIso (Submodule.orderIsoMapComapOfBijective F hF) L).symm

private theorem ord_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    Ring.ord R r = Ring.ord S (e r) := by
  letI : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let F := e.toRingHom.toSemilinearMap
  have hspan : (Submodule.span R {r}).map F = Submodule.span S {e r} := by
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hlen := quotientLength_map F e.bijective (Submodule.span R {r})
  rw [hspan] at hlen
  exact hlen

/-- A chosen generator of the source differential module gives the single
generator of the image after extending scalars. -/
private theorem differentialRange {k B C : Type*}
    [CommRing k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    [Algebra B C] [IsScalarTower k B C] (v : B)
    (hv : ∀ m : Ω[B⁄k], ∃ b : B, m = b • KaehlerDifferential.D k B v) :
    LinearMap.range (KaehlerDifferential.mapBaseChange k B C) =
      Submodule.span C {KaehlerDifferential.D k C (algebraMap B C v)} := by
  let d := KaehlerDifferential.mapBaseChange k B C
  let L := Submodule.span C {KaehlerDifferential.D k C (algebraMap B C v)}
  change LinearMap.range d = L
  apply le_antisymm
  · intro z hz
    obtain ⟨m, rfl⟩ := hz
    refine TensorProduct.inductionOn (motive := fun w ↦ d w ∈ L) m ?_ ?_
    · intro c m
      obtain ⟨b, rfl⟩ := hv m
      change KaehlerDifferential.mapBaseChange k B C (c ⊗ₜ (b • KaehlerDifferential.D k B v)) ∈ L
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul, KaehlerDifferential.map_D]
      rw [← IsScalarTower.algebraMap_smul C b]
      exact L.smul_mem c (L.smul_mem (algebraMap B C b)
        (Submodule.subset_span (Set.mem_singleton _)))
    · intro m n hm hn
      rw [map_add]
      exact L.add_mem hm hn
  · apply Submodule.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨1 ⊗ₜ KaehlerDifferential.D k B v, by
      rw [show d = KaehlerDifferential.mapBaseChange k B C from rfl,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]⟩

open Specs.SchemeFoundations.RelativeProjectiveSpace
  (projectiveSpace affinePolynomialSpec CoordinateIndices) in
private theorem projective_quasiCompact {k : Type u} [Field k] {X : Scheme.{u}}
    {q : X ⟶ Spec (.of k)} (hq : ClassicallyProjective q) : QuasiCompact q := by
  obtain ⟨n, j, hj, _⟩ := hq
  let S := Spec (CommRingCat.of k)
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts S n
  let W := (projectiveSpace S n).left
  have hcompact (m : Fin (n + 1)) : IsCompact (C.opens m : Set W) := by
    obtain ⟨e⟩ := RelativeProjectiveSpace.affineSpecialization
      (CommRingCat.of k) (ULift.{u} (CoordinateIndices m))
    let chartIso := C.affineIso m ≪≫ (Over.forget S).mapIso e
    apply isCompact_iff_compactSpace.mpr
    letI : CompactSpace (((Over.forget S).obj (affinePolynomialSpec (CommRingCat.of k)
        (ULift.{u} (CoordinateIndices m)))) : Type u) :=
      inferInstanceAs (CompactSpace (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (CoordinateIndices m)) k))))
    exact chartIso.schemeIsoToHomeo.symm.compactSpace
  letI : CompactSpace W := by
    rw [← isCompact_univ_iff, ← Opens.coe_top, ← C.cover, Opens.coe_iSup]
    exact isCompact_iUnion hcompact
  letI : IsClosedImmersion j := hj
  letI : CompactSpace X := j.isClosedEmbedding.compactSpace
  infer_instance

private def stalkCongrOver {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (.of k)) {x y : X} (h : x = y) :
    letI := pointAlgebra q x
    letI := pointAlgebra q y
    StalkRing x ≃ₐ[k] StalkRing y := by
  letI := pointAlgebra q x
  letI := pointAlgebra q y
  let E := X.presheaf.stalkCongr (Inseparable.of_eq h)
  refine { E.commRingCatIsoToRingEquiv with commutes' := ?_ }
  intro a
  change E.hom (X.presheaf.germ ⊤ x trivial (q.appTop ((Scheme.ΓSpecIso _).inv a))) =
    X.presheaf.germ ⊤ y trivial (q.appTop ((Scheme.ΓSpecIso _).inv a))
  exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf
    (show x ∈ (⊤ : X.Opens) from trivial) (Inseparable.of_eq h).ge _

set_option backward.isDefEq.respectTransparency false in
theorem fixedPointOrders : Specs.SchemeFoundations.RamificationStalkTransport.fixedPointOrders.{u} := by
  intro k _ _ X _ f q _ _ hq hp hdim hnc hsep x hx h A _ _ _ i g τ hg t ht s hs v
  letI := pointAlgebra q x
  letI := pointAlgebra q (f x)
  let a : StalkRing (f x) ≃ₐ[k] A := (stalkCongrOver q h.symm).symm.trans i
  have hav' : a.symm t = v := rfl
  have hav : a v = t := hav' ▸ a.apply_symm_apply t
  have hv : Ideal.span {v} = maximalIdeal (StalkRing (f x)) := by
    calc
      Ideal.span {v} = (Ideal.span {t}).map a.symm.toRingEquiv := by
        rw [Ideal.map_span, Set.image_singleton, ← hav']
        rfl
      _ = maximalIdeal (StalkRing (f x)) := by
        rw [ht, map_ringEquiv_maximalIdeal]
  let iRing := i.toRingEquiv
  have hi (r : k) : iRing (algebraMap k (StalkRing x) r) = algebraMap k A r := i.commutes r
  have hvalue : iRing (f.stalkMap x v) = g t :=
    (hg (i.symm t)).trans (congrArg g (i.apply_symm_apply t))
  refine ⟨hv, (ord_equiv iRing _).trans (congrArg (Ring.ord A) hvalue), ?_⟩
  have hcurve : Curve X q := ⟨hp, projective_quasiCompact hp, hdim⟩
  have hcurve' : Curve X (f ≫ q) := hq.symm ▸ hcurve
  letI : Smooth (f ≫ q) := hq.symm ▸ (inferInstance : Smooth q)
  obtain ⟨df, _, hdf, _⟩ :=
    RelativeDifferentialRamification.ramification f q hcurve' hcurve hnc hsep
  have hcomp := (RelativeDifferentialRamification.compareDifferential f q df hdf
    (RelativeDifferentialRamification.differentialLine q hcurve)).2 x
  refine ⟨df, hdf, hcomp, ?_⟩
  obtain ⟨tower, E, E', _, _, hE⟩ := hcomp
  let B := StalkRing (f x)
  let C := StalkRing x
  letI : Algebra k C := pointAlgebra (f ≫ q) x
  letI : Algebra B C := (f.stalkMap x).hom.toAlgebra
  letI := tower
  let j : C ≃ₐ[k] A := {
    iRing with
    commutes' := fun r ↦
      (congrArg (fun p : X ⟶ Spec (.of k) ↦
        iRing (@algebraMap k C _ _ (pointAlgebra p x) r)) hq).trans (hi r) }
  have hgen (m : Ω[B⁄k]) : ∃ b : B, m = b • KaehlerDifferential.D k B v := by
    let b := a.symm (s (differentialMap a m))
    refine ⟨b, (differentialMap_bijective a).injective ?_⟩
    rw [map_smulₛₗ, differentialMap_D, hav]
    apply s.injective
    rw [s.map_smul, hs]
    change _ = a b * 1
    simp [b]
  let d := KaehlerDifferential.mapBaseChange k B C
  let L := LinearMap.range d
  have hcomm : (stalkLinear df x).comp E.toLinearMap = E'.toLinearMap.comp d :=
    LinearMap.ext hE
  have hrange : L.map E'.toLinearMap = LinearMap.range (stalkLinear df x) := by
    rw [← LinearMap.range_comp, ← hcomm, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  calc
    coefficient df x = Module.length C (Ω[C⁄k] ⧸ L) := by
      unfold coefficient
      rw [← hrange]
      exact (quotientLength_map E'.toLinearMap E'.bijective L).symm
    _ = Module.length A (Ω[A⁄k] ⧸ Submodule.span A {KaehlerDifferential.D k A (g t)}) := by
      have hgt : j (algebraMap B C v) = g t := hvalue
      change Module.length C (Ω[C⁄k] ⧸ LinearMap.range d) = _
      rw [differentialRange v hgen]
      letI : RingHomSurjective j.toRingEquiv.toRingHom := ⟨j.surjective⟩
      let m := KaehlerDifferential.D k C (algebraMap B C v)
      have hspan : (Submodule.span C {m}).map (differentialMap j) =
          Submodule.span A {KaehlerDifferential.D k A (g t)} := by
        rw [Submodule.map_span, Set.image_singleton]
        dsimp only [m]
        rw [differentialMap_D, hgt]
      have hlen := quotientLength_map (differentialMap j) (differentialMap_bijective j)
        (Submodule.span C {m})
      rw [hspan] at hlen
      exact hlen

end SchemeFoundations.RamificationStalkTransport
