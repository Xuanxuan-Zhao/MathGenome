import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothTransverseSurfaceQuotients
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace SchemeFoundations.SmoothTransverseSurfaceQuotients

universe u v

noncomputable section

set_option linter.style.haveILetI false

theorem regularQuotientOfParameter :
    Specs.SchemeFoundations.SmoothTransverseSurfaceQuotients.regularQuotientOfParameter.{u} := by
  intro R _ _ s hs hn d hd
  let m := maximalIdeal R
  let x : Fin 1 → m := fun _ ↦ ⟨s, hs⟩
  have hx : LinearIndependent (ResidueField R) (fun i ↦ m.toCotangent (x i)) := by
    rw [linearIndependent_unique_iff]
    exact fun hz ↦ hn ((m.toCotangent_eq_zero _).mp hz)
  have h := AdvCommAlg.Smooth.regular_quotient_of_cotangent_independent hd x hx
  have he : Set.range (fun _ : Fin 1 ↦ s) = {s} := by
    ext r
    simp
  change IsRegularLocalRing (R ⧸ Ideal.span (Set.range (fun _ : Fin 1 ↦ s))) ∧
    ringKrullDim (R ⧸ Ideal.span (Set.range (fun _ : Fin 1 ↦ s))) = _ at h
  rwa [he] at h

private theorem exists_character_with_kernel (k A : Type u) [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (p : Ideal A) [p.IsMaximal] :
    ∃ ψ : A →ₐ[k] k, RingHom.ker ψ.toRingHom = p := by
  obtain ⟨e, he, _⟩ := WeakNullstellensatz.algHom_maximalSpectrum k A
  let m : MaximalSpectrum A := ⟨p, inferInstance⟩
  exact ⟨e.symm m, by simpa only [Equiv.apply_symm_apply, m] using (he (e.symm m)).symm⟩

private theorem localized_equation_not_mem_square
    {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (p : Ideal A) [p.IsPrime] (ψ : A →ₐ[k] k) (hψ : RingHom.ker ψ.toRingHom = p)
    (s : A) (hs : s ∈ p)
    (hd : letI : Algebra A k := ψ.toRingHom.toAlgebra
          (1 : k) ⊗ₜ[A] D k A s ≠ 0) :
    algebraMap A (Localization.AtPrime p) s ∉ maximalIdeal (Localization.AtPrime p) ^ 2 := by
  letI : Algebra A k := ψ.toRingHom.toAlgebra
  let L := Localization.AtPrime p
  let d : A →+ k ⊗[A] Ω[A⁄k] :=
    (TensorProduct.mk A k Ω[A⁄k] 1).toAddMonoidHom.comp (D k A).toLinearMap.toAddMonoidHom
  have dleibniz (a b : A) : d (a * b) = ψ a • d b + ψ b • d a := by
    change (1 : k) ⊗ₜ[A] D k A (a * b) =
      ψ a • ((1 : k) ⊗ₜ[A] D k A b) + ψ b • ((1 : k) ⊗ₜ[A] D k A a)
    rw [(D k A).leibniz, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have vanish (x : A) (hx : x ∈ p ^ 2) : d x = 0 := by
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · have ha' : ψ a = 0 := RingHom.mem_ker.mp (hψ.symm ▸ ha)
      have hb' : ψ b = 0 := RingHom.mem_ker.mp (hψ.symm ▸ hb)
      simp [dleibniz, ha', hb']
    · rw [map_add, hx, hy, add_zero]
  intro h
  have hm : p.map (algebraMap A L) = maximalIdeal L :=
    IsLocalization.AtPrime.map_eq_maximalIdeal p L
  rw [← hm, ← Ideal.map_pow] at h
  obtain ⟨t, ht, hts⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl L (p ^ 2) s).mp h
  have ht' : ψ t ≠ 0 := fun hz ↦ ht (hψ ▸ RingHom.mem_ker.mpr hz)
  have hs' : ψ s = 0 := RingHom.mem_ker.mp (hψ.symm ▸ hs)
  have hz : ψ t • d s = 0 := by simpa [dleibniz, hs'] using vanish (t * s) hts
  exact hd ((smul_eq_zero.mp hz).resolve_left ht')

private theorem localization_dim_two
    (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (hA : ringKrullDim A = 2)
    (p : Ideal A) [p.IsMaximal] :
    ringKrullDim (Localization.AtPrime p) = 2 := by
  obtain ⟨d, h, r, hd, _, hh, hr, hsum⟩ := AffineDimensionHeight.affine_height k A p
  letI : Module.Finite k (A ⧸ p) :=
    WeakNullstellensatz.maximal_quotient_finite k A p inferInstance
  letI : Module.Finite k p.ResidueField :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom k (A ⧸ p) p.ResidueField).toLinearMap
      (p.bijective_algebraMap_quotient_residueField).surjective
  have hr0 : r = 0 := by
    rw [trdeg_eq_zero] at hr
    exact_mod_cast hr.symm
  have hd2 : d = 2 := by exact_mod_cast hd.symm.trans hA
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, hh]
  have : h = 2 := by omega
  subst h
  rfl

/-- At each maximal ideal of the quotient, the localized principal equation
is a parameter in the two-dimensional ambient regular local ring. -/
private theorem regular_localization_of_transverse_quotient
    (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (hA : ringKrullDim A = 2)
    (J : Ideal A) (s : A) (hJ : J = Ideal.span {s})
    (hs : ∀ ψ : A →ₐ[k] k, ψ s = 0 →
      letI : Algebra A k := ψ.toRingHom.toAlgebra
      (1 : k) ⊗ₜ[A] D k A s ≠ 0)
    (hreg : ∀ (p : Ideal A) [p.IsMaximal], IsRegularLocalRing (Localization.AtPrime p))
    (q : Ideal (A ⧸ J)) [q.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime q) ∧ ringKrullDim (Localization.AtPrime q) = 1 := by
  let π := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let p := q.comap π
  letI : p.IsMaximal := Ideal.comap_isMaximal_of_surjective _ hπ
  let L := Localization.AtPrime p
  letI : IsRegularLocalRing L := hreg p
  obtain ⟨ψ, hψ⟩ := exists_character_with_kernel k A p
  have hs_mem : s ∈ p := by
    have h : s ∈ J := hJ ▸ Ideal.mem_span_singleton_self s
    change π s ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h]
    exact q.zero_mem
  have hs_res : ψ s = 0 := RingHom.mem_ker.mp (hψ.symm ▸ hs_mem)
  have hn := localized_equation_not_mem_square p ψ hψ s hs_mem (hs ψ hs_res)
  have hm : algebraMap A L s ∈ maximalIdeal L :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L p s).mpr hs_mem
  obtain ⟨hR, hD⟩ := regularQuotientOfParameter L (algebraMap A L s) hm hn 2
    (by simpa using localization_dim_two k A hA p)
  have heq : Ideal.span {algebraMap A L s} = (RingHom.ker π).map (algebraMap A L) := by
    calc
      Ideal.span {algebraMap A L s} = (Ideal.span {s}).map (algebraMap A L) := by
        rw [Ideal.map_span, Set.image_singleton]
      _ = J.map (algebraMap A L) := congrArg (Ideal.map (algebraMap A L)) hJ.symm
      _ = (RingHom.ker π).map (algebraMap A L) :=
        congrArg (Ideal.map (algebraMap A L)) Ideal.mk_ker.symm
  let e := (Ideal.quotEquivOfEq heq).trans (AdvCommAlg.Smooth.localQuotientEquiv π hπ q)
  letI := hR
  exact ⟨IsRegularLocalRing.of_ringEquiv e, by simpa using e.ringKrullDim.symm.trans hD⟩

open private isSmoothAt_of_regular_rational_point from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

private theorem smooth_of_regular_maximal (k A : Type u)
    [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (hreg : ∀ (p : Ideal A) [p.IsMaximal], IsRegularLocalRing (Localization.AtPrime p)) :
    Algebra.Smooth k A := by
  letI : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  haveI : JacobsonSpace (PrimeSpectrum A) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp inferInstance
  have hall : Algebra.smoothLocus k A = Set.univ := by
    by_contra hne
    have hnonempty : (Algebra.smoothLocus k A)ᶜ.Nonempty := Set.nonempty_compl.mpr hne
    have hclosed : IsClosed (Algebra.smoothLocus k A)ᶜ :=
      (Algebra.isOpen_smoothLocus (R := k) (A := A)).isClosed_compl
    obtain ⟨p, hp, hc⟩ := nonempty_inter_closedPoints hnonempty hclosed.isLocallyClosed
    letI : p.asIdeal.IsMaximal := p.isClosed_singleton_iff_isMaximal.mp hc
    obtain ⟨ψ, hψ⟩ := exists_character_with_kernel k A p.asIdeal
    letI := hreg p.asIdeal
    exact hp (isSmoothAt_of_regular_rational_point k A p.asIdeal ψ hψ)
  letI : Algebra.FormallySmooth k A := Algebra.smoothLocus_eq_univ_iff.mp hall
  exact ⟨inferInstance, inferInstance⟩

open private regularStalks_of_smooth_spec from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

set_option backward.isDefEq.respectTransparency false in
private theorem transverse_chart
    {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [Smooth f]
    (I : X.IdealSheafData) (U : X.affineOpens) [Nonempty U.1]
    [Nonempty (Spec (I.subschemeCover.X U))]
    (alg : Algebra k Γ(X, U.1)) :
    letI := alg
    Algebra.FiniteType k Γ(X, U.1) →
    ringKrullDim Γ(X, U.1) = 2 →
    ∀ s : Γ(X, U.1), I.ideal U = Ideal.span {s} →
      (∀ ψ : Γ(X, U.1) →ₐ[k] k, ψ s = 0 →
        letI : Algebra Γ(X, U.1) k := ψ.toRingHom.toAlgebra
        (1 : k) ⊗ₜ[Γ(X, U.1)] D k Γ(X, U.1) s ≠ 0) →
      Smooth (I.subschemeCover.f U ≫ I.subschemeι ≫ f) ∧
      topologicalKrullDim (Spec (I.subschemeCover.X U)) = 1 := by
  letI := alg
  intro hft hdim s hI hs
  letI := hft
  letI : IsDomain Γ(X, U.1) := IsIntegral.component_integral _
  let A := Γ(X, U.1)
  let B := A ⧸ I.ideal U
  let φ : CommRingCat.of k ⟶ A := (Scheme.Spec.preimage (U.2.fromSpec ≫ f)).unop
  have hφ : Spec.map φ = U.2.fromSpec ≫ f := Scheme.Spec.map_preimage _
  have hφsmooth : Smooth (Spec.map φ) := by
    rw [hφ]
    letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    exact HasRingHomProperty.comp_of_isOpenImmersion (P := @Smooth)
      (f := U.2.fromSpec) (g := f) ‹Smooth f›
  have hreg (p : Ideal A) [p.IsMaximal] : IsRegularLocalRing (Localization.AtPrime p) := by
    let x : PrimeSpectrum A := ⟨p, inferInstance⟩
    letI := regularStalks_of_smooth_spec φ hφsmooth x
    exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso A x).commRingCatIsoToRingEquiv
  have hlocal (q : Ideal B) [q.IsMaximal] :=
    regular_localization_of_transverse_quotient k A hdim (I.ideal U) s hI hs hreg q
  constructor
  · let π : A ⟶ CommRingCat.of B := CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))
    let β : CommRingCat.of k ⟶ CommRingCat.of B := φ ≫ π
    let j : Spec (CommRingCat.of B) ⟶ I.subscheme := I.subschemeCover.f U
    have hj : j ≫ I.subschemeι = Spec.map π ≫ U.2.fromSpec := by
      change I.subschemeCover.f U ≫ I.subschemeι = _
      rw [I.subschemeCover_map_subschemeι]
      change (Spec.map π ≫ U.2.isoSpec.inv) ≫ U.1.ι =
        Spec.map π ≫ (U.2.isoSpec.inv ≫ U.1.ι)
      exact Category.assoc _ _ _
    have he : Spec.map β = j ≫ I.subschemeι ≫ f := by
      calc
        Spec.map β = Spec.map π ≫ U.2.fromSpec ≫ f := by
          simp only [β, Spec.map_comp, hφ]
        _ = j ≫ I.subschemeι ≫ f := by rw [← Category.assoc, ← hj, Category.assoc]
    have hφft : φ.hom.FiniteType := by
      letI : Algebra k A := φ.hom.toAlgebra
      letI : Algebra.Smooth k A :=
        RingHom.Smooth.toAlgebra ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hφsmooth)
      exact inferInstanceAs (Algebra.FiniteType k A)
    have hquotft : (Ideal.Quotient.mk (I.ideal U)).FiniteType :=
      RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective
    letI : Algebra k B := β.hom.toAlgebra
    letI : Algebra.FiniteType k B := RingHom.finiteType_algebraMap.mp (hquotft.comp hφft)
    have hB := smooth_of_regular_maximal k B fun q ↦ (hlocal q).1
    exact he ▸ (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (show β.hom.Smooth from hB)
  · change topologicalKrullDim (PrimeSpectrum B) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have hheight (q : Ideal B) [q.IsMaximal] : (q.height : WithBot ℕ∞) = 1 :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height q _).symm.trans (hlocal q).2
    letI : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp
      (show Nonempty (PrimeSpectrum B) from inferInstanceAs (Nonempty (Spec (I.subschemeCover.X U))))
    obtain ⟨q, hq⟩ := Ideal.exists_maximal B
    exact le_antisymm ((ringKrullDim_le_iff_isMaximal_height_le 1).mpr fun p hp ↦ (hheight p).le)
      ((hheight q).symm.le.trans Ideal.height_le_ringKrullDim_of_isPrime)

/-- The dimension bound can be tested on an open cover because open embeddings
preserve the coheight of every irreducible closed set that meets the open. -/
private theorem dim_le_of_openCover {X : Scheme.{u}} (C : X.OpenCover.{v})
    {n : WithBot ℕ∞} (h : ∀ i, topologicalKrullDim (C.X i) ≤ n) :
    topologicalKrullDim X ≤ n := by
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z ↦ ?_
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨i, y, rfl⟩ := C.exists_eq x
  let g := C.f i
  letI : IsOpenImmersion g := C.map_prop i
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding g g.isOpenEmbedding
  let W := e.symm ⟨Z, ⟨y, hx⟩⟩
  have he : IrreducibleCloseds.map g g.continuous W = Z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z, ⟨y, hx⟩⟩)
  rw [← he, g.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim W).trans (h i)

theorem smoothTransverseQuotient :
    Specs.SchemeFoundations.SmoothTransverseSurfaceQuotients.smoothTransverseQuotient.{u,v} := by
  classical
  intro k _ _ X _ f _ I _ ι U hcover htrans
  have witnesses (x : I.subscheme) : ∃ j, ∃ y, I.subschemeCover.f (U j) y = x := by
    have hx : I.subschemeι x ∈ ⨆ j, (U j).1 := by rw [hcover]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    letI : IsOpenImmersion (I.subschemeCover.f (U j)) := I.subschemeCover.map_prop (U j)
    refine ⟨j, Scheme.Hom.mem_opensRange.mp ?_⟩
    rwa [I.opensRange_subschemeCover_map]
  let C : I.subscheme.AffineOpenCover.{v} :=
    { I₀ := {j : ι // Nonempty (Spec (I.subschemeCover.X (U j)))}
      X := fun j ↦ I.subschemeCover.X (U j.1)
      f := fun j ↦ I.subschemeCover.f (U j.1)
      idx := fun x ↦ ⟨(witnesses x).choose, ⟨(witnesses x).choose_spec.choose⟩⟩
      covers := fun x ↦ (witnesses x).choose_spec
      map_prop := fun j ↦ I.subschemeCover.map_prop (U j.1) }
  have hcharts (j : C.I₀) :
      Smooth (C.f j ≫ I.subschemeι ≫ f) ∧ topologicalKrullDim (Spec (C.X j)) = 1 := by
    let j' := j.1
    letI : Nonempty (Spec (I.subschemeCover.X (U j'))) := j.2
    have hU : Nonempty (U j').1 := by
      obtain ⟨y⟩ := (j.2 : Nonempty (Spec (I.subschemeCover.X (U j'))))
      letI : IsOpenImmersion (I.subschemeCover.f (U j')) := I.subschemeCover.map_prop (U j')
      have hy : I.subschemeCover.f (U j') y ∈ (I.subschemeCover.f (U j')).opensRange :=
        ⟨y, rfl⟩
      rw [I.opensRange_subschemeCover_map] at hy
      exact ⟨⟨_, hy⟩⟩
    letI := hU
    obtain ⟨alg, hft, hdim, s, hs, hdiff⟩ := htrans j' hU
    exact transverse_chart f I (U j') alg hft hdim s hs hdiff
  constructor
  · letI (j : C.openCover.I₀) : IsAffine (C.openCover.X j) :=
      inferInstanceAs (IsAffine (Spec (C.X j)))
    exact (HasRingHomProperty.iff_of_source_openCover (P := @Smooth)
      (f := I.subschemeι ≫ f) C.openCover).mpr fun j ↦
        (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp (hcharts j).1
  · refine le_antisymm (dim_le_of_openCover C.openCover (fun j ↦ (hcharts j).2.le)) ?_
    let j := C.idx (Classical.choice ‹Nonempty I.subscheme›)
    rw [← (hcharts j).2]
    letI : IsOpenImmersion (C.f j) := C.map_prop j
    exact (C.f j).isOpenEmbedding.isInducing.topologicalKrullDim_le

end

end SchemeFoundations.SmoothTransverseSurfaceQuotients
