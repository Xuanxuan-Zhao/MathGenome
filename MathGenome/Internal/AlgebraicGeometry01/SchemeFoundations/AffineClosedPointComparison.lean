import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineClosedPointComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalAffineSets
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.WeakNullstellensatz

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalRegularSheaf
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology
open PrimeSpectrum (basicOpen)
open Specs.SchemeFoundations.ClassicalAffineSets AlgebraicSet
open Specs.SchemeFoundations.ClassicalRegularSheaf
open Specs.SchemeFoundations.AffineClosedPointComparison

noncomputable section

set_option maxHeartbeats 600000

namespace SchemeFoundations.AffineClosedPointComparison

universe u v

theorem reduced_finite_type_presentation_conditional : ReducedFiniteTypePresentation.{u,v} := by
  intro k A _ _ _ _ _
  obtain ⟨n, π, hπ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := k) (S := A)).mp inferInstance
  exact ⟨n, π, hπ, (RingHom.ker_isRadical_iff_reduced_of_surjective hπ).mpr inferInstance⟩

theorem coordinate_ring_comparison_conditional : CoordinateRingComparison.{u,v} := by
  intro k A _ _ _ _ _ n π hπ f
  have heq : MvPolynomial.vanishingIdeal k (presentedSet π).carrier = RingHom.ker π.toRingHom :=
    (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical _).trans
      ((RingHom.ker_isRadical_iff_reduced_of_surjective hπ).mpr inferInstance).radical
  change Ideal.quotientKerAlgEquivOfSurjective hπ
    (Ideal.quotientEquivAlgOfEq k
      (I := MvPolynomial.vanishingIdeal k (presentedSet π).carrier)
      (J := RingHom.ker π.toRingHom) heq (Ideal.Quotient.mk _ f)) = π f
  rw [Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk hπ f

variable {k : Type u} {A : Type v}
variable [Field k] [CommRing A] [Algebra k A] {n : ℕ}
variable {π : MvPolynomial (Fin n) k →ₐ[k] A} {hπ : Function.Surjective π}

private theorem pointEvaluation_apply (x : (presentedSet π).Points) (f : MvPolynomial (Fin n) k) :
    pointEvaluation π hπ x (π f) = MvPolynomial.aeval x.val f :=
  AlgHom.liftOfSurjective_apply π hπ _ _ f

private theorem pointEvaluation_coordinate [IsAlgClosed k] [IsReduced A]
    (x : (presentedSet π).Points) (a : (presentedSet π).CoordinateRing) :
    pointEvaluation π hπ x (coordinateRingEquiv π hπ a) = eval x a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [coordinate_ring_comparison_conditional π hπ]
  exact pointEvaluation_apply x f

private theorem closedPointMap_bijective [IsAlgClosed k] [Algebra.FiniteType k A] :
    Function.Bijective (fun x => (⟨spectrumPoint π hπ x, spectrumPoint_closed π hπ x⟩ :
      ↥(closedPoints (PrimeSpectrum A)))) := by
  obtain ⟨e, he, _⟩ := SchemeFoundations.WeakNullstellensatz.algHom_maximalSpectrum k A
  constructor
  · intro x y h
    have hk := congrArg (fun q : ↥(closedPoints (PrimeSpectrum A)) => q.val.asIdeal) h
    have hp : e (pointEvaluation π hπ x) = e (pointEvaluation π hπ y) :=
      MaximalSpectrum.ext ((he _).trans (hk.trans (he _).symm))
    apply Subtype.ext
    funext i
    have hv := congrArg (fun g : A →ₐ[k] k => g (π (MvPolynomial.X i))) (e.injective hp)
    simpa only [pointEvaluation_apply, MvPolynomial.aeval_X] using hv
  · intro p
    let m : MaximalSpectrum A := ⟨p.val.asIdeal,
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.property⟩
    let f := e.symm m
    have hk : RingHom.ker f.toRingHom = p.val.asIdeal :=
      (he f).symm.trans (congrArg MaximalSpectrum.asIdeal (e.apply_symm_apply m))
    let x : Fin n → k := fun i => f (π (MvPolynomial.X i))
    have hx : MvPolynomial.aeval x = f.comp π := (MvPolynomial.aeval_unique (f.comp π)).symm
    have hxZ : x ∈ (presentedSet π).carrier := by
      intro g hg
      rw [hx]
      change f (π g) = 0
      change π g = 0 at hg
      rw [hg, map_zero]
    let y : (presentedSet π).Points := ⟨x, hxZ⟩
    have hy : pointEvaluation π hπ y = f := by
      ext a
      obtain ⟨g, rfl⟩ := hπ a
      rw [pointEvaluation_apply]
      exact DFunLike.congr_fun hx g
    refine ⟨y, Subtype.ext (PrimeSpectrum.ext ?_)⟩
    change RingHom.ker (pointEvaluation π hπ y).toRingHom = _
    rw [hy, hk]

private theorem spectrumPoint_preimage_zeroLocus (I : Ideal (MvPolynomial (Fin n) k)) :
    spectrumPoint π hπ ⁻¹' PrimeSpectrum.zeroLocus (I.map π.toRingHom : Set A) =
      Subtype.val ⁻¹' MvPolynomial.zeroLocus k I := by
  ext x
  change I.map π.toRingHom ≤ RingHom.ker (pointEvaluation π hπ x).toRingHom ↔
    ∀ f ∈ I, MvPolynomial.aeval x.val f = 0
  rw [Ideal.map_le_iff_le_comap]
  change (∀ f ∈ I, pointEvaluation π hπ x (π f) = 0) ↔ _
  simp only [pointEvaluation_apply]

private theorem spectrumPoint_inducing : IsInducing (spectrumPoint π hπ) := by
  constructor
  apply TopologicalSpace.ext_iff_isClosed.mpr
  intro C
  have h := @isClosed_induced_iff (presentedSet π).Points (PrimeSpectrum A) _ C
    (spectrumPoint π hπ)
  refine Iff.trans ?_ h.symm
  constructor
  · intro hC
    obtain ⟨I, hI⟩ :=
      (SchemeFoundations.ClassicalAffineSets.AlgebraicSet.isClosed_iff_relativeZeroLocus C).mp hC
    exact ⟨_, PrimeSpectrum.isClosed_zeroLocus _,
      (spectrumPoint_preimage_zeroLocus I).trans hI⟩
  · rintro ⟨D, hD, rfl⟩
    exact hD.preimage (spectrumPoint_continuous π hπ)

private theorem classicalOpen_surjective : Function.Surjective (classicalOpen π hπ) := by
  intro U
  obtain ⟨V, hV, heq⟩ := (spectrumPoint_inducing (π := π) (hπ := hπ)).isOpen_iff.mp U.isOpen
  exact ⟨⟨V, hV⟩, Opens.ext heq⟩

private theorem classicalOpen_le_iff [IsAlgClosed k] [Algebra.FiniteType k A]
    (U V : Opens (PrimeSpectrum A)) : classicalOpen π hπ U ≤ classicalOpen π hπ V ↔ U ≤ V := by
  refine ⟨?_ , fun h _ hx => h hx⟩
  intro h p hp
  by_contra hpV
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨q, ⟨hqU, hqV⟩, hq⟩ := nonempty_inter_closedPoints
    (Z := (U : Set (PrimeSpectrum A)) \ (V : Set (PrimeSpectrum A))) ⟨p, hp, hpV⟩
      (U.isOpen.isLocallyClosed.inter V.isOpen.isClosed_compl.isLocallyClosed)
  obtain ⟨x, hx⟩ := (closedPointMap_bijective (π := π) (hπ := hπ)).2 ⟨q, hq⟩
  have heq : spectrumPoint π hπ x = q := congrArg Subtype.val hx
  have hxU : x ∈ classicalOpen π hπ U := by
    change spectrumPoint π hπ x ∈ U
    rwa [heq]
  have hxV := h hxU
  change spectrumPoint π hπ x ∈ V at hxV
  exact hqV (heq ▸ hxV)

theorem closed_point_topology_conditional : ClosedPointTopology.{u,v} := by
  intro k A _ _ _ _ _ _ n π hπ
  let f (x : (presentedSet π).Points) : ↥(closedPoints (PrimeSpectrum A)) :=
    ⟨spectrumPoint π hπ x, spectrumPoint_closed π hπ x⟩
  let e := Equiv.ofBijective f closedPointMap_bijective
  have hi : IsInducing f :=
    IsInducing.subtypeVal.of_comp_iff.mp (spectrumPoint_inducing (π := π) (hπ := hπ))
  let emb : Opens (PrimeSpectrum A) ↪o Opens (presentedSet π).Points :=
    OrderEmbedding.ofMapLEIff (classicalOpen π hπ) (classicalOpen_le_iff (π := π) (hπ := hπ))
  exact ⟨⟨e.toHomeomorphOfIsInducing hi, fun _ => rfl⟩,
    ⟨OrderIso.ofSurjective emb classicalOpen_surjective, fun _ => rfl⟩⟩

private abbrev spectrumPresheaf (A : Type v) [CommRing A] := (Spec.structureSheaf A).presheaf

private def sectionValueHom (U : Opens (PrimeSpectrum A)) (x : classicalOpen π hπ U) :
    spectrumSections U →+* k :=
  (localEvaluation π hπ x.val).comp
    ((Specs.SchemeFoundations.AffineStructureSheaf.stalkIso A (spectrumPoint π hπ x.val)).symm.toRingEquiv.toRingHom.comp
      ((spectrumPresheaf A).germ U (spectrumPoint π hπ x.val) x.property).hom)

private theorem sectionValue_restrict {U V : Opens (PrimeSpectrum A)} (h : V ≤ U)
    (s : spectrumSections U) (x : classicalOpen π hπ V) :
    sectionValue π hπ V ((spectrumPresheaf A).map (homOfLE h).op s) x =
      sectionValue π hπ U s ⟨x.val, h x.property⟩ := by
  have he := (spectrumPresheaf A).germ_res_apply (homOfLE h) (spectrumPoint π hπ x.val) x.property s
  exact congrArg (fun y => localEvaluation π hπ x.val
    ((Specs.SchemeFoundations.AffineStructureSheaf.stalkIso A (spectrumPoint π hπ x.val)).symm y)) he

private theorem sectionValue_algebraMap (U : Opens (PrimeSpectrum A))
    (a : A) (x : classicalOpen π hπ U) :
    sectionValue π hπ U (algebraMap A (spectrumSections U) a) x =
      pointEvaluation π hπ x.val a := by
  let p := spectrumPoint π hπ x.val
  have hg : (spectrumPresheaf A).germ U p x.property (algebraMap A (spectrumSections U) a) =
      algebraMap A ((spectrumPresheaf A).stalk p) a :=
    StructureSheaf.algebraMap_germ_apply U p x.property a
  unfold sectionValue
  rw [hg]
  change localEvaluation π hπ x.val
    ((Specs.SchemeFoundations.AffineStructureSheaf.stalkIso A (spectrumPoint π hπ x.val)).symm
      (algebraMap A ((spectrumPresheaf A).stalk (spectrumPoint π hπ x.val)) a)) = _
  rw [AlgEquiv.commutes]
  exact IsLocalization.lift_eq _ _

private theorem sectionValue_const (a b : A) (x : classicalOpen π hπ (basicOpen b)) :
    sectionValue π hπ (basicOpen b) (StructureSheaf.const a b _ le_rfl) x =
      pointEvaluation π hπ x.val a / pointEvaluation π hπ x.val b := by
  have hb : pointEvaluation π hπ x.val b ≠ 0 := x.property
  apply (eq_div_iff hb).mpr
  let U := basicOpen b
  let c : spectrumSections U := StructureSheaf.const a b U le_rfl
  have hmul : c * algebraMap A (spectrumSections U) b = algebraMap A (spectrumSections U) a :=
    StructureSheaf.const_mul_cancel a b 1 U le_rfl (by simp)
  have he := (sectionValueHom U x).congr_arg hmul
  rw [map_mul] at he
  change sectionValue π hπ U c x *
    sectionValue π hπ U (algebraMap A (spectrumSections U) b) x =
    sectionValue π hπ U (algebraMap A (spectrumSections U) a) x at he
  simpa only [sectionValue_algebraMap] using he

private def sectionEvaluation [IsAlgClosed k] [IsReduced A] (U : Opens (PrimeSpectrum A)) :
    spectrumSections U →+* regularFunctions (classicalOpen π hπ U) where
  toFun s := ⟨sectionValue π hπ U s, by
    intro x
    obtain ⟨b, hx, hU, a, he⟩ := StructureSheaf.exists_const U s (spectrumPoint π hπ x.val) x.property
    let e := coordinateRingEquiv π hπ
    refine ⟨classicalOpen π hπ (basicOpen b), fun _ hy => hU hy, hx, e.symm a, e.symm b, fun y => ?_⟩
    change StructureSheaf.const a b (basicOpen b) le_rfl = (spectrumPresheaf A).map (homOfLE hU).op s at he
    have ha : eval y.val (e.symm a) = pointEvaluation π hπ y.val a := by
      rw [← pointEvaluation_coordinate, AlgEquiv.apply_symm_apply]
    have hb : eval y.val (e.symm b) = pointEvaluation π hπ y.val b := by
      rw [← pointEvaluation_coordinate, AlgEquiv.apply_symm_apply]
    refine ⟨hb ▸ y.property, ?_⟩
    rw [ha, hb, ← sectionValue_restrict hU, ← he, sectionValue_const]⟩
  map_zero' := Subtype.ext (funext fun x => map_zero (sectionValueHom U x))
  map_one' := Subtype.ext (funext fun x => map_one (sectionValueHom U x))
  map_add' a b := Subtype.ext (funext fun x => map_add (sectionValueHom U x) a b)
  map_mul' a b := Subtype.ext (funext fun x => map_mul (sectionValueHom U x) a b)

private theorem sectionEvaluation_restrict [IsAlgClosed k] [IsReduced A]
    {U V : Opens (PrimeSpectrum A)} (h : V ≤ U) (s : spectrumSections U) :
    sectionEvaluation V ((spectrumPresheaf A).map (homOfLE h).op s) =
      restrict (show classicalOpen π hπ V ≤ classicalOpen π hπ U from fun _ hx => h hx)
        (sectionEvaluation U s) :=
  Subtype.ext (funext fun x => sectionValue_restrict h s x)

private theorem classicalOpen_basicOpen [IsAlgClosed k] [IsReduced A]
    (b : (presentedSet π).CoordinateRing) :
    classicalOpen π hπ (basicOpen (coordinateRingEquiv π hπ b)) = distinguishedOpen b := by
  ext x
  change (pointEvaluation π hπ x (coordinateRingEquiv π hπ b) ≠ 0) ↔ eval x b ≠ 0
  rw [pointEvaluation_coordinate]

private theorem cast_regularFunctions_apply {Z : AlgebraicSet k n} {U V : Opens Z.Points}
    (h : U = V) (s : regularFunctions U) (x : V) :
    (RingEquiv.cast (R := fun W => ↥(regularFunctions W)) h s).val x =
      s.val ⟨x.val, h.symm ▸ x.property⟩ := by
  subst V
  rfl

private theorem fractionEvaluation_algebraMap {Z : AlgebraicSet k n}
    (b c : Z.CoordinateRing) :
    fractionEvaluation b (algebraMap Z.CoordinateRing (Localization.Away b) c) =
      coordinateEvaluation (distinguishedOpen b) c := by
  unfold fractionEvaluation
  rw [IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq _ _ _

/-- On a principal open, the evaluation map is the AFF04 map transported
through the two canonical localizations of the coordinate ring. -/
private theorem sectionEvaluation_bijective_basic [IsAlgClosed k] [IsReduced A]
    (hprincipal : PrincipalOpenEquivalence.{u}) (a : A) :
    Function.Bijective (sectionEvaluation (π := π) (hπ := hπ) (basicOpen a)) := by
  let e := coordinateRingEquiv π hπ
  obtain ⟨b, rfl⟩ := e.surjective a
  let U := basicOpen (e b)
  let hU : classicalOpen π hπ U = distinguishedOpen b := classicalOpen_basicOpen b
  let castRing : regularFunctions (distinguishedOpen b) ≃+* regularFunctions (classicalOpen π hπ U) :=
    RingEquiv.cast (R := fun W => ↥(regularFunctions W)) hU.symm
  let hM : (Submonoid.powers b).map e.toRingEquiv.toMonoidHom = Submonoid.powers (e b) :=
    Submonoid.map_powers _ _
  let locIso : Localization.Away b ≃+* spectrumSections U :=
    IsLocalization.ringEquivOfRingEquiv _ _ e.toRingEquiv hM
  have comm : (sectionEvaluation U).comp locIso.toRingHom =
      castRing.toRingHom.comp (fractionEvaluation b).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    apply RingHom.ext
    intro c
    apply Subtype.ext
    funext x
    change (sectionEvaluation U (locIso (algebraMap _ _ c))).val x =
      (castRing (fractionEvaluation b (algebraMap _ _ c))).val x
    have hl : locIso (algebraMap _ _ c) = algebraMap A (spectrumSections U) (e c) :=
      IsLocalization.ringEquivOfRingEquiv_eq hM c
    rw [hl, fractionEvaluation_algebraMap]
    calc
      _ = pointEvaluation π hπ x.val (e c) := sectionValue_algebraMap U (e c) x
      _ = eval x.val c := pointEvaluation_coordinate x.val c
      _ = _ := (cast_regularFunctions_apply hU.symm (coordinateEvaluation (distinguishedOpen b) c) x).symm
  obtain ⟨q, hq⟩ := hprincipal (Z := presentedSet π) b
  have hb : Function.Bijective (fractionEvaluation b) := hq ▸ q.bijective
  have hc : Function.Bijective (sectionEvaluation (π := π) (hπ := hπ) U ∘ locIso) := by
    change Function.Bijective (((sectionEvaluation (π := π) (hπ := hπ) U).comp locIso.toRingHom :
      Localization.Away b →+* regularFunctions (classicalOpen π hπ U)))
    rw [comm]
    exact castRing.bijective.comp hb
  exact ⟨hc.1.of_comp_right locIso.surjective, Function.Surjective.of_comp hc.2⟩

/-- Principal preimages agree on principal intersections, so the spectrum
sheaf glues them to a preimage on the given open. -/
private theorem sectionEvaluation_bijective [IsAlgClosed k] [IsReduced A]
    (hprincipal : PrincipalOpenEquivalence.{u}) (U : Opens (PrimeSpectrum A)) :
    Function.Bijective (sectionEvaluation (π := π) (hπ := hπ) U) := by
  classical
  let B (i : {a : A // basicOpen a ≤ U}) := basicOpen i.val
  have hcover (p : PrimeSpectrum A) (hp : p ∈ U) : ∃ i, p ∈ B i := by
    obtain ⟨_, ⟨a, rfl⟩, hpa, ha⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp U.isOpen
    exact ⟨⟨a, ha⟩, hpa⟩
  have hle : U ≤ iSup B := fun p hp => Opens.mem_iSup.mpr (hcover p hp)
  have hb (i : {a : A // basicOpen a ≤ U}) := sectionEvaluation_bijective_basic (π := π) (hπ := hπ) hprincipal i.val
  constructor
  · intro s t hst
    refine (Spec.structureSheaf A).eq_of_locally_eq' B U (fun i => homOfLE i.property) hle s t
      (fun i => (hb i).1 ?_)
    change sectionEvaluation (B i) ((spectrumPresheaf A).map (homOfLE i.property).op s) =
      sectionEvaluation (B i) ((spectrumPresheaf A).map (homOfLE i.property).op t)
    rw [sectionEvaluation_restrict i.property s, sectionEvaluation_restrict i.property t, hst]
  · intro t
    let r (i : {a : A // basicOpen a ≤ U}) : regularFunctions (classicalOpen π hπ (B i)) :=
      restrict (show classicalOpen π hπ (B i) ≤ classicalOpen π hπ U from
        fun _ hx => i.property hx) t
    choose s hs using fun i => (hb i).2 (r i)
    have hcompat : TopCat.Presheaf.IsCompatible (spectrumPresheaf A) B s := by
      intro i j
      have hinj : Function.Injective (sectionEvaluation (π := π) (hπ := hπ) (B i ⊓ B j)) := by
        change Function.Injective (sectionEvaluation (basicOpen i.val ⊓ basicOpen j.val))
        rw [← PrimeSpectrum.basicOpen_mul]
        exact (sectionEvaluation_bijective_basic (π := π) (hπ := hπ) hprincipal _).1
      apply hinj
      have hi := sectionEvaluation_restrict (π := π) (hπ := hπ) (V := B i ⊓ B j) inf_le_left (s i)
      have hj := sectionEvaluation_restrict (π := π) (hπ := hπ) (V := B i ⊓ B j) inf_le_right (s j)
      change sectionEvaluation (B i ⊓ B j) ((spectrumPresheaf A).map (homOfLE inf_le_left).op (s i)) =
        sectionEvaluation (B i ⊓ B j) ((spectrumPresheaf A).map (homOfLE inf_le_right).op (s j))
      rw [hi, hj, hs i, hs j]
      rfl
    obtain ⟨g, hg, _⟩ :=
      (Spec.structureSheaf A).existsUnique_gluing' B U (fun i => homOfLE i.property) hle s hcompat
    refine ⟨g, Subtype.ext (funext fun x => ?_)⟩
    obtain ⟨i, hi⟩ := hcover (spectrumPoint π hπ x.val) x.property
    let y : classicalOpen π hπ (B i) := ⟨x.val, hi⟩
    have hg' := congrArg (fun z : spectrumSections (B i) => sectionValue π hπ (B i) z y) (hg i)
    have hs' := congrArg (fun z : regularFunctions (classicalOpen π hπ (B i)) => z.val y) (hs i)
    exact (sectionValue_restrict i.property g y).symm.trans (hg'.trans hs')

theorem section_comparison_conditional (hprincipal : PrincipalOpenEquivalence.{u}) :
    SectionComparison.{u,v} := by
  intro k A _ _ _ _ _ _ n π hπ
  let e (U : Opens (PrimeSpectrum A)) :=
    RingEquiv.ofBijective (sectionEvaluation (π := π) (hπ := hπ) U)
      (sectionEvaluation_bijective hprincipal U)
  refine ⟨e, fun _ _ _ => rfl, ?_, fun _ _ => sectionEvaluation_restrict⟩
  intro U a
  apply Subtype.ext
  funext x
  change sectionValue π hπ U (algebraMap A (spectrumSections U) (algebraMap k A a)) x = a
  rw [sectionValue_algebraMap]
  exact (pointEvaluation π hπ x.val).commutes a

private def comparedGerm (e : SectionEquivalences π hπ) (U : Opens (PrimeSpectrum A))
    (x : (presentedSet π).Points) (hx : spectrumPoint π hπ x ∈ U) :
    spectrumSections U →+* (regularRingPresheaf (presentedSet π)).stalk x :=
  ((regularRingPresheaf (presentedSet π)).germ (classicalOpen π hπ U) x hx).hom.comp
    (e U).toRingHom

private theorem comparedGerm_restrict {e : SectionEquivalences π hπ}
    (he : IsSectionComparison e) {U V : Opens (PrimeSpectrum A)} (h : V ≤ U)
    (x : (presentedSet π).Points) (hx : spectrumPoint π hπ x ∈ V) (s : spectrumSections U) :
    comparedGerm e V x hx ((spectrumPresheaf A).map (homOfLE h).op s) = comparedGerm e U x (h hx) s := by
  let F := regularRingPresheaf (presentedSet π)
  let h' : classicalOpen π hπ V ≤ classicalOpen π hπ U := fun _ hx => h hx
  change F.germ (classicalOpen π hπ V) x hx
    (e V ((spectrumPresheaf A).map (homOfLE h).op s)) =
    F.germ (classicalOpen π hπ U) x (h hx) (e U s)
  rw [he.2.2 U V h s]
  exact F.germ_res_apply (homOfLE h') x hx (e U s)

private def comparedConstant (e : SectionEquivalences π hπ) (x : (presentedSet π).Points) :
    A →+* (regularRingPresheaf (presentedSet π)).stalk x :=
  (comparedGerm e ⊤ x trivial).comp (algebraMap A (spectrumSections ⊤))

private theorem comparedGerm_algebraMap {e : SectionEquivalences π hπ}
    (he : IsSectionComparison e) (U : Opens (PrimeSpectrum A)) (x : (presentedSet π).Points)
    (hx : spectrumPoint π hπ x ∈ U) (a : A) :
    comparedGerm e U x hx (algebraMap A (spectrumSections U) a) = comparedConstant e x a := by
  have hle : U ≤ ⊤ := le_top
  have hmap : (spectrumPresheaf A).map (homOfLE hle).op (algebraMap A (spectrumSections ⊤) a) =
      algebraMap A (spectrumSections U) a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (StructureSheaf.algebraMap_self_map A (op U) (op ⊤) (homOfLE hle).op)) a
  rw [← hmap]
  exact comparedGerm_restrict he hle x hx _

/-- The section comparison sends each element outside the evaluation kernel
to a unit in the classical stalk, giving the map from the localized stalk. -/
private def stalkHom {e : SectionEquivalences π hπ} (he : IsSectionComparison e)
    (x : (presentedSet π).Points) :
    (spectrumPresheaf A).stalk (spectrumPoint π hπ x) →+* (regularRingPresheaf (presentedSet π)).stalk x :=
  IsLocalization.lift (M := (spectrumPoint π hπ x).asIdeal.primeCompl)
    (g := comparedConstant e x) fun a => by
      have ha : spectrumPoint π hπ x ∈ basicOpen a.val := a.property
      have hu := IsLocalization.Away.algebraMap_isUnit a.val
        (S := spectrumSections (basicOpen a.val))
      have hm := hu.map (comparedGerm e (basicOpen a.val) x ha)
      exact (comparedGerm_algebraMap he (basicOpen a.val) x ha a.val) ▸ hm

private theorem stalkHom_germ_basic {e : SectionEquivalences π hπ} (he : IsSectionComparison e)
    (x : (presentedSet π).Points) (a : A) (hx : spectrumPoint π hπ x ∈ basicOpen a)
    (s : spectrumSections (basicOpen a)) :
    stalkHom he x ((spectrumPresheaf A).germ (basicOpen a) (spectrumPoint π hπ x) hx s) =
      comparedGerm e (basicOpen a) x hx s := by
  let U := basicOpen a
  let p := spectrumPoint π hπ x
  have h : (stalkHom he x).comp ((spectrumPresheaf A).germ U p hx).hom = comparedGerm e U x hx := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro b
    change stalkHom he x ((spectrumPresheaf A).germ U p hx (algebraMap A (spectrumSections U) b)) =
      comparedGerm e U x hx (algebraMap A (spectrumSections U) b)
    have hg : (spectrumPresheaf A).germ U p hx (algebraMap A (spectrumSections U) b) =
        algebraMap A ((spectrumPresheaf A).stalk p) b := StructureSheaf.algebraMap_germ_apply U p hx b
    rw [hg, comparedGerm_algebraMap he U x hx b]
    exact IsLocalization.lift_eq _ _
  exact DFunLike.congr_fun h s

private theorem stalkHom_germ {e : SectionEquivalences π hπ} (he : IsSectionComparison e)
    (x : (presentedSet π).Points) (U : Opens (PrimeSpectrum A)) (hx : spectrumPoint π hπ x ∈ U)
    (s : spectrumSections U) :
    stalkHom he x ((spectrumPresheaf A).germ U (spectrumPoint π hπ x) hx s) = comparedGerm e U x hx s := by
  obtain ⟨_, ⟨a, rfl⟩, ha, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  calc
    _ = stalkHom he x ((spectrumPresheaf A).germ (basicOpen a) (spectrumPoint π hπ x) ha
        ((spectrumPresheaf A).map (homOfLE hle).op s)) :=
      congrArg (stalkHom he x) ((spectrumPresheaf A).germ_res_apply (homOfLE hle) _ ha s).symm
    _ = comparedGerm e (basicOpen a) x ha ((spectrumPresheaf A).map (homOfLE hle).op s) :=
      stalkHom_germ_basic he x a ha _
    _ = _ := comparedGerm_restrict he hle x ha s

private theorem stalkHom_bijective [IsAlgClosed k] [Algebra.FiniteType k A]
    {e : SectionEquivalences π hπ} (he : IsSectionComparison e) (x : (presentedSet π).Points) :
    Function.Bijective (stalkHom he x) := by
  let p := spectrumPoint π hπ x
  let F := regularRingPresheaf (presentedSet π)
  constructor
  · intro s t h
    obtain ⟨U, hxU, s, rfl⟩ := (spectrumPresheaf A).exists_germ_eq (x := p) s
    obtain ⟨V, hxV, t, rfl⟩ := (spectrumPresheaf A).exists_germ_eq (x := p) t
    rw [stalkHom_germ he x U hxU, stalkHom_germ he x V hxV] at h
    change F.germ (classicalOpen π hπ U) x hxU (e U s) =
      F.germ (classicalOpen π hπ V) x hxV (e V t) at h
    obtain ⟨W, hxW, iU, iV, hres⟩ := F.germ_eq x hxU hxV _ _ h
    obtain ⟨W', rfl⟩ := classicalOpen_surjective (π := π) (hπ := hπ) W
    have hU := (classicalOpen_le_iff (π := π) (hπ := hπ) W' U).mp iU.le
    have hV := (classicalOpen_le_iff (π := π) (hπ := hπ) W' V).mp iV.le
    have hres' : restrict iU.le (e U s) = restrict iV.le (e V t) := hres
    rw [← he.2.2 U W' hU s, ← he.2.2 V W' hV t] at hres'
    have heq := (e W').injective hres'
    exact ((spectrumPresheaf A).germ_res_apply (homOfLE hU) p hxW s).symm.trans
      ((congrArg (fun w : spectrumSections W' => (spectrumPresheaf A).germ W' p hxW w) heq).trans
        ((spectrumPresheaf A).germ_res_apply (homOfLE hV) p hxW t))
  · intro t
    obtain ⟨W, hxW, s, rfl⟩ := F.exists_germ_eq (x := x) t
    obtain ⟨U, rfl⟩ := classicalOpen_surjective (π := π) (hπ := hπ) W
    obtain ⟨g, hg⟩ := (e U).surjective s
    refine ⟨(spectrumPresheaf A).germ U p hxW g, ?_⟩
    rw [stalkHom_germ he x U hxW]
    exact congrArg (fun w : regularFunctions (classicalOpen π hπ U) =>
      F.germ (classicalOpen π hπ U) x hxW w) hg

theorem stalk_comparison_conditional (hprincipal : PrincipalOpenEquivalence.{u}) :
    StalkComparison.{u,v} := by
  intro k A _ _ _ _ _ _ n π hπ
  obtain ⟨e, he⟩ := section_comparison_conditional hprincipal π hπ
  refine ⟨e, he, fun x => ?_⟩
  let e' := Specs.SchemeFoundations.AffineStructureSheaf.stalkIso A (spectrumPoint π hπ x)
  refine ⟨e'.toRingEquiv.trans (RingEquiv.ofBijective (stalkHom he x) (stalkHom_bijective he x)),
    fun U hx s => ?_⟩
  change stalkHom he x (e' (e'.symm ((spectrumPresheaf A).germ U (spectrumPoint π hπ x) hx s))) =
    comparedGerm e U x hx s
  rw [AlgEquiv.apply_symm_apply]
  exact stalkHom_germ he x U hx s

end SchemeFoundations.AffineClosedPointComparison

universe v8_closure_3634772431301422_u0 v8_closure_3634772431301422_u1
theorem _root_.«SchemeFoundations».«AffineClosedPointComparison».«closed_point_topology» : _root_.«Specs».«SchemeFoundations».«AffineClosedPointComparison».«ClosedPointTopology».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1} :=
  @_root_.«SchemeFoundations».«AffineClosedPointComparison».«closed_point_topology_conditional».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1}
theorem _root_.«SchemeFoundations».«AffineClosedPointComparison».«coordinate_ring_comparison» : _root_.«Specs».«SchemeFoundations».«AffineClosedPointComparison».«CoordinateRingComparison».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1} :=
  @_root_.«SchemeFoundations».«AffineClosedPointComparison».«coordinate_ring_comparison_conditional».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1}
theorem _root_.«SchemeFoundations».«AffineClosedPointComparison».«reduced_finite_type_presentation» : _root_.«Specs».«SchemeFoundations».«AffineClosedPointComparison».«ReducedFiniteTypePresentation».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1} :=
  @_root_.«SchemeFoundations».«AffineClosedPointComparison».«reduced_finite_type_presentation_conditional».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1}
theorem _root_.«SchemeFoundations».«AffineClosedPointComparison».«section_comparison» : _root_.«Specs».«SchemeFoundations».«AffineClosedPointComparison».«SectionComparison».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1} :=
  @_root_.«SchemeFoundations».«AffineClosedPointComparison».«section_comparison_conditional».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1} (@_root_.«SchemeFoundations».«ClassicalRegularSheaf».«principal_open_equivalence».{v8_closure_3634772431301422_u0})
theorem _root_.«SchemeFoundations».«AffineClosedPointComparison».«stalk_comparison» : _root_.«Specs».«SchemeFoundations».«AffineClosedPointComparison».«StalkComparison».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1} :=
  @_root_.«SchemeFoundations».«AffineClosedPointComparison».«stalk_comparison_conditional».{v8_closure_3634772431301422_u0, v8_closure_3634772431301422_u1} (@_root_.«SchemeFoundations».«ClassicalRegularSheaf».«principal_open_equivalence».{v8_closure_3634772431301422_u0})
