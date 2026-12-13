import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Etale.Field
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaNormalCover
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSmoothNormal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Normalization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsor

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.EtaTorsor
open Specs.SchemeFoundations.NormalSchemes
open scoped AlgebraicGeometry nonZeroDivisors
universe u
noncomputable section
namespace GeoVolumeTwo.EtaNormalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- For each field, IsIntegralClosure.finite uses the dual basis of the trace
form. The integral closure in the product embeds into the product of these
finite modules, including for a disconnected cover. -/
theorem traceFinite : Specs.GeoVolumeTwo.EtaNormalCover.traceFinite.{u} := by
  intro B _ _ _ _ ι _ L _ _ _ _ _ _
  have : ∀ i, Module.Finite B (integralClosure B (L i)) :=
    fun i => IsIntegralClosure.finite B (FractionRing B) (L i) _
  exact Normalization.finitePiClosure L

theorem localization : Specs.GeoVolumeTwo.EtaNormalCover.localization.{u} := by
  intro R S Rf Sf _ _ _ _ _ _ _ _ _ _ _ M _ _ _ _ _
  exact IsLocalization.integralClosure M

section
variable {X T : Scheme.{u}} (p : T ⟶ X) [QuasiCompact p] [QuasiSeparated p]
  {M : Type u} [Group M] (r : M → (T ⟶ T))

theorem extendAction (hr : RightLaws r) (hp : ∀ m, r m ≫ p = p) :
    ∃ s : M → (p.normalization ⟶ p.normalization), RightLaws s ∧
    (∀ m, s m ≫ p.fromNormalization = p.fromNormalization ∧
      p.toNormalization ≫ s m = r m ≫ p.toNormalization) := by
  let s (m : M) := p.normalizationDesc (r m ≫ p.toNormalization) p.fromNormalization
    (by simp [hp])
  have hs (m : M) : s m ≫ p.fromNormalization = p.fromNormalization :=
    p.normalizationDesc_comp ..
  have ht (m : M) : p.toNormalization ≫ s m = r m ≫ p.toNormalization :=
    p.toNormalization_normalizationDesc ..
  refine ⟨s, ⟨?_, ?_⟩, fun m => ⟨hs m, ht m⟩⟩
  · apply Scheme.Hom.normalization.hom_ext p _ _ p.fromNormalization
    · simp [ht, hr.1]
    · exact hs _
    · simp
  · intro m n
    apply Scheme.Hom.normalization.hom_ext p _ _ p.fromNormalization
    · rw [ht, hr.2, ← Category.assoc, ht, Category.assoc, Category.assoc, ht]
    · exact hs _
    · rw [Category.assoc, hs, hs]
end

private lemma preirreducible_of_local {W : Type*} [TopologicalSpace W] [ConnectedSpace W]
    (h : ∀ x : W, ∃ V : Set W, x ∈ V ∧ IsOpen V ∧ IsIrreducible V) :
    PreirreducibleSpace W := by
  refine (preirreducibleSpace_iff_open_dense W).mpr fun U hu hn => ?_
  have hc : IsClopen (closure U) := by
    refine ⟨isClosed_closure, isOpen_iff_forall_mem_open.mpr fun x hx => ?_⟩
    obtain ⟨V,hxv,hv,hi⟩ := h x
    have hm := mem_closure_iff_nhds.mp hx V (hv.mem_nhds hxv)
    exact ⟨V, (subset_closure_inter_of_isPreirreducible_of_isOpen hi.2 hu hm).trans
      (closure_mono Set.inter_subset_right), hv, hxv⟩
  exact dense_iff_closure_eq.mpr (hc.eq_univ (hn.mono subset_closure))

/-- Clopen irreducible components on smooth affine charts give open irreducible
neighborhoods. Normality of the stalks also holds without Noetherianity. -/
lemma smoothLocal (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) [Smooth f] (x : X) :
    isNormalAt X x ∧ ∃ V : Set X, x ∈ V ∧ IsOpen V ∧ IsIrreducible V := by
  obtain ⟨_, ⟨U,hU,rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R := Γ(Spec (.of A), ⊤)
  let e : R ≃+* A := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have : IsDomain R := e.injective.isDomain
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.symm
  let l : U ≤ f ⁻¹ᵁ ⊤ := by simp
  let : Algebra R Γ(X,U) := (f.appLE ⊤ U l).hom.toAlgebra
  have : Algebra.Smooth R Γ(X,U) :=
    RingHom.smooth_algebraMap.mp (f.smooth_appLE (isAffineOpen_top _) hU l)
  let q := hU.primeIdealOf ⟨x,hx⟩
  obtain ⟨hn, _, hc, _⟩ := EtaSmoothNormal.smoothNormal R Γ(X,U)
  constructor
  · let := X.presheaf.algebra_section_stalk (⟨x,hx⟩ : U)
    have : IsLocalization.AtPrime (X.presheaf.stalk x) q.asIdeal :=
      hU.isLocalization_stalk ⟨x,hx⟩
    obtain ⟨hd,hi⟩ := hn q.asIdeal
    let a := IsLocalization.algEquiv q.asIdeal.primeCompl (X.presheaf.stalk x)
      (Localization.AtPrime q.asIdeal)
    exact ⟨a.injective.isDomain, IsIntegrallyClosed.of_equiv a.symm.toRingEquiv⟩
  · let C := irreducibleComponent q
    have ho : IsOpen C := (hc _ (irreducibleComponent_mem_irreducibleComponents q)).2
    exact ⟨hU.fromSpec '' C, ⟨q,mem_irreducibleComponent,hU.fromSpec_primeIdealOf ⟨x,hx⟩⟩,
      hU.fromSpec.isOpenEmbedding.isOpenMap _ ho,
      isIrreducible_irreducibleComponent.image _ hU.fromSpec.continuous.continuousOn⟩

theorem total : Specs.GeoVolumeTwo.EtaNormalCover.total.{u} := by
  intro A _ _ _ _ X f _ _ _ _
  have h := smoothLocal A X f
  have hn : isNormal X := fun x => (h x).1
  have : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x => (hn x).1
  have := isReduced_of_isReduced_stalk X
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace f f.isOpenMap
  have := preirreducible_of_local (fun x => (h x).2)
  have : IrreducibleSpace X := { toNonempty := inferInstance }
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced X, hn⟩


lemma Chart.finite {B C : Type u} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [IsNoetherianRing B] [CommRing C] [Algebra B C] (h : Chart B C) :
    Module.Finite B (integralClosure B C) := by
  obtain ⟨ι, fi, L, fl, ak, ab, st, hf, a, ha, -, -⟩ := h
  have : ∀ i, Module.Finite (FractionRing B) (L i) := fun i => (hf i).1
  have : ∀ i, Algebra.IsSeparable (FractionRing B) (L i) := fun i => (hf i).2
  have := traceFinite B ι L
  let b : integralClosure B C →ₐ[B] integralClosure B (∀ i, L i) :=
    (a.comp (integralClosure B C).val).codRestrict _ (fun x => x.property.map a)
  exact Module.Finite.of_injective b.toLinearMap fun x y hxy =>
    Subtype.ext (ha (congrArg Subtype.val hxy))

lemma closedSections {X : Scheme.{u}} [IsIntegral X] (hn : isNormal X)
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) : IsIntegrallyClosed Γ(X,U) := by
    apply IsIntegrallyClosed.of_localization_maximal
    intro P _ hp
    let q : PrimeSpectrum Γ(X,U) := ⟨P, hp.isPrime⟩
    have hv : hU.fromSpec q ∈ U := by
      have hq : hU.fromSpec q ∈ hU.fromSpec.opensRange := Set.mem_range_self q
      rwa [hU.opensRange_fromSpec] at hq
    let := X.presheaf.algebra_section_stalk (⟨_,hv⟩ : U)
    have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec q)) P :=
      hU.isLocalization_stalk' q hv
    have : IsIntegrallyClosed (X.presheaf.stalk (hU.fromSpec q)) := (hn _).2
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk (hU.fromSpec q))
        (Localization.AtPrime P)).toRingEquiv

lemma finite_of_charts {X T : Scheme.{u}} (p : T ⟶ X) [QuasiCompact p] [QuasiSeparated p]
    [IsIntegral X] [IsLocallyNoetherian X] (hn : isNormal X)
    (h : ∀ U : X.Opens, ∀ [Nonempty U], IsAffineOpen U →
      ∃ _ : IsDomain Γ(X,U), letI := (p.app U).hom.toAlgebra
      Chart Γ(X,U) Γ(T,p ⁻¹ᵁ U)) : IsFinite p.fromNormalization := by
  refine { toIsAffineHom := inferInstance, finite_app := fun U hU => ?_ }
  rcases U.1.eq_empty_or_nonempty with h0 | hu
  · have h0 : U = ⊥ := SetLike.ext' h0
    subst U
    have : Subsingleton Γ(p.normalization, p.fromNormalization ⁻¹ᵁ ⊥) := by
      rw [Scheme.Hom.preimage_bot]
      infer_instance
    exact RingHom.Finite.of_surjective _ fun b => ⟨0, Subsingleton.elim _ b⟩
  let : Nonempty U := by simpa using hu
  obtain ⟨hd,hc⟩ := h U hU
  let := (p.app U).hom.toAlgebra
  have := closedSections hn U hU
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  rw [p.fromNormalization_app hU]
  exact (p.normalizationObjIso hU).symm.commRingCatIsoToRingEquiv.finite.comp
    (RingHom.finite_algebraMap.mpr (Chart.finite hc))


private def LocallyNormal (R : Type u) [CommRing R] : Prop :=
  ∀ q : PrimeSpectrum R, IsDomain (Localization.AtPrime q.asIdeal) ∧
    IsIntegrallyClosed (Localization.AtPrime q.asIdeal)

private lemma localTransfer {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : LocallyNormal S) : LocallyNormal R := by
  intro q
  let t := PrimeSpectrum.comap e.symm.toRingHom q
  have he : q.asIdeal = t.asIdeal.comap e := by
    ext x
    change x ∈ q.asIdeal ↔ e.symm (e x) ∈ q.asIdeal
    rw [e.symm_apply_apply]
  let a := Localization.localRingEquiv q.asIdeal t.asIdeal e he
  obtain ⟨hd,hi⟩ := h t
  exact ⟨a.injective.isDomain, IsIntegrallyClosed.of_equiv a.symm⟩

private lemma localPi {ι : Type u} [Finite ι] (R : ι → Type u)
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] [∀ i, IsIntegrallyClosed (R i)] :
    LocallyNormal (∀ i, R i) := by
  intro t
  obtain ⟨i,q,rfl⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq t
  let a := RingEquiv.ofBijective (Localization.AtPrime.mapPiEvalRingHom (R := R) q.asIdeal)
    (Localization.AtPrime.mapPiEvalRingHom_bijective _)
  have : IsIntegrallyClosed (Localization.AtPrime q.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ q.asIdeal.primeCompl (fun _ ha =>
      mem_nonZeroDivisors_iff_ne_zero.mpr fun h => ha (h.symm ▸ q.asIdeal.zero_mem))
  exact ⟨a.injective.isDomain, IsIntegrallyClosed.of_equiv a.symm⟩

/-- The integral elements in the product of fields already lie in C. Thus the
relative closure is the product of the ordinary integral closures. -/
private lemma Chart.normal {B C : Type u} [CommRing B] [IsDomain B]
    [CommRing C] [Algebra B C] (h : Chart B C) : LocallyNormal (integralClosure B C) := by
  obtain ⟨ι, fi, L, fl, ak, ab, st, hf, a, ha, -, hs⟩ := h
  have : ∀ i, Module.Finite (FractionRing B) (L i) := fun i => (hf i).1
  have : ∀ i, IsIntegrallyClosed (integralClosure B (L i)) :=
    fun i => integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing B)
  let b : integralClosure B C →+* (∀ i, integralClosure B (L i)) :=
    { toFun := fun x i => ⟨a x.val i, (Normalization.integralPi (a x.val)).mp (x.property.map a) i⟩
      map_zero' := by ext i; change a 0 i = 0; rw [map_zero]; rfl
      map_one' := by ext i; change a 1 i = 1; rw [map_one]; rfl
      map_add' := by intro x y; ext i; change a (x.val + y.val) i = _; rw [map_add]; rfl
      map_mul' := by intro x y; ext i; change a (x.val * y.val) i = _; rw [map_mul]; rfl }
  have hb : Function.Bijective b := by
    refine ⟨fun x y hxy => Subtype.ext (ha (funext fun i =>
      congrArg Subtype.val (congrFun hxy i))), fun y => ?_⟩
    have hy := (Normalization.integralPi (fun i => (y i).val)).mpr (fun i => (y i).property)
    obtain ⟨x,hx⟩ := hs _ hy
    refine ⟨⟨x,(isIntegral_algHom_iff a ha).mp (hx.symm ▸ hy)⟩, ?_⟩
    exact funext fun i => Subtype.ext (congrFun hx i)
  exact localTransfer (RingEquiv.ofBijective b hb) (localPi _)

lemma normal_of_charts {X T : Scheme.{u}} (p : T ⟶ X) [QuasiCompact p] [QuasiSeparated p]
    (h : ∀ U : X.Opens, ∀ [Nonempty U], IsAffineOpen U →
      ∃ _ : IsDomain Γ(X,U), letI := (p.app U).hom.toAlgebra
      Chart Γ(X,U) Γ(T,p ⁻¹ᵁ U)) : isNormal p.normalization := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (p.fromNormalization x)) isOpen_univ
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  obtain ⟨hd,hc⟩ := h U hU
  let := (p.app U).hom.toAlgebra
  let W := p.fromNormalization ⁻¹ᵁ U
  let y : W := ⟨x,hx⟩
  let hW := hU.preimage p.fromNormalization
  let := p.normalization.presheaf.algebra_section_stalk y
  let := hW.isLocalization_stalk y
  let q := hW.primeIdealOf y
  obtain ⟨hd',hi⟩ := localTransfer (p.normalizationObjIso hU).commRingCatIsoToRingEquiv
    (Chart.normal hc) q
  let e := IsLocalization.algEquiv q.asIdeal.primeCompl (p.normalization.presheaf.stalk x)
    (Localization.AtPrime q.asIdeal)
  exact ⟨e.injective.isDomain, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

open TensorProduct
open private generic_closed from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSmoothNormal

private lemma chartOfSplit (B C D : Type u) [CommRing B] [IsDomain B] [CommRing C]
    [Algebra B C] [CommRing D] [Algebra C D] [Algebra B D] [IsScalarTower B C D]
    [Algebra (FractionRing B) D] [IsScalarTower B (FractionRing B) D]
    [Algebra.Etale (FractionRing B) D] [IsIntegrallyClosedIn C D]
    [IsLocalization (Algebra.algebraMapSubmonoid C B⁰) D] : Chart B C := by
  classical
  let K := FractionRing B
  obtain ⟨ι, fi, L, fl, ak, e, hs⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod K D).mp inferInstance
  let ab : ∀ i, Algebra B (L i) := fun i =>
    ((algebraMap K (L i)).comp (algebraMap B K)).toAlgebra
  have st : ∀ i, IsScalarTower B K (L i) := fun i => .of_algebraMap_eq' rfl
  have : Module.Finite K D := Algebra.FormallyUnramified.finite_of_free K D
  have : Module.Finite K (∀ i, L i) := Module.Finite.of_surjective e.toLinearMap e.surjective
  have hf (i : ι) : Module.Finite K (L i) := by
    refine Module.Finite.of_surjective (Pi.evalAlgHom K L i).toLinearMap ?_
    intro x
    exact ⟨Pi.single i x, Pi.single_eq_same _ _⟩
  let d := e.restrictScalars B
  let a := d.toAlgHom.comp (IsScalarTower.toAlgHom B C D)
  have hi := (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn C D)).1
  refine ⟨ι, fi, L, fl, ak, ab, st, fun i => ⟨hf i, hs i⟩, a, d.injective.comp hi, ?_, ?_⟩
  · let := a.toRingHom.toAlgebra
    exact IsLocalization.isLocalization_of_algEquiv _ (show D ≃ₐ[C] (∀ i, L i) from
      { d.toRingEquiv with commutes' := fun _ => rfl })
  · intro x hx
    have hi : _root_.IsIntegral B (d.symm x) := hx.map d.symm.toAlgHom
    obtain ⟨c,hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
      (show _root_.IsIntegral C (d.symm x) from hi.tower_top)
    exact ⟨c,(congrArg d hc).trans (d.apply_symm_apply x)⟩

private lemma chartTower (B R C D : Type u) [CommRing B] [IsDomain B]
    [CommRing R] [Algebra B R] [CommRing C] [Algebra R C] [Algebra B C] [IsScalarTower B R C]
    [CommRing D] [Algebra R D] [Algebra C D] [IsScalarTower R C D]
    [Algebra R (FractionRing B)] [IsScalarTower B R (FractionRing B)]
    [Algebra (FractionRing B) D] [IsScalarTower R (FractionRing B) D]
    [Algebra.Etale (FractionRing B) D] [IsIntegrallyClosedIn C D]
    [IsLocalization (Algebra.algebraMapSubmonoid C B⁰) D] : Chart B C := by
  let K := FractionRing B
  let : Algebra B D := ((algebraMap K D).comp (algebraMap B K)).toAlgebra
  have : IsScalarTower B K D := IsScalarTower.of_algebraMap_eq' (R := B) (S := K) (A := D) rfl
  have : IsScalarTower B C D := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq B K D, IsScalarTower.algebraMap_eq B R K,
      IsScalarTower.algebraMap_eq B R C, ← RingHom.comp_assoc, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R K D, ← IsScalarTower.algebraMap_eq R C D]
  exact chartOfSplit B C D

/-- Here B is a chart of X and R is its restriction to the generic fibre.
Étaleness over R implies integral closedness of C in its generic algebra
by smooth base change of integral closure. -/
lemma chartOfEtaleLocalization (B R C : Type u) [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] [CommRing R] [Algebra B R] [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower B R C] (M : Submonoid B) (hm : M ≤ B⁰)
    [IsLocalization M R] [Algebra.Etale R C] : Chart B C := by
  let K := FractionRing B
  let := IsLocalization.localizationAlgebraOfSubmonoidLe R K M B⁰ hm
  have := IsLocalization.localization_isScalarTower_of_submonoid_le R K M B⁰ hm
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hm
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R M hm
  have : IsFractionRing R K := IsFractionRing.isFractionRing_of_isLocalization M R K hm
  let D := K ⊗[R] C
  let : Algebra C D := Algebra.TensorProduct.rightAlgebra
  have : IsIntegrallyClosedIn C D :=
    (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid C R⁰)
      (C ⊗[R] FractionRing R) D).isIntegrallyClosedIn.mp
      (generic_closed R C toIntegralClosure_bijective_of_smooth)
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid R B⁰) K :=
    IsLocalization.isLocalization_of_submonoid_le R K M B⁰ hm
  have : IsLocalization (Algebra.algebraMapSubmonoid C B⁰) D := by
    have he : Algebra.algebraMapSubmonoid C B⁰ =
        Algebra.algebraMapSubmonoid C (Algebra.algebraMapSubmonoid R B⁰) := by
      unfold Algebra.algebraMapSubmonoid
      rw [IsScalarTower.algebraMap_eq B R C]
      exact (Submonoid.map_map B⁰ (algebraMap R C).toMonoidHom (algebraMap B R).toMonoidHom).symm
    rw [he]
    infer_instance
  exact chartTower B R C D


private lemma locPushout (A : Type u) [CommRing A] [IsDomain A] {B R : CommRingCat.{u}}
    (a : CommRingCat.of A ⟶ B) (b : B ⟶ R) (c : CommRingCat.of (FractionRing A) ⟶ R)
    (h : IsPushout a (CommRingCat.ofHom (algebraMap A (FractionRing A))) b c) :
    letI := b.hom.toAlgebra
    IsLocalization (Submonoid.map a.hom A⁰) R := by
  let : Algebra A B := a.hom.toAlgebra
  let : Algebra B R := b.hom.toAlgebra
  let : Algebra (FractionRing A) R := c.hom.toAlgebra
  let : Algebra A R := (a ≫ b).hom.toAlgebra
  have : IsScalarTower A B R := .of_algebraMap_eq' rfl
  have : IsScalarTower A (FractionRing A) R :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  exact (Algebra.isLocalization_iff_isPushout A⁰ (FractionRing A)).mpr
    (CommRingCat.isPushout_iff_isPushout.mp h)

section Generic
variable (A : Type u) [CommRing A] [IsDomain A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
local notation "j" => pullback.fst f η

omit [IsDomain A] in
lemma genericDominant [Smooth f] : IsDominant j := by
  constructor
  change Dense (Set.range (pullback.fst f η))
  rw [Scheme.Pullback.range_fst, dense_iff_closure_eq,
    ← f.isOpenMap.preimage_closure_eq_closure_preimage f.continuous]
  have he : closure (Set.range η) = Set.univ := by
    change closure (Set.range (PrimeSpectrum.comap (algebraMap A (FractionRing A)))) = _
    rw [PrimeSpectrum.closure_range_comap, (RingHom.injective_iff_ker_eq_bot _).mp
      (IsFractionRing.injective A (FractionRing A))]
    simp
  rw [he, Set.preimage_univ]

lemma genericLocalization (U : X.Opens) (hu : IsAffineOpen U) :
    letI := ((j).app U).hom.toAlgebra
    ∃ M : Submonoid Γ(X,U), IsLocalization M Γ(pullback f η, j ⁻¹ᵁ U) := by
  let l : U ≤ f ⁻¹ᵁ ⊤ := by simp
  let k : (⊤ : (Spec (.of (FractionRing A))).Opens) ≤ η ⁻¹ᵁ ⊤ := by simp
  have eq : j ⁻¹ᵁ U = j ⁻¹ᵁ U ⊓ (pullback.snd f η) ⁻¹ᵁ ⊤ := by simp
  have h := (isIso_pushoutSection_iff (.of_hasPullback f η) k l eq).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hu)
  rw [Scheme.Hom.appLE_eq_app] at h
  let a := (Scheme.ΓSpecIso (.of A)).inv ≫ f.appLE ⊤ U l
  let c := (Scheme.ΓSpecIso (.of (FractionRing A))).inv ≫
    (pullback.snd f η).appLE ⊤ (j ⁻¹ᵁ U) (by simp)
  exact ⟨_, locPushout A a ((j).app U) c (h.of_iso (Scheme.ΓSpecIso (.of A)) (.refl _)
    (Scheme.ΓSpecIso (.of (FractionRing A))) (.refl _) (by simp [a])
    (Scheme.ΓSpecIso_naturality _) (by simp) (by simp [c]))⟩

lemma genericCharts [IsIntegral X] [Smooth f] (hn : isNormal X)
    {Y : Scheme.{u}} (q : Y ⟶ pullback f η) [IsFinite q] [Etale q]
    (U : X.Opens) [Nonempty U] (hu : IsAffineOpen U) :
    ∃ _ : IsDomain Γ(X,U), letI := ((q ≫ j).app U).hom.toAlgebra
    Chart Γ(X,U) Γ(Y,(q ≫ j) ⁻¹ᵁ U) := by
  refine ⟨inferInstance, ?_⟩
  let V := j ⁻¹ᵁ U
  have : IsAffineHom j := MorphismProperty.pullback_fst f η (inferInstance : IsAffineHom η)
  have hv : IsAffineOpen V := hu.preimage j
  let := ((j).app U).hom.toAlgebra
  let := (q.app V).hom.toAlgebra
  let : Algebra Γ(X,U) Γ(Y,q ⁻¹ᵁ V) := ((q ≫ j).app U).hom.toAlgebra
  have : IsScalarTower Γ(X,U) Γ(pullback f η,V) Γ(Y,q ⁻¹ᵁ V) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := closedSections hn U hu
  obtain ⟨M,hl⟩ := genericLocalization A f U hu
  have := genericDominant A f
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  have : Nontrivial Γ(pullback f η,V) := ((j).app_injective U).nontrivial
  have hm : M ≤ Γ(X,U)⁰ := by
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h
    subst x
    exact (IsLocalization.map_units Γ(pullback f η,V) (⟨0,hx⟩ : M)).ne_zero (map_zero _)
  have he := q.etale_appLE hv (hv.preimage q) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at he
  have : Algebra.Etale Γ(pullback f η,V) Γ(Y,q ⁻¹ᵁ V) := he
  exact chartOfEtaleLocalization Γ(X,U) Γ(pullback f η,V) Γ(Y,q ⁻¹ᵁ V) M hm

lemma genericModel [IsIntegrallyClosed A] [IsNoetherianRing A] [Smooth f]
    [GeometricallyConnected f] [QuasiCompact f] [IsSeparated f]
    {Y : Scheme.{u}} (q : Y ⟶ pullback f η) [IsFinite q] [Etale q] [Surjective q] :
    Model (q ≫ j) := by
  obtain ⟨hi, hn⟩ := total A X f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have hc := genericCharts A f hn q
  refine ⟨finite_of_charts _ hn hc, normal_of_charts _ hc, ?_, hc, fun U => inferInstance⟩
  have := genericDominant A f
  let p := q ≫ j
  have : IsDominant (p.toNormalization ≫ p.fromNormalization) := by
    rw [p.toNormalization_fromNormalization]
    infer_instance
  have := IsDominant.of_comp p.toNormalization p.fromNormalization
  exact (inferInstance : Surjective p.fromNormalization)

end Generic

/-- Every element integral over the localization becomes integral over B
after multiplication by an element of M. This recovers the given cover
from its normalization over B by localizing. -/
private lemma closurePushout {B R C : CommRingCat.{u}} (b : B ⟶ R) (c : R ⟶ C)
    (d : B ⟶ C) (hd : d = b ≫ c) (M : Submonoid B)
    (hl : letI := b.hom.toAlgebra; IsLocalization M R) (hc : c.hom.IsIntegral) :
    letI := d.hom.toAlgebra
    IsPushout (CommRingCat.ofHom (algebraMap B (integralClosure B C))) b
      (CommRingCat.ofHom (integralClosure B C).val.toRingHom) c := by
  let := b.hom.toAlgebra
  let := c.hom.toAlgebra
  let := d.hom.toAlgebra
  have : IsScalarTower B R C := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hd)
  let S := integralClosure B C
  have : IsLocalization (M.map (algebraMap B S)) C := by
    constructor
    constructor
    · rintro ⟨_,m,hm,rfl⟩
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B R C]
      exact (IsLocalization.map_units R (⟨m,hm⟩ : M)).map (algebraMap R C)
    · intro x
      obtain ⟨m,hm⟩ := _root_.IsIntegral.exists_multiple_integral_of_isLocalization
        M x (show _root_.IsIntegral R x from hc x)
      refine ⟨⟨⟨m • x,hm⟩,⟨algebraMap B S m, m, m.prop, rfl⟩⟩, ?_⟩
      change x * algebraMap S C (algebraMap B S m) = m • x
      rw [← IsScalarTower.algebraMap_apply, mul_comm, Submonoid.smul_def, Algebra.smul_def]
    · intro x y h
      exact ⟨1, by rw [show x = y from Subtype.ext h]⟩
  exact CommRingCat.isPushout_of_isLocalization (algebraMap B S) c.hom
    ((congrArg CommRingCat.Hom.hom hd.symm).trans (IsScalarTower.algebraMap_eq B S C)) M

section Cartesian
variable {X D T : Scheme.{u}} (j : D ⟶ X) (q : T ⟶ D)
  [IsAffineHom j] [IsFinite q]

private lemma normalizationPushout (U : X.Opens) (hu : IsAffineOpen U)
    (hl : letI := (j.app U).hom.toAlgebra
          ∃ M : Submonoid Γ(X,U), IsLocalization M Γ(D,j ⁻¹ᵁ U)) :
    let p := q ≫ j
    IsPushout (p.fromNormalization.app U) (j.app U)
      (p.toNormalization.appLE _ (p ⁻¹ᵁ U) (by simp [← Scheme.Hom.comp_preimage]))
      (q.app (j ⁻¹ᵁ U)) := by
  let p := q ≫ j
  obtain ⟨M,hM⟩ := hl
  have H := closurePushout (j.app U) (q.app (j ⁻¹ᵁ U)) (p.app U) rfl M hM
    (IsIntegralHom.isIntegral_app q _ (hu.preimage j))
  refine H.of_iso (.refl _) (p.normalizationObjIso hu).symm (.refl _) (.refl _)
    ?_ (by simp) ?_ (by simp)
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp]
    exact (p.fromNormalization_app hu).symm
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    exact p.normalizationObjIso_hom_val hu

private lemma cartesianOfPushouts {N : Scheme.{u}} (g : N ⟶ X) [IsAffineHom g]
    (a : T ⟶ N) (w : a ≫ g = q ≫ j)
    (h : ∀ (U : X.Opens), IsAffineOpen U →
      IsPushout (g.app U) (j.app U)
        (a.appLE (g ⁻¹ᵁ U) ((q ≫ j) ⁻¹ᵁ U) (by rw [← w]; exact le_rfl))
        (q.app (j ⁻¹ᵁ U))) :
    IsPullback q a j g := by
  let b := pullback.lift a q w
  have hb : b ≫ pullback.fst g j = a := pullback.lift_fst ..
  have hb' : b ≫ pullback.snd g j = q := pullback.lift_snd ..
  have : IsAffineHom (pullback.snd g j) := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsAffineHom b := by
    apply MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated)
      b (pullback.snd g j)
    · infer_instance
    · rw [hb']; infer_instance
  suffices IsIso b from (IsPullback.of_iso_pullback ⟨w⟩ (asIso b) hb hb').flip
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro x
  obtain ⟨_,⟨U,hu,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((pullback.snd g j ≫ j) x)) isOpen_univ
  let W := (pullback.snd g j) ⁻¹ᵁ (j ⁻¹ᵁ U)
  have hw : W = (pullback.fst g j) ⁻¹ᵁ (g ⁻¹ᵁ U) ⊓ (pullback.snd g j) ⁻¹ᵁ (j ⁻¹ᵁ U) := by
    unfold W
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition, inf_idem]
  have H := (isIso_pushoutSection_iff (.of_hasPullback g j) le_rfl le_rfl hw).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ hu (hu.preimage j) (hu.preimage g))
  have hw' : (q ≫ j) ⁻¹ᵁ U = b ⁻¹ᵁ W := by
    unfold W
    rw [← Scheme.Hom.comp_preimage b, hb', Scheme.Hom.comp_preimage]
  refine ⟨W,hx,(isIso_morphismRestrict_iff_isIso_app b
    ((hu.preimage j).preimage (pullback.snd g j))).mpr ?_⟩
  rw [Scheme.Hom.app_eq_appLE, ← b.appLE_congr hw'.le rfl hw' (fun f => IsIso f)]
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app] at H
  suffices b.appLE W _ hw'.le = (H.isoIsPushout _ _ (h U hu)).hom by rw [this]; infer_instance
  apply H.hom_ext
  · rw [IsPushout.inl_isoIsPushout_hom, Scheme.Hom.appLE_comp_appLE]
    simp [hb]
  · rw [IsPushout.inr_isoIsPushout_hom, Scheme.Hom.appLE_comp_appLE]
    simp [hb', Scheme.Hom.appLE_eq_app]

lemma genericCartesian
    (hl : ∀ (U : X.Opens), IsAffineOpen U → letI := (j.app U).hom.toAlgebra
          ∃ M : Submonoid Γ(X,U), IsLocalization M Γ(D,j ⁻¹ᵁ U)) :
    IsPullback q (q ≫ j).toNormalization j (q ≫ j).fromNormalization :=
  cartesianOfPushouts j q _ _ (Scheme.Hom.toNormalization_fromNormalization _)
    (fun U hu => normalizationPushout j q U hu (hl U hu))

end Cartesian

private lemma isoClosure {B R : Type u} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [CommRing R] [Algebra B R] (M : Submonoid B) [IsLocalization M R]
    (hin : Function.Injective (algebraMap B R)) :
    IsIso (CommRingCat.ofHom (algebraMap B (integralClosure B R))) := by
  have : Nontrivial R := hin.nontrivial
  have hm : M ≤ B⁰ := by
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h
    subst x
    exact (IsLocalization.map_units R (⟨0,hx⟩ : M)).ne_zero (map_zero _)
  let K := FractionRing B
  let := IsLocalization.localizationAlgebraOfSubmonoidLe R K M B⁰ hm
  have := IsLocalization.localization_isScalarTower_of_submonoid_le R K M B⁰ hm
  have : IsFractionRing R K := IsFractionRing.isFractionRing_of_isLocalization M R K hm
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hm
  have : IsIntegrallyClosedIn B R :=
    (IsScalarTower.toAlgHom B R K).isIntegrallyClosedIn
      (IsFractionRing.injective R K) (inferInstance : IsIntegrallyClosed B)
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y h =>
    hin (congrArg Subtype.val h), fun b => ?_⟩
  obtain ⟨x,hx⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral b.property
  exact ⟨x,Subtype.ext hx⟩

/-- On a normal integral total space, normalizing in the generic fibre is
the identity. Smooth pullback of this fact will give uniqueness. -/
lemma genericClosed (A : Type u) [CommRing A] [IsDomain A] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of A)) [Smooth f] (hn : isNormal X) :
    IsIso (pullback.fst f (Spec.map
      (CommRingCat.ofHom (algebraMap A (FractionRing A))))).fromNormalization := by
  let j := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))))
  have := genericDominant A f
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro x
  obtain ⟨_,⟨U,hu,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let : Nonempty U := ⟨⟨_,hx⟩⟩
  have := closedSections hn U hu
  let := (j.app U).hom.toAlgebra
  obtain ⟨M,hM⟩ := genericLocalization A f U hu
  have := isoClosure (B := Γ(X,U)) (R := Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))),j ⁻¹ᵁ U)) M (j.app_injective U)
  refine ⟨U,hx,(isIso_morphismRestrict_iff_isIso_app j.fromNormalization hu).mpr ?_⟩
  rw [j.fromNormalization_app hu]
  infer_instance

section Lift
variable {X D Z : Scheme.{u}} (j : D ⟶ X) [QuasiCompact j] [QuasiSeparated j]
  [IsIso j.fromNormalization]

lemma smoothClosed (g : Z ⟶ X) [Smooth g] :
    IsIso (pullback.snd j g).fromNormalization := by
  rw [← j.normalizationPullback_snd g]
  infer_instance

lemma integralLift {W : Scheme.{u}} (g : W ⟶ X) [IsIntegralHom g]
    (a : D ⟶ W) (h : a ≫ g = j) :
    ∃! b : X ⟶ W, b ≫ g = 𝟙 _ ∧ j ≫ b = a := by
  let d := j.normalizationDesc a g h.symm
  refine ⟨inv j.fromNormalization ≫ d, ⟨?_,?_⟩, ?_⟩
  · simp [d]
  · rw [← Category.assoc, (IsIso.comp_inv_eq _).mpr j.toNormalization_fromNormalization.symm]
    exact j.toNormalization_normalizationDesc ..
  · rintro b ⟨hb,hb'⟩
    rw [IsIso.eq_inv_comp]
    apply Scheme.Hom.normalization.hom_ext j _ _ g
    · simp [d,hb']
    · simp [hb]
    · simp [d]


lemma integralLiftOver {T W : Scheme.{u}} (q : T ⟶ D) (a : T ⟶ Z)
    (g : Z ⟶ X) [Smooth g] (h : IsPullback q a j g)
    (v : W ⟶ Z) [IsIntegralHom v] (s : T ⟶ W) (hs : s ≫ v = a) :
    ∃! b : Z ⟶ W, b ≫ v = 𝟙 _ ∧ a ≫ b = s := by
  have := smoothClosed j g
  obtain ⟨b,⟨hb,hb'⟩,hu⟩ := integralLift (pullback.snd j g) v (h.isoPullback.inv ≫ s)
    (by rw [Category.assoc, hs, h.isoPullback_inv_snd])
  refine ⟨b,⟨hb,?_⟩,?_⟩
  · rw [← cancel_epi h.isoPullback.inv, ← Category.assoc, h.isoPullback_inv_snd, hb']
  · rintro c ⟨hc,hc'⟩
    exact hu _ ⟨hc, by rw [← h.isoPullback_inv_snd, Category.assoc, hc']⟩

/-- The universal map to a finite étale extension is invertible. The inverse
is a section obtained by lifting over the smooth target. -/
lemma uniqueDesc {T : Scheme.{u}} (q : T ⟶ D) (a : T ⟶ Z)
    (g : Z ⟶ X) [Etale g] [IsFinite g] (h : IsPullback q a j g)
    (p : T ⟶ X) [QuasiCompact p] [QuasiSeparated p] (hp : p = a ≫ g) :
    ∃! b : p.normalization ⟶ Z, IsIso b ∧ b ≫ g = p.fromNormalization ∧
      p.toNormalization ≫ b = a := by
  let d := p.normalizationDesc a g hp
  have hd : d ≫ g = p.fromNormalization := p.normalizationDesc_comp ..
  have he : p.toNormalization ≫ d = a := p.toNormalization_normalizationDesc ..
  obtain ⟨b,⟨hb,hb'⟩,-⟩ := integralLiftOver j q a g h d p.toNormalization he
  have hi : d ≫ b = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext p _ _ p.fromNormalization
    · rw [← Category.assoc, he, hb', Category.comp_id]
    · rw [← hd, Category.assoc, ← Category.assoc b, hb, Category.id_comp]
    · simp
  refine ⟨d, ⟨⟨b,hi,hb⟩, hd, he⟩, ?_⟩
  rintro c ⟨-,hc,hc'⟩
  exact Scheme.Hom.normalization.hom_ext p c d g (hc'.trans he.symm) hc hd

lemma uniqueModel {T : Scheme.{u}} (q : T ⟶ D) [QuasiCompact (q ≫ j)]
    [QuasiSeparated (q ≫ j)] (h : IsPullback q (q ≫ j).toNormalization j
      (q ≫ j).fromNormalization) : UniqueModel j q := by
  let p := q ≫ j
  refine ⟨h, ?_⟩
  intro U Z g _ _ a ha
  have := smoothClosed j U.ι
  let v := pullback.snd p U.ι
  let e := p.normalizationPullback U.ι
  have he : v.toNormalization ≫ e = pullback.map p U.ι p.fromNormalization U.ι
      p.toNormalization (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp [v,e]
  obtain ⟨b,⟨hi,hb,hb'⟩,hu⟩ := uniqueDesc (pullback.snd j U.ι) _ a g ha v
    (by rw [← ha.w]; simp [v,p])
  refine ⟨inv e ≫ b,⟨inferInstance,?_,?_⟩,?_⟩
  · rw [Category.assoc, hb, IsIso.inv_comp_eq]
    exact (p.normalizationPullback_snd U.ι).symm
  · rw [← he, Category.assoc, IsIso.hom_inv_id_assoc, hb']
  · rintro c ⟨hc,hg,ht⟩
    rw [IsIso.eq_inv_comp]
    exact hu _ ⟨inferInstance, by rw [Category.assoc, hg]; exact p.normalizationPullback_snd _,
      by rw [← Category.assoc, he]; exact ht⟩

end Lift

open GeoVolumeTwo.Etale
section Restriction
variable {X D : Scheme.{u}} (j : D ⟶ X) [QuasiCompact j] [QuasiSeparated j]
  [IsIso j.fromNormalization]

lemma finiteProduct (Y Z : X.Etale) [IsFinite Y.hom] [IsFinite Z.hom] :
    IsFinite (Y ⨯ Z).hom := by
  have H : IsPullback (prod.fst : Y ⨯ Z ⟶ Y).left (prod.snd : Y ⨯ Z ⟶ Z).left
      Y.hom Z.hom := Over.isPullback_of_binaryFan_isLimit _
        (isLimitOfHasBinaryProductOfPreservesLimit (Scheme.Etale.forget X) Y Z)
  have : IsFinite (prod.fst : Y ⨯ Z ⟶ Y).left := MorphismProperty.of_isPullback H.flip
    (inferInstance : IsFinite Z.hom)
  rw [← MorphismProperty.Over.w (prod.fst : Y ⨯ Z ⟶ Y)]
  infer_instance

/-- A map to a finite étale scheme is a section of its pullback. The integral
lifting property over the smooth source gives full faithfulness on restriction. -/
lemma restrictBijective (Y Z : X.Etale) [IsFinite Z.hom] :
    Function.Bijective (fun a : Y ⟶ Z => (change j).map a) := by
  let F := change j
  let l := pullback.fst Y.hom j
  let k := pullback.fst Z.hom j
  have sq : IsPullback (pullback.snd Y.hom j) l j Y.hom := (IsPullback.of_hasPullback _ _).flip
  have ex (a : F.obj Y ⟶ F.obj Z) : ∃! b : Y ⟶ Z, F.map b = a := by
    let v := pullback.fst Y.hom Z.hom
    have w : l ≫ Y.hom = a.left ≫ k ≫ Z.hom := by
      rw [show k ≫ Z.hom = pullback.snd Z.hom j ≫ j from pullback.condition, ← Category.assoc,
        show a.left ≫ pullback.snd Z.hom j = pullback.snd Y.hom j from MorphismProperty.Over.w a]
      exact pullback.condition
    let s := pullback.lift l (a.left ≫ k) w
    obtain ⟨t,⟨ht,ht'⟩,hu⟩ := integralLiftOver j _ _ _ sq v s (pullback.lift_fst ..)
    let b : Y ⟶ Z := MorphismProperty.Over.homMk (t ≫ pullback.snd _ _) (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, ht]; exact Category.id_comp _)
    refine ⟨b,?_,?_⟩
    · apply MorphismProperty.Over.Hom.ext
      apply pullback.hom_ext
      · change (F.map b).left ≫ k = a.left ≫ k
        rw [show (F.map b).left ≫ k = l ≫ b.left by simp [F,k,l,change]]
        change l ≫ t ≫ pullback.snd _ _ = _
        rw [← Category.assoc, ht']
        exact pullback.lift_snd ..
      · exact (MorphismProperty.Over.w (F.map b)).trans (MorphismProperty.Over.w a).symm
    · intro c hc
      let t' := pullback.lift (𝟙 Y.left) c.left
        (show 𝟙 _ ≫ Y.hom = c.left ≫ Z.hom by simp)
      have he : t' = t := by
        refine hu t' ⟨pullback.lift_fst ..,?_⟩
        apply pullback.hom_ext
        · simp [t',s]
        · simp [t',s,← hc,F,k,l,change]
      apply MorphismProperty.Over.Hom.ext
      change c.left = t ≫ pullback.snd _ _
      rw [← he]
      exact (pullback.lift_snd ..).symm
  exact ⟨fun a b h => (ex (F.map b)).unique h rfl, fun a => (ex a).exists⟩


lemma descendIso (Y Z : X.Etale) [IsFinite Y.hom] [IsFinite Z.hom]
    (e : (change j).obj Y ≅ (change j).obj Z) :
    ∃ b : Y ≅ Z, (change j).map b.hom = e.hom := by
  obtain ⟨b,hb⟩ := (restrictBijective j Y Z).2 e.hom
  obtain ⟨c,hc⟩ := (restrictBijective j Z Y).2 e.inv
  change (change j).map b = _ at hb
  change (change j).map c = _ at hc
  have h1 : b ≫ c = 𝟙 _ := (restrictBijective j Y Y).1 (by simp [hb,hc])
  have h2 : c ≫ b = 𝟙 _ := (restrictBijective j Z Z).1 (by simp [hb,hc])
  exact ⟨⟨b,c,h1,h2⟩,hb⟩
end Restriction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X D : Scheme.{u}} {M : Type u}
section
variable (Y Z : D.Etale) (r : M → (Z ⟶ Z)) (H : Sheets D M)
    (e : Z ⨯ H.G ≅ Z ⨯ Z) (he : e.hom ≫ prod.fst = prod.fst)
    (hs : ∀ m, prod.lift (𝟙 Z) (H.label Z m) ≫ e.hom ≫ prod.snd = r m)

include he hs in
lemma transportShear (G : D.Etale) (l : M → (Y ⟶ G))
    (s : M → (Y ⟶ Y)) (b : Y ≅ Z) (c : G ≅ H.G)
    (hl : ∀ m, l m ≫ c.hom = b.hom ≫ H.label Z m)
    (ha : ∀ m, s m ≫ b.hom = b.hom ≫ r m) :
    ∃ d : Y ⨯ G ≅ Y ⨯ Y, d.hom ≫ prod.fst = prod.fst ∧
      ∀ m, prod.lift (𝟙 Y) (l m) ≫ d.hom ≫ prod.snd = s m := by
  refine ⟨prod.mapIso b c ≪≫ e ≪≫ prod.mapIso b.symm b.symm, ?_, ?_⟩
  · simp [prod.mapIso, reassoc_of% he]
  · intro m
    have h : prod.lift (𝟙 Y) (l m) ≫ (prod.mapIso b c).hom =
        b.hom ≫ prod.lift (𝟙 Z) (H.label Z m) := by
      apply prod.hom_ext <;> simp [prod.mapIso,hl]
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc, h]
    simp only [Category.assoc, prod.mapIso_hom, prod.map_snd, Iso.symm_hom, reassoc_of% (hs m)]
    rw [← Category.assoc, ← ha, Category.assoc, b.hom_inv_id, Category.comp_id]

end

/-- Descend the generic shear isomorphism between finite étale products.
Faithfulness checks both the projection and the labelled action maps. -/
lemma descendShear (j : D ⟶ X) [QuasiCompact j] [QuasiSeparated j] [IsIso j.fromNormalization]
    (Y : X.Etale) [IsFinite Y.hom] (G : Sheets X M) [IsFinite G.G.hom]
    (s : M → (Y ⟶ Y))
    (h : ∃ d : (change j).obj Y ⨯ (change j).obj G.G ≅ (change j).obj Y ⨯ (change j).obj Y,
      d.hom ≫ prod.fst = prod.fst ∧
      ∀ m, prod.lift (𝟙 _) ((change j).map (G.label Y m)) ≫ d.hom ≫ prod.snd =
        (change j).map (s m)) :
    ∃ d : Y ⨯ G.G ≅ Y ⨯ Y, d.hom ≫ prod.fst = prod.fst ∧
      ∀ m, prod.lift (𝟙 _) (G.label Y m) ≫ d.hom ≫ prod.snd = s m := by
  obtain ⟨d,hd,hs⟩ := h
  let F := change j
  have : PreservesFiniteLimits F := inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale.{u}) ⊤ j))
  let l := PreservesLimitPair.iso F Y G.G
  let k := PreservesLimitPair.iso F Y Y
  have := finiteProduct Y G.G
  have := finiteProduct Y Y
  obtain ⟨b,hb⟩ := descendIso j _ _ (l ≪≫ d ≪≫ k.symm)
  change F.map b.hom = l.hom ≫ d.hom ≫ k.inv at hb
  refine ⟨b,?_,?_⟩
  · apply (restrictBijective j _ Y).1
    change F.map _ = F.map _
    rw [F.map_comp,hb]
    simp [k,l,F,hd]
  · intro m
    apply (restrictBijective j _ Y).1
    change F.map _ = F.map _
    have h : F.map (prod.lift (𝟙 Y) (G.label Y m)) ≫ l.hom =
        prod.lift (𝟙 _) (F.map (G.label Y m)) := by
      apply prod.hom_ext <;> simp [l,← F.map_comp]
    rw [F.map_comp,F.map_comp,hb, ← Category.assoc, ← Category.assoc, h]
    simp [k,F,hs]

lemma torsorOfGeneric [Group M] (j : D ⟶ X) [QuasiCompact j] [QuasiSeparated j] [IsIso j.fromNormalization]
    (Y : X.Etale) [IsFinite Y.hom] [Surjective Y.hom]
    (s : M → (Y ⟶ Y)) (hs : RightLaws s)
    (Z : D.Etale) (r : M → (Z ⟶ Z)) (hr : SchemeTorsor Z r)
    (b : (change j).obj Y ≅ Z) (ha : ∀ m, (change j).map (s m) ≫ b.hom = b.hom ≫ r m)
    (G : Sheets X M) [IsFinite G.G.hom]
    (hc : ∀ H : Sheets D M, ∃ c : (change j).obj G.G ≅ H.G,
      ∀ m, (change j).map (G.label Y m) ≫ c.hom = b.hom ≫ H.label Z m) :
    SchemeTorsor Y s := by
  obtain ⟨-, -, -, H, e, he, hk⟩ := hr
  obtain ⟨c,hl⟩ := hc H
  exact ⟨inferInstance, inferInstance, hs, G, descendShear j Y G s
    (transportShear _ Z r H e he hk _ _ _ b c hl ha)⟩

lemma actionIso (j : D ⟶ X) (Z : D.Etale) (Y : X.Etale)
    (a : Z.left ⟶ Y.left) (h : IsPullback Z.hom a j Y.hom)
    (s : M → (Y ⟶ Y)) (r : M → (Z ⟶ Z)) (ha : ∀ m, a ≫ (s m).left = (r m).left ≫ a) :
    ∃ b : (change j).obj Y ≅ Z, ∀ m, (change j).map (s m) ≫ b.hom = b.hom ≫ r m := by
  let e : Z ≅ (change j).obj Y := MorphismProperty.Over.isoMk h.flip.isoPullback
    h.flip.isoPullback_hom_snd
  refine ⟨e.symm, fun m => ?_⟩
  rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (h.flip.isoPullback.hom ≫ ((change j).map (s m)).left) ≫ pullback.fst Y.hom j =
      ((r m).left ≫ h.flip.isoPullback.hom) ≫ pullback.fst Y.hom j
    simp [change,ha]
  · exact (MorphismProperty.Over.w (e.hom ≫ (change j).map (s m))).trans
      (MorphismProperty.Over.w (r m ≫ e.hom)).symm


section Comparison
open Opposite
variable [D.smallEtaleTopology.Subcanonical]

def sheetMap (G : Sheets D M) : (Functor.const D.Etaleᵒᵖ).obj M ⟶ yoneda.obj G.G :=
  { app := fun U => ↾fun m => G.label U.unop m
    naturality := by
      intro U V a
      ext m
      change G.label V.unop m = a.unop ≫ G.label U.unop m
      unfold Sheets.label
      rw [← Category.assoc, G.t.hom_ext (a.unop ≫ _) (G.t.from V.unop)] }

def SheetIso (G : Sheets D M) :=
  (constantSet D).obj M ≅ D.smallEtaleTopology.yoneda.obj G.G

lemma sameSheets (i : ∀ G : Sheets D M, SheetIso G)
    (hi : ∀ G, ((sheafificationAdjunction D.smallEtaleTopology (Type u)).homEquiv _ _)
      (i G).hom = sheetMap G) (G H : Sheets D M) :
    ∃ c : G.G ≅ H.G, ∀ (U : D.Etale) m, G.label U m ≫ c.hom = H.label U m := by
  let F := D.smallEtaleTopology.yoneda
  let c : G.G ≅ H.G := F.preimageIso ((i G).symm ≪≫ i H)
  have he : (i G).hom ≫ F.map c.hom = (i H).hom := by simp [c]
  let adj := sheafificationAdjunction D.smallEtaleTopology (Type u)
  have hh : sheetMap G ≫ (sheafToPresheaf _ _).map (F.map c.hom) = sheetMap H := by
    rw [← hi, ← hi, ← adj.homEquiv_naturality_right, he]
  refine ⟨c, fun U m => ?_⟩
  exact congrArg (fun a => a m) (NatTrans.congr_app hh (op U))

end Comparison

def CompatibleSheets (j : D ⟶ X) (M : Type u) : Prop :=
  ∃ G : Sheets X M, IsFinite G.G.hom ∧
    ∀ H : Sheets D M, ∃ c : (change j).obj G.G ≅ H.G,
      ∀ (Y : X.Etale) m, (change j).map (G.label Y m) ≫ c.hom =
        H.label ((change j).obj Y) m

lemma torsorAction [Group M] (j : D ⟶ X) [QuasiCompact j] [QuasiSeparated j] [IsIso j.fromNormalization]
    (Z : D.Etale) (r : M → (Z ⟶ Z)) (hr : SchemeTorsor Z r)
    [QuasiCompact (Z.hom ≫ j)] [QuasiSeparated (Z.hom ≫ j)]
    (hm : Model (Z.hom ≫ j)) (hu : UniqueModel j Z.hom)
    (hc : CompatibleSheets j M) : Action (Z.hom ≫ j) (fun m => (r m).left) := by
  let p := Z.hom ≫ j
  have hl : RightLaws (fun m => (r m).left) :=
    ⟨congrArg (fun a : Z ⟶ Z => a.left) hr.2.2.1.1,
      fun m n => congrArg (fun a : Z ⟶ Z => a.left) (hr.2.2.1.2 m n)⟩
  obtain ⟨s,hs,hw⟩ := extendAction p _ hl (fun m => by
    dsimp only [p]
    rw [← Category.assoc, MorphismProperty.Over.w])
  refine ⟨s,hs,hw,?_⟩
  intro het Y
  let t (m : M) : Y ⟶ Y := MorphismProperty.Over.homMk (s m) (hw m).1
  have ht : RightLaws t :=
    ⟨MorphismProperty.Over.Hom.ext hs.1,fun m n => MorphismProperty.Over.Hom.ext (hs.2 m n)⟩
  have : IsFinite Y.hom := hm.1
  have : Surjective Y.hom := hm.2.2.1
  obtain ⟨b,hb⟩ := actionIso j Z Y p.toNormalization hu.1 t r (fun m => (hw m).2)
  obtain ⟨G,hG,hc⟩ := hc
  refine ⟨t,fun _ => rfl,torsorOfGeneric j Y t ht Z r hr b hb G ?_⟩
  intro H
  obtain ⟨c,hc⟩ := hc H
  refine ⟨c,fun m => ?_⟩
  rw [hc]
  unfold Sheets.label
  rw [← Category.assoc, H.t.hom_ext (b.hom ≫ _) (H.t.from _)]

lemma coverWith (hs : ∀ {B S : Scheme.{u}} (j : B ⟶ S) (M : Type u) [Finite M],
    CompatibleSheets j M) : Specs.GeoVolumeTwo.EtaNormalCover.cover.{u} := by
  intro A _ _ _ _ X f _ _ _ _ j M _ _ Y r hr
  have : IsFinite Y.hom := hr.1
  have : Surjective Y.hom := hr.2.1
  have : IsAffineHom j := MorphismProperty.pullback_fst f _ (inferInstance : IsAffineHom
    (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))))
  obtain ⟨hi,hn⟩ := total A X f
  have := genericClosed A f hn
  have hm := genericModel A f Y.hom
  have hu := uniqueModel j Y.hom (genericCartesian j Y.hom (genericLocalization A f))
  exact ⟨inferInstance,inferInstance,hm,hu,torsorAction j Y r hr hm hu (hs j M)⟩


/-- Identify two labellings via the constant sheaf and Yoneda. Applying the
sheafification adjunction retains the individual labelled maps. -/
private lemma compatible (j : D ⟶ X) (M : Type u) [Finite M] : CompatibleSheets j M := by
  have : D.smallEtaleTopology.Subcanonical := EtaLocSys.subcanonical D
  obtain ⟨W,p,hp,he,i,w,hc,hd⟩ := EtaLocSys.sheets X M
  let G : Sheets X M :=
    { T := MorphismProperty.Over.mk ⊤ (𝟙 X) (inferInstance : Etale (𝟙 X))
      t := MorphismProperty.Over.mkIdTerminal @Etale X
      G := MorphismProperty.Over.mk ⊤ p he
      i := fun m => MorphismProperty.Over.homMk (i m) (w m)
      cover := Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (hc y)
      disjoint := hd }
  refine ⟨G,hp,fun H => ?_⟩
  let C := G.pull j (EtaImages.pushCover j)
  let d : ∀ E : Sheets D M, SheetIso E := fun E =>
    EtaLocSys.splitConstant E.t E.i E.cover E.disjoint
  have ht (E : Sheets D M) :
      ((sheafificationAdjunction D.smallEtaleTopology (Type u)).homEquiv _ _)
        (d E).hom = sheetMap E := by
    let adj := sheafificationAdjunction D.smallEtaleTopology (Type u)
    exact (adj.homEquiv ((Functor.const D.Etaleᵒᵖ).obj M)
      (D.smallEtaleTopology.yoneda.obj E.G)).apply_symm_apply (sheetMap E)
  obtain ⟨c,hc⟩ := sameSheets d ht C H
  refine ⟨c,fun Y m => ?_⟩
  have hl : (change j).map (G.label Y m) = C.label ((change j).obj Y) m := by
    unfold Sheets.label
    rw [Functor.map_comp]
    exact congrArg (fun a => a ≫ (change j).map (G.i m)) (C.t.hom_ext _ _)
  rw [hl]
  exact hc _ m

/-- The construction works in every relative dimension and for any finite
group. In particular it applies to the cyclic torsor on the generic curve. -/
theorem cover : Specs.GeoVolumeTwo.EtaNormalCover.cover.{u} := coverWith compatible

end GeoVolumeTwo.EtaNormalCover
