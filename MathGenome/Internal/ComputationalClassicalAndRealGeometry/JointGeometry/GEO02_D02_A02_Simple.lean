import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Simple
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Regular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Degree
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Module.Prod

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WeierstrassCurve.Affine

universe u

namespace JointGeometry.ShortWeierstrass.Differential

open Specs.JointGeometry.ShortWeierstrass.Differential
open Specs.JointGeometry.ShortWeierstrass.Cubic (originValue chartRatio)
open SchemeFoundations.Specs.IntegralCurves (nonconstant map_genericPoint)
open private fieldPoint_ext from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Regular
open private endomorphism_nonconstant_iff normalCurve dominant_iff from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Degree
open private coheight_eq_one_of_ne_generic from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
open private closed_ne_generic ord_algebraMap_eq_length from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DegreeOfCurvePullback

attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option linter.style.haveILetI false

local notation "specPoint" => Specs.JointGeometry.ShortWeierstrass.specPoint
local notation "scheme" => Specs.JointGeometry.ShortWeierstrass.scheme
local notation "structureMap" => Specs.JointGeometry.ShortWeierstrass.structureMap
local notation "origin" => Specs.JointGeometry.ShortWeierstrass.origin
local notation "zeroMorphism" => Specs.JointGeometry.ShortWeierstrass.zeroMorphism

variable {k : Type u} [Field k] {E : Data k}

private abbrev m (x : scheme E) := IsLocalRing.maximalIdeal ((scheme E).presheaf.stalk x)

private theorem maps_maximal {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] {r : R}
    (hr : r ∈ IsLocalRing.maximalIdeal R) : f r ∈ IsLocalRing.maximalIdeal S :=
  IsLocalRing.map_maximalIdeal_le f (Ideal.mem_map_of_mem f hr)

private theorem maps_maximal_sq {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] {r : R}
    (hr : r ∈ IsLocalRing.maximalIdeal R ^ 2) : f r ∈ IsLocalRing.maximalIdeal S ^ 2 := by
  have h := Ideal.mem_map_of_mem f hr
  rw [Ideal.map_pow] at h
  exact pow_le_pow_left' (IsLocalRing.map_maximalIdeal_le f) 2 h

private theorem nonzero_precomp (f g : scheme E ⟶ scheme E) (x : scheme E)
    (h : NonzeroDifferentialAt (f ≫ g) x) : NonzeroDifferentialAt g (f x) := by
  obtain ⟨t, ht, hn⟩ := h
  refine ⟨t, ht, fun hz => hn ?_⟩
  rw [Scheme.Hom.stalkMap_comp, ConcreteCategory.comp_apply]
  exact maps_maximal_sq (f.stalkMap x).hom hz

private theorem nonzero_postcomp_iso (f g : scheme E ⟶ scheme E) [IsIso g]
    (x : scheme E) (h : NonzeroDifferentialAt f x) : NonzeroDifferentialAt (f ≫ g) x := by
  obtain ⟨t, ht, hn⟩ := h
  have surj : Function.Surjective (g.stalkMap (f x)).hom :=
    (ConcreteCategory.bijective_of_isIso (g.stalkMap (f x))).2
  obtain ⟨t', he⟩ := surj t
  refine ⟨t', ?_, ?_⟩
  · change t' ∈ m (g (f x))
    have : t' ∈ (m (f x)).comap (g.stalkMap (f x)).hom := by simpa only [Ideal.mem_comap, he] using ht
    have hh : (m (f x)).comap (g.stalkMap (f x)).hom = m (g (f x)) :=
      IsLocalRing.maximalIdeal_comap _
    rwa [hh] at this
  · rw [Scheme.Hom.stalkMap_comp, ConcreteCategory.comp_apply]
    change ¬ (f.stalkMap x) ((g.stalkMap (f x)).hom t') ∈ _
    rw [he]
    exact hn

private theorem nonconstant_of_nonzero [IsAlgClosed k] (f : Endomorphism E)
    (h : NonzeroDifferentialAt f.hom (originValue E)) : nonconstant f.hom := by
  apply (endomorphism_nonconstant_iff f).2
  intro he
  rw [he] at h
  change NonzeroDifferentialAt (structureMap E ≫ origin E) (originValue E) at h
  obtain ⟨t, ht, hn⟩ := h
  have ht' := maps_maximal ((origin E).stalkMap (structureMap E (originValue E))).hom ht
  have hz : (origin E).stalkMap (structureMap E (originValue E)) t = 0 := by
    have hfield (y : Spec (.of k)) : IsField ((Spec (.of k)).presheaf.stalk y) := by
      obtain rfl : y = IsLocalRing.closedPoint k := Subsingleton.elim _ _
      exact MulEquiv.isField (Field.toIsField k)
        (stalkClosedPointIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
    rwa [(IsLocalRing.isField_iff_maximalIdeal_eq.mp (hfield _)), Ideal.mem_bot] at ht'
  apply hn
  rw [Scheme.Hom.stalkMap_comp, ConcreteCategory.comp_apply]
  change (structureMap E).stalkMap (originValue E)
    ((origin E).stalkMap (structureMap E (originValue E)) t) ∈ _
  rw [hz, map_zero]
  exact Ideal.zero_mem _

private theorem specPoint_section (P : Point E k) : specPoint P ≫ structureMap E = 𝟙 _ := by
  rw [specPoint_over_base]
  simp

private theorem pointAction_eq [IsAlgClosed k] (f : Endomorphism E)
    (T : Point E k) (a b : scheme E ≅ scheme E)
    (ha : a.hom ≫ structureMap E = structureMap E)
    (hb : b.hom ≫ structureMap E = structureMap E)
    (hta : ∀ P : Point E k, specPoint P ≫ a.hom = specPoint (P + T))
    (htb : ∀ P : Point E k, specPoint P ≫ b.hom = specPoint (P + f.mapPoint k T)) :
    a.hom ≫ f.hom = f.hom ≫ b.hom := by
  have h₁ : (a.hom ≫ f.hom) ≫ structureMap E = structureMap E := by
    rw [Category.assoc, f.over_base, ha]
  have h₂ : (f.hom ≫ b.hom) ≫ structureMap E = structureMap E := by
    rw [Category.assoc, hb, f.over_base]
  haveI : LocallyOfFiniteType ((a.hom ≫ f.hom) ≫ structureMap E) := by
    rw [h₁]
    infer_instance
  apply ext_of_apply_eq (structureMap E) Set.univ isClosed_univ.isLocallyClosed dense_univ _
    (h₁.trans h₂.symm)
  intro x _ hx
  obtain ⟨P, hp⟩ := (Cubic.fieldPoints E k).2
    (pointOfClosedPoint (structureMap E) x hx) |>.mp (by simp)
  have hxP : specPoint P (IsLocalRing.closedPoint k) = x := by rw [hp, pointOfClosedPoint_apply]
  have he : specPoint P ≫ (a.hom ≫ f.hom) = specPoint P ≫ (f.hom ≫ b.hom) := by
    rw [← Category.assoc, hta, f.realizes, ← Category.assoc, f.realizes, htb, map_add]
  exact hxP ▸ congrArg (fun g : Spec (.of k) ⟶ scheme E => g (IsLocalRing.closedPoint k)) he

private theorem derivativeAt_closed [IsAlgClosed k] (hc : 3 < ringChar k)
    (f : Endomorphism E) (h : NonzeroDifferentialAt f.hom (originValue E))
    (x : scheme E) (hx : IsClosed ({x} : Set (scheme E))) :
    NonzeroDifferentialAt f.hom x := by
  obtain ⟨T, hT⟩ := (Cubic.fieldPoints E k).2
    (pointOfClosedPoint (structureMap E) x hx) |>.mp (by simp)
  obtain ⟨a, ha, hta, _⟩ := Translation.regularTranslation hc E T
  obtain ⟨b, hb, htb, _⟩ := Translation.regularTranslation hc E (f.mapPoint k T)
  have hax : a.hom (originValue E) = x := by
    have e := hta (0 : Point E k)
    rw [zero_add, hT] at e
    exact (congrArg (fun g : Spec (.of k) ⟶ scheme E => g (IsLocalRing.closedPoint k)) e).trans
      (pointOfClosedPoint_apply (structureMap E) x hx _)
  have hh := nonzero_postcomp_iso f.hom b.hom (originValue E) h
  rw [← pointAction_eq f T a b ha hb hta htb] at hh
  exact hax ▸ nonzero_precomp a.hom f.hom (originValue E) hh

private theorem span_of_mem_not_mem_sq {R : Type*} [CommRing R] [IsLocalRing R]
    (w : R) (hw : IsLocalRing.maximalIdeal R = Ideal.span {w}) {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) (hn : a ∉ IsLocalRing.maximalIdeal R ^ 2) :
    Ideal.span {a} = IsLocalRing.maximalIdeal R := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (hw ▸ ha)
  have hb : IsUnit b := by
    by_contra hb
    exact hn (by
      rw [pow_two]
      exact Ideal.mul_mem_mul hb (hw ▸ Ideal.mem_span_singleton_self w))
  rw [Ideal.span_singleton_mul_left_unit hb w, ← hw]

private theorem span_pullback_of_nonzero {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    (t : R) (ht : Ideal.span {t} = IsLocalRing.maximalIdeal R)
    (w : S) (hw : IsLocalRing.maximalIdeal S = Ideal.span {w})
    (p : R) (hp : p ∈ IsLocalRing.maximalIdeal R)
    (hn : f p ∉ IsLocalRing.maximalIdeal S ^ 2) :
    Ideal.span {f t} = IsLocalRing.maximalIdeal S := by
  apply span_of_mem_not_mem_sq w hw (maps_maximal f (ht ▸ Ideal.mem_span_singleton_self t))
  intro hz
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (ht.symm ▸ hp)
  exact hn (by rw [map_mul]; exact Ideal.mul_mem_left _ _ hz)

private theorem closed_source [IsIntegral (scheme E)] (f : scheme E ⟶ scheme E)
    [IsDominant f] (x : scheme E) (hy : IsClosed ({f x} : Set (scheme E))) :
    IsClosed ({x} : Set (scheme E)) :=
  SchemeFoundations.IntegralCurves.isClosed_singleton_of_ne_genericPoint
    (normalCurve E).isCurve.2.2.2 (fun h =>
      closed_ne_generic (normalCurve E) hy ((congrArg f h).trans (map_genericPoint f)))

theorem simpleFibres : SimpleFibres.{u} := by
  intro k _ _ hc E f h
  letI : IsIntegral (scheme E) := scheme_integral E
  have hn := nonconstant_of_nonzero f h
  refine ⟨hn, ?_⟩
  intro x hy t ht
  haveI : IsDominant f.hom := (dominant_iff f.hom f.over_base).2 hn
  have hx := closed_source f.hom x hy
  obtain ⟨p, hp, hpn⟩ := derivativeAt_closed hc f h x hx
  obtain ⟨hD, hDVR⟩ := PlaneCurveCharts.closedPointDVR (planeCurve E) (Cubic.smooth E)
    (Cubic.geometricallyIntegral E) ⟨x, hx⟩
  letI : IsDomain ((scheme E).presheaf.stalk x) := hD
  letI : IsDiscreteValuationRing ((scheme E).presheaf.stalk x) := hDVR
  obtain ⟨w, hw⟩ := (IsPrincipalIdealRing.principal (m x)).principal
  exact span_pullback_of_nonzero (f.hom.stalkMap x).hom t ht w hw p hp hpn


private theorem closedFibreOrder [IsIntegral (scheme E)] [IsLocallyNoetherian (scheme E)]
    (x : scheme E) (hx : IsClosed ({x} : Set (scheme E))) (s : (scheme E).presheaf.stalk x)
    (hs : Ideal.span {s} = m x) :
    Scheme.ord (algebraMap ((scheme E).presheaf.stalk x) (scheme E).functionField s) x = 1 := by
  have hη := closed_ne_generic (normalCurve E) hx
  have hco := coheight_eq_one_of_ne_generic (normalCurve E) hη
  obtain ⟨hD, hDVR⟩ := PlaneCurveCharts.closedPointDVR (planeCurve E) (Cubic.smooth E)
    (Cubic.geometricallyIntegral E) ⟨x, hx⟩
  letI : IsDomain ((scheme E).presheaf.stalk x) := hD
  letI : IsDiscreteValuationRing ((scheme E).presheaf.stalk x) := hDVR
  have hirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer s).2 hs.symm
  rw [ord_algebraMap_eq_length hco s hirr.ne_zero, Ring.ord_of_irreducible hirr]
  rfl

private theorem kernelEquiv [IsAlgClosed k] [IsIntegral (scheme E)] (f : Endomorphism E)
    [IsDominant f.hom] (ho : IsClosed ({originValue E} : Set (scheme E))) :
    Nonempty ({P : Point E k // f.mapPoint k P = 0} ≃ {x : scheme E // f.hom x = originValue E}) := by
  refine ⟨Equiv.ofBijective (fun P => ⟨specPoint P.val (IsLocalRing.closedPoint k), ?_⟩) ?_⟩
  · have h := congrArg (fun g : Spec (.of k) ⟶ scheme E => g (IsLocalRing.closedPoint k))
      (f.realizes k P.val)
    rw [P.property] at h
    exact h
  · constructor
    · intro P Q he
      apply Subtype.ext
      apply (Cubic.fieldPoints E k).1
      exact ext_of_apply_closedPoint_eq (structureMap E)
        (specPoint_section P.val) (specPoint_section Q.val) (congrArg Subtype.val he)
    · intro x
      have hx := closed_source f.hom x.val (x.property.symm ▸ ho)
      obtain ⟨P, hP⟩ := (Cubic.fieldPoints E k).2
        (pointOfClosedPoint (structureMap E) x.val hx) |>.mp (by simp)
      have hxP : specPoint P (IsLocalRing.closedPoint k) = x.val := by
        rw [hP, pointOfClosedPoint_apply]
      refine ⟨⟨P, ?_⟩, Subtype.ext hxP⟩
      apply (Cubic.fieldPoints E k).1
      apply ext_of_apply_closedPoint_eq (structureMap E) (specPoint_section _) (specPoint_section _)
      rw [← f.realizes]
      exact (congrArg f.hom hxP).trans x.property

theorem kernelCard : KernelCard.{u} := by
  intro k _ _ hc E _ f h
  obtain ⟨hn, hs⟩ := simpleFibres hc E f h
  haveI : IsDominant f.hom := (dominant_iff f.hom f.over_base).2 hn
  obtain ⟨ho, _, hU, _, ht, _⟩ := Cubic.originParameter E
  let t := (scheme E).presheaf.germ _ _ hU (chartRatio E 1 0)
  change m (originValue E) = Ideal.span {t} at ht
  obtain ⟨hN, hh⟩ := CurveDegree.fibreOrders E f.hom f.over_base hn
  letI := hN
  obtain ⟨hf, hsum⟩ := hh (originValue E) ho
  haveI : Finite {x : scheme E // f.hom x = originValue E} := hf
  obtain ⟨e⟩ := kernelEquiv f ho
  have order_one (x y : scheme E) (he : f.hom x = y) (hy : IsClosed ({y} : Set (scheme E)))
      (v : (scheme E).presheaf.stalk y) (hv : Ideal.span {v} = m y) :
      Scheme.ord (algebraMap ((scheme E).presheaf.stalk x) (scheme E).functionField
        (f.hom.stalkMap x ((eqToHom (congrArg (scheme E).presheaf.stalk he.symm)).hom v))) x = 1 := by
    subst y
    simp only [eqToHom_refl, CommRingCat.hom_id, RingHom.id_apply]
    exact closedFibreOrder x (closed_source f.hom x hy) _ (hs x hy v hv)
  have hord (x : {x : scheme E // f.hom x = originValue E}) :=
    order_one x.val (originValue E) x.property ho t ht.symm
  have hdeg := hsum t ht.symm
  simp_rw [hord] at hdeg
  refine ⟨Finite.of_injective e e.injective, ?_⟩
  rw [Nat.card_congr e, CurveDegree.endomorphismDegreeEq E f]
  haveI := Fintype.ofFinite {x : scheme E // f.hom x = originValue E}
  rwa [finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card, ← Nat.card_eq_fintype_card, Nat.cast_inj] at hdeg


open TrivSqZeroExt
open private origin_on_chart from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic

section LocalPoints

variable {X : Scheme.{u}} {x : X}
variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The ring map of a local point, with the centre fixed in the type. -/
private def localPointMap (a : Spec (.of R) ⟶ X) (h : a (IsLocalRing.closedPoint R) = x) :
    X.presheaf.stalk x ⟶ CommRingCat.of R :=
  (X.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ Scheme.stalkClosedPointTo a

private instance (a : Spec (.of R) ⟶ X) (h : a (IsLocalRing.closedPoint R) = x) :
    IsLocalHom (localPointMap a h).hom := by
  unfold localPointMap
  haveI := isLocalHom_of_iso (X.presheaf.stalkCongr (Inseparable.of_eq h.symm))
  exact CommRingCat.isLocalHom_comp _ _

private def localPoint (r : X.presheaf.stalk x ⟶ CommRingCat.of R) :
    Spec (.of R) ⟶ X := Spec.map r ≫ X.fromSpecStalk x

private theorem localPoint_centre (r : X.presheaf.stalk x ⟶ CommRingCat.of R)
    [IsLocalHom r.hom] : localPoint r (IsLocalRing.closedPoint R) = x := by
  rw [localPoint, Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

private theorem localPoint_injective :
    Function.Injective (localPoint (x := x) (R := R)) := by
  intro r s h
  apply Spec.map_injective
  exact (cancel_mono (X.fromSpecStalk x)).mp h

private theorem localPoint_localPointMap (a : Spec (.of R) ⟶ X)
    (h : a (IsLocalRing.closedPoint R) = x) : localPoint (localPointMap a h) = a := by
  subst x
  simpa [localPoint, localPointMap, TopCat.Presheaf.stalkCongr]
    using Scheme.Spec_stalkClosedPointTo_fromSpecStalk a

private theorem localPoint_precomp {S : Type u} [CommRing S] [IsLocalRing S]
    (r : X.presheaf.stalk x ⟶ CommRingCat.of R) (g : CommRingCat.of R ⟶ CommRingCat.of S) :
    Spec.map g ≫ localPoint r = localPoint (r ≫ g) := by
  simp [localPoint, Spec.map_comp, Category.assoc]

private theorem localPoint_postcomp {Y : Scheme.{u}} (g : X ⟶ Y)
    (r : X.presheaf.stalk x ⟶ CommRingCat.of R) :
    localPoint r ≫ g = localPoint (g.stalkMap x ≫ r) := by
  simp [localPoint, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]

end LocalPoints

section AtInfinity

variable (E : Data k)

private abbrev OriginRing := (scheme E).presheaf.stalk (originValue E)

private def parameter : OriginRing E :=
  (scheme E).presheaf.germ _ _ (origin_on_chart E) (chartRatio E 1 0)

private theorem parameter_spec :
    parameter E ≠ 0 ∧ m (originValue E) = Ideal.span {parameter E} := by
  obtain ⟨_, _, hU, hn, hs, _⟩ := Cubic.originParameter E
  exact ⟨hn, hs⟩

private def groundSection : CommRingCat.of k ⟶ OriginRing E :=
  Spec.preimage ((scheme E).fromSpecStalk (originValue E) ≫ structureMap E)

private def augmentation : OriginRing E ⟶ CommRingCat.of k :=
  localPointMap (origin E) rfl

private theorem groundSection_augmentation : groundSection E ≫ augmentation E = 𝟙 _ := by
  apply Spec.map_injective
  rw [Spec.map_comp, groundSection, Spec.map_preimage]
  change localPoint (augmentation E) ≫ structureMap E = _
  rw [augmentation, localPoint_localPointMap]
  rw [Spec.map_id]
  exact specPoint_section (0 : Point E k)

private instance : IsLocalHom (augmentation E).hom := by
  unfold augmentation
  infer_instance

private theorem augmentation_ker : RingHom.ker (augmentation E).hom = m (originValue E) := by
  have h : (IsLocalRing.maximalIdeal k).comap (augmentation E).hom = m (originValue E) :=
    IsLocalRing.maximalIdeal_comap _
  rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp (Field.toIsField k)] at h
  exact h

private theorem parameter_aug : augmentation E (parameter E) = 0 := by
  apply RingHom.mem_ker.mp
  rw [augmentation_ker, (parameter_spec E).2]
  exact Ideal.mem_span_singleton_self _

variable {E}
variable {M N : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

private instance : IsLocalHom (CommRingCat.ofHom (fstHom k k M).toRingHom).hom :=
  ⟨fun a h => isUnit_iff_isUnit_fst.mpr h⟩

private instance (f : M →ₗ[k] N) : IsLocalHom (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom).hom :=
  ⟨fun a h => isUnit_iff_isUnit_fst.mpr (by simpa using isUnit_iff_isUnit_fst.mp h)⟩

private theorem centre_of_atOrigin (a : Test k M ⟶ scheme E) (h : AtOrigin a) :
    a (IsLocalRing.closedPoint (FirstOrder k M)) = originValue E := by
  have e := congrArg (fun f : Spec (.of k) ⟶ scheme E => f (IsLocalRing.closedPoint k)) h.1
  change a (Spec.map (CommRingCat.ofHom (fstHom k k M).toRingHom)
    (IsLocalRing.closedPoint k)) = originValue E at e
  rwa [Spec_closedPoint] at e

private theorem originCoordinate_localPoint (r : OriginRing E ⟶ CommRingCat.of (FirstOrder k M))
    [IsLocalHom r.hom] : originCoordinate (localPoint r) = (r (parameter E)).snd := by
  unfold originCoordinate
  dsimp only
  have hx := localPoint_centre r
  have hm : localPoint r (IsLocalRing.closedPoint (FirstOrder k M)) ∈
      PlaneCurve.standardOpen (planeCurve E) 1 := hx.symm ▸ origin_on_chart E
  rw [dite_eq_left hm]
  have he := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk r
    (PlaneCurve.standardOpen (planeCurve E) 1) hm
  exact congrArg TrivSqZeroExt.snd (ConcreteCategory.congr_hom he (chartRatio E 1 0))

private theorem tangentMap_aug (a : Test k M ⟶ scheme E) (ha : AtOrigin a) :
    localPointMap a (centre_of_atOrigin a ha) ≫
      CommRingCat.ofHom (fstHom k k M).toRingHom = augmentation E := by
  apply localPoint_injective
  rw [← localPoint_precomp, localPoint_localPointMap, augmentation, localPoint_localPointMap]
  exact ha.1

private theorem tangentMap_base (a : Test k M ⟶ scheme E) (ha : AtOrigin a) :
    groundSection E ≫ localPointMap a (centre_of_atOrigin a ha) =
      CommRingCat.ofHom (algebraMap k (FirstOrder k M)) := by
  apply Spec.map_injective
  rw [Spec.map_comp, groundSection, Spec.map_preimage, ← Category.assoc]
  change localPoint (localPointMap a (centre_of_atOrigin a ha)) ≫ structureMap E = _
  rw [localPoint_localPointMap]
  exact ha.2

private theorem localPoint_atOrigin (r : OriginRing E ⟶ CommRingCat.of (FirstOrder k M))
    (hr : r ≫ CommRingCat.ofHom (fstHom k k M).toRingHom = augmentation E)
    (hb : groundSection E ≫ r = CommRingCat.ofHom (algebraMap k (FirstOrder k M))) :
    AtOrigin (localPoint r) := by
  constructor
  · rw [reduction, localPoint_precomp, hr, augmentation, localPoint_localPointMap]
  · unfold localPoint testBase
    rw [Category.assoc]
    rw [← Spec.map_preimage ((scheme E).fromSpecStalk (originValue E) ≫ structureMap E)]
    rw [← Spec.map_comp]
    exact congrArg Spec.map hb

private abbrev reparametrize (f : M →ₗ[k] N) :
    Test k N ⟶ Test k M :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom)

private theorem coord_reparametrize (f : M →ₗ[k] N) (a : Test k M ⟶ scheme E)
    (ha : AtOrigin a) :
    originCoordinate (reparametrize f ≫ a) = f (originCoordinate a) := by
  let r := localPointMap a (centre_of_atOrigin a ha)
  have hloc : localPoint r = a := localPoint_localPointMap _ _
  haveI : IsLocalHom (r ≫ CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom).hom :=
    CommRingCat.isLocalHom_comp _ _
  rw [← hloc, reparametrize, localPoint_precomp, originCoordinate_localPoint,
    originCoordinate_localPoint]
  exact snd_map f _

private theorem atOrigin_reparametrize (f : M →ₗ[k] N) (a : Test k M ⟶ scheme E)
    (ha : AtOrigin a) : AtOrigin (reparametrize f ≫ a) := by
  have he : reduction k N ≫ reparametrize f = reduction k M := by
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact fst_map f z
  have hb : reparametrize f ≫ testBase k M = testBase k N := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact (TrivSqZeroExt.map f).commutes z
  exact ⟨by rw [← Category.assoc, he, ha.1], by rw [Category.assoc, ha.2, hb]⟩

end AtInfinity

section ParameterJets

variable (E : Data k)

private theorem parameterExpansion (r : OriginRing E) :
    ∃ b : OriginRing E, r = groundSection E (augmentation E r) + b * parameter E := by
  have hr : augmentation E (r - groundSection E (augmentation E r)) = 0 := by
    rw [map_sub]
    have e := ConcreteCategory.congr_hom (groundSection_augmentation E) (augmentation E r)
    change augmentation E (groundSection E (augmentation E r)) = augmentation E r at e
    rw [e, sub_self]
  have hm := RingHom.mem_ker.mpr hr
  rw [augmentation_ker, (parameter_spec E).2] at hm
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hm
  exact ⟨b, by rw [hb, add_sub_cancel]⟩

private def coefficient (r : OriginRing E) : OriginRing E :=
  (parameterExpansion E r).choose

private theorem coefficient_spec (r : OriginRing E) :
    r = groundSection E (augmentation E r) + coefficient E r * parameter E :=
  (parameterExpansion E r).choose_spec

private theorem coefficient_unique (r b : OriginRing E)
    (h : r = groundSection E (augmentation E r) + b * parameter E) :
    coefficient E r = b := by
  letI : IsDomain (OriginRing E) := (Cubic.originParameter E).2.1.choose
  apply mul_right_cancel₀ (parameter_spec E).1
  exact add_left_cancel ((coefficient_spec E r).symm.trans h)

private theorem coefficient_parameter : coefficient E (parameter E) = 1 := by
  apply coefficient_unique
  rw [parameter_aug, map_zero, zero_add, one_mul]

private theorem coefficient_ground (c : k) : coefficient E (groundSection E c) = 0 := by
  apply coefficient_unique
  have e := ConcreteCategory.congr_hom (groundSection_augmentation E) c
  change augmentation E (groundSection E c) = c at e
  rw [e, zero_mul, add_zero]

variable {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]

/-- A local function has constant term given by its residue. Its linear term
is the residue of the coefficient after division by the origin parameter. -/
private def parameterJet (v : M) : OriginRing E →+* FirstOrder k M where
  toFun r := inl (augmentation E r) + inr (augmentation E (coefficient E r) • v)
  map_zero' := by
    have h : coefficient E 0 = 0 := by
      apply coefficient_unique
      simp
    simp [h]
  map_one' := by
    have h : coefficient E 1 = 0 := by
      apply coefficient_unique
      simp
    simp [h]
  map_add' r s := by
    have h : coefficient E (r + s) = coefficient E r + coefficient E s := by
      apply coefficient_unique
      simp only [map_add]
      calc
        r + s = (groundSection E (augmentation E r) + coefficient E r * parameter E) +
                 (groundSection E (augmentation E s) + coefficient E s * parameter E) :=
          congrArg₂ (· + ·) (coefficient_spec E r) (coefficient_spec E s)
        _ = _ := by ring
    simp [h, add_smul, add_add_add_comm]
  map_mul' r s := by
    let cr := groundSection E (augmentation E r)
    let cs := groundSection E (augmentation E s)
    let br := coefficient E r
    let bs := coefficient E s
    let t := parameter E
    have h : coefficient E (r * s) = cr * bs + cs * br + br * bs * t := by
      apply coefficient_unique
      simp only [map_mul]
      change r * s = cr * cs + (cr * bs + cs * br + br * bs * t) * t
      calc
        r * s = (cr + br * t) * (cs + bs * t) :=
          congrArg₂ (· * ·) (coefficient_spec E r) (coefficient_spec E s)
        _ = _ := by ring
    apply TrivSqZeroExt.ext
    · simp only [fst_add, fst_inl, fst_inr, add_zero, fst_mul, map_mul]
    · have er : augmentation E cr = augmentation E r :=
        ConcreteCategory.congr_hom (groundSection_augmentation E) _
      have es : augmentation E cs = augmentation E s :=
        ConcreteCategory.congr_hom (groundSection_augmentation E) _
      simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add,
        snd_mul, map_mul, h, map_add, er, es, add_smul, op_smul_eq_smul, mul_smul]
      change _ + _ + (_ • (_ • (augmentation E (parameter E) • v))) = _
      rw [parameter_aug, zero_smul, smul_zero, smul_zero, add_zero]

private theorem parameterJet_fst (v : M) (r : OriginRing E) :
    (parameterJet E v r).fst = augmentation E r := by
  change (inl _ + inr _ : FirstOrder k M).fst = _
  simp

private theorem parameterJet_parameter (v : M) :
    parameterJet E v (parameter E) = inr v := by
  change inl (augmentation E (parameter E)) + inr
    (augmentation E (coefficient E (parameter E)) • v) = inr v
  erw [parameter_aug E, coefficient_parameter E]
  simp

private instance (v : M) : IsLocalHom (CommRingCat.ofHom (parameterJet E v)).hom :=
  ⟨fun r hr => isUnit_of_map_unit (augmentation E).hom r (by
    change IsUnit (parameterJet E v r) at hr
    rw [isUnit_iff_isUnit_fst, parameterJet_fst E v r] at hr
    exact hr)⟩

private def jetMap (v : M) : OriginRing E ⟶ CommRingCat.of (FirstOrder k M) :=
  CommRingCat.ofHom (parameterJet E v)

private instance (v : M) : IsLocalHom (jetMap E v).hom := by
  unfold jetMap
  infer_instance

private def jet (v : M) : Test k M ⟶ scheme E := localPoint (jetMap E v)

variable {E}

private theorem jet_atOrigin (v : M) : AtOrigin (jet E v) := by
  apply localPoint_atOrigin
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact parameterJet_fst E v r
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change parameterJet E v (groundSection E c) = inl c
    have h := ConcreteCategory.congr_hom (groundSection_augmentation E) c
    change augmentation E (groundSection E c) = c at h
    change inl (augmentation E (groundSection E c)) +
      inr (augmentation E (coefficient E (groundSection E c)) • v) = inl c
    erw [h, coefficient_ground E c]
    simp

private theorem jet_coord (v : M) : originCoordinate (jet E v) = v := by
  rw [jet, originCoordinate_localPoint]
  change (parameterJet E v (parameter E)).snd = v
  rw [parameterJet_parameter, snd_inr]

private theorem jetMap_unique
    (q : OriginRing E ⟶ CommRingCat.of (FirstOrder k M)) (v : M)
    (hf : ∀ r : OriginRing E, (q r).fst = augmentation E r)
    (hc : ∀ c : k, q (groundSection E c) = inl c) (hu : q (parameter E) = inr v) :
    q = jetMap E v := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change q r = parameterJet E v r
  calc
    q r = q (groundSection E (augmentation E r) + coefficient E r * parameter E) :=
      congrArg (fun x : OriginRing E => q x) (coefficient_spec E r)
    _ = inl (augmentation E r) + q (coefficient E r) * inr v := by
      rw [map_add, map_mul, hc, hu]
    _ = parameterJet E v r := by
      change _ = inl (augmentation E r) + inr (augmentation E (coefficient E r) • v)
      congr 1
      apply TrivSqZeroExt.ext
      · simp only [fst_mul, fst_inr, mul_zero]
      · simp only [snd_mul, snd_inr, fst_inr, op_smul_eq_smul, zero_smul, add_zero, hf]

private def tangentRingMap (a : Test k M ⟶ scheme E) (ha : AtOrigin (E := E) a) :
    OriginRing E ⟶ CommRingCat.of (FirstOrder k M) :=
  localPointMap a (centre_of_atOrigin a ha)

private instance (a : Test k M ⟶ scheme E) (ha : AtOrigin (E := E) a) :
    IsLocalHom (tangentRingMap a ha).hom := by
  unfold tangentRingMap
  infer_instance

private theorem tangentRingMap_point (a : Test k M ⟶ scheme E) (ha : AtOrigin (E := E) a) :
    localPoint (tangentRingMap a ha) = a :=
  localPoint_localPointMap a (centre_of_atOrigin a ha)

private theorem tangentRingMap_parameter (a : Test k M ⟶ scheme E) (ha : AtOrigin (E := E) a) :
    tangentRingMap a ha (parameter E) = inr (originCoordinate (E := E) a) := by
  apply TrivSqZeroExt.ext
  · exact (ConcreteCategory.congr_hom (tangentMap_aug a ha) (parameter E)).trans (parameter_aug E)
  · exact (originCoordinate_localPoint (tangentRingMap a ha)).symm.trans
      (congrArg (originCoordinate (E := E)) (tangentRingMap_point a ha))

private theorem tangentRingMap_fst (a : Test k M ⟶ scheme E) (ha : AtOrigin (E := E) a)
    (r : OriginRing E) : (tangentRingMap a ha r).fst = augmentation E r :=
  ConcreteCategory.congr_hom (tangentMap_aug a ha) r

private theorem tangentRingMap_ground (a : Test k M ⟶ scheme E) (ha : AtOrigin (E := E) a)
    (c : k) : tangentRingMap a ha (groundSection E c) = inl c := by
  change (groundSection E ≫ tangentRingMap a ha) c =
    (CommRingCat.ofHom (algebraMap k (FirstOrder k M))) c
  exact congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of (FirstOrder k M) => g c)
    (tangentMap_base a ha)

private theorem jet_unique (a : Test k M ⟶ scheme E) (ha : AtOrigin (E := E) a) :
    a = jet (M := M) E (originCoordinate (E := E) a) := by
  have hq : tangentRingMap a ha = jetMap E (originCoordinate (E := E) a) :=
    jetMap_unique (tangentRingMap a ha) (originCoordinate (E := E) a)
      (tangentRingMap_fst a ha) (tangentRingMap_ground a ha) (tangentRingMap_parameter a ha)
  rw [jet, ← hq, tangentRingMap_point a ha]

theorem originTangentCoordinates : OriginTangentCoordinates.{u} := by
  intro k _ E c
  refine ⟨jet E c, ⟨jet_atOrigin c, jet_coord c⟩, ?_⟩
  rintro a ⟨ha, hc⟩
  exact (jet_unique a ha).trans (congrArg (jet E) hc)

end ParameterJets

open Specs.JointGeometry.ShortWeierstrass.Regular (Square Realizes)
open private pointMap specPoint_pointMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Translation

private theorem origin_section (E : Data k) : origin E ≫ structureMap E = 𝟙 _ :=
  specPoint_section (0 : Point E k)

private theorem zero_over_base (E : Data k) :
    zeroMorphism E ≫ structureMap E = structureMap E := by
  change (structureMap E ≫ origin E) ≫ structureMap E = structureMap E
  rw [Category.assoc, origin_section, Category.comp_id]

private theorem zero_on_point {L : Type u} [Field L] [Algebra k L] (P : Point E L) :
    specPoint P ≫ zeroMorphism E = specPoint (0 : Point E L) := by
  change specPoint P ≫ (structureMap E ≫ origin E) = _
  rw [← Category.assoc, specPoint_over_base]
  have h := specPoint_pointMap (Algebra.ofId k L) (0 : Point E k)
  rw [map_zero] at h
  exact h.symm

private theorem constant_coord {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] : originCoordinate (testBase k M ≫ origin E) = 0 := by
  have h : testBase k M ≫ origin E =
      localPoint (augmentation E ≫ CommRingCat.ofHom (algebraMap k (FirstOrder k M))) := by
    rw [← localPoint_precomp, augmentation, localPoint_localPointMap]
  haveI : IsLocalHom (CommRingCat.ofHom (algebraMap k (FirstOrder k M))).hom := by
    refine ⟨fun r hr => ?_⟩
    exact isUnit_iff_isUnit_fst.mp hr
  haveI : IsLocalHom (augmentation E ≫ CommRingCat.ofHom (algebraMap k (FirstOrder k M))).hom :=
    CommRingCat.isLocalHom_comp _ _
  rw [h, originCoordinate_localPoint]
  change (inl (augmentation E (parameter E)) : FirstOrder k M).snd = 0
  rfl

private theorem sum_atOrigin {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] (s : Square E ⟶ scheme E)
    (hs : Realizes E (fun L [Field L] [Algebra k L] P Q => P + Q) s)
    (a : Test k M ⟶ Square E)
    (ha : AtOrigin (a ≫ pullback.fst _ _)) (hb : AtOrigin (a ≫ pullback.snd _ _)) :
    AtOrigin (a ≫ s) := by
  constructor
  · rw [← Category.assoc]
    exact (hs.2 k 0 0 (reduction k M ≫ a)
      (by rw [Category.assoc]; exact ha.1)
      (by rw [Category.assoc]; exact hb.1)).trans (by change specPoint ((0 : Point E k) + 0) = _; rw [zero_add]; rfl)
  · rw [Category.assoc, hs.1, ← Category.assoc]
    exact ha.2

private def firstAxis (E : Data k) : scheme E ⟶ Square E :=
  pullback.lift (𝟙 _) (zeroMorphism E) (by rw [Category.id_comp, zero_over_base])

private def secondAxis (E : Data k) : scheme E ⟶ Square E :=
  pullback.lift (zeroMorphism E) (𝟙 _) (by rw [Category.id_comp, zero_over_base])

private theorem firstAxis_sum (s : Square E ⟶ scheme E)
    (hs : Realizes E (fun L [Field L] [Algebra k L] P Q => P + Q) s) :
    firstAxis E ≫ s = 𝟙 _ := by
  apply fieldPoint_ext (structureMap E)
  · rw [Category.assoc, hs.1]
    simp [firstAxis]
  · simp
  intro L _ _ a ha
  obtain ⟨P, rfl⟩ := (Cubic.fieldPoints E L).2 a |>.mp ha
  simpa only [Category.assoc, Category.comp_id, add_zero] using
    hs.2 L P 0 (specPoint P ≫ firstAxis E) (by simp [firstAxis])
      (by simp [firstAxis, zero_on_point])

private theorem secondAxis_sum (s : Square E ⟶ scheme E)
    (hs : Realizes E (fun L [Field L] [Algebra k L] P Q => P + Q) s) :
    secondAxis E ≫ s = 𝟙 _ := by
  apply fieldPoint_ext (structureMap E)
  · rw [Category.assoc, hs.1, ← Category.assoc]
    simp [secondAxis, zero_over_base]
  · simp
  intro L _ _ a ha
  obtain ⟨P, rfl⟩ := (Cubic.fieldPoints E L).2 a |>.mp ha
  simpa only [Category.assoc, Category.comp_id, zero_add] using
    hs.2 L 0 P (specPoint P ≫ secondAxis E) (by simp [secondAxis, zero_on_point])
      (by simp [secondAxis])

private theorem coord_comp_zero (a : Test k k ⟶ scheme E) (ha : AtOrigin a) :
    AtOrigin (a ≫ zeroMorphism E) ∧ originCoordinate (a ≫ zeroMorphism E) = 0 := by
  unfold Specs.JointGeometry.ShortWeierstrass.zeroMorphism
  rw [← Category.assoc, ha.2]
  refine ⟨⟨?_, ?_⟩, constant_coord⟩
  · have he : reduction k k ≫ testBase k k = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
    rw [← Category.assoc, he, Category.id_comp]
  · rw [Category.assoc]
    rw [origin_section, Category.comp_id]

private theorem tangent_eq (a b : Test k k ⟶ scheme E) (ha : AtOrigin a) (hb : AtOrigin b)
    (h : originCoordinate a = originCoordinate b) : a = b := by
  rw [jet_unique a ha, jet_unique b hb, h]

theorem additionDifferential : AdditionDifferential.{u} := by
  intro k _ _ hc E s hs a ha hb
  refine ⟨sum_atOrigin s hs a ha hb, ?_⟩
  let x := originCoordinate (a ≫ pullback.fst _ _)
  let y := originCoordinate (a ≫ pullback.snd _ _)
  -- Use two independent square-zero directions and then add their coefficients.
  let F : k × k →ₗ[k] k := LinearMap.fst k k k
  let G : k × k →ₗ[k] k := LinearMap.snd k k k
  let P := jet E (x, (0 : k))
  let Q := jet E ((0 : k), y)
  have hp : AtOrigin P := jet_atOrigin _
  have hq : AtOrigin Q := jet_atOrigin _
  let A : Test k (k × k) ⟶ Square E := pullback.lift P Q (hp.2.trans hq.2.symm)
  have ap : A ≫ pullback.fst _ _ = P := by simp [A]
  have aq : A ≫ pullback.snd _ _ = Q := by simp [A]
  have hAs := sum_atOrigin s hs A (ap.symm ▸ hp) (aq.symm ▸ hq)
  have hF : reparametrize F ≫ A = (a ≫ pullback.fst _ _) ≫ firstAxis E := by
    apply pullback.hom_ext
    · simp only [Category.assoc, ap, firstAxis, pullback.lift_fst, Category.comp_id]
      apply tangent_eq _ _ (atOrigin_reparametrize F P hp) ha
      rw [coord_reparametrize _ _ hp, jet_coord]
      rfl
    · simp only [Category.assoc, aq, firstAxis, pullback.lift_snd]
      apply tangent_eq _ _ (atOrigin_reparametrize F Q hq) (coord_comp_zero _ ha).1
      rw [coord_reparametrize _ _ hq, jet_coord, (coord_comp_zero _ ha).2]
      rfl
  have hG : reparametrize G ≫ A = (a ≫ pullback.snd _ _) ≫ secondAxis E := by
    apply pullback.hom_ext
    · simp only [Category.assoc, ap, secondAxis, pullback.lift_fst]
      apply tangent_eq _ _ (atOrigin_reparametrize G P hp) (coord_comp_zero _ hb).1
      rw [coord_reparametrize _ _ hp, jet_coord, (coord_comp_zero _ hb).2]
      rfl
    · simp only [Category.assoc, aq, secondAxis, pullback.lift_snd, Category.comp_id]
      apply tangent_eq _ _ (atOrigin_reparametrize G Q hq) hb
      rw [coord_reparametrize _ _ hq, jet_coord]
      rfl
  have hA : reparametrize (F + G) ≫ A = a := by
    apply pullback.hom_ext
    · rw [Category.assoc, ap]
      apply tangent_eq _ _ (atOrigin_reparametrize _ P hp) ha
      rw [coord_reparametrize _ _ hp, jet_coord]
      exact add_zero x
    · rw [Category.assoc, aq]
      apply tangent_eq _ _ (atOrigin_reparametrize _ Q hq) hb
      rw [coord_reparametrize _ _ hq, jet_coord]
      exact zero_add y
  have hFx : F (originCoordinate (A ≫ s)) = x := by
    rw [← coord_reparametrize F _ hAs, ← Category.assoc, hF, Category.assoc,
      firstAxis_sum s hs, Category.comp_id]
  have hGy : G (originCoordinate (A ≫ s)) = y := by
    rw [← coord_reparametrize G _ hAs, ← Category.assoc, hG, Category.assoc,
      secondAxis_sum s hs, Category.comp_id]
  calc
    originCoordinate (a ≫ s) = (F + G) (originCoordinate (A ≫ s)) := by
      rw [← coord_reparametrize _ _ hAs, ← Category.assoc, hA]
    _ = x + y := by rw [LinearMap.add_apply, hFx, hGy]


private theorem endomorphism_atOrigin {M : Type u} [AddCommGroup M] [Module k M]
    [Module kᵐᵒᵖ M] [IsCentralScalar k M] (f : Endomorphism E)
    (a : Test k M ⟶ scheme E) (ha : AtOrigin a) : AtOrigin (a ≫ f.hom) :=
  ⟨by rw [← Category.assoc, ha.1, f.fixes_origin],
   by rw [Category.assoc, f.over_base]; exact ha.2⟩

private theorem endo_originValue (f : Endomorphism E) : f.hom (originValue E) = originValue E :=
  congrArg (fun g : Spec (.of k) ⟶ scheme E => g (IsLocalRing.closedPoint k)) f.fixes_origin

private def originPullback (f : Endomorphism E) : OriginRing E ⟶ OriginRing E :=
  ((scheme E).presheaf.stalkCongr (Inseparable.of_eq (endo_originValue f).symm)).hom ≫ f.hom.stalkMap (originValue E)

private instance (f : Endomorphism E) : IsLocalHom (originPullback f).hom := by
  unfold originPullback
  haveI := isLocalHom_of_iso
    ((scheme E).presheaf.stalkCongr (Inseparable.of_eq (endo_originValue f).symm))
  exact CommRingCat.isLocalHom_comp _ _

private theorem point_comp_endo (f : Endomorphism E) {M : Type u} [AddCommGroup M] [Module k M]
    [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    (q : OriginRing E ⟶ CommRingCat.of (FirstOrder k M)) :
    localPoint q ≫ f.hom = localPoint (originPullback f ≫ q) := by
  rw [localPoint_postcomp]
  unfold localPoint originPullback
  simp only [Spec.map_comp, Category.assoc, TopCat.Presheaf.stalkCongr_hom,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

private theorem nonzero_on_parameter (f : Endomorphism E) :
    NonzeroDifferentialAt f.hom (originValue E) ↔
      originPullback f (parameter E) ∉ m (originValue E) ^ 2 := by
  let j := (scheme E).presheaf.stalkCongr (Inseparable.of_eq (endo_originValue f).symm)
  have hj : (m (f.hom (originValue E))).comap j.hom.hom = m (originValue E) :=
    IsLocalRing.maximalIdeal_comap _
  constructor
  · rintro ⟨t, ht, hn⟩ h
    let t' := j.inv t
    have he : j.hom t' = t := by
      exact ConcreteCategory.congr_hom j.inv_hom_id t
    have hm : t' ∈ m (originValue E) := by
      rw [← hj]
      change j.hom t' ∈ m (f.hom (originValue E))
      rwa [he]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ((parameter_spec E).2 ▸ hm)
    apply hn
    have hh : originPullback f t' = f.hom.stalkMap (originValue E) t := by
      change f.hom.stalkMap (originValue E) (j.hom t') = _
      rw [he]
    rw [← hh, ← hb, map_mul]
    exact Ideal.mul_mem_left _ _ h
  · intro h
    refine ⟨j.hom (parameter E), ?_, h⟩
    have hp : parameter E ∈ m (originValue E) := by
      rw [(parameter_spec E).2]
      exact Ideal.mem_span_singleton_self _
    exact maps_maximal j.hom.hom hp

private theorem parameterJet_nonzero (r : OriginRing E) (hr : r ∈ m (originValue E)) :
    augmentation E (coefficient E r) ≠ 0 ↔ r ∉ m (originValue E) ^ 2 := by
  letI : IsDomain (OriginRing E) := (Cubic.originParameter E).2.1.choose
  have h0 : augmentation E r = 0 := RingHom.mem_ker.mp (by rwa [augmentation_ker])
  have he : r = coefficient E r * parameter E := by
    simpa [h0] using coefficient_spec E r
  apply not_congr
  change coefficient E r ∈ RingHom.ker (augmentation E).hom ↔ _
  rw [augmentation_ker, (parameter_spec E).2, Ideal.span_singleton_pow]
  constructor
  · intro hb
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hb
    exact Ideal.mem_span_singleton'.mpr ⟨b, by rw [he, ← hb]; ring⟩
  · intro hb
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hb
    refine Ideal.mem_span_singleton'.mpr ⟨b, mul_right_cancel₀ (parameter_spec E).1 ?_⟩
    rw [← he, ← hb, pow_two, mul_assoc]

theorem originDifferentialCriterion : OriginDifferentialCriterion.{u} := by
  intro k _ E f
  let r := originPullback f (parameter E)
  have hp : parameter E ∈ m (originValue E) := by
    rw [(parameter_spec E).2]
    exact Ideal.mem_span_singleton_self _
  have hr : r ∈ m (originValue E) := maps_maximal (originPullback f).hom hp
  have hjet (v : k) :
      originCoordinate (jet E v ≫ f.hom) = augmentation E (coefficient E r) • v := by
    haveI : IsLocalHom (originPullback f ≫ jetMap E v).hom :=
      CommRingCat.isLocalHom_comp (originPullback f) (jetMap E v)
    rw [jet, point_comp_endo, originCoordinate_localPoint]
    change (inl (augmentation E r) +
      inr (augmentation E (coefficient E r) • v) : FirstOrder k k).snd = _
    simp
  rw [nonzero_on_parameter, ← parameterJet_nonzero r hr]
  constructor
  · intro h
    refine ⟨jet E (1 : k), jet_atOrigin (1 : k), ?_⟩
    rw [hjet, smul_eq_mul, mul_one]
    exact h
  · rintro ⟨a, ha, hn⟩ h
    rw [jet_unique a ha, hjet, h, zero_smul] at hn
    exact hn rfl

private theorem integer_step [IsAlgClosed k] (hc : 3 < ringChar k)
    {j : ℤ} (f g : Endomorphism E)
    (hf : ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L), f.mapPoint L P = j • P)
    (hg : ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L), g.mapPoint L P = (j + 1) • P)
    (a : Test k k ⟶ scheme E) (ha : AtOrigin a) :
    originCoordinate (a ≫ g.hom) = originCoordinate (a ≫ f.hom) + originCoordinate a := by
  obtain ⟨s, hs⟩ := Regular.addition hc E
  let l : scheme E ⟶ Square E := pullback.lift f.hom (𝟙 _) (by rw [f.over_base, Category.id_comp])
  have he : l ≫ s = g.hom := by
    refine fieldPoint_ext (structureMap E) (l ≫ s) g.hom ?_ g.over_base ?_
    · rw [Category.assoc, hs.1]
      simp [l, f.over_base]
    · intro L _ _ a ha
      obtain ⟨P, rfl⟩ := (Cubic.fieldPoints E L).2 a |>.mp ha
      rw [← Category.assoc, g.realizes, hg, add_zsmul, one_zsmul, ← hf]
      exact hs.2 L (f.mapPoint L P) P (specPoint P ≫ l) (by
        simp [l, f.realizes]) (by simp [l])
  have hfa := endomorphism_atOrigin f a ha
  have h1 : (a ≫ l) ≫ pullback.fst _ _ = a ≫ f.hom := by simp [l]
  have h2 : (a ≫ l) ≫ pullback.snd _ _ = a := by simp [l]
  have hdiff := (additionDifferential hc E s hs (a ≫ l) (h1.symm ▸ hfa) (h2.symm ▸ ha)).2
  rwa [Category.assoc a l s, he, h1, h2] at hdiff

theorem integerDifferential : IntegerDifferential.{u} := by
  intro k _ _ hc E n
  induction n using Int.induction_on with
  | zero =>
    intro f hf a ha
    have he : f.hom = zeroMorphism E := by
      apply fieldPoint_ext (structureMap E) _ _ f.over_base (zero_over_base E)
      intro L _ _ a ha
      obtain ⟨P, rfl⟩ := (Cubic.fieldPoints E L).2 a |>.mp ha
      rw [f.realizes, hf, zero_zsmul, zero_on_point]
    rw [he, (coord_comp_zero a ha).2, zero_zsmul]
  | succ j ih =>
    intro g hg a ha
    obtain ⟨f, hf⟩ := Regular.integerMultiplication hc E j
    rw [integer_step hc f g hf hg a ha, ih f hf a ha, add_zsmul, one_zsmul]
  | pred j ih =>
    intro f hf a ha
    obtain ⟨g, hg⟩ := Regular.integerMultiplication hc E (-(j : ℤ))
    have hg' (L : Type u) [Field L] [Algebra k L] (P : Point E L) :
        g.mapPoint L P = ((-(j : ℤ) - 1) + 1) • P := by rw [sub_add_cancel]; exact hg L P
    have h := integer_step hc f g hf hg' a ha
    rw [ih g hg a ha] at h
    change originCoordinate (a ≫ f.hom) = (-(j : ℤ) - 1) • originCoordinate a
    rw [sub_zsmul, one_zsmul, h]
    simp [add_assoc]

end JointGeometry.ShortWeierstrass.Differential
