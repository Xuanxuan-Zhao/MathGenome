import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiNormalizationComponents
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GraphOrders
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionSampleMultiplicity
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open GeoVolumeTwo.Analytification GeoVolumeTwo.Betti.Fundamental
open Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)
open SchemeFoundations SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType)
open private pointDim_finite from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionSampleMultiplicity
open private dimension_normalization pointDim_eq_iff_coheight_eq pointDim_generic
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

namespace GeoVolumeTwo.BettiNormalizationComponents
attribute [local instance] specializationOrder
set_option backward.isDefEq.respectTransparency false

private lemma principal {T : Scheme.{0}} [IsLocallyNoetherian T]
    (s : Γ(T, ⊤)) (x : T) (hx : ¬ IsUnit (T.presheaf.germ ⊤ x trivial s)) :
    ∃ y : T, y ⤳ x ∧ Order.coheight y ≤ 1 ∧ ¬ IsUnit (T.presheaf.germ ⊤ y trivial s) := by
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have : IsNoetherianRing Γ(T,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  let a : Γ(T,U) := T.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s
  have ha (z : U) : a ∈ (hU.primeIdealOf z).asIdeal ↔
      ¬ IsUnit (T.presheaf.germ ⊤ z.val trivial s) := by
    rw [hU.primeIdealOf_eq_map_closedPoint]
    change ¬ IsUnit (T.presheaf.germ U z.val z.property a) ↔ _
    unfold a
    rw [T.presheaf.germ_res_apply]
  let z : U := ⟨x,hu⟩
  obtain ⟨p,hp,hle⟩ := Ideal.exists_minimalPrimes_le
    (Ideal.span_le.mpr (singleton_subset_iff.mpr ((ha z).mpr hx)))
  let q : PrimeSpectrum Γ(T,U) := ⟨p,hp.1.1⟩
  refine ⟨hU.fromSpec q, ?_, ?_, ?_⟩
  · have e := ((PrimeSpectrum.le_iff_specializes q (hU.primeIdealOf z)).mp hle).map
      hU.fromSpec.continuous
    rw [hU.fromSpec_primeIdealOf] at e
    exact e
  · rw [coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp
  · obtain ⟨w,hw⟩ := hU.isoSpec.hom.surjective q
    change hU.primeIdealOf w = q at hw
    rw [← hw, hU.fromSpec_primeIdealOf, ← ha, hw]
    exact hp.1.2 (Ideal.subset_span (mem_singleton a))

private lemma range_generic {A T : Scheme.{0}} [IsIntegral A] (g : A ⟶ T)
    [UniversallyClosed g] : range g = closure {g (genericPoint A)} := by
  rw [← image_singleton, g.isClosedMap.closure_image_eq_of_continuous g.continuous,
    (genericPoint_spec A).def, image_univ]

private lemma ker_rad {A T : Scheme.{0}} [IsReduced A] (g : A ⟶ T) [QuasiCompact g] :
    g.ker.radical = g.ker := by
  ext U : 2
  rw [Scheme.IdealSheafData.radical_ideal, g.ker_apply, Ideal.radical_eq_iff]
  rintro a ⟨n, hn⟩
  rw [RingHom.mem_ker, map_pow] at hn
  exact RingHom.mem_ker.mpr (IsNilpotent.mk _ _ hn).eq_zero

private lemma factor {A Z T : Scheme.{0}} [IsReduced A] [IsReduced Z]
    (g : A ⟶ T) [IsFinite g] (i : Z ⟶ T) [IsClosedImmersion i]
    (hr : range g = range i) :
    ∃ f : A ⟶ Z, IsFinite f ∧ Function.Surjective f ∧ g = f ≫ i := by
  have hs : i.ker.support = g.ker.support := by
    apply SetLike.coe_injective
    rw [i.support_ker, g.support_ker, hr]
  have hk : i.ker = g.ker := by
    simpa only [Scheme.IdealSheafData.vanishingIdeal_support, ker_rad] using
      congrArg Scheme.IdealSheafData.vanishingIdeal hs
  let f := IsClosedImmersion.lift i g hk.le
  have hf : f ≫ i = g := IsClosedImmersion.lift_fac i g hk.le
  have : IsFinite (f ≫ i) := hf.symm ▸ inferInstanceAs (IsFinite g)
  refine ⟨f, IsFinite.of_comp f i, ?_, hf.symm⟩
  intro z
  obtain ⟨x,hx⟩ := (show i z ∈ range g by rw [hr]; exact mem_range_self z)
  exact ⟨x, i.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hf, hx])⟩

private lemma cover {T X : Scheme.{0}} [IsIntegral T] [IsIntegral X]
    (p : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType p] [QuasiCompact p]
    (ν : T ⟶ X) [IsFinite ν] (hd : topologicalKrullDim T = topologicalKrullDim X)
    (η : X) (hη : Order.coheight η = 1) (s : Γ(X,⊤))
    (hs : ∀ z : X, ¬ IsUnit (X.presheaf.germ ⊤ z trivial s) ↔ z ∈ closure {η})
    (x : T) (hx : ν x ∈ closure {η}) :
    ∃ y : T, ν y = η ∧ x ∈ closure {y} := by
  let := noetherianOfFiniteType (ν ≫ p)
  have e (w : T) : ¬ IsUnit (T.presheaf.germ ⊤ w trivial (ν.appTop s)) ↔
      ν w ∈ closure {η} := by
    have h := ν.germ_stalkMap_apply ⊤ w trivial s
    change (ν.stalkMap w).hom (X.presheaf.germ ⊤ (ν w) trivial s) =
      T.presheaf.germ ⊤ w trivial (ν.appTop s) at h
    rw [← h, isUnit_map_iff, hs]
  obtain ⟨y,hy,hc,he⟩ := principal _ x ((e x).mpr hx)
  refine ⟨y, ?_, specializes_iff_mem_closure.mp hy⟩
  have hle : ν y ≤ η := specializes_iff_mem_closure.mpr ((e y).mp he)
  by_contra hne
  have ht := Order.coheight_add_one_le (lt_of_le_of_ne hle hne)
  rw [hη, ← (pointDim_eq_iff_coheight_eq p ν hd y).mp (pointDim_finite p ν y)] at ht
  exact (by decide : ¬ (1:ℕ∞) + 1 ≤ 1) (ht.trans hc)

private lemma branch_range {T : Scheme.{0}} (x : T) :
    range (reducedClosureι x) = closure {x} := by
  rw [reducedClosureι, Scheme.IdealSheafData.range_subschemeι, reducedClosureIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

private lemma branch_generic {T : Scheme.{0}} (x : T) [IsIntegral (reducedClosure x)] :
    reducedClosureι x (genericPoint (reducedClosure x)) = x := by
  apply Inseparable.eq
  apply Specializes.antisymm
  · rw [specializes_iff_mem_closure, ← range_generic, branch_range]
    exact subset_closure (mem_singleton x)
  · rw [specializes_iff_mem_closure, ← branch_range]
    exact mem_range_self _

theorem decomposition : _root_.Specs.GeoVolumeTwo.BettiNormalizationComponents.decomposition := by
  intro X Z _ _ d hx hz i _ η hi hη s _ hs
  obtain ⟨⟨hlt,hq,hsep⟩,_,_⟩ := hx
  obtain ⟨⟨hzlt,hzq,_⟩,_,hd⟩ := hz
  obtain ⟨hint,hfin,_,_⟩ := GraphOrders.normalizationFibre X.hom
  let ν := fromNormalization X.left
  let N : Variety := Over.mk (ν ≫ X.hom)
  let B := {x : normalization X.left // ν x = η}
  let W (b : B) : Variety := Over.mk (reducedClosureι b.val ≫ N.hom)
  let j (b : B) : W b ⟶ N := Over.homMk (reducedClosureι b.val) rfl
  have hr : range i.left = closure {η} := by rw [range_generic, hi]
  have hw (b : B) : IntegralDim (W b) d := by
    refine ⟨?_, ChowCycleGroups.reducedClosureIntegral b.val, ?_⟩
    · let g := reducedClosureι b.val ≫ fromNormalization X.left ≫ X.hom
      change LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsSeparated g
      exact ⟨inferInstance,inferInstance,inferInstance⟩
    · change topologicalKrullDim (reducedClosure b.val) = _
      rw [ChowCycleGroups.reducedClosureDimension, pointDim_finite X.hom ν, b.property,
        ← hi, ← pointDim_finite X.hom i.left, pointDim_generic, hd]
  have hg (b : B) : letI := (hw b).2.1
                    (j b).left (genericPoint (W b).left) = b.val := by
    have := ChowCycleGroups.reducedClosureIntegral b.val
    exact branch_generic b.val
  have hj (b : B) : IsClosedImmersion (j b).left :=
    inferInstanceAs (IsClosedImmersion (reducedClosureι b.val))
  have hf (b : B) : ∃ f : W b ⟶ Z, IsFinite f.left ∧ Function.Surjective f.left ∧
      (j b).left ≫ ν = f.left ≫ i.left := by
    have := (hw b).2.1
    have he : range ((j b).left ≫ ν) = range i.left := by
      rw [range_generic, Scheme.Hom.comp_apply, hg, hr]
      exact congrArg (fun t : X.left => closure ({t} : Set X.left)) b.property
    obtain ⟨g,hgfin,honto,eq⟩ := factor _ _ he
    have e : g ≫ Z.hom = (W b).hom := by
      rw [← Over.w i, ← Category.assoc, ← eq, Category.assoc]
      rfl
    exact ⟨Over.homMk g e,hgfin,honto,eq⟩
  choose f hff hsur he using hf
  refine ⟨W,hw,j,f,hj,hg,?_,hff,hsur,he,?_⟩
  · intro b c h
    exact Subtype.ext ((hg b).symm.trans (h.trans (hg c)))
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨b,y,rfl⟩
      exact ⟨(f b).left y, congrArg (fun g : (W b).left ⟶ X.left => g y) (he b).symm⟩
    · intro h
      change ν x ∈ range i.left at h
      rw [hr] at h
      obtain ⟨y,hy,hm⟩ := cover X.hom ν (dimension_normalization X.left X.hom) η hη s
        (fun z => (hs z).trans (by rw [hr])) x h
      exact ⟨⟨y,hy⟩,(branch_range y).symm ▸ hm⟩

end GeoVolumeTwo.BettiNormalizationComponents
