import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupLinePullback
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SmoothFactorial
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace
open SchemeFoundations SchemeFoundations.DivisorSpecs SchemeFoundations.CartierWeilComparison
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)
open scoped nonZeroDivisors
open private coheight_eq_zero_iff_generic genericFiber_flat genericFiber_integral_dominant
  coheight_eq_of_flat_preimmersion order_eq_of_flat_preimmersion
  genericStalkMap_isIso_of_flat_preimmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private fibre_stalk_length
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
open private order_zero_of_stalk_unit order_pullback_fraction flatDifferenceOfQuotientLengths order_pullback_zero_over_generic
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
open private affine_primeOf_height affine_primeOf_injective orderHom
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison

universe u
noncomputable section
namespace GeoVolumeTwo.GroupLinePullback
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

section DivisorArgument
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

lemma above_one {x z : X} (hx : coheight x = 1) (hz : z ⤳ x) (hne : z ≠ x) :
    z = genericPoint X := by
  have h := (coheight_le_coe_iff (n := 1)).mp (by simpa using hx.le : coheight x ≤ ↑(1:ℕ))
    z ⟨hz, fun h => hne (hz.antisymm h).eq⟩
  exact (coheight_eq_zero_iff_generic X z).mp (by simpa using h)

variable (q : X ⟶ Y) [IsDominant q] [Flat q]

lemma image_one {x : X} (hx : coheight x = 1) (hn : q x ≠ genericPoint Y) :
    coheight (q x) = 1 := by
  apply le_antisymm
  · rw [← Nat.cast_one (R := ℕ∞)]
    apply coheight_le_coe_iff.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Flat.generalizingMap q (show y ⤳ q x from hy.le)
    rw [above_one hx hz (fun h => hy.not_ge (le_of_eq (congrArg q h))), generic_image,
      (coheight_eq_zero_iff_generic Y _).mpr rfl]
    simp
  · exact Order.one_le_iff_ne_zero.mpr (mt (coheight_eq_zero_iff_generic Y _).mp hn)

variable [∀ y, IsIntegral (q.fiber y)]

def liftPoint (y : Y) : X := q.fiberι y (genericPoint (q.fiber y))

omit [Flat q] in
lemma liftPoint_eq {x : X} (hx : coheight x = 1) (hn : q x ≠ genericPoint Y) :
    liftPoint q (q x) = x := by
  by_contra h
  obtain ⟨z,hz⟩ : x ∈ Set.range (q.fiberι (q x)) := by rw [q.range_fiberι]; exact rfl
  have hs : liftPoint q (q x) ⤳ x :=
    by simpa only [hz, liftPoint] using (genericPoint_specializes z).map (q.fiberι (q x)).continuous
  have e : q (liftPoint q (q x)) = q x := (q.fiberHomeo (q x) (genericPoint _)).property
  rw [above_one hx hs h, generic_image] at e
  exact hn e.symm

omit [IsIntegral X] [IsIntegral Y] [IsDominant q] [Flat q] in
open IsLocalRing in
lemma fiber_length (y : Y) :
    let x := liftPoint q y
    Module.length (X.presheaf.stalk x) ((X.presheaf.stalk x) ⧸
      (maximalIdeal (Y.presheaf.stalk (q x))).map (q.stalkMap x).hom) = 1 := by
  let z := genericPoint (q.fiber y)
  have hy : q (q.fiberι y z) = y := (q.fiberHomeo y z).property
  let e := Y.presheaf.stalkCongr (Inseparable.of_eq hy.symm)
  have he : (maximalIdeal (Y.presheaf.stalk y)).map e.hom.hom =
      maximalIdeal (Y.presheaf.stalk (q (q.fiberι y z))) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ (ConcreteCategory.bijective_of_isIso e.hom).2
  have h := fibre_stalk_length q y z
  dsimp only at h
  rw [CommRingCat.hom_comp, ← Ideal.map_map, he] at h
  refine h.symm.trans ?_
  change Module.length (q.fiber y).functionField (q.fiber y).functionField = 1
  exact Module.length_eq_one _ _

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

lemma ord_vertical {x : X} (hx : coheight x = 1) (hn : q x ≠ genericPoint Y)
    (a : Y.functionFieldˣ) :
    Scheme.ord (functionFieldPullback q a.val) x = Scheme.ord a.val (q x) := by
  have h := fiber_length q (q x)
  dsimp only at h
  rw [liftPoint_eq q hx hn] at h
  let R := Y.presheaf.stalk (q x)
  let S := X.presheaf.stalk x
  letI : Algebra R S := (q.stalkMap x).hom.toAlgebra
  letI : Module.Flat R S := Flat.stalkMap q x
  letI : IsLocalHom (algebraMap R S) := q.toLRSHom.prop x
  obtain ⟨b,c,hbc⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) a.val
  have hb : b ≠ 0 := fun e => a.ne_zero (by rw [← hbc,e,IsLocalization.mk'_zero])
  let b' : nonZeroDivisors R := ⟨b,mem_nonZeroDivisors_of_ne_zero hb⟩
  rw [order_pullback_fraction q x hx b' c a hbc.symm, ← hbc,
    ChowCycleGroups.principalOrderLength (q x) (image_one q hx hn) b' c]
  have hh := flatDifferenceOfQuotientLengths (B := S) b c.val
  change Module.length S (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) = 1 at h
  rw [h, ENat.toNat_one, Nat.cast_one, mul_one] at hh
  exact hh

open scoped Classical in
lemma prime_function [IsAffine X] [UniqueFactorizationMonoid Γ(X, ⊤)]
    (hN : X.IsNormal) (y : X) (hy : coheight y = 1) :
    ∃ a : X.functionFieldˣ, ∀ z : X, coheight z = 1 →
      Scheme.ord a.val z = if z = y then 1 else 0 := by
  let U : X.Opens := ⊤
  letI : Nonempty U := ⟨⟨y,trivial⟩⟩
  have hU : IsAffineOpen U := isAffineOpen_top X
  let p := fun x : X => (hU.primeIdealOf ⟨x, trivial⟩).asIdeal
  have hp (x : X) : (p x).height = coheight x := affine_primeOf_height hU ⟨x,trivial⟩
  have hpy := (hp y).trans hy
  obtain ⟨r,hr⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hpy
  change p y = Ideal.span {r} at hr
  have hr0 : r ≠ 0 := fun e => (p y).ne_bot_of_height_eq_one hpy
    (by rw [hr,e,Ideal.span_singleton_zero])
  let a : X.functionFieldˣ := Units.mk0 (X.germToFunctionField U r)
    ((map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr hr0)
  refine ⟨a, fun z hz => ?_⟩
  let g := (X.presheaf.germ U z trivial).hom
  have he : a.val = algebraMap (X.presheaf.stalk z) X.functionField (g r) :=
    (X.algebraMap_germ_eq_germToFunctionField (show z ∈ U from trivial) r).symm
  by_cases h : z = y
  · subst y
    letI := stalk_isDVR hN hz
    letI := X.presheaf.algebra_section_stalk (⟨z,trivial⟩ : U)
    letI := hU.isLocalization_stalk ⟨z,trivial⟩
    have hm : (p z).map g = IsLocalRing.maximalIdeal (X.presheaf.stalk z) :=
      IsLocalization.AtPrime.map_eq_maximalIdeal _ _
    rw [hr,Ideal.map_span,Set.image_singleton] at hm
    rw [ite_eq_left rfl, Scheme.ord_eq_iff hz a.ne_zero, he]
    exact Ring.ordFrac_irreducible ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hm.symm)
  · rw [ite_eq_right h,he]
    apply order_zero_of_stalk_unit
    by_contra hn
    have hrz : r ∈ p z := by
      unfold p
      rw [hU.primeIdealOf_eq_map_closedPoint]
      exact hn
    have hle : p y ≤ p z := by rw [hr,Ideal.span_singleton_le_iff_mem]; exact hrz
    letI : (p y).FiniteHeight := ⟨Or.inr (by rw [hpy]; simp)⟩
    have heq := (p y).eq_of_le_of_height_le hle (by rw [hp,hp,hz,hy])
    exact h (congrArg Subtype.val (affine_primeOf_injective hU
      (show hU.primeIdealOf ⟨z,trivial⟩ = hU.primeIdealOf ⟨y,trivial⟩ from
        PrimeSpectrum.ext heq.symm)))

section Generic
variable [IsAffine (q.fiber (genericPoint Y))]
  [IsLocallyNoetherian (q.fiber (genericPoint Y))]
  [UniqueFactorizationMonoid Γ(q.fiber (genericPoint Y), ⊤)]

omit [Flat q] [IsLocallyNoetherian Y] in
open scoped Classical in
lemma horizontal_function (hN : (q.fiber (genericPoint Y)).IsNormal)
    (y : X) (hy : coheight y = 1) (he : q y = genericPoint Y) :
    ∃ a : X.functionFieldˣ, ∀ z : X, coheight z = 1 → q z = genericPoint Y →
      Scheme.ord a.val z = if z = y then 1 else 0 := by
  let i := q.fiberι (genericPoint Y)
  letI : Flat i := genericFiber_flat q
  letI : IsDominant i := (genericFiber_integral_dominant q).2
  letI : IsIso (genericStalkMap i) := genericStalkMap_isIso_of_flat_preimmersion i
  obtain ⟨y',rfl⟩ : y ∈ Set.range i := by unfold i; rw [q.range_fiberι]; exact he
  obtain ⟨b,hb⟩ := prime_function hN y' ((coheight_eq_of_flat_preimmersion i y').symm.trans hy)
  let e := (asIso (genericStalkMap i)).commRingCatIsoToRingEquiv
  let a := Units.map e.symm.toMonoidHom b
  refine ⟨a,fun z hz h => ?_⟩
  obtain ⟨z',rfl⟩ : z ∈ Set.range i := by unfold i; rw [q.range_fiberι]; exact h
  have ha : genericStalkMap i a.val = b.val := e.apply_symm_apply _
  rw [← order_eq_of_flat_preimmersion i z' a,ha,
    hb z' ((coheight_eq_of_flat_preimmersion i z').symm.trans hz),
    i.isEmbedding.injective.eq_iff]

omit [Flat q] [IsLocallyNoetherian Y] in
lemma clear_horizontal [CompactSpace X] (hN : (q.fiber (genericPoint Y)).IsNormal)
    (W : WeilDiv X) :
    ∃ a : X.functionFieldˣ, ∀ z : X, coheight z = 1 → q z = genericPoint Y →
      Scheme.ord a.val z = weilCoefficient W z := by
  classical
  let T := {y : X | weilCoefficient W y ≠ 0 ∧ q y = genericPoint Y}
  have ht : T.Finite := W.val.finite_support.subset (fun _ h => h.1)
  letI := ht.fintype
  choose g hg using fun y : T => horizontal_function q hN y.val (W.property y.property.1) y.property.2
  let a : Additive X.functionFieldˣ := ∑ y : T, weilCoefficient W y.1 • Additive.ofMul (g y)
  refine ⟨a.toMul,fun z hz he => ?_⟩
  change orderHom z a = _
  have h (y : T) : orderHom z (Additive.ofMul (g y)) = if z = y.1 then 1 else 0 :=
    hg y z hz he
  simp only [a,map_sum,map_zsmul,h]
  by_cases hw : weilCoefficient W z = 0
  · rw [hw]
    apply Finset.sum_eq_zero
    intro y _
    have hn : z ≠ y.1 := fun e => y.2.1 (e ▸ hw)
    simp [hn]
  · rw [Finset.sum_eq_single_of_mem (⟨z,hw,he⟩ : T) (Finset.mem_univ _) ?_]
    · simp
    · intro y _ hy
      have hn : z ≠ y.1 := fun e => hy (Subtype.ext e.symm)
      simp [hn]
end Generic


lemma vertical_descent [CompactSpace X] (hX : X.IsNormal) (hY : Y.IsNormal)
    (hF : CartierWeilSpecs.LocallyFactorial Y)
    (D : CartierDiv X) (hD : ∀ x, coheight x = 1 → q x = genericPoint Y →
      weilCoefficient (toWeil X D) x = 0) :
    ∃ L : LineBundle Y, Nonempty ((modulePullback q).obj L.val ≅ associatedModule D) := by
  classical
  let W := toWeil X D
  let c : Y → ℤ := fun y => if coheight y = 1 then weilCoefficient W (liftPoint q y) else 0
  have hc : (Function.support c).Finite := by
    refine (W.val.finite_support.image q).subset ?_
    intro y hy
    refine ⟨liftPoint q y, ?_, (q.fiberHomeo y (genericPoint _)).property⟩
    change c y ≠ 0 at hy
    unfold c at hy
    split at hy
    · exact hy
    · contradiction
  let B : WeilDiv Y := ⟨⟨c, Set.subset_univ _, fun y _ =>
    ⟨Set.univ, Filter.univ_mem, hc.subset (fun _ h => h.2)⟩⟩, by
      intro y hy
      change c y ≠ 0 at hy
      by_contra h
      simp [c] at hy
      exact h hy.1⟩
  obtain ⟨E,hE⟩ := toWeil_surjective hY hF B
  obtain ⟨p,hp,hi⟩ := CartierAndWeilDivisors.cartierPullback q
  have hd : p E = D := by
    apply toWeil_injective hX
    apply Subtype.ext
    ext x
    change weilCoefficient (toWeil X (p E)) x = weilCoefficient W x
    by_cases hx : coheight x = 1
    · obtain ⟨U,hu,a,ha⟩ := CartierAndWeilDivisors.exists_equation E (q x)
      rw [toWeil_equation (hp E U a ha) (⟨x,hu⟩ : q ⁻¹ᵁ U)]
      change Scheme.ord (functionFieldPullback q a.val) x = _
      by_cases hn : q x = genericPoint Y
      · exact (order_pullback_zero_over_generic q x hn a).trans (hD x hx hn).symm
      rw [ord_vertical q hx hn, ← toWeil_equation ha (⟨q x,hu⟩ : U), hE]
      change c (q x) = _
      simp only [c,image_one q hx hn,ite_true,liftPoint_eq q hx hn]
    · exact (not_not.mp fun h => hx ((toWeil X (p E)).property h)).trans
        (not_not.mp fun h => hx (W.property h)).symm
  exact ⟨⟨_,Divisors.associatedLine Y E⟩,hd ▸ hi E⟩

lemma descend [CompactSpace X] [IsAffine (q.fiber (genericPoint Y))]
    [IsLocallyNoetherian (q.fiber (genericPoint Y))]
    [UniqueFactorizationMonoid Γ(q.fiber (genericPoint Y), ⊤)]
    (hN : (q.fiber (genericPoint Y)).IsNormal)
    (hX : X.IsNormal) (hY : Y.IsNormal) (hF : CartierWeilSpecs.LocallyFactorial Y)
    (M : LineBundle X) :
    ∃ L : LineBundle Y, Nonempty ((modulePullback q).obj L.val ≅ M.val) := by
  obtain ⟨D,⟨e⟩⟩ := CartierPicard.representsLineBundles X M
  obtain ⟨a,ha⟩ := clear_horizontal q hN (toWeil X D)
  let P := principalCartierHom X (Additive.ofMul a)
  have h : ∀ x, coheight x = 1 → q x = genericPoint Y →
      weilCoefficient (toWeil X (D - P)) x = 0 := by
    intro x hx he
    rw [map_sub]
    unfold P
    rw [toWeil_principal]
    exact sub_eq_zero.mpr (ha x hx he).symm
  obtain ⟨L,⟨i⟩⟩ := vertical_descent q hX hY hF (D-P) h
  have hp : P ∈ (CartierPicard.toPic X).ker := by
    rw [CartierPicard.toPic_ker]
    exact ⟨_,rfl⟩
  have he : CartierPicard.toPic X (D-P) = CartierPicard.toPic X D := by
    rw [map_sub,AddMonoidHom.mem_ker.mp hp,sub_zero]
  rw [CartierPicard.toPic_apply _ (Divisors.associatedLine X _),
    CartierPicard.toPic_apply D (Divisors.associatedLine X D)] at he
  obtain ⟨j⟩ : Nonempty (associatedModule (D-P) ≅ associatedModule D) :=
    Quotient.exact (congrArg Additive.toMul he)
  exact ⟨L,⟨i ≪≫ j ≪≫ e⟩⟩

end DivisorArgument

open TensorProduct in
lemma tensor_ufd {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (f : MvPolynomial (Fin r) k) (hf : f ≠ 0) :
    IsDomain (K ⊗[k] Localization.Away f) ∧
    UniqueFactorizationMonoid (K ⊗[k] Localization.Away f) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin r) k K
  letI := e.toRingEquiv.isDomain_iff.mpr inferInstance
  letI := e.symm.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hn : (1 : K) ⊗ₜ[k] f ≠ 0 := by
    rw [← MvPolynomial.algebraTensorAlgEquiv_symm_map]
    exact (map_ne_zero_iff _ e.symm.injective).mpr
      ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k K).injective)).mpr hf)
  let d := IsLocalization.Away.tensorProductEquivTMulRight k K f (Localization.Away f)
  exact ⟨d.toRingEquiv.isDomain_iff.mpr (Localization.Away.isDomain hn),
    d.symm.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance⟩

lemma field_pullback {k K : Type u} [Field k] [Field K] {r : ℕ}
    (f : MvPolynomial (Fin r) k) (hf : f ≠ 0)
    (y : Spec (.of K) ⟶ Spec (.of k)) {Z : Scheme.{u}}
    {a : Z ⟶ Spec (.of (Localization.Away f))} {b : Z ⟶ Spec (.of K)}
    (h : IsPullback a b (Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f)))) y) :
    IsIntegral Z ∧ IsAffine Z ∧ UniqueFactorizationMonoid Γ(Z,⊤) := by
  obtain ⟨g,rfl⟩ := Scheme.Spec.map_surjective y
  letI : Algebra k K := g.unop.hom.toAlgebra
  let e := h.flip.isoPullback ≪≫ pullbackSpecIso k K (Localization.Away f)
  obtain ⟨hd,hu⟩ := tensor_ufd (K := K) f hf
  let t := (Scheme.Γ.mapIso e.op) 
  exact ⟨IsIntegral.of_isIso e.inv, IsAffine.of_isIso e.hom,
    ((Scheme.ΓSpecIso _).symm ≪≫ t).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid hu⟩

open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

lemma smooth_normal {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [Smooth p] : X.IsNormal := by
  intro x
  letI := regularStalks_of_smooth p x
  obtain ⟨hd,hu⟩ := SmoothFactorial.factorial (X.presheaf.stalk x)
  exact ⟨hd,inferInstance⟩

/-- All components through a point coincide when its stalk is a domain. -/
lemma component_at {X : Scheme.{u}} (x : X) [IsDomain (X.presheaf.stalk x)]
    {C : Set X} (hC : C ∈ irreducibleComponents X) (hx : x ∈ C) :
    C = closure (Set.range (X.fromSpecStalk x)) := by
  have hir : IsIrreducible (Set.range (X.fromSpecStalk x)) := by
    rw [← Set.image_univ]
    exact
      (irreducibleSpace_def _ |>.mp (inferInstance : IrreducibleSpace (Spec (X.presheaf.stalk x)))).image
        _ (X.fromSpecStalk x).continuous.continuousOn
  have hg := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)
  have hsub : C ⊆ closure (Set.range (X.fromSpecStalk x)) := by
    have hm : hC.1.genericPoint ∈ Set.range (X.fromSpecStalk x) := by
      rw [X.range_fromSpecStalk]
      exact hg.specializes hx
    exact hg ▸ closure_mono (Set.singleton_subset_iff.mpr hm)
  exact le_antisymm hsub (hC.2 hir.closure hsub)

lemma connected_integral (X : Scheme.{u}) [ConnectedSpace X] [AlgebraicGeometry.IsNoetherian X]
    (h : X.IsNormal) : IsIntegral X := by
  letI (x : X) : IsDomain (X.presheaf.stalk x) := (h x).1
  letI := isReduced_of_isReduced_stalk X
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let C := irreducibleComponent x
  have hc : C ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  have he : Cᶜ = ⋃₀ (irreducibleComponents X \ {C}) := by
    ext y
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,?_⟩,
        mem_irreducibleComponent⟩
      intro e
      exact hy ((show irreducibleComponent y = C from e) ▸ mem_irreducibleComponent)
    · rintro ⟨D,⟨hd,hn⟩,hy⟩ hcy
      exact hn ((component_at y hd hy).trans (component_at y hc hcy).symm)
  have hop : IsOpen C := by
    rw [← isClosed_compl_iff,he]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_sUnion
      fun D hd => isClosed_of_mem_irreducibleComponents _ hd.1
  have hcl : IsClopen C := ⟨isClosed_of_mem_irreducibleComponents _ hc,hop⟩
  letI : IrreducibleSpace X := (irreducibleSpace_def _).mpr (show IsIrreducible (Set.univ : Set X) from by rw [← hcl.eq_univ hc.1.1]; exact hc.1)
  exact isIntegral_of_irreducibleSpace_of_isReduced X

lemma principal_smooth {k : Type u} [Field k] {r : ℕ} (f : MvPolynomial (Fin r) k) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f)))) := by
  apply HasRingHomProperty.Spec_iff.mpr
  apply RingHom.smooth_algebraMap.mpr
  letI : Algebra.Smooth k (MvPolynomial (Fin r) k) := ⟨inferInstance,inferInstance⟩
  letI : Algebra.Smooth (MvPolynomial (Fin r) k) (Localization.Away f) :=
    Algebra.Smooth.of_isLocalization_Away f
  exact Algebra.Smooth.comp k (MvPolynomial (Fin r) k) _

open SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType)

theorem fromBase : Specs.GeoVolumeTwo.GroupLinePullback.fromBase.{u} := by
  intro k _ _ G _ _ _ _ r _ _ f hf v M
  letI : Smooth v := principal_smooth f
  letI : GeometricallyIntegral v := by
    constructor
    intro K _ y Z a b h
    exact (field_pullback f hf y h).1
  letI := noetherianOfFiniteType G.hom
  have hY := smooth_normal G.hom
  letI := connected_integral G.left hY
  let q := pullback.fst G.hom v
  letI : Smooth q := inferInstanceAs (Smooth (pullback.fst G.hom v))
  letI : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.fst G.hom v))
  letI := noetherianOfFiniteType (q ≫ G.hom)
  let η := genericPoint G.left
  let p := q.fiberToSpecResidueField η
  letI : Smooth p := inferInstanceAs (Smooth (pullback.snd q (G.left.fromSpecResidueField η)))
  letI := noetherianOfFiniteType p
  have hpb := (IsPullback.of_hasPullback q (G.left.fromSpecResidueField η)).paste_horiz
    (IsPullback.of_hasPullback G.hom v).flip
  obtain ⟨_,ha,hu⟩ := field_pullback f hf _ hpb
  letI : IsAffine (q.fiber (genericPoint G.left)) := ha
  letI : UniqueFactorizationMonoid Γ(q.fiber (genericPoint G.left),⊤) := hu
  exact descend q (smooth_normal p) (smooth_normal (q ≫ G.hom)) hY
    (SmoothFactorial.comparison G.hom).1 M

end GeoVolumeTwo.GroupLinePullback
