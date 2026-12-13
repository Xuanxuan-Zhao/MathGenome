import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.EtaleMorphisms
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDivisor
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# The divisor sequence on the small étale site of a smooth integral curve

We use the chartwise proof of the fundamental exact sequence in the Stacks
Project, Étale Cohomology, section “Higher vanishing for the multiplicative
group”. The valuation on an integral affine chart is computed in its
function field. Étale maps preserve that valuation because they carry
uniformizers to uniformizers.

Finite support is used on affine charts. Descent then gives a morphism on
the entire site, including non-quasi-compact objects. For surjectivity we
test cancellation on each summand and lift its sections Zariski locally.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.IntegralSchemeNormalization
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Divisor
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace GeoVolumeTwo.EtaDivisor
variable (d : rootsDescent.{u}) (c : continuousChange.{u}) (X : Scheme.{u}) [IsIntegral X]

lemma genericQC : QuasiCompact (genericPointMorphism X) :=
  ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩

lemma genericDominant : IsSchemeTheoreticallyDominant (genericPointMorphism X) := by
  have : IsDominant (genericPointMorphism X) :=
    ⟨(dense_iff_closure_eq.mpr (genericPoint_spec X)).mono (by
      rw [Set.singleton_subset_iff]
      exact ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩)⟩
  exact IsSchemeTheoreticallyDominant.of_isDominant _

lemma restrict_injective (U : X.Etale) :
    Function.Injective (resRoot 0 (pullback.fst U.hom (genericPointMorphism X))) := by
  have := genericQC X
  have := genericDominant X
  have : AlgebraicGeometry.Etale U.hom := U.prop
  have : Flat U.hom := (AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp U.prop).1
  intro a b h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply (pullback.fst U.hom (genericPointMorphism X)).app_injective ⊤
  exact congrArg (fun z : Roots 0 (pullback U.hom (genericPointMorphism X)) =>
    z.toMul.val.val) h

lemma inclusion_mono : Mono (inclusion d c X) := by
  constructor
  intro T a b e
  ext U t
  apply restrict_injective X U.unop
  exact ConcreteCategory.congr_hom (congrArg (fun f : T ⟶ rational d c X => f.hom.app U) e) t

lemma quotient_exact :
    (ShortComplex.mk _ _ (cokernel.condition (inclusion d c X))).ShortExact := by
  have := inclusion_mono d c X
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

open SchemeFoundations
open private mem_affine_sections_of_orders_zero
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
variable [IsLocallyNoetherian X]

def orderAt (x : X) : Additive X.functionFieldˣ →+ ℤ where
  toFun f := Scheme.ord f.toMul.val x
  map_zero' := by
    have e := Scheme.ord_mul (x := x) (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
    rw [one_mul] at e
    change Scheme.ord (1 : X.functionField) x = 0
    omega
  map_add' f g := Scheme.ord_mul f.toMul.ne_zero g.toMul.ne_zero

theorem order_surjective (x : X) (hx : Order.coheight x = 1)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    Function.Surjective (orderAt X x) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x)
  have hne : algebraMap (X.presheaf.stalk x) X.functionField t ≠ 0 :=
    fun e => ht.ne_zero (IsFractionRing.injective _ X.functionField (e.trans (map_zero _).symm))
  let a := Additive.ofMul (Units.mk0 _ hne)
  have ha : orderAt X x a = 1 :=
    (Scheme.ord_eq_iff hx hne).mpr (Ring.ordFrac_irreducible ht)
  intro n
  exact ⟨n • a, by rw [map_zsmul, ha, zsmul_eq_mul, mul_one, Int.cast_id]⟩

theorem affine_kernel (hn : X.IsNormal) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (f : X.functionFieldˣ) :
    (∀ x : U, Scheme.ord f.val x.val = 0) ↔
      ∃ a : Γ(X,U)ˣ, algebraMap Γ(X,U) X.functionField a = f.val := by
  constructor
  · intro h
    have hi : ∀ x : U, Scheme.ord (f⁻¹).val x.val = 0 := by
      intro x
      change orderAt X x.val (-Additive.ofMul f) = 0
      rw [map_neg, show orderAt X x.val (Additive.ofMul f) = 0 from h x, neg_zero]
    obtain ⟨a, ha⟩ := mem_affine_sections_of_orders_zero hn hU f h
    obtain ⟨b, hb⟩ := mem_affine_sections_of_orders_zero hn hU f⁻¹ hi
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    have hab : a * b = 1 := by
      apply IsFractionRing.injective Γ(X,U) X.functionField
      rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact ⟨Units.mkOfMulEqOne a b hab, ha⟩
  · rintro ⟨a, ha⟩ x
    rw [← ha]
    exact Scheme.ord_of_isUnit a.isUnit x.property

open scoped Topology

lemma finite_support [CompactSpace X] (a : X.functionFieldˣ) :
    (Function.support (Scheme.ord a.val)).Finite := by
  choose U hu hf using CartierAndWeilDivisors.principalWeilLocallyFinite X a
  obtain ⟨t, ht⟩ := finite_cover_nhds hu
  have h := t.finite_toSet.biUnion (fun i _ => hf i)
  simpa only [Finset.mem_coe, ← Set.iUnion_inter, ht, Set.univ_inter] using h

variable {X} {k : Type u} [Field k]

lemma local_principal (p : X ⟶ Spec (.of k)) [Smooth p] (hc : IsIntegralCurve p)
    (D : X → ℤ) (hf : (Function.support D).Finite)
    (hD : D (genericPoint X) = 0) (x : X) :
    ∃ (a : X.functionFieldˣ) (U : X.Opens), x ∈ U ∧
      ∀ y ∈ U, Scheme.ord a.val y = D y := by
  have hn := (CurveModel.smoothIntegral p hc.2.2.2).2
  have := hc.2.2.1
  have := QuasiCompact.compactSpace_of_compactSpace p
  have hex : ∃ a : X.functionFieldˣ, Scheme.ord a.val x = D x := by
    by_cases h : x = genericPoint X
    · subst x
      rw [hD]
      exact ⟨1, (orderAt X _).map_zero⟩
    have hx := IntegralCurves.isClosed_singleton_of_ne_genericPoint hc.2.2.2 h
    obtain ⟨h1, hd⟩ := CurveModel.closedDVR p hc hn x hx
    obtain ⟨a, ha⟩ := order_surjective X x h1 (D x)
    exact ⟨a.toMul, ha⟩
  obtain ⟨a, ha⟩ := hex
  let S := {y : X | Scheme.ord a.val y ≠ D y}
  have hs : S.Finite := by
    apply ((finite_support X a).union hf).subset
    intro y hy
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hy (h.1.trans h.2.symm)
  have hg : genericPoint X ∉ S := by
    have h0 : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr (fun y _ => genericPoint_specializes y)
    exact fun h => h ((Scheme.ord_eq_zero_of_coheight_neq_one (by rw [h0]; simp) _).trans hD.symm)
  have hcl : IsClosed S := by
    simpa using hs.isClosed_biUnion (f := fun y => ({y} : Set X)) fun y hy =>
      IntegralCurves.isClosed_singleton_of_ne_genericPoint hc.2.2.2
        (show y ≠ genericPoint X from fun e => hg (e ▸ hy))
  exact ⟨a, ⟨Sᶜ, hcl.isOpen_compl⟩, fun h => h ha, fun _ hy => not_not.mp hy⟩


open private flat_fromSpecStalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

omit [IsLocallyNoetherian X] in
lemma generic_fibre {Y : Scheme.{u}} [IsIntegral Y] [JacobsonSpace X]
    (f : Y ⟶ X) [AlgebraicGeometry.Etale f]
    (hx : topologicalKrullDim X = 1) (hy : topologicalKrullDim Y = 1) :
    ∃ g : Spec Y.functionField ⟶ pullback f (genericPointMorphism X),
      g ≫ pullback.fst _ _ = genericPointMorphism Y ∧ IsIso g := by
  let j := genericPointMorphism X
  let P := pullback f j
  let r : P ⟶ Y := pullback.fst f j
  let s : P ⟶ Spec X.functionField := pullback.snd f j
  have hj : QuasiCompact j := genericQC X
  have hd : IsSchemeTheoreticallyDominant j := genericDominant X
  have hm : Mono j := by unfold j genericPointMorphism; infer_instance
  have hr : IsDominant r := by unfold r; infer_instance
  have hs : AlgebraicGeometry.Etale s := by unfold s; infer_instance
  have : Subsingleton ↥(Spec X.functionField) :=
    inferInstanceAs (Subsingleton ↥(Spec (.of (↥X.functionField))))
  have hu (z : P) : r z = genericPoint Y := by
    have e : f (r z) = genericPoint X := by
      rw [← Scheme.Hom.comp_apply, show r ≫ f = s ≫ j from pullback.condition,
        Scheme.Hom.comp_apply, Subsingleton.elim (s z) (IsLocalRing.closedPoint X.functionField)]
      exact Scheme.fromSpecStalk_closedPoint
    by_contra hn
    have hc := f.closedPoints_subset_preimage_closedPoints
      (IntegralCurves.isClosed_singleton_of_ne_genericPoint hy hn)
    change IsClosed ({f (r z)} : Set X) at hc
    rw [e] at hc
    exact CurveModel.generic_not_closed hx hc
  have hi : Function.Injective r := by unfold r; exact Scheme.Hom.injective _
  obtain ⟨z⟩ := r.denseRange.nonempty
  have hη : ∃ t : Spec Y.functionField ⟶ Spec X.functionField,
      t ≫ j = genericPointMorphism Y ≫ f := by
    have e : f (genericPoint Y) = genericPoint X := by
      rw [← hu z, ← Scheme.Hom.comp_apply, show r ≫ f = s ≫ j from pullback.condition,
        Scheme.Hom.comp_apply, Subsingleton.elim (s z) (IsLocalRing.closedPoint X.functionField)]
      exact Scheme.fromSpecStalk_closedPoint
    change ∃ t : Spec Y.functionField ⟶ Spec (X.presheaf.stalk (genericPoint X)), t ≫ X.fromSpecStalk (genericPoint X) = Y.fromSpecStalk (genericPoint Y) ≫ f
    rw [← e]
    exact ⟨_, Scheme.SpecMap_stalkMap_fromSpecStalk f⟩
  obtain ⟨t, ht⟩ := hη
  let g : Spec Y.functionField ⟶ P := pullback.lift _ t ht.symm
  have he : g ≫ r = genericPointMorphism Y := pullback.lift_fst _ _ _
  have : Mono r := by unfold r; infer_instance
  have hm' : Mono (genericPointMorphism Y) := by unfold genericPointMorphism; infer_instance
  have hsub : Subsingleton P := ⟨fun a b => hi ((hu a).trans (hu b).symm)⟩
  have hsur : Surjective (P.fromSpecStalk z) :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
  have hqc : QuasiCompact (P.fromSpecStalk z) := by
    constructor
    intro U _ _
    by_cases h : U.Nonempty
    · have eu : U = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim h.some y) ▸ h.some_mem
      rw [eu,
        Set.preimage_univ]
      exact isCompact_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.preimage_empty]
      exact isCompact_empty
  have : Flat (P.fromSpecStalk z) := flat_fromSpecStalk P z
  have := Flat.isIso_of_surjective_of_mono (P.fromSpecStalk z)
  refine ⟨g, he, ?_⟩
  have hfactor : ∃ l : P ⟶ Spec Y.functionField, l ≫ genericPointMorphism Y = r := by
    change ∃ l : P ⟶ Spec (Y.presheaf.stalk (genericPoint Y)), l ≫ Y.fromSpecStalk (genericPoint Y) = r
    rw [← hu z]
    refine ⟨inv (P.fromSpecStalk z) ≫ Spec.map (r.stalkMap z), ?_⟩
    rw [Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, IsIso.inv_hom_id_assoc]
  obtain ⟨l, hl⟩ := hfactor
  exact ⟨l, (cancel_mono (genericPointMorphism Y)).mp (by rw [Category.assoc, hl, he, Category.id_comp]),
    (cancel_mono r).mp (by rw [Category.assoc, he, hl, Category.id_comp])⟩


open private app_ambientIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationAffineComparison

variable {T : Scheme.{u}} (g : Spec X.functionField ⟶ T)

def evaluate (a : Roots 0 T) : X.functionFieldˣ :=
  Units.map (Scheme.ΓSpecIso X.functionField).hom.hom.toMonoidHom (resRoot 0 g a).toMul.val

omit [IsLocallyNoetherian X] in
lemma evaluate_bijective [IsIso g] : Function.Bijective (evaluate g) := by
  let back (u : X.functionFieldˣ) : Roots 0 T := resRoot 0 (inv g)
    (Additive.ofMul ⟨Units.map (Scheme.ΓSpecIso X.functionField).inv.hom.toMonoidHom u,
      (mem_rootsOfUnity _ _).mpr (pow_zero _)⟩)
  have h : Function.LeftInverse back (evaluate g) := by
    intro a
    have e : (Additive.ofMul (⟨Units.map (Scheme.ΓSpecIso X.functionField).inv.hom.toMonoidHom
        (evaluate g a), (mem_rootsOfUnity _ _).mpr (pow_zero _)⟩ : rootsOfUnity 0 _)) =
        resRoot 0 g a := by
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso X.functionField).hom_inv_id
        (resRoot 0 g a).toMul.val.val
    unfold back
    rw [e, ← resRoot_comp, IsIso.inv_hom_id, resRoot_id]
  refine ⟨h.injective, fun u => ⟨back u, ?_⟩⟩
  unfold evaluate back
  rw [← resRoot_comp, IsIso.hom_inv_id, resRoot_id]
  apply Units.ext
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso X.functionField).inv_hom_id u.val

local instance topNonempty (S : Scheme.{u}) [IsIntegral S] : Nonempty (⊤ : S.Opens) := ⟨⟨genericPoint S, trivial⟩⟩

omit [IsLocallyNoetherian X] in
lemma evaluate_restrict (r : T ⟶ X) (he : g ≫ r = genericPointMorphism X)
    (u : Roots 0 X) :
    (evaluate g (resRoot 0 r u)).val =
      algebraMap Γ(X,⊤) X.functionField u.toMul.val.val := by
  unfold evaluate
  rw [← resRoot_comp, he]
  have e : (genericPointMorphism X).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso X.functionField).hom = X.germToFunctionField ⊤ := app_ambientIso X ⊤
  change (genericPointMorphism X).appLE ⊤ ((genericPointMorphism X) ⁻¹ᵁ ⊤) le_rfl ≫ _ = _ at e
  rw [Scheme.Hom.appLE_eq_app] at e
  exact ConcreteCategory.congr_hom e u.toMul.val.val

lemma chart_kernel [IsAffine X] (hn : X.IsNormal) [IsIso g]
    (r : T ⟶ X) (he : g ≫ r = genericPointMorphism X) (a : Roots 0 T) :
    (∀ x : X, Scheme.ord (evaluate g a).val x = 0) ↔
      ∃ u : Roots 0 X, resRoot 0 r u = a := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (affine_kernel X hn (isAffineOpen_top X) (evaluate g a)).mp
      (fun x => h x.val)
    let v : Roots 0 X := Additive.ofMul ⟨u, (mem_rootsOfUnity _ _).mpr (pow_zero _)⟩
    exact ⟨v, (evaluate_bijective g).1 (Units.ext ((evaluate_restrict g r he v).trans hu))⟩
  · rintro ⟨u, rfl⟩ x
    rw [evaluate_restrict g r he]
    exact Scheme.ord_of_isUnit (U := ⊤) (f := u.toMul.val.val) u.toMul.val.isUnit trivial

/- The three section calculations on a single integral affine chart.
The last clause produces a single rational section realizing the prescribed
coefficients on an open neighbourhood of the selected point. -/
omit [IsLocallyNoetherian X] in
theorem chart (p : X ⟶ Spec (.of k)) (hc : IsIntegralCurve p)
    (U : X.Etale) [IsIntegral U.left] [IsAffine U.left] [IsLocallyNoetherian U.left]
    [Smooth (U.hom ≫ p)] (hu : IsIntegralCurve (U.hom ≫ p)) :
    ∃ g : Spec U.left.functionField ⟶ pullback U.hom (genericPointMorphism X),
      g ≫ pullback.fst _ _ = genericPointMorphism U.left ∧ IsIso g ∧
      (∀ a : Roots 0 (pullback U.hom (genericPointMorphism X)),
        (Function.support (Scheme.ord (evaluate g a).val)).Finite ∧
        ((∀ y : U.left, Scheme.ord (evaluate g a).val y = 0) ↔
          ∃ u : Roots 0 U.left, resRoot 0 (pullback.fst _ _) u = a)) ∧
      (∀ D : U.left → ℤ, (Function.support D).Finite → D (genericPoint U.left) = 0 →
        ∀ y : U.left, ∃ (a : Roots 0 (pullback U.hom (genericPointMorphism X)))
          (V : U.left.Opens), y ∈ V ∧ ∀ z ∈ V, Scheme.ord (evaluate g a).val z = D z) := by
  have := hc.2.1
  have hJ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  have : AlgebraicGeometry.Etale U.hom := U.prop
  obtain ⟨g, he, hi⟩ := generic_fibre (X := X) (Y := U.left) U.hom hc.2.2.2 hu.2.2.2
  have hn := (CurveModel.smoothIntegral (X := U.left) (U.hom ≫ p) hu.2.2.2).2
  refine ⟨g, he, hi, fun a => ⟨finite_support U.left (evaluate g a), chart_kernel g hn _ he a⟩, ?_⟩
  intro D hf hd y
  obtain ⟨b, V, hy, hb⟩ := local_principal (X := U.left) (U.hom ≫ p) hu D hf hd y
  obtain ⟨a, rfl⟩ := (evaluate_bijective g).2 b
  exact ⟨a, V, hy, hb⟩

end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor
open SchemeFoundations.Specs.IntegralCurves
open private genericStalkMap_algebraMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

lemma uniformizer_map [IsIntegral X] [IsIntegral Y] [AlgebraicGeometry.Etale f] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (Y.presheaf.stalk (f x))]
    {t : Y.presheaf.stalk (f x)} (ht : Irreducible t) :
    Irreducible (f.stalkMap x t) := by
  let := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
  have : Algebra.EssFiniteType (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap f x
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    FormallyUnramified.stalkMap f x
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := Y.presheaf.stalk (f x)),
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht, Ideal.map_span,
    Set.image_singleton]
  rfl

variable [IsIntegral X] [IsIntegral Y] [IsDominant f]

lemma generic_comm :
    Spec.map (genericStalkMap f) ≫ genericPointMorphism Y = genericPointMorphism X ≫ f := by
  unfold genericStalkMap genericPointMorphism
  rw [Spec.map_comp, Category.assoc]
  change Spec.map (f.stalkMap (genericPoint X)) ≫
    Spec.map (Y.presheaf.stalkSpecializes (show f (genericPoint X) ⤳ genericPoint Y from
      (map_genericPoint f).symm ▸ specializes_rfl)) ≫ _ = _
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

lemma ord_generic [AlgebraicGeometry.Etale f] (x : X)
    (hx : Order.coheight x = 1) (hy : Order.coheight (f x) = 1)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (Y.presheaf.stalk (f x))]
    (a : Y.functionFieldˣ) :
    Scheme.ord (genericStalkMap f a.val) x = Scheme.ord a.val (f x) := by
  let φ := (Units.map (genericStalkMap f).hom.toMonoidHom).toAdditive
  let v := orderAt Y (f x)
  let w := (orderAt X x).comp φ
  have hk (b : Additive Y.functionFieldˣ) (hb : v b = 0) : w b = 0 := by
    have hker : b.toMul.val ∈ MonoidHom.mker (Ring.ordFrac (Y.presheaf.stalk (f x))) :=
      (Scheme.ord_eq_iff hy b.toMul.ne_zero).mp hb
    rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hker
    obtain ⟨u, hu, e⟩ := hker
    change Scheme.ord (genericStalkMap f b.toMul.val) x = 0
    rw [← e, genericStalkMap_algebraMap]
    have hu' := hu.map (f.stalkMap x).hom
    exact (Scheme.ord_eq_iff hx (hu'.map (algebraMap _ X.functionField)).ne_zero).mpr
      (Ring.ordFrac_of_isUnit hu')
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk (f x))
  have hn : algebraMap (Y.presheaf.stalk (f x)) Y.functionField t ≠ 0 :=
    fun e => ht.ne_zero (IsFractionRing.injective _ Y.functionField (e.trans (map_zero _).symm))
  let b := Additive.ofMul (Units.mk0 _ hn)
  have hv : v b = 1 := (Scheme.ord_eq_iff hy hn).mpr (Ring.ordFrac_irreducible ht)
  have hw : w b = 1 := by
    change Scheme.ord (genericStalkMap f (algebraMap (Y.presheaf.stalk (f x)) Y.functionField t)) x = 1
    rw [genericStalkMap_algebraMap]
    have ht' := uniformizer_map f x ht
    have hn' : algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x t) ≠ 0 :=
      fun e => ht'.ne_zero (IsFractionRing.injective _ X.functionField (e.trans (map_zero _).symm))
    exact (Scheme.ord_eq_iff hx hn').mpr (Ring.ordFrac_irreducible ht')
  let z := Additive.ofMul a
  have e := hk (z - v z • b) (by simp [hv])
  rw [map_sub, map_zsmul, hw, zsmul_eq_mul, mul_one, Int.cast_id, sub_eq_zero] at e
  exact e

end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor
open SchemeFoundations.Specs.IntegralCurves
variable {X Y B : Scheme.{u}} {k : Type u} [Field k]

lemma etale_dominant (f : X ⟶ Y) [AlgebraicGeometry.Etale f] [Nonempty X]
    [IsIntegral Y] : IsDominant f :=
  ⟨f.isOpenMap.denseRange_of_isPreirreducibleSpace⟩

open private locallyQuasiFinite_of_etale from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.EtaleMorphisms
local instance (Z : Scheme.{u}) : PartialOrder Z := specializationOrder Z
lemma etale_dimension (f : X ⟶ Y) [AlgebraicGeometry.Etale f] [IsIntegral X]
    [IsIntegral Y] [JacobsonSpace Y] (hy : topologicalKrullDim Y = 1) :
    topologicalKrullDim X = 1 := by
  have hd := etale_dominant f
  have := locallyQuasiFinite_of_etale f
  have hs : StrictMono f := by
    intro x y h
    refine lt_of_le_of_ne (show f x ≤ f y from Specializes.map h.le f.continuous) fun e => h.ne ?_
    exact ((f.isDiscrete_preimage_singleton (f x)).eq_of_specializes h.le e.symm rfl).symm
  change Order.krullDim (IrreducibleCloseds X) = 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  have dy : Order.krullDim Y = 1 :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))).symm.trans hy
  refine le_antisymm ((Order.krullDim_le_of_strictMono _ hs).trans_eq dy)
    (Order.one_le_krullDim_iff.mpr ?_)
  by_contra h
  have e (x : X) : x = genericPoint X := by
    by_contra hn
    exact h ⟨x, _, lt_of_le_of_ne (show x ≤ genericPoint X from genericPoint_specializes x) hn⟩
  have hr : Set.range f = {genericPoint Y} :=
    Set.ext fun y => ⟨by
      rintro ⟨x, rfl⟩
      exact (congrArg f (e x)).trans (map_genericPoint f), by
      rintro (rfl : y = genericPoint Y)
      exact ⟨_, map_genericPoint f⟩⟩
  have ho := f.isOpenMap.isOpen_range
  rw [hr] at ho
  exact CurveModel.generic_not_closed hy (isClosed_singleton_of_isLocallyClosed_singleton ho.isLocallyClosed)

lemma chart_curve (p : Y ⟶ Spec (.of k)) (hc : IsIntegralCurve p)
    (f : X ⟶ Y) [AlgebraicGeometry.Etale f] [IsIntegral X] [CompactSpace X] :
    IsIntegralCurve (f ≫ p) := by
  have := hc.1
  have := hc.2.1
  have := LocallyOfFiniteType.jacobsonSpace p
  exact ⟨inferInstance, inferInstance, quasiCompact_of_compactSpace _, etale_dimension f hc.2.2.2⟩

variable [IsIntegral X] [IsIntegral Y]

lemma evaluate_map (f : X ⟶ Y) [IsDominant f] {S T : Scheme.{u}}
    (g : Spec X.functionField ⟶ S) (h : Spec Y.functionField ⟶ T)
    (m : S ⟶ T) (e : g ≫ m = Spec.map (genericStalkMap f) ≫ h) (a : Roots 0 T) :
    (evaluate g (resRoot 0 m a)).val = genericStalkMap f (evaluate h a).val := by
  unfold evaluate
  rw [← resRoot_comp, e, resRoot_comp]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (genericStalkMap f))
    (resRoot 0 h a).toMul.val.val

end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
open private isOpen_component from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
variable {k : Type u} [Field k] {X : Scheme.{u}}

lemma smooth_affine_around (p : X ⟶ Spec (.of k)) [Smooth p] (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffine V.toScheme ∧ IsIntegral V.toScheme := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hd (y : X) : IsDomain (X.presheaf.stalk y) := by
    have := regularStalks_of_smooth p y
    exact AdvCommAlg.Normality.regularLocal_isDomain _
  have := isReduced_of_isReduced_stalk X
  have hc := irreducibleComponent_mem_irreducibleComponents x
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hx, hv⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (mem_irreducibleComponent (x := x)) (isOpen_component hc)
  have hp := hc.1.2.preimage V.ι.isOpenEmbedding
  rw [Set.eq_univ_of_forall (s := V.ι ⁻¹' irreducibleComponent x) (fun y => hv y.property)] at hp
  have : IrreducibleSpace V.toScheme := (irreducibleSpace_def _).mpr ⟨⟨⟨x,hx⟩, trivial⟩, hp⟩
  exact ⟨V, hx, hV, isIntegral_of_irreducibleSpace_of_isReduced _⟩

def Good (U : X.Etale) := IsIntegral U.left ∧ IsAffine U.left

lemma chart_cover (p : X ⟶ Spec (.of k)) [Smooth p] (U : X.Etale) :
    ∃ (V : U.left → X.Etale) (r : ∀ i, V i ⟶ U),
      (∀ i, Good (V i)) ∧ (∀ i, IsOpenImmersion (r i).left) ∧
      Sieve.ofArrows _ r ∈ X.smallEtaleTopology U := by
  have : AlgebraicGeometry.Etale U.hom := U.prop
  choose W hw ha hi using smooth_affine_around (X := U.left) (U.hom ≫ p)
  let V := fun i => Scheme.Etale.mk ((W i).ι ≫ U.hom)
  let r : ∀ i, V i ⟶ U := fun i => MorphismProperty.Over.homMk (W i).ι rfl trivial
  refine ⟨V, r, fun i => ⟨hi i, ha i⟩, fun i => inferInstanceAs (IsOpenImmersion (W i).ι), ?_⟩
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, ⟨x, hw x⟩, rfl⟩

end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor
variable {X : Scheme.{u}} {U V W : X.Etale}

abbrev Sec (F : AbSheaf X) (U : X.Etale) := ↥(F.obj.obj (op U))
abbrev res (F : AbSheaf X) (r : V ⟶ U) : Sec F U →+ Sec F V :=
  (F.obj.map r.op).hom

lemma res_comp (F : AbSheaf X) (f : W ⟶ V) (g : V ⟶ U) (a : Sec F U) :
    res F f (res F g a) = res F (f ≫ g) a := by
  unfold res
  rw [op_comp, Functor.map_comp]
  rfl

lemma glue (F : AbSheaf X) {ι : Type*} {T : ι → X.Etale} (r : ∀ i, T i ⟶ U)
    (hr : Sieve.ofArrows T r ∈ X.smallEtaleTopology U)
    (a : ∀ i, Sec F (T i)) (ha : ∀ i j (W : X.Etale) (f : W ⟶ T i) (g : W ⟶ T j),
      f ≫ r i = g ≫ r j → res F f (a i) = res F g (a j)) :
    ∃! b : Sec F U, ∀ i, res F (r i) b = a i := by
  have h : Presieve.IsSheaf X.smallEtaleTopology (F.obj ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp ((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj F).property
  exact (Presieve.isSheafFor_arrows_iff _ _).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (h _ hr)) a ha

lemma sec_ext (F : AbSheaf X) {ι : Type*} {T : ι → X.Etale} (r : ∀ i, T i ⟶ U)
    (hr : Sieve.ofArrows T r ∈ X.smallEtaleTopology U) {a b : Sec F U}
    (he : ∀ i, res F (r i) a = res F (r i) b) : a = b := by
  have h := glue F r hr (fun i => res F (r i) b) fun i j W f g e => by
    rw [res_comp, res_comp, e]
  exact h.unique he (fun _ => rfl)

lemma cover_lift (S : Sieve U) (hS : S ∈ X.smallEtaleTopology U) (x : U.left) :
    ∃ (W : X.Etale) (g : W ⟶ U), S g ∧ ∃ y, g.left y = x := by
  obtain ⟨C, _, _, hc⟩ := (Scheme.mem_smallGrothendieckTopology _ _).mp hS
  obtain ⟨i, y, hy⟩ := C.exists_eq x
  exact ⟨_, _, hc _ _ ⟨i⟩, y, hy⟩

lemma integer_res (r : V ⟶ U) (n : ℤ) :
    res (Z X) r (integerSection U n) = integerSection V n :=
  (ConcreteCategory.congr_hom ((toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (integerCoefficients X)))).naturality r.op)
      (ULift.up n)).symm

lemma integer_injective (x : U.left) : Function.Injective (integerSection U) := by
  intro n m e
  let P := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (integerCoefficients X))
  have h := Presheaf.equalizerSieve_mem X.smallEtaleTopology
    (toSheafify X.smallEtaleTopology P) (X := op U) (ULift.up n) (ULift.up m) e
  obtain ⟨W, g, hg, _⟩ := cover_lift _ h x
  exact congrArg ULift.down (show (ULift.up n : integerCoefficients X) = ULift.up m from hg)

lemma integer_local (a : Sec (Z X) U) (x : U.left) :
    ∃ (W : X.Etale) (r : W ⟶ U) (w : W.left) (n : ℤ),
      r.left w = x ∧ res (Z X) r a = integerSection W n := by
  let P := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (integerCoefficients X))
  have h := Presheaf.imageSieve_mem X.smallEtaleTopology
    (toSheafify X.smallEtaleTopology P) (U := op U) a
  obtain ⟨W, g, ⟨n, hn⟩, w, hw⟩ := cover_lift _ h x
  exact ⟨W, g, w, n.down, hw, hn.symm⟩

lemma empty_ext (F : AbSheaf X) [IsEmpty U.left] (a b : Sec F U) : a = b := by
  apply sec_ext F (T := fun _ : Empty => U) (fun _ => 𝟙 U)
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    exact Set.eq_univ_of_forall fun x => isEmptyElim x
  · exact fun i => nomatch i

section
variable (U) [DiscreteTopology U.left]

def pointOpen (x : U.left) : U.left.Opens := ⟨{x}, isOpen_discrete _⟩
abbrev piece (x : U.left) : X.Etale := Scheme.Etale.mk ((pointOpen U x).ι ≫ U.hom)
abbrev inc (x : U.left) : piece U x ⟶ U :=
  MorphismProperty.Over.homMk (pointOpen U x).ι rfl trivial

lemma inc_const (x : U.left) (y : (piece U x).left) : (inc U x).left y = x := y.property

lemma inc_cover : Sieve.ofArrows _ (inc U) ∈ X.smallEtaleTopology U := by
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, ⟨x, rfl⟩, rfl⟩

lemma inc_factor (x : U.left) (r : V ⟶ U) (h : ∀ y, r.left y = x) :
    ∃ t : V ⟶ piece U x, t ≫ inc U x = r := by
  have hr : Set.range r.left ⊆ Set.range (pointOpen U x).ι := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨r.left y, h y⟩, rfl⟩
  let t := IsOpenImmersion.lift (pointOpen U x).ι r.left hr
  have ht : t ≫ (pointOpen U x).ι = r.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨MorphismProperty.Over.homMk t (by
    change t ≫ (pointOpen U x).ι ≫ U.hom = V.hom
    rw [← Category.assoc, ht]
    exact MorphismProperty.Over.w r) trivial, ?_⟩
  apply MorphismProperty.Over.Hom.ext
  exact ht

lemma point_glue (F : AbSheaf X) (a : ∀ x, Sec F (piece U x)) :
    ∃! b : Sec F U, ∀ x, res F (inc U x) b = a x := by
  apply glue F _ (inc_cover U)
  intro i j W f g e
  by_cases h : Nonempty W.left
  · obtain ⟨w⟩ := h
    have eq : i = j := (inc_const U i (f.left w)).symm.trans
      ((congrArg (fun t : W ⟶ U => t.left w) e).trans (inc_const U j (g.left w)))
    subst j
    have hfg : f = g := by
      have hleft : f.left ≫ (pointOpen U i).ι = g.left ≫ (pointOpen U i).ι :=
        congrArg (fun t : W ⟶ U => t.left) e
      apply MorphismProperty.Over.Hom.ext
      exact (cancel_mono _).mp hleft
    rw [hfg]
  · have := not_nonempty_iff.mp h
    exact empty_ext F _ _

def encode (a : U.left → ℤ) : Sec (Z X) U :=
  (point_glue U (Z X) (fun i => integerSection _ (a i))).choose

lemma encode_res (a : U.left → ℤ) (x : U.left) (r : V ⟶ U) (h : ∀ y, r.left y = x) :
    res (Z X) r (encode U a) = integerSection V (a x) := by
  obtain ⟨t, rfl⟩ := inc_factor U x r h
  rw [← res_comp]
  unfold encode
  rw [(point_glue U (Z X) (fun i => integerSection _ (a i))).choose_spec.1, integer_res]

end

lemma integer_add (n m : ℤ) :
    integerSection U (n + m) = integerSection U n + integerSection U m :=
  map_add (((toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (integerCoefficients X)))).app (op U)).hom)
    (ULift.up n) (ULift.up m)

lemma integer_zero : integerSection U 0 = 0 :=
  map_zero (((toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (integerCoefficients X)))).app (op U)).hom)

lemma integer_singleton [Subsingleton U.left] (x : U.left) (a : Sec (Z X) U) :
    ∃ n, a = integerSection U n := by
  obtain ⟨W, r, w, n, _, h⟩ := integer_local a x
  refine ⟨n, sec_ext (Z X) (fun _ : Unit => r) ?_ (fun _ => h.trans (integer_res r n).symm)⟩
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  exact Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨(), w, Subsingleton.elim _ _⟩

variable (U) [DiscreteTopology U.left]

lemma encode_inc (a : U.left → ℤ) (x : U.left) :
    res (Z X) (inc U x) (encode U a) = integerSection _ (a x) :=
  encode_res U a x _ (inc_const U x)

lemma encode_bijective : Function.Bijective (encode U) := by
  constructor
  · intro a b h
    funext x
    apply integer_injective (U := piece U x) ⟨x, rfl⟩
    rw [← encode_inc, ← encode_inc, h]
  · intro a
    have h (x : U.left) : ∃ n, res (Z X) (inc U x) a = integerSection _ n := by
      have : Subsingleton (piece U x).left :=
        ⟨fun y z => (pointOpen U x).ι.isOpenEmbedding.injective
          ((inc_const U x y).trans (inc_const U x z).symm)⟩
      exact integer_singleton (U := piece U x) ⟨x, rfl⟩ _
    choose n hn using h
    exact ⟨n, sec_ext (Z X) _ (inc_cover U) fun x => (encode_inc U n x).trans (hn x).symm⟩

def integralValues : (U.left → ℤ) ≃+ Sec (Z X) U where
  toEquiv := Equiv.ofBijective _ (encode_bijective U)
  map_add' a b := by
    apply sec_ext (Z X) _ (inc_cover U)
    intro x
    change res (Z X) (inc U x) (encode U (a + b)) = res (Z X) (inc U x) (encode U a + encode U b)
    rw [map_add, encode_inc, encode_inc, encode_inc, Pi.add_apply, integer_add]

lemma encode_natural [DiscreteTopology V.left] (r : V ⟶ U) (a : U.left → ℤ) :
    res (Z X) r (encode U a) = encode V (a ∘ r.left) := by
  apply sec_ext (Z X) _ (inc_cover V)
  intro x
  rw [encode_inc, res_comp]
  exact encode_res U a (r.left x) _ fun y => congrArg r.left (inc_const V x y)

open private locallyQuasiFinite_of_etale from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.EtaleMorphisms
omit [DiscreteTopology U.left] in
lemma discrete_over_point [Subsingleton X] : DiscreteTopology U.left := by
  have : AlgebraicGeometry.Etale U.hom := U.prop
  have := locallyQuasiFinite_of_etale U.hom
  by_cases h : Nonempty U.left
  · obtain ⟨u⟩ := h
    have hd := U.hom.isDiscrete_preimage_singleton (U.hom u)
    rw [Set.eq_univ_of_forall (s := U.hom ⁻¹' {U.hom u})
      (fun _ => Subsingleton.elim (α := ↥X) _ _), isDiscrete_univ_iff] at hd
    exact hd
  · have := not_nonempty_iff.mp h
    infer_instance

end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor
variable {X : Scheme.{u}} {U V : X.Etale}
open GeoVolumeTwo.Etale.Divisor
attribute [local instance] coproducts

abbrev onSections {F G : AbSheaf X} (h : F ⟶ G) (U : X.Etale) :
    Sec F U →+ Sec G U := (h.hom.app (op U)).hom

lemma onSections_natural {F G : AbSheaf X} (h : F ⟶ G) (r : V ⟶ U) (a : Sec F U) :
    res G r (onSections h U a) = onSections h V (res F r a) :=
  (h.hom.naturality_apply r.op a).symm

variable (c : continuousChange.{u})

abbrev fibreObj (U : X.Etale) (x : Divisor.Closed X) := (change (X.fromSpecResidueField x.val)).obj U

local instance fibreDisc (U : X.Etale) (x : Divisor.Closed X) :
    DiscreteTopology (fibreObj U x).left := by
  have : Subsingleton ↥(Spec (X.residueField x.val)) :=
    inferInstanceAs (Subsingleton ↥(Spec (.of (↥(X.residueField x.val)))))
  exact discrete_over_point _

def component (U : X.Etale) (x : Divisor.Closed X) : (U.left → ℤ) →+ Sec (summand c x) U :=
  (integralValues (fibreObj U x)).toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun a : U.left → ℤ => fun y => a (U.hom.fiberι x.val y)) (by intros; rfl))

lemma component_apply (x : Divisor.Closed X) (a : U.left → ℤ) :
    component c U x a = encode (fibreObj U x) (fun y => a (U.hom.fiberι x.val y)) := rfl

lemma component_res (x : Divisor.Closed X) (r : V ⟶ U) (a : U.left → ℤ) :
    res (summand c x) r (component c U x a) = component c V x (a ∘ r.left) := by
  let t := (change (X.fromSpecResidueField x.val)).map r
  change res (Z _) t (encode (fibreObj U x) _) = encode (fibreObj V x) _
  rw [encode_natural]
  apply congrArg (encode _)
  funext y
  apply congrArg a
  have h : t.left ≫ U.hom.fiberι x.val = V.hom.fiberι x.val ≫ r.left := by
    simp [t, change, Scheme.Hom.fiberι]
  exact congrArg (fun f : V.hom.fiber x.val ⟶ U.left => f y) h

lemma component_zero (x : Divisor.Closed X) (a : U.left → ℤ)
    (h : x.val ∉ U.hom '' Function.support a) : component c U x a = 0 := by
  suffices e : (fun y : (fibreObj U x).left => a (U.hom.fiberι x.val y)) = 0 by
    rw [component_apply, e]
    exact map_zero (integralValues _)
  funext y
  by_contra hn
  exact h ⟨_, hn, (U.hom.fiberHomeo x.val y).property⟩

abbrev insertPoint (x : Divisor.Closed X) : summand c x ⟶ divisors c X :=
  Sigma.ι (summand c) x

def term (U : X.Etale) (x : Divisor.Closed X) : (U.left → ℤ) →+ Sec (divisors c X) U :=
  (onSections (insertPoint c x) U).comp (component c U x)

lemma term_support (a : U.left → ℤ) (ha : Function.HasFiniteSupport a) :
    Function.HasFiniteSupport (fun x => term c U x a) := by
  apply ((ha.image U.hom).preimage (Subtype.val_injective.injOn
    (s := Subtype.val ⁻¹' (U.hom '' Function.support a)))).subset
  intro x hx
  by_contra h
  apply hx
  change onSections _ _ (component c U x a) = 0
  rw [component_zero c x a h, map_zero]

/-- Group the coefficients on a chart by closed point downstairs and
insert the resulting sections into the sheaf coproduct. All uses of the
sum in the construction of the morphism have finite support. -/
def assemble (U : X.Etale) (a : U.left → ℤ) : Sec (divisors c X) U :=
  ∑ᶠ x, term c U x a

lemma assemble_add (a b : U.left → ℤ) (ha : Function.HasFiniteSupport a)
    (hb : Function.HasFiniteSupport b) :
    assemble c U (a + b) = assemble c U a + assemble c U b := by
  unfold assemble
  simp only [map_add]
  exact finsum_add_distrib (term_support c a ha) (term_support c b hb)

lemma assemble_res (r : V ⟶ U) (a : U.left → ℤ) (ha : Function.HasFiniteSupport a) :
    res (divisors c X) r (assemble c U a) = assemble c V (a ∘ r.left) := by
  unfold assemble
  rw [AddMonoidHom.map_finsum _ (term_support c a ha)]
  congr 1
  funext x
  change res _ r (onSections (insertPoint c x) U (component c U x a)) =
    onSections _ V (component c V x _)
  rw [onSections_natural, component_res]

open scoped Classical
lemma insert_projection (x y : Divisor.Closed X) :
    insertPoint c y ≫ Divisor.projection c x =
      (if h : y = x then eqToHom (congrArg (summand c) h) else 0) := by
  unfold insertPoint Divisor.projection
  rw [Sigma.ι_comp_desc]

lemma assemble_projection (x : Divisor.Closed X) (a : U.left → ℤ)
    (ha : Function.HasFiniteSupport a) :
    onSections (Divisor.projection c x) U (assemble c U a) = component c U x a := by
  unfold assemble
  rw [AddMonoidHom.map_finsum _ (term_support c a ha), finsum_eq_single _ x]
  · change onSections (insertPoint c x ≫ Divisor.projection c x) U (component c U x a) = _
    rw [insert_projection, dite_eq_left rfl]
    rfl
  · intro y hy
    change onSections (insertPoint c y ≫ Divisor.projection c x) U (component c U y a) = _
    rw [insert_projection, dite_eq_right hy]
    rfl

lemma assemble_detect (a : U.left → ℤ) (ha : Function.HasFiniteSupport a)
    (h : assemble c U a = 0) (y : U.left) (hy : IsClosed ({U.hom y} : Set X)) : a y = 0 := by
  let x : Divisor.Closed X := ⟨U.hom y, hy⟩
  have := fibreDisc U x
  have e := assemble_projection c x a ha
  rw [h, map_zero] at e
  have e' : (fun t : (fibreObj U x).left => a (U.hom.fiberι x.val t)) = 0 :=
    (integralValues (fibreObj U x)).injective (e.symm.trans (map_zero (integralValues (fibreObj U x))).symm)
  obtain ⟨z, hz⟩ : y ∈ Set.range (U.hom.fiberι x.val) := by rw [Scheme.Hom.range_fiberι]; exact rfl
  exact (congrArg a hz).symm.trans (congrFun e' z)

open private locallyQuasiFinite_of_etale from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.EtaleMorphisms
lemma assemble_single [CompactSpace U.left] (x : Divisor.Closed X) (b : Sec (summand c x) U) :
    ∃ a : U.left → ℤ, Function.HasFiniteSupport a ∧ (∀ y, U.hom y ≠ x.val → a y = 0) ∧
      assemble c U a = onSections (insertPoint c x) U b := by
  obtain ⟨v, hv⟩ := (encode_bijective (fibreObj U x)).surjective b
  let a (y : U.left) := if h : U.hom y = x.val then v ((U.hom.fiberHomeo x.val).symm ⟨y,h⟩) else 0
  have hz (y : U.left) (h : U.hom y ≠ x.val) : a y = 0 := dite_eq_right h
  have : AlgebraicGeometry.Etale U.hom := U.prop
  have := locallyQuasiFinite_of_etale U.hom
  have hf : Function.HasFiniteSupport a := by
    have : CompactSpace ((𝟭 Scheme).obj U.left) := inferInstanceAs (CompactSpace U.left)
    have := (U.hom.isDiscrete_preimage_singleton x.val).1
    have : CompactSpace (U.hom ⁻¹' {x.val}) :=
      isCompact_iff_compactSpace.mp (x.property.preimage U.hom.continuous).isCompact
    apply (Set.finite_coe_iff.mp (finite_of_compact_of_discrete (X := ↥(U.hom ⁻¹' {x.val})))).subset
    intro y hy
    by_contra he
    exact hy (hz y he)
  refine ⟨a, hf, hz, ?_⟩
  unfold assemble
  rw [finsum_eq_single _ x]
  · have e : component c U x a = b := by
      rw [component_apply]
      refine Eq.trans (congrArg (encode (fibreObj U x)) ?_) hv
      funext y
      dsimp only [a]
      rw [dite_eq_left (show U.hom (U.hom.fiberι x.val y) = x.val from
        (U.hom.fiberHomeo x.val y).property)]
      exact congrArg v ((U.hom.fiberHomeo x.val).symm_apply_apply y)
    exact congrArg (onSections (insertPoint c x) U) e
  · intro z hz'
    have he : z.val ∉ U.hom '' Function.support a := by
      rintro ⟨y, hy, e⟩
      exact hy (hz y fun h => hz' (Subtype.ext (e.symm.trans h)))
    change onSections _ _ (component c U z a) = 0
    rw [component_zero c z a he, map_zero]


abbrev charts (X : Scheme.{u}) : ObjectProperty X.Etale := Good

variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) [Smooth p]
include p

lemma charts_dense : (charts X).ι.IsCoverDense X.smallEtaleTopology where
  is_cover U := by
    obtain ⟨T, r, ht, _, hr⟩ := chart_cover p U
    refine X.smallEtaleTopology.superset_covering ?_ hr
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i => ⟨⟨⟨T i, ht i⟩, 𝟙 _, r i, by simp⟩⟩

lemma extend_charts {F G : AbSheaf X}
    (q : ∀ U : X.Etale, Good U → (Sec F U →+ Sec G U))
    (nat : ∀ {U V : X.Etale} (f : V ⟶ U) (hu : Good U) (hv : Good V) (a : Sec F U),
      res G f (q U hu a) = q V hv (res F f a)) :
    ∃ m : F ⟶ G, ∀ (U : X.Etale) (hu : Good U), onSections m U = q U hu := by
  have := charts_dense p
  let t : (charts X).ι.op ⋙ F.obj ⟶ (charts X).ι.op ⋙ G.obj :=
    { app := fun U => AddCommGrpCat.ofHom (q U.unop.obj U.unop.property)
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro a
        exact (nat f.unop.hom U.unop.property V.unop.property a).symm }
  refine ⟨⟨Functor.IsCoverDense.sheafHom (ℱ' := G) t⟩, fun U hu => ?_⟩
  have e := NatTrans.congr_app (Functor.IsCoverDense.sheafHom_restrict_eq (ℱ' := G) t)
    (op ⟨U, hu⟩)
  exact congrArg AddCommGrpCat.Hom.hom e

lemma charts_ext {F G : AbSheaf X} {m n : F ⟶ G}
    (e : ∀ U : X.Etale, Good U → ∀ a : Sec F U, onSections m U a = onSections n U a) :
    m = n := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨T, r, ht, _, hr⟩ := chart_cover p U.unop
  change onSections m U.unop a = onSections n U.unop a
  apply sec_ext G r hr
  intro i
  rw [onSections_natural, onSections_natural]
  exact e _ (ht i) _

end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor
open SchemeFoundations.Specs.IntegralCurves
open private locallyQuasiFinite_of_etale from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.EtaleMorphisms
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
local instance (Z : Scheme.{u}) : PartialOrder Z := specializationOrder Z

lemma ord_at_generic [IsLocallyNoetherian X] (a : X.functionField) :
    Scheme.ord a (genericPoint X) = 0 := by
  have h0 : Order.coheight (genericPoint X) = 0 :=
    Order.coheight_eq_zero.mpr (fun y _ => genericPoint_specializes y)
  exact Scheme.ord_eq_zero_of_coheight_neq_one (by rw [h0]; simp) _

lemma local_dvr [IsLocallyNoetherian X] (hn : X.IsNormal)
    (hd : topologicalKrullDim X = 1) {x : X} (hx : x ≠ genericPoint X) :
    Order.coheight x = 1 ∧ IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have h := Order.coheight_le_krullDim x
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at h
  have hp : 0 < Order.coheight x := Order.coheight_pos.mpr fun hm =>
    hx (le_antisymm (genericPoint_specializes x) (hm (genericPoint_specializes x)))
  have he : Order.coheight x = 1 := le_antisymm
    (WithBot.coe_le_coe.mp (h.trans_eq hd)) (Order.one_le_iff_pos.mpr hp)
  exact ⟨he, SchemeFoundations.CartierWeilComparison.stalk_isDVR hn he⟩

lemma ord_etale [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y)
    [AlgebraicGeometry.Etale f] [IsDominant f] (nx : X.IsNormal) (ny : Y.IsNormal)
    (dx : topologicalKrullDim X = 1) (dy : topologicalKrullDim Y = 1)
    (a : Y.functionFieldˣ) (x : X) :
    Scheme.ord (genericStalkMap f a.val) x = Scheme.ord a.val (f x) := by
  by_cases hx : x = genericPoint X
  · rw [hx, map_genericPoint, ord_at_generic, ord_at_generic]
  have := locallyQuasiFinite_of_etale f
  have hy : f x ≠ genericPoint Y := fun e =>
    hx ((f.isDiscrete_preimage_singleton (genericPoint Y)).eq_of_specializes
      (genericPoint_specializes x) (map_genericPoint f) e).symm
  obtain ⟨h₁, h₂⟩ := local_dvr nx dx hx
  obtain ⟨h₃, h₄⟩ := local_dvr ny dy hy
  exact ord_generic f x h₁ h₃ a

variable {U V : X.Etale}
abbrev Rat (U : X.Etale) := Roots 0 (pullback U.hom (genericPointMorphism X))
abbrev Lift (U : X.Etale) [IsIntegral U.left] :=
  Spec U.left.functionField ⟶ pullback U.hom (genericPointMorphism X)

def orders [IsIntegral U.left] [IsLocallyNoetherian U.left] (g : Lift U) :
    Rat U →+ (U.left → ℤ) where
  toFun a := Scheme.ord (evaluate g a).val
  map_zero' := by
    funext x
    have e : evaluate g 0 = 1 := by unfold evaluate; rw [map_zero]; exact map_one _
    rw [e]
    exact (orderAt U.left x).map_zero
  map_add' a b := by
    funext x
    have e : evaluate g (a + b) = evaluate g a * evaluate g b := by
      unfold evaluate
      rw [map_add]
      exact map_mul _ _ _
    rw [e]
    exact Scheme.ord_mul (evaluate g a).ne_zero (evaluate g b).ne_zero

variable (p : X ⟶ Spec (.of k)) [Smooth p] (hc : IsIntegralCurve p)
include p hc
lemma chart_dim (U : X.Etale) [IsIntegral U.left] : topologicalKrullDim U.left = 1 := by
  have := LocallyOfFiniteType.jacobsonSpace p
  exact etale_dimension (X := U.left) (Y := X) U.hom hc.2.2.2

lemma lifts (U : X.Etale) [IsIntegral U.left] :
    ∃ g : Lift U, g ≫ pullback.fst _ _ = genericPointMorphism U.left ∧ IsIso g := by
  have := LocallyOfFiniteType.jacobsonSpace p
  exact generic_fibre (X := X) (Y := U.left) U.hom hc.2.2.2 (chart_dim p hc U)

lemma orders_res [IsIntegral U.left] [IsLocallyNoetherian U.left]
    [IsIntegral V.left] [IsLocallyNoetherian V.left]
    (g : Lift U) (h : Lift V) (eg : g ≫ pullback.fst _ _ = genericPointMorphism U.left)
    (eh : h ≫ pullback.fst _ _ = genericPointMorphism V.left) (r : V ⟶ U) (a : Rat U) :
    orders h (resRoot 0 ((change (genericPointMorphism X)).map r).left a) =
      (orders g a) ∘ r.left := by
  have hd := etale_dominant (X := V.left) (Y := U.left) r.left
  have nu := (CurveModel.smoothIntegral (X := U.left) (U.hom ≫ p) (chart_dim p hc U)).2
  have nv := (CurveModel.smoothIntegral (X := V.left) (V.hom ≫ p) (chart_dim p hc V)).2
  let m := ((change (genericPointMorphism X)).map r).left
  have hj : Mono (genericPointMorphism X) := by unfold genericPointMorphism; infer_instance
  have em : h ≫ m = Spec.map (genericStalkMap (X := V.left) (Y := U.left) r.left) ≫ g := by
    apply (cancel_mono (pullback.fst U.hom (genericPointMorphism X))).mp
    have e : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r.left := by simp [m, change]
    rw [Category.assoc, e, ← Category.assoc, eh, Category.assoc, eg]
    exact (generic_comm (X := V.left) (Y := U.left) r.left).symm
  funext y
  change Scheme.ord (evaluate h (resRoot 0 m a)).val y = Scheme.ord (evaluate g a).val (r.left y)
  refine (congrArg (fun z : V.left.functionField => Scheme.ord z y) (evaluate_map (X := V.left) (Y := U.left) r.left h g m em a)).trans ?_
  exact ord_etale (X := V.left) (Y := U.left) r.left nv nu (chart_dim p hc V)
    (chart_dim p hc U) _ _

end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (d : rootsDescent.{u}) (c : continuousChange.{u})

/-- The formula on the dense family of integral affine charts. -/
def Formula (q : rational d c X ⟶ divisors c X) : Prop :=
  ∀ (U : X.Etale) [IsIntegral U.left] [IsAffine U.left] [IsLocallyNoetherian U.left]
    (g : Lift U), g ≫ pullback.fst _ _ = genericPointMorphism U.left →
      ∀ a : Rat U, onSections q U a = assemble c U (orders g a)

def chartMap (U : X.Etale) [IsIntegral U.left] [IsAffine U.left] [IsLocallyNoetherian U.left]
    (g : Lift U) : Sec (rational d c X) U →+ Sec (divisors c X) U where
  toFun a := assemble c U (orders g a)
  map_zero' := by
    have e : orders g (0 : Rat U) = 0 := map_zero _
    change assemble c U (orders g (0 : Rat U)) = 0
    rw [e]
    simp [assemble]
  map_add' a b := by
    change assemble c U (orders g (a + b)) = _
    rw [map_add]
    exact assemble_add c _ _ (finite_support U.left (evaluate g a))
      (finite_support U.left (evaluate g b))

variable (p : X ⟶ Spec (.of k)) [Smooth p] (hc : IsIntegralCurve p)

omit [IsIntegral X] in
include p in
lemma chart_noeth (U : X.Etale) : IsLocallyNoetherian U.left :=
  LocallyOfFiniteType.isLocallyNoetherian (X := U.left) (U.hom ≫ p)

include p hc in
lemma exists_map : ∃ q : rational d c X ⟶ divisors c X, Formula d c q := by
  have h (U : X.Etale) (hu : Good U) :
      letI := hu.1
      ∃ g : Lift U, g ≫ pullback.fst _ _ = genericPointMorphism U.left ∧ IsIso g := by
    let := hu.1
    exact lifts p hc U
  let t (U : X.Etale) (hu : Good U) : Sec (rational d c X) U →+ Sec (divisors c X) U :=
    letI := hu.1
    letI := hu.2
    letI := chart_noeth p U
    chartMap d c U (h U hu).choose
  have nat {U V : X.Etale} (r : V ⟶ U) (hu : Good U) (hv : Good V)
      (a : Sec (rational d c X) U) :
      res (divisors c X) r (t U hu a) = t V hv (res (rational d c X) r a) := by
    have := hu.1
    have := hu.2
    have := hv.1
    have := hv.2
    have := chart_noeth p U
    have := chart_noeth p V
    let g := (h U hu).choose
    let l := (h V hv).choose
    change res _ r (assemble c U (orders g a)) =
      assemble c V (orders l (resRoot 0 ((change (genericPointMorphism X)).map r).left a))
    refine (assemble_res c r (orders g a) (finite_support U.left (evaluate g a))).trans ?_
    exact congrArg (assemble c V) (orders_res p hc g l (h U hu).choose_spec.1
      (h V hv).choose_spec.1 r a).symm
  obtain ⟨q, hq⟩ := extend_charts p t nat
  refine ⟨q, ?_⟩
  intro U iu au nu g eg a
  let hu : Good U := ⟨iu, au⟩
  have : Mono (genericPointMorphism X) := by unfold genericPointMorphism; infer_instance
  have he : g = (h U hu).choose :=
    (cancel_mono (pullback.fst U.hom (genericPointMorphism X))).mp
      (eg.trans (h U hu).choose_spec.1.symm)
  rw [he, hq U hu]
  rfl
end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor
open SchemeFoundations.Specs.IntegralCurves
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {d : rootsDescent.{u}} {c : continuousChange.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p] (hc : IsIntegralCurve p)
    {q : rational d c X ⟶ divisors c X} (hq : Formula d c q)
include p hc hq

lemma kernel_sections (U : X.Etale) (hu : Good U) (a : Sec (rational d c X) U) :
    onSections q U a = 0 ↔ ∃ u : Sec (Gm d X) U, onSections (inclusion d c X) U u = a := by
  have := hu.1
  have := hu.2
  have := chart_noeth p U
  obtain ⟨g, eg, hi⟩ := lifts p hc U
  have hn := (CurveModel.smoothIntegral (X := U.left) (U.hom ≫ p) (chart_dim p hc U)).2
  rw [hq U g eg]
  refine Iff.trans ?_ (chart_kernel g hn _ eg a)
  constructor
  · intro h y
    by_cases e : y = genericPoint U.left
    · rw [e, ord_at_generic]
    have := LocallyOfFiniteType.jacobsonSpace p
    have hy := SchemeFoundations.IntegralCurves.isClosed_singleton_of_ne_genericPoint
      (chart_dim p hc U) e
    have hcy : IsClosed ({U.hom y} : Set X) :=
      Scheme.Hom.closedPoints_subset_preimage_closedPoints (X := U.left) (Y := X) U.hom hy
    exact assemble_detect c (orders g a) (finite_support U.left (evaluate g a)) h y hcy
  · intro h
    have e : orders g a = 0 := funext h
    rw [e]
    simp [assemble]

lemma zero_comp : inclusion d c X ≫ q = 0 := by
  apply charts_ext p
  intro U hu a
  exact (kernel_sections p hc hq U hu _).mpr ⟨a, rfl⟩

lemma exact_middle (w : inclusion d c X ≫ q = 0) : (ShortComplex.mk _ _ w).Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  change kernel.ι q ≫ cokernel.π (inclusion d c X) = 0
  apply charts_ext p
  intro U hu a
  have h : onSections q U (onSections (kernel.ι q) U a) = 0 :=
    congrArg (fun f : kernel q ⟶ divisors c X => onSections f U a) (kernel.condition q)
  obtain ⟨b, hb⟩ := (kernel_sections p hc hq U hu _).mp h
  change onSections (cokernel.π (inclusion d c X)) U (onSections (kernel.ι q) U a) = 0
  rw [← hb]
  exact congrArg (fun f : Gm d X ⟶ cokernel (inclusion d c X) => onSections f U b)
    (cokernel.condition (inclusion d c X))

end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor
open SchemeFoundations.Specs.IntegralCurves
attribute [local instance] coproducts
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {d : rootsDescent.{u}} {c : continuousChange.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p] (hc : IsIntegralCurve p)
    {q : rational d c X ⟶ divisors c X} (hq : Formula d c q)

omit [IsIntegral X] in
lemma shrink {U : X.Etale} [IsIntegral U.left] (W : U.left.Opens) (y : U.left) (hy : y ∈ W) :
    ∃ (V : X.Etale) (r : V ⟶ U), Good V ∧ y ∈ Set.range r.left ∧ ∀ t, r.left t ∈ W := by
  obtain ⟨_, ⟨A : U.left.Opens, hA, rfl⟩, hya, ha⟩ :=
    U.left.isBasis_affineOpens.exists_subset_of_mem_open hy W.isOpen
  have : Nonempty A.toScheme := ⟨⟨y, hya⟩⟩
  have : IrreducibleSpace A.toScheme := A.ι.isOpenEmbedding.irreducibleSpace
  have hi : IsIntegral A.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let V := Scheme.Etale.mk (A.ι ≫ U.hom)
  exact ⟨V, MorphismProperty.Over.homMk A.ι rfl trivial, ⟨hi, hA⟩, ⟨⟨y,hya⟩,rfl⟩,
    fun t => ha t.property⟩

include p hc hq
lemma lift_point {U : X.Etale} (hu : Good U) (x : Divisor.Closed X)
    (b : Sec (summand c x) U) (y : U.left) :
    ∃ (V : X.Etale) (r : V ⟶ U), y ∈ Set.range r.left ∧
      ∃ a : Sec (rational d c X) V, onSections q V a =
        res (divisors c X) r (onSections (insertPoint c x) U b) := by
  have := hu.1
  have := hu.2
  have := chart_noeth p U
  obtain ⟨D, hf, hz, he⟩ := assemble_single c x b
  have hd := etale_dominant (X := U.left) (Y := X) U.hom
  have h0 : D (genericPoint U.left) = 0 := by
    apply hz
    intro e
    have he : x.val = genericPoint X := e.symm.trans (map_genericPoint (X := U.left) (Y := X) U.hom)
    exact CurveModel.generic_not_closed hc.2.2.2 (he ▸ x.property)
  obtain ⟨g, eg, hi⟩ := lifts p hc U
  have hu' := chart_curve (X := U.left) p hc U.hom
  obtain ⟨v, W, hw, hW⟩ := local_principal (X := U.left) (U.hom ≫ p) hu' D hf h0 y
  obtain ⟨V, r, hv, hr, hV⟩ := shrink (U := U) W y hw
  have := hv.1
  have := hv.2
  have := chart_noeth p V
  obtain ⟨l, el, _⟩ := lifts p hc V
  obtain ⟨a, ha⟩ := (evaluate_bijective g).surjective v
  refine ⟨V, r, hr, res (rational d c X) r a, ?_⟩
  rw [hq V l el, ← he, assemble_res c r D hf]
  apply congrArg (assemble c V)
  refine (orders_res p hc g l eg el r a).trans ?_
  funext t
  change Scheme.ord (evaluate g a).val (r.left t) = D (r.left t)
  rw [ha]
  exact hW _ (hV t)

lemma epi_order : Epi q := by
  constructor
  intro T j k e
  apply Sigma.hom_ext
  intro x
  apply charts_ext p
  intro U hu b
  choose V r hr a ha using lift_point p hc hq hu x b
  have hcov : Sieve.ofArrows _ r ∈ X.smallEtaleTopology U :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
      (Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨y, hr y⟩)
  apply sec_ext T r hcov
  intro y
  change res T (r y) (onSections j U (onSections (insertPoint c x) U b)) =
    res T (r y) (onSections k U (onSections (insertPoint c x) U b))
  rw [onSections_natural j, onSections_natural k, ← ha y]
  exact congrArg (fun f : rational d c X ⟶ T => onSections f (V y) (a y)) e

end GeoVolumeTwo.EtaDivisor

namespace GeoVolumeTwo.EtaDivisor

section
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {d : rootsDescent.{u}} {c : continuousChange.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p] (hc : IsIntegralCurve p)
    {q : rational d c X ⟶ divisors c X} (hq : Formula d c q)
include p hc hq

lemma order_component (U : X.Etale) [IsIntegral U.left] [IsLocallyNoetherian U.left]
    (g : Lift U) (eg : g ≫ pullback.fst _ _ = genericPointMorphism U.left)
    (a : Rat U) (x : Divisor.Closed X) :
    onSections (q ≫ Divisor.projection c x) U a = component c U x (orders g a) := by
  obtain ⟨V, r, hv, _, hr⟩ := chart_cover p U
  apply sec_ext (summand c x) r hr
  intro i
  have := (hv i).1
  have := (hv i).2
  have := chart_noeth p (V i)
  obtain ⟨l, el, _⟩ := lifts p hc (V i)
  rw [onSections_natural, component_res]
  let b := res (rational d c X) (r i) a
  change onSections (Divisor.projection c x) (V i) (onSections q (V i) b) = _
  rw [hq (V i) l el]
  refine (assemble_projection c x (orders l b) (finite_support (V i).left (evaluate l b))).trans ?_
  exact congrArg (component c (V i) x) (orders_res p hc g l eg el (r i) a)

lemma normalized : IsOrder d c q := by
  intro U iu nu a g eg x V r y hy
  change res (Z _) r (onSections (q ≫ Divisor.projection c x) U a) =
    integerSection V (orders g a y)
  rw [order_component p hc hq U g eg a x, component_apply]
  have := fibreDisc U x
  obtain ⟨z, _⟩ := hy.ge (Set.mem_singleton y)
  have he (w : V.left) : U.hom.fiberι x.val (r.left w) = y :=
    hy.le ⟨w, rfl⟩
  have hconst (w : V.left) : r.left w = r.left z :=
    (U.hom.fiberι x.val).isEmbedding.injective ((he w).trans (he z).symm)
  exact (encode_res (fibreObj U x) (fun t => orders g a (U.hom.fiberι x.val t))
    (r.left z) r hconst).trans (congrArg (fun w => integerSection V (orders g a w)) (he z))

end

/-- The divisor sequence, with its orders normalized on every integral
étale neighbourhood. No properness assumption is needed. -/
theorem sequence : Specs.GeoVolumeTwo.EtaDivisor.sequence.{u} := by
  intro d c k _ _ X p hc hs
  have := hc.1
  obtain ⟨q, hq⟩ := exists_map d c p hc
  have w := zero_comp p hc hq
  exact ⟨q, w, normalized p hc hq, ShortComplex.ShortExact.mk' (exact_middle p hc hq w)
    (inclusion_mono d c X) (epi_order p hc hq)⟩

end GeoVolumeTwo.EtaDivisor
