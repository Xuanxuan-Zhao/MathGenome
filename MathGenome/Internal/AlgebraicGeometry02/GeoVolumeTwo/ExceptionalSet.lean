import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ExceptionalSet
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegDepth
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationDominantFactorization
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue)
open SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private map_genericPoint functionFieldIso finiteFiber_of_valuationRing
  finiteFiber_of_mem_isomorphismLocus isOpen_isomorphismLocus isClosed_singleton_of_coheight_two
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private lt_of_specializes_ne finite_nonclosed_points closed_of_closed_image_of_mem_isomorphismLocus
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps

universe u
namespace GeoVolumeTwo.ExceptionalSet
set_option backward.isDefEq.respectTransparency false
variable {Y X : Scheme.{u}}

private theorem genericIso (f : Y ⟶ X) [IsIntegral Y] (h : Scheme.BirationalOver f (𝟙 X)) :
    IsDominant f ∧ IsIso (f.stalkMap (genericPoint Y)) := by
  obtain ⟨e, he⟩ := h
  unfold Scheme.PartialIso.IsOver at he
  rw [Category.comp_id] at he
  have := Opens.isDominant_ι e.dense_target
  have : IsDominant (e.source.ι ≫ f) := by rw [← he]; infer_instance
  refine ⟨IsDominant.of_comp e.source.ι f, ?_⟩
  let y : e.source := ⟨genericPoint Y, (genericPoint_spec Y).mem_open_set_iff
    e.source.isOpen |>.mpr (by simpa using e.dense_source.nonempty)⟩
  have : IsOpenImmersion (e.source.ι ≫ f) := by rw [← he]; infer_instance
  have hi := (IsOpenImmersion.iff_isIso_stalkMap.mp this).2 y
  rw [Scheme.Hom.stalkMap_comp] at hi
  exact IsIso.of_isIso_comp_right (f.stalkMap (e.source.ι y)) (e.source.ι.stalkMap y)

section
variable [IsIntegral Y] [IsIntegral X] (f : Y ⟶ X) [IsProper f] [IsDominant f]
  [IsIso (f.stalkMap (genericPoint Y))]

private theorem affineApp (hn : isNormal X) (U : X.Opens) [Nonempty U]
    (ha : IsAffineOpen U) : IsIso (f.app U) := by
  have : IsAffine U := ha
  have he : Arrow.mk ((f ∣_ U).appTop) ≅ Arrow.mk (f.app U) := by
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] using
      arrowResLEAppIso f U (f ⁻¹ᵁ U) le_rfl
  have hi : (f.app U).hom.IsIntegral :=
    (RingHom.isIntegral_respectsIso.arrow_mk_iso_iff he).mp
      (isIntegral_appTop_of_universallyClosed (f ∣_ U))
  have hn' := SchemeFoundations.NormalizationDominantFactorization.isIntegrallyClosed_sections
    (Y := X) hn U ha
  have hη : f (genericPoint Y) ∈ U := by
    rw [map_genericPoint f]
    exact (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr
      (by simpa using (inferInstance : Nonempty U))
  have : Nonempty (f ⁻¹ᵁ U : Y.Opens) := ⟨⟨genericPoint Y, hη⟩⟩
  let K := Y.functionField
  let e := functionFieldIso f
  let A := Γ(X, U)
  let B := Γ(Y, f ⁻¹ᵁ U)
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Algebra A K := (X.germToFunctionField U ≫ e.hom).hom.toAlgebra
  let : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U ha
  let eA : X.functionField ≃ₐ[A] K :=
    { e.commRingCatIsoToRingEquiv with commutes' := fun _ => rfl }
  let : IsFractionRing A K := IsFractionRing.of_algEquiv eA
  have comm : X.germToFunctionField U ≫ e.hom =
      f.app U ≫ Y.germToFunctionField (f ⁻¹ᵁ U) := by
    simp only [e, functionFieldIso, Iso.trans_hom, TopCat.Presheaf.stalkCongr_hom, asIso_hom,
      Scheme.germToFunctionField]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, f.germ_stalkMap]
  let j : B →ₐ[A] K :=
    { (Y.germToFunctionField (f ⁻¹ᵁ U)).hom with
      commutes' := fun a => congrArg (fun g : A ⟶ K => g a) comm.symm }
  have hj : Function.Injective j := Y.germToFunctionField_injective _
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (algebraMap A B)
  constructor
  · intro a b hab
    apply IsFractionRing.injective A K
    rw [← j.commutes, ← j.commutes, hab]
  · intro b
    have hb : _root_.IsIntegral A b := hi b
    obtain ⟨a, ha'⟩ := (isIntegrallyClosed_iff (R := A) K).mp hn' (hb.map j)
    exact ⟨a, hj ((j.commutes a).trans ha')⟩

private theorem allApp (hn : isNormal X) (U : X.Opens) : IsIso (f.app U) := by
  let B := {V : X.Opens // IsAffineOpen V ∧ Nonempty V}
  have hb : Opens.IsBasis (Set.range (fun V : B => V.val)) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    obtain ⟨V, hv, hxv, hle⟩ := exists_isAffineOpen_mem_and_subset (X := X) hx
    exact ⟨V, ⟨⟨V, hv, ⟨⟨x,hxv⟩⟩⟩, rfl⟩, hxv, hle⟩
  let φ : X.sheaf ⟶ (TopCat.Sheaf.pushforward _ f.base).obj Y.sheaf := ⟨f.c⟩
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis (φ := φ) hb fun V => by
    have := V.2.2
    exact affineApp f hn V.val V.2.1
  have : IsIso φ.hom := (TopCat.Sheaf.forget _ _).map_isIso φ
  exact NatIso.isIso_app_of_isIso φ.hom (Opposite.op U)

end

theorem pushforward [IsNoetherian X] (f : Y ⟶ X) (hm : IsModification f)
    (hn : isNormal X) (U : X.Opens) : IsIso (f.app U) := by
  obtain ⟨_, _, _, hb⟩ := hm
  obtain ⟨_, _⟩ := genericIso f hb
  exact allApp f hn U

private theorem restrictIso (f : Y ⟶ X) (U : X.Opens)
    (h : (U : Set X) ⊆ isomorphismLocusValue f) : IsIso (f ∣_ U) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x ↦ ?_
  obtain ⟨V, hx, hv⟩ := h x.2
  refine ⟨U.ι ⁻¹ᵁ V, hx, ?_⟩
  rw [(MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictRestrict f U _),
    Scheme.Hom.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_comm,
    ← V.opensRange_ι, ← Scheme.Hom.image_preimage_eq_opensRange_inf,
    ← (MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictRestrict f V _)]
  change IsIso _
  infer_instance

private theorem finiteIff [IsIntegral Y] [IsIntegral X] (f : Y ⟶ X) [IsProper f]
    [IsDominant f] [IsIso (f.stalkMap (genericPoint Y))] (hn : isNormal X) (x : X) :
    Finite (f.fiber x) ↔ x ∈ isomorphismLocusValue f := by
  refine ⟨fun h => ?_, finiteFiber_of_mem_isomorphismLocus f x⟩
  obtain ⟨V, hx, hv⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f x
    (Set.finite_coe_iff.mp ((f.fiberHomeo x).toEquiv.finite_iff.mp h))
  obtain ⟨W, hw, hxw, _⟩ := exists_isAffineOpen_mem_and_subset (X := V.toScheme)
    (Opens.mem_top (⟨x,hx⟩ : V))
  let U := V.ι ''ᵁ W
  have ha : IsAffineOpen U := (V.ι.isAffineOpen_iff_of_isOpenImmersion).mpr hw
  have : IsFinite (f ∣_ U) := by
    rw [← MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) (morphismRestrictRestrict f V W)]
    infer_instance
  have : IsAffine U := ha
  have he : Arrow.mk ((f ∣_ U).appTop) ≅ Arrow.mk (f.app U) := by
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] using
      arrowResLEAppIso f U (f ⁻¹ᵁ U) le_rfl
  refine ⟨U, ⟨⟨x,hx⟩, hxw, rfl⟩, ?_⟩
  exact (HasAffineProperty.iff_of_isAffine (P := .isomorphisms Scheme) (f := f ∣_ U)).mpr
    ⟨isAffine_of_isAffineHom (f ∣_ U),
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff he).mpr (allApp f hn U)⟩

private theorem finiteClosed [IsNoetherian X] {S : Set X} (hs : IsClosed S)
    (hc : ∀ x ∈ S, IsClosed ({x} : Set X)) : S.Finite := by
  obtain ⟨C, hC, hcl, hir, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  refine hC.sUnion fun Z hz => ?_
  obtain ⟨x, hx⟩ := QuasiSober.sober (hir Z hz) (hcl Z hz)
  have h := hc x (Set.mem_sUnion_of_mem hx.mem hz)
  rw [← hx.def, h.closure_eq]
  exact Set.finite_singleton _

private theorem orderDim (hd : schemeDimension X = 2) : Order.krullDim X = 2 :=
  (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm.trans hd

private theorem genericMem [IsIntegral Y] [IsIntegral X] (f : Y ⟶ X) [IsProper f]
    [IsDominant f] [IsIso (f.stalkMap (genericPoint Y))] (hn : isNormal X) :
    genericPoint X ∈ isomorphismLocusValue f := by
  have : ValuationRing (X.presheaf.stalk (genericPoint X)) :=
    inferInstanceAs (ValuationRing X.functionField)
  exact (finiteIff f hn _).mp (finiteFiber_of_valuationRing f _)

theorem exceptional [IsNoetherian X] (f : Y ⟶ X) (hm : IsModification f)
    (hn : isNormal X) (hd : schemeDimension X = 2) :
    ((isomorphismLocusValue f)ᶜ).Finite ∧
    (∀ x ∉ isomorphismLocusValue f, IsClosed ({x} : Set X) ∧ Order.coheight x = 2) ∧
    (∀ x : X, Finite (f.fiber x) ↔ x ∈ isomorphismLocusValue f) ∧
    (∀ U : X.Opens, (U : Set X) ⊆ isomorphismLocusValue f → IsIso (f ∣_ U)) := by
  obtain ⟨_, _, _, hb⟩ := hm
  obtain ⟨_, _⟩ := genericIso f hb
  have codim (x : X) (hx : x ∉ isomorphismLocusValue f) : Order.coheight x = 2 := by
    have hle := Order.coheight_le_krullDim x
    rw [orderDim hd] at hle
    obtain ⟨n, he, hn2⟩ := ENat.le_natCast_iff.mp
      (WithBot.coe_le_coe.mp hle : Order.coheight x ≤ (2 : ℕ))
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · have htop : (⊤ : X) ≤ x := (Order.coheight_eq_zero.mp he) le_top
      have eq := ((Scheme.le_iff_specializes.mp htop).antisymm (genericPoint_specializes x)).eq
      exact (hx (eq.symm ▸ genericMem f hn)).elim
    · have hdim : ringKrullDim (X.presheaf.stalk x) = 1 := by
        rw [ringKrullDim_stalk_eq_coheight, he]; rfl
      have t := RegDepth.dimensionOne (X.presheaf.stalk x) hdim
      have := t.2.mp (t.1.mp (hn x).2)
      exact (hx ((finiteIff f hn x).mp (finiteFiber_of_valuationRing f x))).elim
    · exact he
  have closed (x : X) (hx : x ∉ isomorphismLocusValue f) :=
    isClosed_singleton_of_coheight_two x hd (codim x hx)
  exact ⟨finiteClosed (isOpen_isomorphismLocus f).isClosed_compl closed,
    fun x hx => ⟨closed x hx, codim x hx⟩, finiteIff f hn, restrictIso f⟩

private theorem curveHeight [IsIntegral Y] (hd : schemeDimension Y = 2)
    (y : Y) (hy : y ≠ genericPoint Y) (hc : ¬ IsClosed ({y} : Set Y)) :
    Order.height y = 1 := by
  have h : Order.height y + Order.coheight y ≤ 2 := by
    have e := orderDim hd
    rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty] at e
    exact (le_iSup (fun z : Y => Order.height z + Order.coheight z) y).trans
      (WithBot.coe_le_coe.mp e.le)
  have lt : y < genericPoint Y :=
    lt_of_specializes_ne (genericPoint_specializes y) hy
  have h1 : 1 ≤ Order.coheight y :=
    le_trans (by simp) (Order.coheight_add_one_le lt)
  have h2 : Order.height y ≤ 1 := by
    by_contra! hgt
    have hh : 2 ≤ Order.height y := Order.add_one_le_of_lt hgt
    have := (add_le_add hh h1).trans h
    norm_num at this
  refine le_antisymm h2 ?_
  rw [← closure_subset_iff_isClosed] at hc
  obtain ⟨z, hz, hne⟩ := Set.not_subset.mp hc
  have lt' : z < y := lt_of_specializes_ne (specializes_iff_mem_closure.mpr hz) hne
  exact le_trans (by simp) (Order.height_add_one_le lt')

theorem contracted [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X) (hm : IsModification f)
    (hn : isNormal X) (hd : schemeDimension X = 2) (hdY : schemeDimension Y = 2) :
    let C := {y : Y | Order.height y = 1 ∧ IsClosed ({f y} : Set X)}
    C.Finite ∧ f '' C = (isomorphismLocusValue f)ᶜ := by
  have he := exceptional f hm hn hd
  obtain ⟨_, _, _, hb⟩ := hm
  obtain ⟨_, _⟩ := genericIso f hb
  intro C
  let S := f ⁻¹' (isomorphismLocusValue f)ᶜ
  have hs : IsClosed S := (isOpen_isomorphismLocus f).isClosed_compl.preimage f.continuous
  have hg : genericPoint Y ∉ S := by
    change ¬ f (genericPoint Y) ∉ isomorphismLocusValue f
    rw [map_genericPoint f]
    exact not_not.mpr (genericMem f hn)
  have sub : C ⊆ {y ∈ S | ¬ IsClosed ({y} : Set Y)} := by
    rintro y ⟨hy,hx⟩
    have hc : ¬ IsClosed ({y} : Set Y) := fun h =>
      one_ne_zero (hy.symm.trans (Scheme.height_of_isClosed h))
    exact ⟨fun h => hc (closed_of_closed_image_of_mem_isomorphismLocus f hx h), hc⟩
  refine ⟨(finite_nonclosed_points hdY hs hg).subset sub, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (sub hy).1
  · intro x hx
    have hc := (he.2.1 x hx).1
    by_contra h
    apply hx
    apply (he.2.2.1 x).mp
    apply (f.fiberHomeo x).toEquiv.finite_iff.mpr
    apply Set.finite_coe_iff.mpr
    apply finiteClosed (hc.preimage f.continuous)
    intro y hy
    have eq : f y = x := hy
    by_contra hncl
    have hyS : y ∈ S := show f y ∉ isomorphismLocusValue f by rwa [eq]
    have hne : y ≠ genericPoint Y := fun e => hg (e ▸ hyS)
    exact h ⟨y, ⟨curveHeight hdY y hne hncl, eq.symm ▸ hc⟩, eq⟩

theorem punctured (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (hd : ringDimension A = 2)
    {Y : Scheme.{u}} (f : Y ⟶ Spec A) (hm : IsModification f) :
    IsIso f.appTop ∧ ∀ U : (Spec A).Opens, IsLocalRing.closedPoint A ∉ U →
      IsIso (f ∣_ U) ∧ IsIso (f.app U) := by
  have hn : isNormal (Spec A) := by
    intro x
    have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal)
      x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv
      (Spec.stalkIso A x).commRingCatIsoToRingEquiv.symm⟩
  have hd' : schemeDimension (Spec A) = 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans hd
  have he := exceptional f hm hn hd'
  refine ⟨pushforward f hm hn ⊤, fun U hu => ⟨he.2.2.2 U ?_, pushforward f hm hn U⟩⟩
  intro x hx
  by_contra h
  have eq : IsLocalRing.closedPoint A = x :=
    (IsLocalRing.specializes_closedPoint x).mem_closed (he.2.1 x h).1 (Set.mem_singleton _)
  exact hu (eq.symm ▸ hx)

end GeoVolumeTwo.ExceptionalSet
