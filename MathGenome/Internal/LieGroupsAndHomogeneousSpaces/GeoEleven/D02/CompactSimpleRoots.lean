import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactSimpleRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumSimpleBases

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootDatum
open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.D02.CompactSimpleRoots

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open Specs.GeoEleven
open Specs.GeoEleven.C05.CompactRootDatum (compactRootDatumType)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.GeoEleven.D02.CompactSimpleRoots
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.VermaModules (Direction Regular)
open Specs.LieAlgebrasAndRepresentations.SerreRelations (positive simple)
open Specs.LieAlgebrasAndRepresentations.IntegrableHighestWeightQuotient (IsDominant)

local notation "τ" => (2 * Real.pi)
local notation "κ" => ((τ : ℂ) * Complex.I)

noncomputable section

private theorem turn_pos : 0 < τ := by positivity

private theorem turn_ne : κ ≠ 0 :=
  mul_ne_zero (by exact_mod_cast turn_pos.ne') Complex.I_ne_zero

private theorem im_turn (t : ℝ) : (κ * (t : ℂ)).im = τ * t := by
  simp [Complex.mul_im, Complex.mul_re, mul_assoc]

private theorem complexMap_injective {M N : Type*} [LieRing M] [LieAlgebra ℝ M]
    [LieRing N] [LieAlgebra ℝ N] {f : M →ₗ⁅ℝ⁆ N} (hf : Function.Injective f) :
    Function.Injective (map f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) f.toLinearMap hf

section Cartan

variable {D : Type*} [LieRing D] [LieAlgebra ℝ D] (C : LieSubalgebra ℝ D)

private def cartanEquiv : space C ≃ₗ[ℂ] complexSubalgebra C :=
  LinearEquiv.ofInjective (map C.incl).toLinearMap
    (complexMap_injective (f := C.incl) Subtype.val_injective)

private theorem cartanEquiv_tmul (z : ℂ) (v : C) :
    cartanEquiv C (z ⊗ₜ[ℝ] v) = z • cartanPoint C 1 v := by
  apply Subtype.ext
  change z ⊗ₜ[ℝ] (v : D) = z • ((1 : ℂ) ⊗ₜ[ℝ] (v : D))
  simp [TensorProduct.smul_tmul']

variable {S : Type*} [AddCommGroup S] [Module ℝ S]

/-- Extend a real covector and convert it to the full-turn convention. -/
private def scaledExtension (q : S ≃ₗ[ℝ] C) (f : Module.Dual ℝ S) :
    Module.Dual ℂ (complexSubalgebra C) :=
  κ • (((Complex.ofRealAm.toLinearMap.comp (f.comp q.symm.toLinearMap)).liftBaseChange ℂ).comp
    (cartanEquiv C).symm.toLinearMap)

private theorem scaledExtension_apply (q : S ≃ₗ[ℝ] C) (f : Module.Dual ℝ S) (y : S) :
    scaledExtension C q f (cartanPoint C 1 (q y)) = κ * (f y : ℂ) := by
  have h : (cartanEquiv C).symm (cartanPoint C 1 (q y)) = (1 : ℂ) ⊗ₜ[ℝ] q y := by
    apply (cartanEquiv C).injective
    rw [LinearEquiv.apply_symm_apply, cartanEquiv_tmul, one_smul]
  simp [scaledExtension, h, LinearMap.liftBaseChange_tmul, Complex.ofRealAm_coe]

private theorem cartan_dual_ext {a b : Module.Dual ℂ (complexSubalgebra C)}
    (q : S ≃ₗ[ℝ] C) (h : ∀ y, a (cartanPoint C 1 (q y)) = b (cartanPoint C 1 (q y))) :
    a = b := by
  have heq : a.comp (cartanEquiv C).toLinearMap = b.comp (cartanEquiv C).toLinearMap := by
    apply LinearMap.restrictScalars_injective ℝ
    apply TensorProduct.ext'
    intro z v
    change a (cartanEquiv C (z ⊗ₜ[ℝ] v)) = b (cartanEquiv C (z ⊗ₜ[ℝ] v))
    rw [cartanEquiv_tmul, map_smul, map_smul]
    obtain ⟨y, rfl⟩ := q.surjective v
    rw [h]
  ext v
  obtain ⟨x, rfl⟩ := (cartanEquiv C).surjective v
  exact DFunLike.congr_fun heq x

private def scaledExtensionLinear (q : S ≃ₗ[ℝ] C) :
    Module.Dual ℝ S →ₗ[ℝ] Module.Dual ℂ (complexSubalgebra C) where
  toFun := scaledExtension C q
  map_add' a b := by
    apply cartan_dual_ext C q
    intro y
    simp only [scaledExtension_apply, LinearMap.add_apply, Complex.ofReal_add]
    exact mul_add _ _ _
  map_smul' t a := by
    apply cartan_dual_ext C q
    intro y
    simp only [scaledExtension_apply, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.real_smul]
    ring

end Cartan

section Datum

variable {Λ D : Type*} [AddCommGroup Λ] [Module ℤ Λ]
  [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℂ (space D)]
  (datum : IntegralRootDatum Λ) (C : LieSubalgebra ℝ D)

private theorem realRoot_eq_zero (α : datum.roots) (z : rootKernel datum.roots) :
    realRoot α.val z.val = 0 :=
  LinearMap.mem_ker.mp ((iInf_le (fun a : datum.roots => (realRoot a.val).ker) α) z.property)

private theorem realRoot_add (α β : Module.Dual ℤ Λ) :
    realRoot (α + β) = realRoot α + realRoot β := by
  apply LinearMap.restrictScalars_injective ℤ
  apply TensorProduct.ext'
  intro t x
  change realRoot (α + β) (t ⊗ₜ[ℤ] x) = realRoot α (t ⊗ₜ[ℤ] x) +
    realRoot β (t ⊗ₜ[ℤ] x)
  simp [realRoot, LinearMap.liftBaseChange_tmul, mul_add]

private theorem comparison
    (q : corootSpan datum.coroots ≃ₗ[ℝ] C)
    (r : datum.roots ≃ rootSet_value (complexSubalgebra C))
    (hroot : ∀ α : datum.roots, ∀ y : corootSpan datum.coroots,
      (r α).val (cartanPoint C 1 (q y)) =
        κ * (restrictRoot datum.coroots α.val y : ℂ))
    (hcoroot : ∀ α : datum.roots,
      cartanPoint C 1 (q (corootVector datum α)) =
        κ • coroot_value (complexSubalgebra C) (r α).val) :
    Comparison r ((cartanPoint C 1).comp q.toLinearMap) := by
  classical
  let S := corootSpan datum.coroots
  let H := complexSubalgebra C
  let j := (cartanPoint C 1).comp q.toLinearMap
  let E := scaledExtensionLinear C q
  have hE (α : datum.roots) : E (restrictRoot datum.coroots α.val) = (r α).val := by
    apply cartan_dual_ext C q
    intro y
    exact (scaledExtension_apply C q _ y).trans (hroot α y).symm
  -- The common kernel contributes zero when lifting a sum relation back to the lattice.
  have hadd (α β γ : datum.roots) :
      (r α).val = (r β).val + (r γ).val ↔ α.val = β.val + γ.val := by
    constructor
    · intro h
      have hr (y : S) :
          restrictRoot datum.coroots α.val y =
            restrictRoot datum.coroots β.val y + restrictRoot datum.coroots γ.val y := by
        have hv := DFunLike.congr_fun h (j y)
        change (r α).val (cartanPoint C 1 (q y)) =
          (r β).val (cartanPoint C 1 (q y)) + (r γ).val (cartanPoint C 1 (q y)) at hv
        rw [hroot, hroot, hroot, ← mul_add] at hv
        exact_mod_cast mul_left_cancel₀ turn_ne hv
      ext x
      let z := (Submodule.prodEquivOfIsCompl _ _ datum.isCompl).symm (toReal x)
      have hz : toReal x = z.1.val + z.2.val :=
        ((Submodule.prodEquivOfIsCompl _ _ datum.isCompl).apply_symm_apply (toReal x)).symm
      have hv (a : datum.roots) : (a.val x : ℝ) = restrictRoot datum.coroots a.val z.1 := by
        rw [← IntegralRootDatum.realRoot_toReal, hz, map_add, realRoot_eq_zero datum a, add_zero]
        rfl
      exact_mod_cast (show (α.val x : ℝ) = (β.val x : ℝ) + (γ.val x : ℝ) by
        rw [hv, hv, hv, hr])
    · intro h
      rw [← hE, ← hE, ← hE, ← map_add]
      congr 1
      simp [restrictRoot, h, realRoot_add, LinearMap.add_comp]
  refine ⟨hroot, hcoroot, ?_, ?_, ?_⟩
  · intro x
    let z := (Submodule.prodEquivOfIsCompl _ _ datum.isCompl).symm x.val
    have hz : x.val = z.1.val + z.2.val :=
      ((Submodule.prodEquivOfIsCompl _ _ datum.isCompl).apply_symm_apply x.val).symm
    let φ : Direction H := Complex.imLm.comp ((Module.Dual.eval ℂ H (j z.1)).restrictScalars ℝ)
    have hm : Matches r x φ := by
      intro α
      change ((r α).val (cartanPoint C 1 (q z.1))).im = _
      rw [hroot, im_turn]
      congr 1
      change realRoot α.val z.1.val = realRoot α.val x.val
      rw [hz, map_add, realRoot_eq_zero datum α, add_zero]
    refine ⟨z.1, ?_, hm⟩
    intro a ha
    obtain ⟨α, he⟩ := r.surjective ⟨a, ha⟩
    have he' : (r α).val = a := congrArg Subtype.val he
    change φ a ≠ 0
    rw [← he', hm α]
    exact mul_ne_zero turn_pos.ne' (x.property α.val α.property)
  · intro φ hφ
    -- Represent the transported functional on the real dual by evaluation.
    let : FiniteDimensional ℝ S := by
      let : Finite datum.roots := datum.roots_finite.to_subtype
      let : Finite datum.coroots := Finite.of_equiv datum.roots datum.pairing
      exact FiniteDimensional.span_of_finite ℝ ((Set.toFinite datum.coroots).image _)
    let y : S := (Module.evalEquiv ℝ S).symm ((τ⁻¹ : ℝ) • (φ.comp E))
    have hy (α : datum.roots) : φ (r α).val = τ * restrictRoot datum.coroots α.val y := by
      dsimp only [y]
      rw [Module.apply_evalEquiv_symm_apply]
      change φ (r α).val = τ * (τ⁻¹ * φ (E (restrictRoot datum.coroots α.val)))
      rw [hE, ← mul_assoc, mul_inv_cancel₀ turn_pos.ne', one_mul]
    have hreg : isRegularValue datum y.val := by
      intro a ha hzero
      exact hφ _ (r ⟨a, ha⟩).property (by rw [hy]; simp [restrictRoot, hzero])
    exact ⟨⟨y.val, hreg⟩, hy⟩
  · intro x φ hm
    have hp (α : datum.roots) : (r α).val ∈ positive H φ ↔
        α.val ∈ positiveRootsValue datum x := by
      change (_ ∈ rootSet_value H ∧ 0 < φ (r α).val) ↔
        (_ ∈ datum.roots ∧ 0 < realRoot α.val x.val)
      rw [hm α, mul_pos_iff_of_pos_left turn_pos]
      simp [α.property]
    have hs (α : datum.roots) : (r α).val ∈ simple H φ ↔ α.val ∈ Simple datum x := by
      constructor
      · rintro ⟨ha, hi⟩
        refine ⟨(hp α).1 ha, ?_⟩
        rintro ⟨b, hb, c, hc, he⟩
        let β : datum.roots := ⟨b, hb.1⟩
        let γ : datum.roots := ⟨c, hc.1⟩
        exact hi _ ((hp β).2 hb) _ ((hp γ).2 hc) ((hadd α β γ).2 he)
      · rintro ⟨ha, hi⟩
        refine ⟨(hp α).2 ha, ?_⟩
        intro b hb c hc he
        let β := r.symm ⟨b, hb.1⟩
        let γ := r.symm ⟨c, hc.1⟩
        have eb : (r β).val = b := congrArg Subtype.val (r.apply_symm_apply _)
        have ec : (r γ).val = c := congrArg Subtype.val (r.apply_symm_apply _)
        rw [← eb, ← ec] at he
        exact hi ⟨β.val, (hp β).1 (eb.symm ▸ hb), γ.val,
          (hp γ).1 (ec.symm ▸ hc), (hadd α β γ).1 he⟩
    have himage (P : Set (Module.Dual ℤ Λ)) (Q : Set (Module.Dual ℂ H))
        (hQ : Q ⊆ rootSet_value H)
        (he : ∀ α : datum.roots, (r α).val ∈ Q ↔ α.val ∈ P) :
        (fun α : datum.roots => (r α).val) '' {α | α.val ∈ P} = Q := by
      ext a
      constructor
      · rintro ⟨α, hα, rfl⟩
        exact (he α).2 hα
      · intro ha
        obtain ⟨α, hα⟩ := r.surjective ⟨a, hQ ha⟩
        have hα' : (r α).val = a := congrArg Subtype.val hα
        exact ⟨α, (he α).1 (hα'.symm ▸ ha), hα'⟩
    have hpos := himage _ _ (fun _ h => h.1) hp
    have hsimple := himage _ _ (fun _ h => h.1.1) hs
    obtain ⟨b, hb⟩ := (IntegralRootDatum.simple_bases datum x).2.1
    let μ (i : Simple datum x) := E (b.coord i)
    have hμ (i : Simple datum x) (y : S) : μ i (j y) = κ * (b.coord i y : ℂ) :=
      scaledExtension_apply C q _ y
    -- The full-turn factor in the weight cancels the coroot normalization.
    have hdelta (i k : Simple datum x) :
        μ i (coroot_value H (r (simpleRoot datum k)).val) = if i = k then 1 else 0 := by
      apply mul_left_cancel₀ turn_ne
      rw [← smul_eq_mul, ← map_smul, ← hcoroot]
      change μ i (j (corootVector datum (simpleRoot datum k))) = _
      rw [← hb, hμ, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      by_cases h : i = k <;> simp [h, eq_comm]
    refine ⟨hpos, hsimple, b, hb, μ, hμ, hdelta, ?_⟩
    intro i a
    have ha : a.val ∈ (fun α : datum.roots => (r α).val) ''
        {α | α.val ∈ Simple datum x} :=
      (Set.ext_iff.mp hsimple a.val).2 a.property
    obtain ⟨α, hα, he⟩ := ha
    let k : Simple datum x := ⟨α.val, hα⟩
    change ∃ n : ℕ, μ i (coroot_value H a.val) = (n : ℂ)
    rw [← he, show α = simpleRoot datum k from rfl, hdelta]
    by_cases h : i = k
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩

end Datum

open Specs.GeoEleven.CharacterDefs Specs.GeoEleven.PeriodNormalization

universe u v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
theorem compactSimpleRoots_conditional (hcompact : compactRootDatumType.{u, v}) :
    compactSimpleRootsType.{u, v} := by
  classical
  intro V G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T hT
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  letI : LieRing L := TangentLie.tangentLieRingValue (E := V) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  let D := LieAlgebra.derivedSeries ℝ L 1
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  have hdatum := hcompact (V := V) T hT
  obtain ⟨A, hA, atlas, grpT, hemb, e, he, core, ρ, hρ, c, a, p, datum, rr,
    hperiod, hp, hc, ha, _, hroots, hnormalized, hspan, _, _⟩ := hdatum
  letI := atlas
  letI := grpT
  letI := core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore core.toCore
  let C := A.comap D.incl
  let S := corootSpan datum.coroots
  let f : Realification _ →ₗ[ℝ] L := A.incl.toLinearMap.comp (e.toLinearMap.comp p.toLinearMap)
  have hmem (x : S) : f x.val ∈ D.toSubmodule ⊓ A.toSubmodule := by
    rw [← hspan]
    exact ⟨x.val, x.property, rfl⟩
  let g : S →ₗ[ℝ] C :=
    { toFun := fun x => ⟨⟨f x.val, (hmem x).1⟩, (hmem x).2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        exact f.map_add x.val y.val
      map_smul' := by
        intro t x
        apply Subtype.ext
        apply Subtype.ext
        exact f.map_smul t x.val }
  let q : S ≃ₗ[ℝ] C := LinearEquiv.ofBijective g (by
    constructor
    · intro x y h
      apply Subtype.ext
      exact p.injective (e.injective (Subtype.ext (congrArg (fun z : C => ((z : D) : L)) h)))
    · intro y
      have hy : ((y : D) : L) ∈ S.map f := hspan.symm ▸ ⟨(y : D).property, y.property⟩
      obtain ⟨x, hx, heq⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext (Subtype.ext heq)⟩)
  have hq (x : S) : ((q x : D) : L) = (e (p x.val) : L) := rfl
  let U : Submodule ℝ V := A.toSubmodule
  let R := {χ : SmoothCharacterValue U T |
    χ ≠ 0 ∧ characterWeightSpaceValue
      (Specs.GeoEleven.D03.ComplexActions.unitaryToRepresentation ρ) χ ≠ ⊥}
  let eR : R ≃ datum.roots := Equiv.ofBijective (fun χ : R => (⟨a χ.val, by
    rw [hroots]
    exact ⟨χ.val, χ.property, rfl⟩⟩ : datum.roots)) (by
    constructor
    · intro χ ψ h
      exact Subtype.ext (a.injective (congrArg Subtype.val h))
    · intro α
      have himage : α.val ∈ a '' R := by
        rw [← hroots]
        exact α.property
      obtain ⟨χ, hχ, heq⟩ := himage
      exact ⟨⟨χ, hχ⟩, Subtype.ext heq⟩)
  let r := eR.symm.trans rr
  refine ⟨A, hA, atlas, grpT, hemb, e, he, core, ρ, hρ, c, a, p, datum, r, q,
    hperiod, hc, hp, ha, hroots, hq, ?_⟩
  have hr (χ : R) : r (eR χ) = rr χ := by
    change rr (eR.symm (eR χ)) = _
    rw [Equiv.symm_apply_apply]
  apply comparison datum C q r
  · intro α y
    obtain ⟨χ, rfl⟩ := eR.surjective α
    rw [hr, (hnormalized χ).1]
    have heq : e.symm ⟨(q y : D), (q y).property⟩ = p y.val := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext (hq y)
    rw [heq]
    have hreal : (realCharacterValue χ.val).comp p.toLinearMap = realRoot (a χ.val) := by
      apply LinearMap.restrictScalars_injective ℤ
      apply TensorProduct.ext'
      intro t x
      change realCharacterValue χ.val (p (t ⊗ₜ[ℤ] x)) = realRoot (a χ.val) (t ⊗ₜ[ℤ] x)
      rw [hp, map_smul, ha]
      rfl
    exact congrArg (fun t : ℝ => κ * (t : ℂ)) (DFunLike.congr_fun hreal y.val)
  · intro α
    obtain ⟨χ, rfl⟩ := eR.surjective α
    rw [hr]
    apply Subtype.ext
    apply complexMap_injective (f := D.incl) Subtype.val_injective
    change (1 : ℂ) ⊗ₜ[ℝ] ((q (corootVector datum (eR χ)) : D) : L) =
      map D.incl (κ • (coroot_value (complexSubalgebra C) (rr χ).val : space D))
    rw [map_smul, hq]
    change ofReal L (e (p (toReal _)) : L) = _
    rw [show p (toReal ((datum.pairing (eR χ)).val)) =
      ((datum.pairing (eR χ)).val : U) by
        exact (hp 1 _).trans (one_smul ℝ _)]
    exact (hnormalized χ).2

end
end GeoEleven.D02.CompactSimpleRoots

universe v8_closure_e4a9f46d9784e33b_u0 v8_closure_e4a9f46d9784e33b_u1
theorem _root_.«GeoEleven».«D02».«CompactSimpleRoots».«compactSimpleRoots» : _root_.«Specs».«GeoEleven».«D02».«CompactSimpleRoots».«compactSimpleRootsType».{v8_closure_e4a9f46d9784e33b_u0, v8_closure_e4a9f46d9784e33b_u1} :=
  @_root_.«GeoEleven».«D02».«CompactSimpleRoots».«compactSimpleRoots_conditional».{v8_closure_e4a9f46d9784e33b_u0, v8_closure_e4a9f46d9784e33b_u1} (@_root_.«GeoEleven».«C05».«CompactRootDatum».«compactRootDatum».{v8_closure_e4a9f46d9784e33b_u0, v8_closure_e4a9f46d9784e33b_u1})
