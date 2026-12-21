import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityQuotient
import Batteries.Tactic.OpenPrivate

open Module
open Specs.GeoEleven.DensityDefs (frameEquiv)
open Specs.GeoEleven.DensityQuotient

open private GeoEleven.coordinateAbsDet_same from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityDefs

namespace GeoEleven

local notation "coordDet" => Specs.GeoEleven.DensityDefs.coordinateAbsDet

abbrev ShortExactSequence := @Specs.GeoEleven.DensityQuotient.ShortExactSequence

namespace ShortExactSequence

noncomputable abbrev quotientValues := @Specs.GeoEleven.DensityQuotient.ShortExactSequence.quotientValues

variable {U V E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E]

variable (S : ShortExactSequence U V E)

private theorem splitBasis_isAdapted {ι κ : Type} (b : Basis ι ℝ E) (c : Basis κ ℝ U)
    (s : E →ₗ[ℝ] V) (hs : Function.RightInverse s S.projection) :
    S.IsAdapted b c ((b.prod c).map (S.splitEquiv s hs)) := by
  constructor
  · intro i
    simpa using hs (b i)
  · intro j
    simp

theorem exists_adapted : exists_adaptedType := by
  intro U V E _ _ _ _ _ _ S ι κ b c lift hlift
  let s := b.constr ℝ lift
  have hs : Function.RightInverse s S.projection := by
    have h : S.projection.comp s = LinearMap.id := by
      apply b.ext
      intro i
      simpa [s] using hlift i
    exact DFunLike.congr_fun h
  refine ⟨(b.prod c).map (S.splitEquiv s hs), splitBasis_isAdapted S b c s hs, ?_⟩
  intro i
  simp [s]

private theorem adapted_repr_inl {ι κ : Type} {b : Basis ι ℝ E} {c : Basis κ ℝ U}
    {a : Basis (ι ⊕ κ) ℝ V} (ha : S.IsAdapted b c a) (x : V) (i : ι) :
    a.repr x (Sum.inl i) = b.repr (S.projection x) i := by
  classical
  have h : (Finsupp.lapply (R := ℝ) (Sum.inl i)).comp a.repr.toLinearMap =
      (Finsupp.lapply (R := ℝ) i).comp (b.repr.toLinearMap.comp S.projection) := by
    apply a.ext
    intro j
    cases j with
    | inl j =>
      simp [ha.1 j, Finsupp.single_apply]
    | inr j =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
      rw [show S.projection (a (Sum.inr j)) = 0 by rw [ha.2, S.projection_inclusion]]
      simp
  exact DFunLike.congr_fun h x

private theorem adapted_repr_inr_inclusion {ι κ : Type}
    {b : Basis ι ℝ E} {c : Basis κ ℝ U} {a : Basis (ι ⊕ κ) ℝ V}
    (ha : S.IsAdapted b c a) (x : U) (i : κ) :
    a.repr (S.inclusion x) (Sum.inr i) = c.repr x i := by
  classical
  have h : (Finsupp.lapply (R := ℝ) (Sum.inr i)).comp (a.repr.toLinearMap.comp S.inclusion) =
      (Finsupp.lapply (R := ℝ) i).comp c.repr.toLinearMap := by
    apply c.ext
    intro j
    simp [← ha.2 j, Finsupp.single_apply]
  exact DFunLike.congr_fun h x

private theorem coordinateAbsDet_of_commutes
    {U' V' E' : Type*} [AddCommGroup U'] [Module ℝ U'] [AddCommGroup V'] [Module ℝ V']
    [AddCommGroup E'] [Module ℝ E'] (T : ShortExactSequence U' V' E')
    {fU : U →ₗ[ℝ] U'} {fV : V →ₗ[ℝ] V'} {fE : E →ₗ[ℝ] E'} (hf : S.Commutes T fU fV fE)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {b : Basis ι ℝ E} {b' : Basis ι ℝ E'} {c : Basis κ ℝ U} {c' : Basis κ ℝ U'}
    {a : Basis (ι ⊕ κ) ℝ V} {a' : Basis (ι ⊕ κ) ℝ V'}
    (ha : S.IsAdapted b c a) (ha' : T.IsAdapted b' c' a') :
    coordDet a a' (Equiv.refl _) fV =
      coordDet b b' (Equiv.refl _) fE * coordDet c c' (Equiv.refl _) fU := by
  classical
  let : DecidableEq ι := Classical.decEq ι
  let : DecidableEq κ := Classical.decEq κ
  let : DecidableEq (ι ⊕ κ) := Classical.decEq (ι ⊕ κ)
  let C : Matrix κ ι ℝ := Matrix.of fun i j => a'.repr (fV (a (Sum.inl j))) (Sum.inr i)
  have hm : LinearMap.toMatrix a a' fV =
      Matrix.fromBlocks (LinearMap.toMatrix b b' fE) 0 C (LinearMap.toMatrix c c' fU) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [LinearMap.toMatrix_apply, adapted_repr_inl T ha', hf.2, ha.1]
      | inr j =>
        simp [LinearMap.toMatrix_apply, adapted_repr_inl T ha', hf.2, ha.2, S.projection_inclusion]
    | inr i =>
      cases j with
      | inl j => simp [LinearMap.toMatrix_apply, C]
      | inr j =>
        simp [LinearMap.toMatrix_apply, ha.2, hf.1, adapted_repr_inr_inclusion T ha']
  rw [GeoEleven.coordinateAbsDet_same, GeoEleven.coordinateAbsDet_same,
    GeoEleven.coordinateAbsDet_same, hm, ← abs_mul]
  congr 1
  convert Matrix.det_fromBlocks_zero₁₂ (LinearMap.toMatrix b b' fE) C
    (LinearMap.toMatrix c c' fU) using 1
  congr 1

private theorem id_commutes :
    S.Commutes S LinearMap.id LinearMap.id LinearMap.id :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem quotientValues_isDensity : quotientValues_isDensityType := by
  intro U V E _ _ _ _ _ _ _ S u v _
  let c := Module.finBasis ℝ U
  let a {ι : Type} (b : Basis ι ℝ E) :=
    (b.prod c).map (S.splitEquiv S.sectionMap S.sectionMap_rightInverse)
  have ha {ι : Type} (b : Basis ι ℝ E) : S.IsAdapted b c (a b) :=
    splitBasis_isAdapted S b c _ _
  constructor
  · intro ι _ b b'
    change v.val (a b') / u.val c = coordDet b' b (Equiv.refl _) LinearMap.id *
      (v.val (a b) / u.val c)
    rw [v.property.change (a b) (a b'), coordinateAbsDet_of_commutes S S (id_commutes S)
      (ha b') (ha b)]
    have hc : coordDet c c (Equiv.refl _) LinearMap.id = 1 := by
      classical
      let : DecidableEq (Fin (Module.finrank ℝ U)) := Classical.decEq _
      simp [GeoEleven.coordinateAbsDet_same]
    rw [hc, mul_one, mul_div_assoc]
  · intro ι κ _ _ b e
    change v.val (a (b.reindex e)) / u.val c = v.val (a b) / u.val c
    have h : a (b.reindex e) = (a b).reindex (Equiv.sumCongr e (Equiv.refl _)) := by
      apply DFunLike.ext
      intro i
      cases i <;> simp [a, Basis.prod_apply]
    rw [h, v.property.reindex]

theorem quotientValues_apply : quotientValues_applyType := by
  intro U V E _ _ _ _ _ _ _ S u v hu ι κ _ _ b c a ha
  let c₀ := Module.finBasis ℝ U
  let a₀ := (b.prod c₀).map (S.splitEquiv S.sectionMap S.sectionMap_rightInverse)
  let e := frameEquiv c₀ c
  let c₁ := c₀.reindex e
  let a₁ := a₀.reindex (Equiv.sumCongr (Equiv.refl ι) e)
  have ha₁ : S.IsAdapted b c₁ a₁ := by
    have h := splitBasis_isAdapted S b c₀ S.sectionMap S.sectionMap_rightInverse
    exact ⟨fun i => by simpa [a₁, a₀] using h.1 i,
      fun j => by simp [a₁, a₀, c₁]⟩
  change v.val a = (v.val a₀ / u.val c₀) * u.val c
  rw [v.property.change a₁ a, coordinateAbsDet_of_commutes S S (id_commutes S) ha ha₁,
    u.property.change c₁ c]
  have hb : coordDet b b (Equiv.refl _) LinearMap.id = 1 := by
    classical
    simp [GeoEleven.coordinateAbsDet_same]
  rw [hb, one_mul]
  change _ * v.val (a₀.reindex _) = _ * (_ * u.val (c₀.reindex e))
  rw [v.property.reindex, u.property.reindex]
  field_simp [ne_of_gt (hu c₀)]

theorem existsUnique_quotientDensity :
    existsUnique_quotientDensityType := by
  intro U V E _ _ _ _ _ _ _ _ _ S u v hu hv
  let w : Density E := ⟨S.quotientValues u v, quotientValues_isDensity S u v hu⟩
  refine ⟨w, ⟨?_, quotientValues_apply S u v hu⟩, ?_⟩
  · intro ι _ b
    exact div_pos (hv _) (hu _)
  · intro w' hw'
    let b := Module.finBasis ℝ E
    let c := Module.finBasis ℝ U
    let a := (b.prod c).map (S.splitEquiv S.sectionMap S.sectionMap_rightInverse)
    apply Density.ext_at b
    apply mul_right_cancel₀ (ne_of_gt (hu c))
    exact (hw'.2 b c a (splitBasis_isAdapted S b c _ _)).symm.trans
      (quotientValues_apply S u v hu b c a (splitBasis_isAdapted S b c _ _))

theorem pullback_quotientDensity :
    pullback_quotientDensityType := by
  intro U V E _ _ _ _ _ _ U' V' E' _ _ _ _ _ _ S T fU fV fE hf u v w hw ι κ _ _ b c a ha
  have ha' : T.IsAdapted (b.map fE) (c.map fU) (a.map fV) := by
    constructor
    · intro i
      simpa only [Basis.map_apply, ha.1 i, LinearEquiv.coe_coe] using hf.2 (a (Sum.inl i))
    · intro j
      simpa only [Basis.map_apply, ha.2 j, LinearEquiv.coe_coe] using hf.1 (c j)
  exact hw (b.map fE) (c.map fU) (a.map fV) ha'

theorem abs_det_eq_mul : abs_det_eq_mulType := by
  intro U V E _ _ _ _ _ _ _ _ _ S fU fV fE hf
  classical
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℝ U
  let : DecidableEq (Fin (Module.finrank ℝ E)) := Classical.decEq _
  let : DecidableEq (Fin (Module.finrank ℝ U)) := Classical.decEq _
  let : DecidableEq (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ U)) := Classical.decEq _
  have ha := splitBasis_isAdapted S b c S.sectionMap S.sectionMap_rightInverse
  have h := coordinateAbsDet_of_commutes S S hf ha ha
  rw [GeoEleven.coordinateAbsDet_same, GeoEleven.coordinateAbsDet_same, GeoEleven.coordinateAbsDet_same,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_toMatrix, mul_comm] at h
  exact h

end ShortExactSequence
end GeoEleven
