import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.HenselData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Valuation
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.Shrink

namespace JointFoundations.FND03

abbrev IsHenselization.{u,v,w} : Valued.Types.IsHenselizationType.{u,v} :=
  @Valued.IsHenselization.{u,v,w}

abbrev IsHenselizationIn.{u,v,w} : Valued.Types.IsHenselizationInType.{u,v} :=
  @Valued.IsHenselizationIn.{u,v,w}

end JointFoundations.FND03

namespace JointFoundations.FND03.Valued
open Polynomial

universe u v w t
variable {E : Type u} [Field E] {L : Type t} [Field L]

private theorem henselian_of_closed {K : Type*} [Field K]
    {D : ValuationSubring K} {C : ValuationSubring L} {j : K →+* L}
    (hj : IsValuedEmbedding D C j) (hc : Henselian C)
    (closed : ∀ q : K[X], q ≠ 0 → ∀ y : L, (q.map j).eval y = 0 → ∃ x, j x = y) :
    Henselian D := by
  intro p a ha hd
  let i := integralMap hj
  let r := residueMap hj
  have comm : (p.map i).map (IsLocalRing.residue C) =
      (p.map (IsLocalRing.residue D)).map r := by
    rw [map_map, map_map]
    exact congrArg (fun f => p.map f) (RingHom.ext fun x =>
      (IsLocalRing.ResidueField.map_residue i x).symm)
  obtain ⟨y, hy, hp⟩ := hc (p.map i) (r a)
    (by rw [comm, eval_map_apply, ha, map_zero])
    (by rw [comm, derivative_map, eval_map_apply]; exact (map_ne_zero_iff r r.injective).mpr hd)
  have pn : p ≠ 0 := by
    intro h
    simp [h] at hd
  have qn : p.map D.subtype ≠ 0 := by
    intro h
    exact pn (Polynomial.map_injective D.subtype Subtype.val_injective
      (h.trans (Polynomial.map_zero _).symm))
  have root : ((p.map D.subtype).map j).eval (y : L) = 0 := by
    have eq : (p.map D.subtype).map j = (p.map i).map C.subtype := by
      rw [map_map, map_map]
      rfl
    rw [eq]
    exact (eval_map_apply C.subtype y).trans (by rw [hp, map_zero])
  obtain ⟨x,hx⟩ := closed _ qn _ root
  let z : D := ⟨x,(hj.mem_iff x).mpr (hx.symm ▸ y.property)⟩
  have iz : i z = y := Subtype.ext hx
  refine ⟨z, r.injective ?_, ?_⟩
  · exact (IsLocalRing.ResidueField.map_residue i z).trans (by rw [iz, hy])
  · have inj : Function.Injective i := fun _ _ h =>
      Subtype.ext (j.injective (congrArg Subtype.val h))
    apply inj
    rw [← eval_map_apply, iz, hp, map_zero]

variable {H : Type v} [Field H] [Algebra E H]
    {A : ValuationSubring E} {B : ValuationSubring H} {C : ValuationSubring L}

private theorem extend_via_equiv [Algebra E L]
    (h : IsHenselization.{u,v,w} A B) (hc : Henselian C)
    (hf : IsValuedEmbedding A C (algebraMap E L))
    {K : Type (max u v w)} [Field K] (e : K ≃+* algebraicClosure E L) :
    ∃! g : H →+* L, IsValuedEmbedding B C g ∧
      g.comp (algebraMap E H) = algebraMap E L := by
  let R := algebraicClosure E L
  let j := (algebraMap R L).comp e.toRingHom
  let D := C.comap j
  have hj : IsValuedEmbedding D C j := extends_iff_comap.mpr rfl
  have hd : Henselian D := by
    apply henselian_of_closed hj hc
    intro q hq y hy
    have hyR : IsAlgebraic R y := by
      refine ⟨q.map e.toRingHom, Polynomial.map_ne_zero hq, ?_⟩
      rw [aeval_def, eval₂_eq_eval_map, map_map]
      exact hy
    have hym : y ∈ R := by
      rw [show R = algebraicClosure E L from rfl, mem_algebraicClosure_iff]
      exact Classical.byContradiction fun hn =>
        (Transcendental.algebraicClosure hn) hyR
    refine ⟨e.symm ⟨y,hym⟩, ?_⟩
    change (algebraMap R L) (e (e.symm _)) = y
    rw [e.apply_symm_apply]
    rfl
  let b := e.symm.toRingHom.comp (algebraMap E R)
  have jb : j.comp b = algebraMap E L := by
    ext x
    change (algebraMap R L) (e (e.symm (algebraMap E R x))) = _
    rw [e.apply_symm_apply]
    rfl
  have hb : IsValuedEmbedding A D b := by
    intro x y
    rw [hj, ← RingHom.comp_apply, ← RingHom.comp_apply, jb]
    exact hf x y
  obtain ⟨g,⟨hg,eg⟩,uniq⟩ := h.2.2.2 K D hd b hb
  refine ⟨j.comp g, ⟨fun x y => (hg x y).trans (hj _ _), ?_⟩, ?_⟩
  · rw [RingHom.comp_assoc, eg, jb]
  rintro k ⟨hk,ek⟩
  let ka : H →ₐ[E] L := ⟨k, fun x => DFunLike.congr_fun ek x⟩
  have km : ∀ x, k x ∈ R := fun x => mem_algebraicClosure_iff.mpr
    ((h.1.isAlgebraic x).algHom ka)
  let l := e.symm.toRingHom.comp (k.codRestrict R km)
  have jl : j.comp l = k := by
    ext x
    change (algebraMap R L) (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    rfl
  have hl : IsValuedEmbedding B D l := by
    intro x y
    rw [hj, ← RingHom.comp_apply, ← RingHom.comp_apply, jl]
    exact hk x y
  have el : l.comp (algebraMap E H) = b := by
    apply (RingHom.cancel_left j.injective).mp
    rw [← RingHom.comp_assoc, jl, ek, jb]
  rw [← uniq l ⟨hl,el⟩, jl]

/-- The target need not belong to the universe used in the defining test. -/
theorem IsHenselization.extend_unique
    (h : IsHenselization.{u,v,w} A B) (hc : Henselian C)
    {f : E →+* L} (hf : IsValuedEmbedding A C f) :
    ∃! g : H →+* L, IsValuedEmbedding B C g ∧ g.comp (algebraMap E H) = f := by
  let := f.toAlgebra
  let R := algebraicClosure E L
  let emb : R →ₐ[E] AlgebraicClosure E := IsAlgClosed.lift
  let : Small.{max u v w} R := small_of_injective emb.injective
  exact extend_via_equiv h hc hf
    (show Shrink.{max u v w} R ≃+* R from (equivShrink R).symm.ringEquiv)

end JointFoundations.FND03.Valued
