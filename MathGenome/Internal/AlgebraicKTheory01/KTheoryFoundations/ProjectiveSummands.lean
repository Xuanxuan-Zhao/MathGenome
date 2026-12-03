import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteProjective
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveSummands
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Projective

/-! Finite free summands and images of idempotent matrices over a unital ring. -/

noncomputable section

universe u v

namespace KTheoryFoundations

open CategoryTheory MulOpposite
open FiniteProjective (matrixToEnd)

private theorem projective_range_of_idempotent
    {S : Type u} [Ring S] {M : Type v} [AddCommGroup M] [Module S M]
    [Module.Projective S M] {f : Module.End S M} (hf : IsIdempotentElem f) :
    Module.Projective S f.range := by
  have hp := LinearMap.IsIdempotentElem.isProj_range f hf
  refine Module.Projective.of_split f.range.subtype hp.codRestrict (LinearMap.ext ?_)
  exact hp.codRestrict_apply_cod

/-- The images of an idempotent and its complementary idempotent split the
column module as an internal direct sum of finite projective right modules. -/
theorem idempotent_range_complement : Specs.IdempotentRangeComplement := by
  intro R _ n e he
  let : Module.Finite Rᵐᵒᵖ (Fin n → R) := (FiniteProjective.freeColumns R n).property.1
  let : Module.Projective Rᵐᵒᵖ (Fin n → R) := (FiniteProjective.freeColumns R n).property.2
  have hp : IsIdempotentElem (matrixToEnd R n e) := by
    simpa only [IsIdempotentElem, map_mul] using congrArg (matrixToEnd R n) he
  have hq : IsIdempotentElem (matrixToEnd R n (1 - e)) := by
    simpa only [map_sub, map_one] using hp.one_sub
  refine ⟨?_, ⟨inferInstance, projective_range_of_idempotent hp⟩,
    ⟨inferInstance, projective_range_of_idempotent hq⟩⟩
  simpa only [map_sub, map_one, ← LinearMap.IsIdempotentElem.ker_eq_range_one_sub hp]
    using LinearMap.IsIdempotentElem.isCompl hp

/-- A finitely generated right module is projective exactly when it is
isomorphic to the image of an idempotent matrix on a finite free column module. -/
theorem projective_iff_exists_idempotent : Specs.ProjectiveIffExistsIdempotent := by
  intro R _ P _ _ _
  constructor
  · intro hP
    let := hP
    obtain ⟨n, q₀, j₀, _, _, hsplit⟩ :=
      Module.Finite.exists_comp_eq_id_of_projective Rᵐᵒᵖ P
    let c := LinearEquiv.piCongrRight
      (fun _ : Fin n => P103.Ch03.MoritaEquivalence.regularRightEquiv R)
    let q := q₀.comp c.toLinearMap
    let j := c.symm.toLinearMap.comp j₀
    have hqj : Function.LeftInverse q j := by
      intro x
      simpa [q, j] using DFunLike.congr_fun hsplit x
    let f : Module.End Rᵐᵒᵖ (Fin n → R) := j.comp q
    have hf : f * f = f := by
      apply LinearMap.ext
      intro x
      change j (q (j (q x))) = j (q x)
      rw [hqj (q x)]
    have hr : f.range = j.range :=
      LinearMap.range_comp_of_range_eq_top j (LinearMap.range_eq_top.mpr hqj.surjective)
    let e := (matrixToEnd R n).symm f
    have he : e * e = e := by
      simpa only [map_mul] using congrArg (matrixToEnd R n).symm hf
    refine ⟨n, e, he, ?_⟩
    rw [show matrixToEnd R n e = f from (matrixToEnd R n).apply_symm_apply f, hr]
    exact ⟨LinearEquiv.ofInjective j hqj.injective⟩
  · rintro ⟨n, e, he, ⟨iso⟩⟩
    let := (idempotent_range_complement R n e he).2.1.2
    exact Module.Projective.of_equiv' iso.symm

private theorem projective_of_column_summand
    {R : Type u} [Ring R] {P : Type v} {Q : Type*}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [AddCommGroup Q] [Module Rᵐᵒᵖ Q] {n : ℕ}
    (iso : (P × Q) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) : Module.Projective Rᵐᵒᵖ P := by
  let : Module.Projective Rᵐᵒᵖ (Fin n → R) := (FiniteProjective.freeColumns R n).property.2
  refine Module.Projective.of_split
    (iso.toLinearMap.comp (LinearMap.inl Rᵐᵒᵖ P Q))
    ((LinearMap.fst Rᵐᵒᵖ P Q).comp iso.symm.toLinearMap) (LinearMap.ext ?_)
  intro x
  simp

/-- A finite projective module admits a finite projective complement in a
finite free right module. -/
theorem projective_iff_exists_finiteProjective_summand :
    Specs.ProjectiveIffExistsFiniteProjectiveSummand := by
  intro R _ P _ _ _
  constructor
  · intro hP
    obtain ⟨n, e, he, ⟨iso⟩⟩ := (projective_iff_exists_idempotent R P).mp hP
    let p := (matrixToEnd R n e).range
    let q := (matrixToEnd R n (1 - e)).range
    obtain ⟨hcompl, _, hq⟩ := idempotent_range_complement R n e he
    let Q : FiniteProjective R := ⟨ModuleCat.of Rᵐᵒᵖ q, hq⟩
    refine ⟨n, Q, ?_⟩
    change Nonempty ((P × q) ≃ₗ[Rᵐᵒᵖ] (Fin n → R))
    exact ⟨(iso.prodCongr (LinearEquiv.refl Rᵐᵒᵖ q)).trans (p.prodEquivOfIsCompl q hcompl)⟩
  · rintro ⟨n, Q, ⟨iso⟩⟩
    exact projective_of_column_summand iso

/-- A finitely generated right module is projective exactly when it is a
direct summand of a finite free right module. -/
theorem projective_iff_exists_summand : Specs.ProjectiveIffExistsSummand := by
  intro R _ P _ _ _
  constructor
  · intro hP
    obtain ⟨n, Q, hQ⟩ := (projective_iff_exists_finiteProjective_summand R P).mp hP
    exact ⟨n, Q.obj, hQ⟩
  · rintro ⟨n, Q, ⟨iso⟩⟩
    exact projective_of_column_summand iso

end KTheoryFoundations
