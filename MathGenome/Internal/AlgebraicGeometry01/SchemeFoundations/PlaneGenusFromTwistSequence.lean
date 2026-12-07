import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PlaneGenusFromTwistSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.PlaneGenusFromTwistSequence

open Specs.SchemeFoundations.PlaneGenusFromTwistSequence (PlaneGenusStatement)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison Upper)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors (IsCohomological)
open SchemeFoundations.DerivedSchemeSections (baseCohomologySystem)
open SchemeFoundations.LineBundleSpecs (unit)
open private cohomological pushforwardCohomology from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private unit_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators

noncomputable section

private theorem upper_negative {d : ℤ} (a : Upper 2 d) (i : Fin 3) :
    a.val.val i < 0 :=
  a.property.resolve_left (by decide) i

private theorem upper_empty {d : ℕ} (hd : d < 3) : IsEmpty (Upper 2 (-(d : ℤ))) := by
  refine ⟨fun a => ?_⟩
  have hsum := a.val.property
  change (∑ i : Fin 3, a.val.val i) = -(d : ℤ) at hsum
  rw [Fin.sum_univ_three] at hsum
  have h₀ := upper_negative a 0
  have h₁ := upper_negative a 1
  have h₂ := upper_negative a 2
  omega

/-- Subtract one from the absolute value of each strictly negative exponent. -/
private def upperEquivNatSum (d : ℕ) (hd : 3 ≤ d) :
    Upper 2 (-(d : ℤ)) ≃ {b : Fin 3 → ℕ // ∑ i, b i = d - 3} where
  toFun a := ⟨fun i => (-1 - a.val.val i).toNat, by
    have hsum := a.val.property
    change (∑ i : Fin 3, a.val.val i) = -(d : ℤ) at hsum
    rw [Fin.sum_univ_three] at hsum ⊢
    have h₀ := upper_negative a 0
    have h₁ := upper_negative a 1
    have h₂ := upper_negative a 2
    omega⟩
  invFun b := ⟨⟨fun i => -1 - (b.val i : ℤ), by
    have hsum := b.property
    change (∑ i : Fin 3, (-1 - (b.val i : ℤ))) = -(d : ℤ)
    rw [Fin.sum_univ_three] at hsum ⊢
    omega⟩, Or.inr (fun i => by
      change -1 - (b.val i : ℤ) < 0
      omega)⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change -1 - ((-1 - a.val.val i).toNat : ℤ) = a.val.val i
    have hi := upper_negative a i
    omega
  right_inv b := by
    apply Subtype.ext
    funext i
    change (-1 - (-1 - (b.val i : ℤ))).toNat = b.val i
    omega

private theorem upper_finrank (k : Type u) [Field k] (d : ℕ) :
    Module.finrank k (Upper 2 (-(d : ℤ)) →₀ k) = (d - 1) * (d - 2) / 2 := by
  by_cases hd : d < 3
  · let := upper_empty hd
    rw [Module.finrank_zero_of_subsingleton]
    have h : d - 2 = 0 := by omega
    simp [h]
  · classical
    let e := (upperEquivNatSum d (by omega)).trans
      (Sym.equivNatSumOfFintype (Fin 3) (d - 3)).symm
    let _ : Fintype (Upper 2 (-(d : ℤ))) := Fintype.ofEquiv _ e.symm
    rw [Module.finrank_finsupp_self, Fintype.card_congr e, Sym.card_sym_eq_choose,
      Fintype.card_fin]
    have hn : 3 + (d - 3) - 1 = d - 1 := by omega
    have h₂ : (d - 1) - (d - 3) = 2 := by omega
    rw [hn, ← Nat.choose_symm (show d - 3 ≤ d - 1 by omega), h₂, Nat.choose_two_right, Nat.sub_sub]

/-- The degree-one connecting map identifies the curve cohomology with the
top cohomology of the negative twist, keeping the ground-field action. -/
theorem planeGenus : PlaneGenusStatement.{u} := by
  intro k _ d M Z j _ f
  dsimp only
  intro w hS
  let p := (Model M.p).hom
  let T := baseCohomologySystem p ⊤
  have hT : IsCohomological T := cohomological p
  have h₁ : IsZero ((baseCohomologyValue p ⊤ 1).obj (unit (Model M.p).left)) :=
    M.vanishes 1 0 (by decide) (by decide)
  have h₂ : IsZero ((baseCohomologyValue p ⊤ 2).obj (unit (Model M.p).left)) := by
    let _ : IsEmpty (Upper 2 0) := upper_empty (d := 0) (by decide)
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ((M.upper 0).injective.subsingleton)
  let δ := T.δ hS 1
  have : Mono δ :=
    (hT.exact₃ hS 1).exact.mono_g (h₁.eq_of_src _ _)
  have : Epi δ :=
    (hT.exact₁ hS 1).exact.epi_f (h₂.eq_of_tgt _ _)
  have hδ : IsIso δ := isIso_of_mono_of_epi δ
  let eδ := @asIso _ _ _ _ δ hδ
  let _ := unit_isQuasicoherent Z
  let e := (pushforwardCohomology j p (unit Z) 1).symm ≪≫ eδ
  exact (e.toLinearEquiv.trans (M.upper (-(d : ℤ)))).finrank_eq.trans (upper_finrank k d)

end

end SchemeFoundations.PlaneGenusFromTwistSequence
