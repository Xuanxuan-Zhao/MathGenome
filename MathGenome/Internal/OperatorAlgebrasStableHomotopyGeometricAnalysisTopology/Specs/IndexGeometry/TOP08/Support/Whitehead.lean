import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.WhiteheadGroup
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.WhiteheadLemma
import Mathlib.Algebra.MonoidAlgebra.MapDomain

noncomputable section

namespace IndexGeometry.TOP08
open KTheoryFoundations
open scoped MonoidAlgebra

universe u v

/-- Additive Whitehead group. The first quotient is by stable elementary
matrices via KOne.equivElementaryQuotient_of, the second by signed monomials. -/
abbrev Wh (G : Type u) [Group G] := Additive (WhiteheadGroup G)

namespace Wh

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Class of a stable matrix in the additive quotient. -/
def ofStable (x : StableGL ℤ[G]) : Wh G :=
  Additive.ofMul (WhiteheadGroup.mk G (KOne.of x))

theorem map_signedClass (f : G →* H) (s : ℤˣ) (g : G) :
    KOne.map (MonoidAlgebra.mapDomainRingHom ℤ f) (WhiteheadGroup.signedClass G (s, g)) =
      WhiteheadGroup.signedClass H (s, f g) := by
  let φ := MonoidAlgebra.mapDomainRingHom ℤ f
  change KOne.map φ (KOne.of (StableGL.ofFinite 1
    (FiniteGL.unitDiagonal le_rfl (WhiteheadGroup.signedUnit G (s, g))))) =
    KOne.of (StableGL.ofFinite 1
    (FiniteGL.unitDiagonal le_rfl (WhiteheadGroup.signedUnit H (s, f g))))
  rw [KOne.map_ofFinite]
  apply congrArg KOne.of
  apply congrArg (StableGL.ofFinite 1)
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  change φ ((FiniteGL.unitDiagonal (n := 1) le_rfl
    (WhiteheadGroup.signedUnit G (s, g))).val 0 0) = _
  simp only [FiniteGL.unitDiagonal_val, Matrix.diagonal_apply_eq, Fin.val_zero,
    ite_true, WhiteheadGroup.signedUnit_val]
  exact MonoidAlgebra.mapDomain_single

/-- Apply the group-ring map entrywise and descend through both quotients. -/
def map (f : G →* H) : Wh G →+ Wh H :=
  (QuotientGroup.map (WhiteheadGroup.signedClasses G) (WhiteheadGroup.signedClasses H)
    (KOne.map (MonoidAlgebra.mapDomainRingHom ℤ f)) (by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨s, g⟩, rfl⟩
      apply Subgroup.mem_comap.mpr
      rw [map_signedClass]
      exact Subgroup.subset_closure ⟨(s, f g), rfl⟩)).toAdditive

end Wh

namespace WhiteheadSpec

abbrev GroupType := ∀ (G : Type u) [Group G], Type u
abbrev ClassType := ∀ {G : Type u} [Group G], StableGL ℤ[G] → Wh G
set_option linter.checkUnivs false in
abbrev MapType := ∀ {G : Type u} {H : Type v} [Group G] [Group H], (G →* H) → Wh G →+ Wh H

end WhiteheadSpec
end IndexGeometry.TOP08
