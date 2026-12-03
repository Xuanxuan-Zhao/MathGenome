import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-! The two assertions of SA01 in `paper.tex`. Over a commutative ring, the
scalar action of a right module is written on the left. -/

universe u v w

namespace KTheoryFoundations.Specs.LocalNakayama

/-- If the maximal ideal times a finite module is the whole module, the module is zero. -/
def eq_zeroType : Prop :=
  ∀ (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M],
    IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = ⊤ → Subsingleton M

/-- Every choice of lifts of a generating family over the residue field spans the module. -/
def generators_liftType : Prop :=
  ∀ (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M],
    let m := IsLocalRing.maximalIdeal R
    let mM := m • (⊤ : Submodule R M)
    ∀ (ι : Type w) (g : ι → M ⧸ mM) (x : ι → M),
      (∀ i, mM.mkQ (x i) = g i) →
      Submodule.span (R ⧸ m) (Set.range g) = ⊤ →
      Submodule.span R (Set.range x) = ⊤

end KTheoryFoundations.Specs.LocalNakayama
