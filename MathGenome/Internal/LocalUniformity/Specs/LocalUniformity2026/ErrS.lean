import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvFreeze

namespace LocalUniformity.ErrSSpec

open InvSizeSpec InvPolySpec InvRankDataSpec.Filtration

noncomputable section

universe u v

variable {G : NilpotentLieGroup.{u,v}} {t d : ℕ}

/-- A linear section of the positive-weight coefficient quotients. -/
structure CoefficientLifts (F : FilteredLieGroup G t) where
  lift : ∀ i : Fin t, CoefficientSpace F i.succ →ₗ[ℝ] lieLayerSpace F i.succ
  mem_layer : ∀ (i : Fin t) (z : CoefficientSpace F i.succ),
    (lift i z : G.Algebra) ∈ F.lieLayer i.succ
  rightInverse : ∀ (i : Fin t) (z : CoefficientSpace F i.succ),
    coefficientProjection F i.succ (lift i z) = z

/-- Exponentiate the sum of the lifted positive-weight monomials. -/
def liftedPolynomial {F : FilteredLieGroup G t} (S : CoefficientLifts F)
    (b : ∀ i : Fin t, CoefficientSpace F i.succ) :
    F.AdaptedPolynomial where
  coefficient := Fin.cases 0 (fun i => (S.lift i (b i) : G.Algebra))
  mem_layer := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change G.exp 0 ∈ F.layer 0
      rw [F.layer_zero]
      trivial
    · change (S.lift j (b j) : G.Algebra) ∈ F.lieLayer j.succ
      exact S.mem_layer j (b j)

/-- Coefficients of the exact remainder, obtained using the two lifted factors. -/
def removeCoefficientsStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (t : ℕ) (F : FilteredLieGroup G t)
    (S : CoefficientLifts F) (g : F.AdaptedPolynomial)
    (r e z : ∀ i : Fin t, CoefficientSpace F i.succ),
    g.eval 0 = 1 →
    (∀ i : Fin t, projectedCoefficient g i.succ = r i + e i + z i) →
    ∃ w : F.AdaptedPolynomial,
      (∀ n : ℝ, w.eval n =
        ((liftedPolynomial S e).eval n)⁻¹ * g.eval n * ((liftedPolynomial S r).eval n)⁻¹) ∧
      w.eval 0 = 1 ∧ ∀ i : Fin t, projectedCoefficient w i.succ = z i

/-- The linear Fourier mode left after removing the two outside factors. -/
def linearMode (N q : ℕ) (j k : ℤ) (n : ℤ) : ℂ :=
  additivePhase (((j : ℝ) / (4 * N) + (k : ℝ) / q) * n)

def linearModeFourStatement : Prop :=
  ∀ (N q : ℕ) (j k n x : ℤ),
    linearMode N q j k n * linearMode N q j k (n+x) *
      conjugate (linearMode N q j k n * linearMode N q j k (n+x)) = 1

/-- Equip the same filtered group with a new rational lattice. -/
def replaceLattice (M : FilteredNilmanifold G t) (Λ : Subgroup G.G)
    (hΛ : IsLattice Λ) (hRational : ∀ i, IsLattice (Λ.subgroupOf (M.layer i))) :
    FilteredNilmanifold G t :=
  { M with lattice := Λ, isLattice := hΛ, rational := hRational }

/-- Input coefficient bounds in the original integral basis. The error bound
is on the lift of the quotient error. The fixed rational lift has a
common controlled denominator and bounded coefficients. -/
def removeErrorsStatement : Prop :=
  ∀ t l C : ℕ, ∃ D : ℕ,
    ∀ (G : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold G t) (d N : ℕ)
      (B : AdaptedIntegralBasis M d) (A : ℝ) (f : IntegerSequence)
      (H : Finset ℕ) (φ : InvRankDataSpec.ShiftTest.{u,v} t)
      (g : ℕ → M.AdaptedPolynomial) (F : ℕ → M.Quotient → ℂ)
      (η : InvRankDataSpec.lastBracketSpace M l →ₗ[ℝ] ℝ)
      (S : CoefficientLifts M.toFilteredLieGroup)
      (r : ∀ i : Fin t, CoefficientSpace M.toFilteredLieGroup i.succ)
      (e z : ℕ → ∀ i : Fin t, CoefficientSpace M.toFilteredLieGroup i.succ),
      0 < t → 0 < l → 2 ≤ A →
      InvRankDataSpec.OneBoundedOnSegment N f →
      H ⊆ initialSegment N → Dense A C H.card N →
      φ.IsControlled A C → InvRankDataSpec.HasFourShiftProperty A C H φ →
      InvRankDataSpec.RankAtMost M l →
      ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      (∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ Q A C ∧
        ∀ (i : Fin t) (j : Fin d), ∃ a : ℤ,
          (b : ℝ) * B.basis.repr (S.lift i (r i) : G.Algebra) j = (a : ℝ) ∧
          |B.basis.repr (S.lift i (r i) : G.Algebra) j| ≤ Q A C) →
      (∀ h ∈ H, (g h).eval M 0 = 1 ∧
        (∀ i : Fin t, projectedCoefficient (g h) i.succ = r i + e h i + z h i) ∧
        (∀ (i : Fin t) (j : Fin d),
          |B.basis.repr (S.lift i (e h i) : G.Algebra) j| ≤ Q A C / (N : ℝ) ^ (i.succ : ℕ)) ∧
        B.LipschitzObservable (F h) ∧ B.lipschitzNorm (F h) ≤ Q A C ∧
        HasVerticalFrequency M η (F h) ∧
        LargeMean A C (finiteAverage (initialSegment N) fun n =>
          InvRankDataSpec.derivative N f h n * φ.eval h n *
            F h (QuotientGroup.mk ((g h).eval M n)))) →
      ∃ (H' : Finset ℕ) (q : ℕ) (j k : ℤ) (a₀ : ZMod q) (r₀ : G.G) (τ : ℝ)
        (L : IsLattice (M.lattice.map (MulAut.conj r₀).toMonoidHom))
        (R : ∀ i, IsLattice ((M.lattice.map (MulAut.conj r₀).toMonoidHom).subgroupOf (M.layer i))),
        let M' := replaceLattice M _ L R
        ∃ (B' : AdaptedIntegralBasis M' d) (w : ℕ → M.AdaptedPolynomial)
          (F' : ℕ → M'.Quotient → ℂ),
        H' ⊆ H ∧ Dense A D H'.card N ∧ 0 < q ∧ (q : ℝ) ≤ Q A D ∧
        |(j : ℝ)| ≤ Q A D ∧ |(k : ℝ)| ≤ Q A D ∧
        0 ≤ τ ∧ τ ≤ N ∧
        B'.structureConstantsHeightAtMost (Q A D) ∧
        ‖ChartSpec.logCoords B.basis r₀‖ ≤ Q A D ∧
        (∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ Q A D ∧
          ChartSpec.logCoords B.basis r₀ ∈ GridsSpec.DenominatorGrid d b) ∧
          (∀ n : ℕ, (n : ZMod q) = a₀ →
            (QuotientGroup.mk ((liftedPolynomial S r).eval n) : M.Quotient) =
              QuotientGroup.mk r₀) ∧
          ∀ h ∈ H',
            (∀ n : ℝ, (w h).eval M n =
              ((liftedPolynomial S (e h)).eval n)⁻¹ * (g h).eval M n *
                ((liftedPolynomial S r).eval n)⁻¹) ∧
            (w h).eval M 0 = 1 ∧
            (∀ i : Fin t, projectedCoefficient (w h) i.succ = z h i) ∧
            ‖ChartSpec.logCoords B.basis ((liftedPolynomial S (e h)).eval τ)‖ ≤ Q A D ∧
            (∀ y : G.G, F' h (QuotientGroup.mk y) =
              F h (QuotientGroup.mk ((liftedPolynomial S (e h)).eval τ * y * r₀))) ∧
            HasVerticalFrequency M' η (F' h) ∧
            B'.LipschitzObservable (F' h) ∧ B'.lipschitzNorm (F' h) ≤ Q A D ∧
            LargeMean A D (finiteAverage (initialSegment N) fun n =>
              InvRankDataSpec.derivative N f h n * φ.eval h n * linearMode N q j k n *
                F' h (QuotientGroup.mk ((w h).eval M n)))

end

end LocalUniformity.ErrSSpec
