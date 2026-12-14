import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bracket
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import Mathlib.Algebra.Lie.Prod

open scoped BigOperators

namespace LocalUniformity.InvPairSpec

open InvPolySpec InvSizeSpec

noncomputable section

universe u v

abbrev Point (r : ℕ) := Fin r → ℤ

def realPoint {r : ℕ} (z : Point r) : Fin r → ℝ := fun i => z i

/-- The integer box with inclusive endpoints in each coordinate. -/
def box {r : ℕ} (l u : Point r) : Finset (Point r) :=
  Fintype.piFinset (fun i => Finset.Icc (l i) (u i))

def cube {r : ℕ} (a : Point r) (n : ℕ) : Finset (Point r) :=
  box (fun i => a i + 1) (fun i => a i + n)

def shifts (r n : ℕ) : Finset (Point r) := box (fun _ => -(n : ℤ)) (fun _ => n)

def overlap {r : ℕ} (n : ℕ) (h : Point r) : Finset (Point r) :=
  box (fun i => max 1 (1 - h i)) (fun i => min n ((n : ℤ) - h i))

def mean {r : ℕ} (S : Finset (Point r)) (f : Point r → ℂ) : ℂ :=
  (∑ x ∈ S, f x) / (S.card : ℂ)

def correlation {r : ℕ} (f : Point r → ℂ) (h x : Point r) : ℂ :=
  f (x + h) * star (f x)

/-- Differencing yields a dense set of shifts, a large overlap mean on each shift,
and an integer cube of a common side retaining a large mean. -/
def selectionStatement : Prop :=
  ∀ r C : ℕ, ∃ D L : ℕ, ∀ (A : ℝ) (n : ℕ), 2 ≤ A → LongEnough A L n →
    ∀ f : Point r → ℂ,
      (∀ x ∈ cube 0 n, ‖f x‖ ≤ Q A C) → LargeMean A C (mean (cube 0 n) f) →
      ∃ (H : Finset (Point r)) (m : ℕ), H ⊆ shifts r n ∧
        (n : ℝ) ^ r / Q A D ≤ (H.card : ℝ) ∧ 0 < m ∧
        (n : ℝ) / Q A D ≤ (m : ℝ) ∧
        ∀ h ∈ H, LargeMean A D (mean (overlap n h) (correlation f h)) ∧
          ∃ a : Point r, cube a m ⊆ overlap n h ∧
            (∀ i, 0 ≤ a i ∧ a i ≤ n) ∧ LargeMean A D (mean (cube a m) (correlation f h))

variable {N : NilpotentLieGroup.{u,v}} {k d r : ℕ}

def pairLayer (M : FilteredNilmanifold N k) (i : ℕ) : Set (N.Algebra × N.Algebra) :=
  {z | z.2 ∈ M.lieLayer (max 1 i) ∧ z.1 - z.2 ∈ M.lieLayer (max 1 i + 1)}

def productLattice (M : FilteredNilmanifold N k) : Subgroup (N.G × N.G) :=
  M.lattice.prod M.lattice

def centralKernel (N : NilpotentLieGroup.{u,v}) (s : ℕ)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) : Set (N.Algebra × N.Algebra) :=
  {z | ∃ Z₁ Z₂ : (N.lowerCentral s).toSubmodule,
    z = (Z₁.val, Z₂.val) ∧ η (Z₁ - Z₂) = 0}

def pairTrajectory {M : FilteredNilmanifold N k} (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (h : Point r) (a γ : N.G) (x : Fin r → ℝ) : N.G × N.G :=
  (a⁻¹ * p.eval (x + realPoint h) * γ⁻¹, p.eval x)

/-- Coordinates of the quotient by the second filtration term, in the order of the
initial segment of an adapted integral basis. -/
def firstLayerCoords {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    {j : ℕ} (hj : j ≤ d) (z : N.Algebra) : Fin j → ℝ :=
  fun i => B.basis.repr z (Fin.castLE hj i)

/-- The projected linear part evaluated at an integer shift. -/
def linearPartAt {M : FilteredNilmanifold N k}
    (p : AdaptedPolynomial M.toFilteredLieGroup r) (h : Point r) : N.Algebra :=
  ∑ β : MultiIndex r k, if totalDegree β.val = 1 then
    monomial β.val (realPoint h) • p.coefficient β else 0

def ControlledObservable {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (A : ℝ) (C : ℕ) (F : M.Quotient → ℂ) : Prop :=
  (∀ x, ‖F x‖ ≤ Q A C) ∧
    ∀ x y, ‖F x - F y‖ ≤ Q A C * B.quotientDistance x y

/-- Bounded frequency in ambient logarithmic coordinates, with integrality
specified separately by HasVerticalFrequency. -/
def ControlledFrequency {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    {T : Submodule ℝ N.Algebra} (A : ℝ) (C : ℕ) (η : T →ₗ[ℝ] ℝ) : Prop :=
  ∀ z : T, |η z| ≤ Q A C * ‖B.basis.equivFun z.val‖

/-- The simultaneous subgroup and quotient construction. The Lie maps and
group maps identify the exponential, the filtration, and both actual lattices. -/
def geometryStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ,
    ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v}) (d s : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
      2 ≤ A → ControlledCount A C d → 2 ≤ s →
      N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      ∀ (p : AdaptedPolynomial M.toFilteredLieGroup r)
        (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
        p.eval 0 = 1 →
        (∀ β, ‖B.basis.equivFun (p.coefficient β)‖ ≤ Q A C) →
        η ≠ 0 → ControlledFrequency B A C η → HasVerticalFrequency M η F →
        ControlledObservable B A C F →
      ∃ (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) (U : Subgroup (N.G × N.G))
        (P R : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold P k)
        (Y : FilteredNilmanifold R k) (e t : ℕ)
        (BX : AdaptedIntegralBasis X e) (BY : AdaptedIntegralBasis Y t)
        (f : P.G ≃* U) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
        (q : P.G →* R.G) (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
        (T : Submodule ℝ R.Algebra) (ξ : T →ₗ[ℝ] ℝ),
        (S : Set (N.Algebra × N.Algebra)) = pairLayer M 0 ∧
        Continuous f ∧ Continuous f.symm ∧ Continuous q ∧ Function.Surjective q ∧
        Function.Surjective L ∧
        P.lowerCentral (s + 1) = ⊥ ∧ R.lowerCentral (s + 1) = ⊥ ∧
        ControlledCount A D e ∧ ControlledCount A D t ∧
        BX.structureConstantsHeightAtMost (Q A D) ∧ BY.structureConstantsHeightAtMost (Q A D) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (l (BX.basis i)).val.1 j) (Q A D) ∧
          RationalEntryHeightAtMost (B.basis.repr (l (BX.basis i)).val.2 j) (Q A D)) ∧
        (∀ i j, RationalEntryHeightAtMost (BY.basis.repr (L (BX.basis i)) j) (Q A D)) ∧
        (∀ z, (f (P.exp z)).val = (N.exp (l z).val.1, N.exp (l z).val.2)) ∧
        (∀ z, q (P.exp z) = R.exp (L z)) ∧
        (∀ z, L z = 0 ↔ (l z).val ∈ centralKernel N s η) ∧
        X.lattice.map f.toMonoidHom = (productLattice M).subgroupOf U ∧
        Y.lattice = X.lattice.map q ∧ (∀ i, Y.layer i = (X.layer i).map q) ∧
        (∀ i z, z ∈ X.lieLayer i ↔ (l z).val ∈ pairLayer M i) ∧
        (T : Set R.Algebra) = {w | ∃ z : P.Algebra,
          (l z).val.1 ∈ (N.lowerCentral s).toSubmodule ∧
          (l z).val.2 ∈ (N.lowerCentral s).toSubmodule ∧ L z = w} ∧
        (∀ (z : P.Algebra) (Z₁ Z₂ : (N.lowerCentral s).toSubmodule) (hw : L z ∈ T),
          (l z).val = (Z₁.val, Z₂.val) → ξ ⟨L z, hw⟩ = η (Z₁ - Z₂)) ∧
        ControlledFrequency BY A D ξ ∧
        ∀ h : Point r,
          ∃ (a γ : N.G) (gₕ : AdaptedPolynomial X.toFilteredLieGroup r)
            (Fₕ : Y.Quotient → ℂ),
            a ∈ HaarBoxSpec.unitRegion (orderedExponential fun j => B.basis j) ∧
            γ ∈ M.lattice ∧ p.eval (realPoint h) = a * γ ∧
            ‖ChartSpec.logCoords B.basis a‖ ≤ Q A D ∧
            (∀ j (hj : j ≤ d), M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra) →
              ∀ i, firstLayerCoords B hj (N.log a) i =
                Int.fract (firstLayerCoords B hj (linearPartAt p h) i)) ∧
            gₕ.eval 0 = 1 ∧ (∀ x, (f (gₕ.eval x)).val = pairTrajectory p h a γ x) ∧
            IsAdapted Y.toFilteredLieGroup (fun x => q (gₕ.eval x)) ∧
            HasVerticalFrequency Y ξ Fₕ ∧ ControlledObservable BY A D Fₕ ∧
            ∀ z, Fₕ (QuotientGroup.mk (q z)) =
              F (QuotientGroup.mk (a * (f z).val.1)) * star (F (QuotientGroup.mk (f z).val.2))

/-- The affine substitution formula for ordinary coefficients. The binomial
coefficient kills all terms that fail coordinatewise domination. -/
def translatedCoefficients {E : Type u} [AddCommMonoid E] [Module ℝ E]
    (b : Point r) (c : MultiIndex r k → E) (β : MultiIndex r k) : E :=
  ∑ α : MultiIndex r k,
    (∏ i, (Nat.choose (α.val i) (β.val i) : ℝ) * (b i : ℝ) ^ (α.val i - β.val i)) • c α

/-- Undo translation of the coefficients in quotient coordinates. The same
horizontal space and its bracket annihilation condition can be used. -/
def transferStatement : Prop :=
  ∀ k r C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (n m d : ℕ), 2 ≤ A → 0 < m → m ≤ n →
    (n : ℝ) / Q A C ≤ (m : ℝ) →
    ∀ (b : Point r) (W : Submodule ℝ (Fin d → ℝ)) (c : MultiIndex r k → Fin d → ℝ),
      (∀ i, |(b i : ℝ)| ≤ n) →
      (∀ β, 0 < totalDegree β.val →
        RjInQuotient A C m (totalDegree β.val) W (translatedCoefficients b c β)) →
      ∀ β, 0 < totalDegree β.val → RjInQuotient A D n (totalDegree β.val) W (c β)

/-- Common rational data, selected from a controlled finite family, retain a dense
set of shifts. The data type can include equations and a basis of frequencies. -/
def commonChoicesStatement : Prop :=
  ∀ r C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (n : ℕ), 2 ≤ A → 0 < n →
    ∀ (H : Finset (Point r)) (t : ℕ) (f : Point r → Fin t),
      (t : ℝ) ≤ Q A C → (n : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
      ∃ a : Fin t, (n : ℝ) ^ r / Q A D ≤
        ((H.filter (fun h => f h = a)).card : ℝ)

end

end LocalUniformity.InvPairSpec
