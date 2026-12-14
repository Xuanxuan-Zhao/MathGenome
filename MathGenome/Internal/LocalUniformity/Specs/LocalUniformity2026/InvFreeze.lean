import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPoly
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids

open scoped BigOperators

namespace LocalUniformity.InvFreezeSpec

noncomputable section

universe u v

abbrev ZPoint (r : ℕ) := Fin r → ℤ

def toReal {r : ℕ} (x : ZPoint r) : Fin r → ℝ := fun i => x i

def residue {r : ℕ} (q : ℕ) (x : ZPoint r) : Fin r → ZMod q :=
  fun i => (x i : ZMod q)

def boxPoint {r n : ℕ} (i : Fin r → Fin n) : ZPoint r := fun j => (i j).val + 1

def progressionPoint {r l : ℕ} (a : ZPoint r) (q : ℕ) (i : Fin r → Fin l) :
    ZPoint r := fun j => a j + (q : ℤ) * (i j).val

def boxAverage {r : ℕ} (n : ℕ) (f : (Fin r → Fin n) → ℂ) : ℂ :=
  finiteAverage Finset.univ f

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}

def BoundedRepresentatives (B : AdaptedIntegralBasis M d) (A : ℝ) (C r : ℕ)
    (g : ZPoint r → N.G) (q : ℕ) (a : (Fin r → ZMod q) → N.G) : Prop :=
  0 < q ∧ (q : ℝ) ≤ InvSizeSpec.Q A C ∧
  (∀ n, (QuotientGroup.mk (g n) : M.Quotient) = QuotientGroup.mk (a (residue q n))) ∧
  (∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ InvSizeSpec.Q A C ∧
    ∀ b, ChartSpec.logCoords B.basis (a b) ∈ GridsSpec.DenominatorGrid d D) ∧
  ∀ b, ‖ChartSpec.logCoords B.basis (a b)‖ ≤ InvSizeSpec.Q A C

/-- Global periodicity, including at negative integer arguments, with one
denominator for the logarithms of all the reduced representatives. -/
def periodStatement : Prop :=
  ∀ s k r C₀ : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ)
    (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d) (A : ℝ)
    (γ : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r),
    N.lowerCentral (s + 1) = ⊥ → 2 ≤ A →
    InvSizeSpec.ControlledCount A C₀ d →
    B.structureConstantsHeightAtMost (InvSizeSpec.Q A C₀) →
    InvPolySpec.RationalPolynomial B A C₀ γ →
    ∃ (q : ℕ) (a : (Fin r → ZMod q) → N.G),
      BoundedRepresentatives B A C r (fun n => γ.eval (toReal n)) q a

/-- Smooth left factors can be frozen on a small box uniformly in the
right-hand group argument. The bounded logarithm applies throughout the box. -/
def smoothVariationStatement : Prop :=
  ∀ s k r C₀ : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d n : ℕ)
    (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d) (A : ℝ)
    (ε : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r),
    N.lowerCentral (s + 1) = ⊥ → 2 ≤ A →
    InvSizeSpec.ControlledCount A C₀ d →
    B.structureConstantsHeightAtMost (InvSizeSpec.Q A C₀) →
    InvPolySpec.SmoothAtScale B A C₀ n ε →
    ∀ x y : Fin r → ℝ, ‖x‖ ≤ (n : ℝ) → ‖y‖ ≤ (n : ℝ) →
      ‖ChartSpec.logCoords B.basis (ε.eval x)‖ ≤ InvSizeSpec.Q A C ∧
      ∀ z : N.G, B.quotientDistance (QuotientGroup.mk (ε.eval x * z))
          (QuotientGroup.mk (ε.eval y * z)) ≤
        InvSizeSpec.Q A C * (‖x - y‖ / (n : ℝ))

/-- The extracted progression has one step and one length in all directions.
The frozen factor is sampled on the progression. -/
def freezeStatement : Prop :=
  ∀ s k r C₀ : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d n : ℕ)
    (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d) (A : ℝ)
    (H : Subgroup N.G) (ε w γ : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r)
    (F : M.Quotient → ℂ),
    N.lowerCentral (s + 1) = ⊥ → 2 ≤ A →
    InvSizeSpec.ControlledCount A C₀ d →
    B.structureConstantsHeightAtMost (InvSizeSpec.Q A C₀) →
    B.subgroupHeightAtMost H (InvSizeSpec.Q A C₀) →
    (∀ x, w.eval x ∈ H) →
    InvPolySpec.SmoothAtScale B A C₀ n ε → InvPolySpec.RationalPolynomial B A C₀ γ →
    B.LipschitzObservable F → B.lipschitzNorm F ≤ InvSizeSpec.Q A C₀ →
    InvSizeSpec.LongEnough A C n →
    InvSizeSpec.LargeMean A C₀ (boxAverage (r := r) n fun i =>
      let x := toReal (boxPoint i)
      F (QuotientGroup.mk (ε.eval x * w.eval x * γ.eval x))) →
    ∃ (q l : ℕ) (a : (Fin r → ZMod q) → N.G) (b : ZPoint r),
      BoundedRepresentatives B A C r (fun j => γ.eval (toReal j)) q a ∧
      0 < l ∧ (n : ℝ) / InvSizeSpec.Q A C ≤ (l : ℝ) ∧
      (∀ i : Fin r → Fin l, ∀ j, 1 ≤ progressionPoint b q i j ∧
        progressionPoint b q i j ≤ (n : ℤ)) ∧
      let ε₀ := ε.eval (toReal b)
      ‖ChartSpec.logCoords B.basis ε₀‖ ≤ InvSizeSpec.Q A C ∧
      InvSizeSpec.LargeMean A C (boxAverage (r := r) l fun i =>
        F (QuotientGroup.mk
          (ε₀ * w.eval (toReal (progressionPoint b q i)) * a (residue q b))))

/-- A realization of the middle group with the actual twisted lattice, the
intersection filtration, and the pullback of the frozen observable. -/
def restrictedTestStatement : Prop :=
  ∀ s k C₀ : ℕ, ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ)
    (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d) (A : ℝ)
    (H : Subgroup N.G) (ε₀ a : N.G) (F : M.Quotient → ℂ),
    N.lowerCentral (s + 1) = ⊥ → 2 ≤ A →
    InvSizeSpec.ControlledCount A C₀ d →
    B.structureConstantsHeightAtMost (InvSizeSpec.Q A C₀) →
    B.subgroupHeightAtMost H (InvSizeSpec.Q A C₀) →
    ‖ChartSpec.logCoords B.basis ε₀‖ ≤ InvSizeSpec.Q A C₀ →
    ‖ChartSpec.logCoords B.basis a‖ ≤ InvSizeSpec.Q A C₀ →
    (∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ InvSizeSpec.Q A C₀ ∧
      ChartSpec.logCoords B.basis a ∈ GridsSpec.DenominatorGrid d D) →
    B.LipschitzObservable F → B.lipschitzNorm F ≤ InvSizeSpec.Q A C₀ →
    ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k) (e : ℕ)
      (E : AdaptedIntegralBasis Y e) (f : P.G ≃* H)
      (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (F₀ : Y.Quotient → ℂ),
      e ≤ d ∧ P.lowerCentral (s + 1) = ⊥ ∧ Continuous f ∧ Continuous f.symm ∧
      Function.Injective J ∧
      (∀ Z, (f (P.exp Z) : N.G) = N.exp (J Z)) ∧
      (∀ y, y ∈ Y.lattice ↔ a⁻¹ * (f y : N.G) * a ∈ M.lattice) ∧
      (∀ i, (Y.layer i).map f.toMonoidHom = (M.layer i).subgroupOf H) ∧
      E.structureConstantsHeightAtMost (InvSizeSpec.Q A C) ∧
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (E.basis i)) j) (InvSizeSpec.Q A C)) ∧
      E.LipschitzObservable F₀ ∧ E.lipschitzNorm F₀ ≤ InvSizeSpec.Q A C ∧
      (∀ y, F₀ (QuotientGroup.mk y) = F (QuotientGroup.mk (ε₀ * (f y : N.G) * a))) ∧
      ∀ (T : Submodule ℝ N.Algebra) (η : T →ₗ[ℝ] ℝ),
        InvPolySpec.HasVerticalFrequency M η F →
        (∃ (t : ℕ) (c : Module.Basis (Fin t) ℝ T),
          (∀ i j, RationalEntryHeightAtMost
            (B.basis.repr (c i : N.Algebra) j) (InvSizeSpec.Q A C₀)) ∧
          ∀ i, |η (c i)| ≤ InvSizeSpec.Q A C₀) →
        let S := T.comap J.toLinearMap
        let ξ : S →ₗ[ℝ] ℝ := η.comp (J.toLinearMap.restrict (p := S) (q := T) (fun _ h => h))
        InvPolySpec.HasVerticalFrequency Y ξ F₀ ∧
        ∃ (m : ℕ) (b : Module.Basis (Fin m) ℝ S),
          (∀ i j, RationalEntryHeightAtMost
            (E.basis.repr (b i : P.Algebra) j) (InvSizeSpec.Q A C)) ∧
          (∀ i, ∃ z : ℤ, ξ (b i) = (z : ℝ) ∧ |(z : ℝ)| ≤ InvSizeSpec.Q A C) ∧
          Set.range (fun z : Fin m → ℤ =>
            P.exp (b.equivFun.symm (fun i => (z i : ℝ)) : S)) =
            {y : P.G | y ∈ Y.lattice ∧ P.log y ∈ S}

end

end LocalUniformity.InvFreezeSpec
