import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMixedData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Polar
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvVertical

open scoped BigOperators

namespace LocalUniformity.InvObstructionSpec

open InvMixedDataSpec InvMultidegreeDataSpec InvPolarizeSpec InvSizeSpec PolarSpec GradedSpec

noncomputable section

universe a b

/-- The cube order is one less than the base degree. There is no base
coordinate when the difference is empty. -/
def freeDim (j : ℕ) : ℕ := if j = 0 then 2 else j + 3

def yIndex (j : ℕ) : Fin (freeDim j) := ⟨0, by unfold freeDim; split <;> omega⟩

def y'Index (j : ℕ) : Fin (freeDim j) := ⟨1, by unfold freeDim; split <;> omega⟩

def base {R : Type*} [Zero R] {j : ℕ} (x : Fin (freeDim j) → R) : R :=
  if h : j = 0 then 0 else x ⟨2, by simp [freeDim, h]⟩

def direction (j : ℕ) (i : Fin j) : Fin (freeDim j) :=
  ⟨i.val + 3, by have := i.isLt; unfold freeDim; split <;> omega⟩

def mixedDomain (j N : ℕ) : Finset (Fin (freeDim j) → ℤ) := by
  classical
  exact if j = 0 then
    Fintype.piFinset (fun _ => Finset.Icc 1 (N : ℤ))
  else
    (Fintype.piFinset (fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
      (fun x => ∀ ω : CubeVertex j,
        CubeSpec.position (base x) (fun i => x (direction j i)) ω ∈
          (ShortInterval.mk 0 (N : ℝ)).integers)

def mixedValue (j : ℕ) (φ : ℤ → ℤ → ℂ) (h z y₀ y₀' : ℤ)
    (x : Fin (freeDim j) → ℤ) : ℂ :=
  mixedCubeProduct (mixedDifference φ h z y₀ y₀' (x (yIndex j)) (x (y'Index j)))
    (base x) (fun i => x (direction j i))

def integerBox {r : ℕ} (v : Fin r → ℤ) (m : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun i => Finset.Ico (v i) (v i + (m : ℤ)))

/-- Interior subbox selection for the integer domain of the mixed mean.
The factor `Q A c` bounds both the integrand and the reciprocal input mean. -/
def interiorBoxStatement : Prop :=
  ∀ j c : ℕ, ∃ C D : ℕ, ∀ (A : ℝ) (N : ℕ)
    (f : (Fin (freeDim j) → ℤ) → ℂ),
    2 ≤ A → LongEnough A D N →
    (∀ x ∈ mixedDomain j N, ‖f x‖ ≤ Q A c) →
    LargeMean A c (finiteAverage (mixedDomain j N) f) →
    ∃ (v : Fin (freeDim j) → ℤ) (m : ℕ),
      (N : ℝ) / Q A C ≤ m ∧ (∀ i, |v i| ≤ (N : ℤ)) ∧
      integerBox v m ⊆ mixedDomain j N ∧ LargeMean A C (finiteAverage (integerBox v m) f)

def coordForm {r : ℕ} (i : Fin r) : AffineForm r :=
  ⟨fun k => if k = i then 1 else 0, 0⟩

/-- First and second slots are swapped in the second copy, and the
direction arguments are shared. -/
def polarizedForms (j : ℕ) (swap : Bool) : Fin (j + 1 + 1) → AffineForm (freeDim j) :=
  Fin.cons (coordForm (if swap then y'Index j else yIndex j))
    (Fin.cons (coordForm (if swap then yIndex j else y'Index j))
      (fun i => coordForm (direction j i)))

def polarizedFactor (j : ℕ) (swap : Bool) : Factor (j + 1) (freeDim j) :=
  ⟨.polarized, false, polarizedForms j swap⟩

/-- The flags record the freezing of each of the first two variables
and selection of the conjugated term of the mixed phase. -/
abbrev ScalarIndex (j : ℕ) := CubeVertex j × Bool × Bool × Bool

def mixedFactor (j : ℕ) (h z y₀ y₀' : ℤ) (i : ScalarIndex j) :
    Factor (j + 1) (freeDim j) :=
  let (ω, freezeY, freezeY', swap) := i
  let Y := (coordForm (yIndex j)).slope
  let Y' := (coordForm (y'Index j)).slope
  let Z : Fin (freeDim j) → ℚ := fun k => base (fun l => if k = l then 1 else 0)
  let u : Fin (freeDim j) → ℚ := ∑ l ∈ ω, (coordForm (direction j l)).slope
  let a : AffineForm (freeDim j) :=
    if swap then
      ⟨if freezeY' then 0 else Y', (h : ℝ) + if freezeY' then (y₀' : ℝ) else 0⟩
    else ⟨if freezeY then 0 else Y, (h : ℝ) + if freezeY then (y₀ : ℝ) else 0⟩
  let n : AffineForm (freeDim j) :=
    ⟨Z + u - (if freezeY then 0 else Y) - (if freezeY' then 0 else Y'),
      (z : ℝ) - (if freezeY then (y₀ : ℝ) else 0) - (if freezeY' then (y₀' : ℝ) else 0)⟩
  ⟨.scalar, Bool.xor (Bool.xor freezeY freezeY') (Bool.xor swap (!decide (Even (j - ω.card)))),
    ![a, n]⟩

/-- Tensor equality in the frozen symmetrized coordinates. The multiplier
of each polarized factor is `s`, so the right hand side is the asserted
`s t!` times the difference of the two displayed simple tensors. -/
def mixedTensorStatement : Prop :=
  ∀ (j : ℕ) (h z y₀ y₀' : ℤ),
    (∑ i : ScalarIndex j, (mixedFactor j h z y₀ y₀' i).tensor) =
      ((j + 1).factorial : ℚ) • ((polarizedFactor j true).tensor - (polarizedFactor j false).tensor)

def polarizedObservable {N : NilpotentLieGroup.{a,b}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (i₁ i₂ : Fin t.factorial → Fin P.m)
    (x y : P.grid.space.Quotient) : ℂ :=
  (∏ i, P.χ x (i₁ i)) * conjugate (∏ i, P.χ y (i₂ i))

/-- Identification of the top-tag frequency as a real linear functional. -/
def topTagFrequency {N : NilpotentLieGroup.{a,b}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) : P.top →ₗ[ℝ] ℝ :=
  let tag : P.top →ₗ[ℝ] L.layer (inputTop t) :=
    { toFun := fun X => ⟨((P.grid.coordinates.symm X.val).val (fullTag t) : N.Algebra),
        by rw [← weight_full]; exact ((P.grid.coordinates.symm X.val).val (fullTag t)).property⟩
      map_add' := fun _ _ => Subtype.ext (by simp)
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  η.comp tag

/-- The last layer of the three-factor product in componentwise coordinates
is `P.top × P.top × {0}`. The third observable is held fixed under its action. -/
def productFrequencyStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (i₁ i₂ : Fin t.factorial → Fin P.m)
    (Z W : P.top) (x y : P.grid.space.Quotient) (lower : ℂ),
    polarizedObservable P i₁ i₂ (P.grid.group.exp Z.val • x) (P.grid.group.exp W.val • y) * lower =
      additivePhase (topTagFrequency P Z - topTagFrequency P W) *
        (polarizedObservable P i₁ i₂ x y * lower)

/-- One ordinary product, with its actual quotient and top-layer projections. -/
structure ObstructionModel {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ}
    {cp : ℕ} (P : PolarizedTests φ η A cp) (C : ℕ) where
  lowerGroup : NilpotentLieGroup.{0,0}
  lowerSpace : FilteredNilmanifold lowerGroup (j + 1)
  lowerPolynomial : InvPolySpec.AdaptedPolynomial lowerSpace.toFilteredLieGroup (freeDim j)
  lowerObservable : lowerSpace.Quotient → ℂ
  group : NilpotentLieGroup.{0,0}
  space : FilteredNilmanifold group (j + 2)
  dim : ℕ
  basis : AdaptedIntegralBasis space dim
  coordinates : group.G ≃* P.grid.group.G × P.grid.group.G × lowerGroup.G
  lieCoordinates : group.Algebra ≃ₗ[ℝ] P.grid.group.Algebra × P.grid.group.Algebra × lowerGroup.Algebra
  bracket_coordinates : ∀ X Y : group.Algebra, lieCoordinates ⁅X, Y⁆ =
    (⁅(lieCoordinates X).1, (lieCoordinates Y).1⁆,
     ⁅(lieCoordinates X).2.1, (lieCoordinates Y).2.1⁆,
     ⁅(lieCoordinates X).2.2, (lieCoordinates Y).2.2⁆)
  continuous_coordinates : Continuous coordinates
  continuous_inverse : Continuous coordinates.symm
  exp_coordinates : ∀ X, coordinates (group.exp X) =
    (P.grid.group.exp (lieCoordinates X).1, P.grid.group.exp (lieCoordinates X).2.1,
      lowerGroup.exp (lieCoordinates X).2.2)
  lattice_coordinates : ∀ g, g ∈ space.lattice ↔
    (coordinates g).1 ∈ P.grid.space.lattice ∧ (coordinates g).2.1 ∈ P.grid.space.lattice ∧
      (coordinates g).2.2 ∈ lowerSpace.lattice
  layer_coordinates : ∀ i g, g ∈ space.layer i ↔
    (coordinates g).1 ∈ P.grid.space.layer i ∧ (coordinates g).2.1 ∈ P.grid.space.layer i ∧
      (coordinates g).2.2 ∈ lowerSpace.layer i
  project₁ : space.Quotient → P.grid.space.Quotient
  project₂ : space.Quotient → P.grid.space.Quotient
  projectLower : space.Quotient → lowerSpace.Quotient
  project₁_mk : ∀ g, project₁ (QuotientGroup.mk g) = QuotientGroup.mk (coordinates g).1
  project₂_mk : ∀ g, project₂ (QuotientGroup.mk g) = QuotientGroup.mk (coordinates g).2.1
  projectLower_mk : ∀ g, projectLower (QuotientGroup.mk g) = QuotientGroup.mk (coordinates g).2.2
  polynomial : InvPolySpec.AdaptedPolynomial space.toFilteredLieGroup (freeDim j)
  polynomial_coordinates : ∀ x, coordinates (polynomial.eval x) =
    (P.trajectory.eval (fun i => (polarizedForms j true i).eval x),
     P.trajectory.eval (fun i => (polarizedForms j false i).eval x), lowerPolynomial.eval x)
  top : Submodule ℝ group.Algebra
  top_eq : (top : Set group.Algebra) = space.lieLayer (j + 2)
  top_coordinates : ∀ X, X ∈ top ↔
    (lieCoordinates X).1 ∈ P.top ∧ (lieCoordinates X).2.1 ∈ P.top ∧ (lieCoordinates X).2.2 = 0
  lieProject₁ : top →ₗ[ℝ] P.top
  lieProject₂ : top →ₗ[ℝ] P.top
  lieProject₁_eq : ∀ X : top, (lieProject₁ X : P.grid.group.Algebra) = (lieCoordinates X.val).1
  lieProject₂_eq : ∀ X : top, (lieProject₂ X : P.grid.group.Algebra) = (lieCoordinates X.val).2.1
  topDim : ℕ
  topBasis : Module.Basis (Fin topDim) ℝ top
  topRational : InvPolySpec.IsRationalCentralSpace space top
  topBounds : InvVerticalSpec.CentralBasisBounds basis topBasis A C
  coord₁ : Fin (j + 1).factorial → Fin P.m
  coord₂ : Fin (j + 1).factorial → Fin P.m

namespace ObstructionModel

variable {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ}
    {cp C : ℕ} {P : PolarizedTests φ η A cp} (X : ObstructionModel P C)

/-- The selected coordinate product, including its lower-degree factor. -/
def observable (x : X.space.Quotient) : ℂ :=
  polarizedObservable P X.coord₁ X.coord₂ (X.project₁ x) (X.project₂ x) *
    X.lowerObservable (X.projectLower x)

/-- Each rescaled coordinate pair is an observable on the very same space. -/
def swapObservable (a b : Fin P.m₀) (x : X.space.Quotient) : ℂ :=
  P.χ₀ (X.project₁ x) a * conjugate (P.χ₀ (X.project₂ x) b)

def frequency : X.top →ₗ[ℝ] ℝ :=
  ((j + 1).factorial : ℝ) • (P.η₁.comp X.lieProject₁ - P.η₁.comp X.lieProject₂)

def swapFrequency : X.top →ₗ[ℝ] ℝ :=
  P.η₀.comp X.lieProject₁ - P.η₀.comp X.lieProject₂

end ObstructionModel

/-- The mixed mean at the supplied polarization yields one model for the
biased observable and for every swapped rescaled coordinate pair. -/
def obstructionStatement : Prop :=
  ∀ j k c cp ce : ℕ, ∃ C D : ℕ,
  ∀ {G : NilpotentLieGroup.{a,b}} {d : ℕ}
    (M : FilteredNilmanifold G k) (B : AdaptedIntegralBasis M d)
    (L : Filtration G (inputDegree (j + 1))) (A : ℝ) (N : ℕ) (φ : ScalarTest L M)
    (η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ) (P : PolarizedTests φ η A cp),
    2 ≤ A → LongEnough A D N → φ.IsControlled B A c →
    InverseCancellation P ce →
    HasLargeMixedMean (j + 1) (castScalarTest (inputDegree_eq_tupleDegreeSet (j + 1)) φ) A c N →
    ∃ (h z y₀ y₀' : ℤ) (v : Fin (freeDim j) → ℤ) (m : ℕ) (X : ObstructionModel P C),
      (if j = 0 then h = 0 ∧ y₀ ∈ Finset.Icc 1 (N : ℤ) ∧ y₀' ∈ Finset.Icc 1 (N : ℤ)
       else h ∈ Finset.Icc 1 (N : ℤ) ∧ y₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
         y₀' ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ∧
      |z| ≤ 3 * (N : ℤ) ∧
      LargeMean A c (finiteAverage (mixedDomain j N)
        (mixedValue j (fun h n => φ.eval ![(h : ℝ), (n : ℝ)]) h z y₀ y₀')) ∧
      (N : ℝ) / Q A C ≤ m ∧ (∀ i, |v i| ≤ (N : ℤ)) ∧ integerBox v m ⊆ mixedDomain j N ∧
      LargeMean A C (finiteAverage (integerBox v m)
        (mixedValue j (fun h n => φ.eval ![(h : ℝ), (n : ℝ)]) h z y₀ y₀')) ∧
      (∀ x : Fin (freeDim j) → ℤ,
        let x' := fun i => (x i : ℝ)
        X.lowerObservable (QuotientGroup.mk (X.lowerPolynomial.eval x')) =
          mixedValue j (fun h n => φ.eval ![(h : ℝ), (n : ℝ)]) h z y₀ y₀' x *
            conjugate (polarizedObservable P X.coord₁ X.coord₂
              (QuotientGroup.mk (P.trajectory.eval (fun i => (polarizedForms j true i).eval x')))
              (QuotientGroup.mk (P.trajectory.eval (fun i => (polarizedForms j false i).eval x'))))) ∧
      ControlledObservable X.basis A C X.observable ∧
      LargeMean A C (finiteAverage (integerBox v m) (fun x =>
        X.observable (QuotientGroup.mk (X.polynomial.eval (fun i => (x i : ℝ)))))) ∧
      InvPolySpec.HasVerticalFrequency X.space X.frequency X.observable ∧
      InvVerticalSpec.FrequencyHeight X.topBasis (Q A C) X.frequency ∧
      X.frequency = (((j + 2) * (j + 1).factorial : ℕ) : ℝ) • X.swapFrequency ∧
      InvVerticalSpec.FrequencyHeight X.topBasis (Q A C) X.swapFrequency ∧
      ∀ a b : Fin P.m₀, ControlledObservable X.basis A C (X.swapObservable a b) ∧
        InvPolySpec.HasVerticalFrequency X.space X.swapFrequency (X.swapObservable a b) ∧
        ∀ x, X.swapObservable a b (QuotientGroup.mk (X.polynomial.eval x)) =
          rescaledValue P (fun i => (polarizedForms j true i).eval x) a *
            conjugate (rescaledValue P (fun i => (polarizedForms j false i).eval x) b)

end
end LocalUniformity.InvObstructionSpec
