import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Coordinate charts and avoidance for GEO-01 SUR-A01. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry BigOperators TensorProduct

universe u v

namespace Specs.SchemeFoundations.SurfaceHyperplaneAvoidance

open RelativeProjectiveSpace (PolynomialPieces grading)
open RelativeProj (Gluing)
open ProjTwistingLine (TwistingData LocalDegreeOne standardOpen chartRatio twisting)
open MvPolynomial (C X)
open ProjectiveDehomogenization (Coordinates)
open Algebra

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Base (k : Type u) [Field k] := Spec (CommRingCat.of k)

abbrev baseOpen (k : Type u) [Field k] : (Base k).affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

/-- Substitute `a_j T` for the homogeneous coefficient coordinate `Y_j`. -/
def coefficientEvaluation {k : Type u} [Field k] {n : ℕ} (a : Fin (n + 1) → k) :
    grading k n →+*ᵍ MvPolynomial.homogeneousSubmodule Unit k :=
  ⟨MvPolynomial.eval₂Hom C (fun j ↦ C (a j) * X ()),
    fun {m p} hp ↦ by
      change (MvPolynomial.eval₂ C (fun j ↦ C (a j) * X ()) p).IsHomogeneous m
      simpa only [one_mul] using
        (show p.IsHomogeneous m from hp).eval₂ C _ (MvPolynomial.isHomogeneous_C _)
          (fun j ↦ MvPolynomial.isHomogeneous_C_mul_X (a j) ())⟩

/-- A point of the dual projective space represented by a nonzero coefficient vector. -/
def coefficientPoint {k : Type u} [Field k] {n : ℕ} (a : Fin (n + 1) → k) (ha : a ≠ 0) :
    ProjectiveSpectrum (grading k n) where
  asHomogeneousIdeal := (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule Unit k)).comap
    (coefficientEvaluation a)
  isPrime := (inferInstance : (⊥ : Ideal (MvPolynomial Unit k)).IsPrime).comap
    (coefficientEvaluation a)
  not_irrelevant_le := by
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    intro h
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem (grading k n) Nat.one_pos
      (MvPolynomial.isHomogeneous_X k j))
    change MvPolynomial.eval₂Hom C (fun l ↦ C (a l) * X ()) (X j) ∈
      (⊥ : Ideal (MvPolynomial Unit k)) at hm
    rw [MvPolynomial.eval₂Hom_X'] at hm
    exact (mul_ne_zero (fun hz ↦ hj (MvPolynomial.C_injective _ _ (hz.trans (map_zero C).symm)))
      (MvPolynomial.X_ne_zero (R := k) ())) (Ideal.mem_bot.mp hm)

variable {k : Type u} [Field k] {n : ℕ}

abbrev projectiveOver (P : PolynomialPieces (Base k) n) : Over (Base k) :=
  RelativeProj.relativeProj (Base k) P.algebra

/-- The degree-one element of the polynomial sheaf over the entire field base. -/
def linearForm (P : PolynomialPieces (Base k) n) (a : Fin (n + 1) → k) :
    LocalDegreeOne P.algebra (baseOpen k) :=
  ⟨∑ j, C ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a j)) * X j,
    Submodule.sum_mem _ (fun j _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ j)⟩

/-- The coordinate `X_j` in the degree-one part of the polynomial sheaf. -/
def coordinate (P : PolynomialPieces (Base k) n) (j : Fin (n + 1)) :
    LocalDegreeOne P.algebra (baseOpen k) :=
  ⟨X j, MvPolynomial.isHomogeneous_X _ j⟩

variable {P : PolynomialPieces (Base k) n}

/-- The chart of the ambient projective space carrying the P07 frame `X_j`. -/
abbrev ambientChart (G : RelativeProj.Gluing P.algebra (projectiveOver P))
    (j : Fin (n + 1)) : (projectiveOver P).left.Opens :=
  standardOpen G (baseOpen k) (coordinate P j)

/-- The pullback to an affine subopen of the ratio of the degree-one form by the frame. -/
def hyperplaneEquation (G : RelativeProj.Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left)
    (a : Fin (n + 1) → k) (j : Fin (n + 1))
    (U : Y.affineOpens) (h : U.1 ≤ i ⁻¹ᵁ ambientChart G j) : Γ(Y, U.1) :=
  i.appLE (ambientChart G j) U.1 h (chartRatio G (baseOpen k) (coordinate P j) (linearForm P a))


def BaseType : Type (u + 1) := ∀ (k : Type u) [Field k], Scheme.{u}

def baseOpenType : Type (u + 1) := ∀ (k : Type u) [Field k], (Base k).affineOpens

def coefficientEvaluationType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {n : ℕ}, (Fin (n + 1) → k) →
    (grading k n →+*ᵍ MvPolynomial.homogeneousSubmodule Unit k)

def coefficientPointType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {n : ℕ} (a : Fin (n + 1) → k),
    a ≠ 0 → ProjectiveSpectrum (grading k n)

def projectiveOverType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {n : ℕ}, PolynomialPieces (Base k) n → Over (Base k)

def coordinateType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {n : ℕ} (P : PolynomialPieces (Base k) n),
    Fin (n + 1) → LocalDegreeOne P.algebra (baseOpen k)

def linearFormType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {n : ℕ} (P : PolynomialPieces (Base k) n),
    (Fin (n + 1) → k) → LocalDegreeOne P.algebra (baseOpen k)

def ambientChartType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {n : ℕ} {P : PolynomialPieces (Base k) n},
    Gluing P.algebra (projectiveOver P) → Fin (n + 1) → (projectiveOver P).left.Opens

def hyperplaneEquationType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {n : ℕ} {P : PolynomialPieces (Base k) n}
    (G : Gluing P.algebra (projectiveOver P)) {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left)
    (a : Fin (n + 1) → k) (j : Fin (n + 1)) (U : Y.affineOpens),
    U.1 ≤ i ⁻¹ᵁ ambientChart G j → Γ(Y, U.1)

/-- Dehomogenization onto the ambient chart, followed by restriction to the
inverse image of that chart in the embedded scheme. -/
def chartPresentation
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) (j : Fin (n + 1)) :
    Coordinates Γ(Base k, ⊤) j →+* Γ(Y, i ⁻¹ᵁ ambientChart G j) := by
  let U := baseOpen k
  let R := Γ(Base k, ⊤)
  let 𝒜 := P.algebra.grading U.1
  let f : P.algebra.ring U.1 := X j
  let e : grading R n →+*ᵍ 𝒜 := ⟨RingHom.id _, fun h ↦ h⟩
  let b := Proj.awayToSection 𝒜 f
  let c := ((G.ι.app U).appIso (Proj.basicOpen 𝒜 f)).inv
  exact ((i.app (ambientChart G j)).hom.comp c.hom).comp
    (b.hom.comp ((HomogeneousLocalization.Away.map e (X j)).comp
      (ProjectiveDehomogenization.ratios R j).toRingHom))

/-- The coefficient algebra on an embedded affine chart. -/
@[instance_reducible] def chartAlgebra (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) (j : Fin (n + 1)) :
    Algebra k Γ(Y, i ⁻¹ᵁ ambientChart G j) :=
  ((chartPresentation G i j).comp (C.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra


/-- The ring of the inverse image of a coordinate chart, with its dehomogenized
coefficient algebra given by `chartAlgebra`. -/
abbrev ChartRing (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) (j : Fin (n + 1)) :=
  Γ(Y, i ⁻¹ᵁ ambientChart G j)

section BaseChange

variable {A B M ι : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Fintype ι] [DecidableEq ι]

/-- A linear map from a finite coordinate space after extension of scalars. -/
def coordinateBaseChange (L : (ι → A) →ₗ[A] M) :
    (ι → B) →ₗ[B] B ⊗[A] M :=
  (L.baseChange B).comp (TensorProduct.piScalarRight A B B ι).symm.toLinearMap


def chartPresentationType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {n : ℕ} {P : PolynomialPieces (Base k) n}
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) (j : Fin (n + 1)),
    Coordinates Γ(Base k, ⊤) j →+* ChartRing G i j

def chartAlgebraType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {n : ℕ} {P : PolynomialPieces (Base k) n}
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) (j : Fin (n + 1)),
    Algebra k (ChartRing G i j)

def coordinateBaseChangeType : Type (u + 1) :=
  ∀ {A B M ι : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Fintype ι] [DecidableEq ι],
    ((ι → A) →ₗ[A] M) → (ι → B) →ₗ[B] B ⊗[A] M

def coordinateBaseChange_algebraMapType : Prop :=
  ∀ {A B M ι : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Fintype ι] [DecidableEq ι]
    (L : (ι → A) →ₗ[A] M) (x : ι → A),
    coordinateBaseChange (B := B) L (fun j ↦ algebraMap A B (x j)) =
      (1 : B) ⊗ₜ[A] L x

end BaseChange

/-- Avoid simultaneous vanishing of the value and differential on a finite
family of affine charts. -/
def existsOpenAvoidingAffineJetsType : Prop :=
  ∀ {k : Type u} [Field k] [PerfectField k] {n : ℕ} {T : Type v} [Fintype T],
    ∀ (R : T → Type u) [∀ t, CommRing (R t)] [∀ t, IsDomain (R t)]
    [∀ t, Algebra k (R t)] [∀ t, Algebra.FiniteType k (R t)]
    (f : ∀ t, ULift.{u} (Fin (n + 1)) → R t)
    (hf : ∀ t, Function.Surjective (MvPolynomial.aeval (R := k) (f t)))
    (j : T → Fin (n + 1)) (hj : ∀ t, f t (ULift.up (j t)) = 1)
    (hd : ∀ t, trdeg k (FractionRing (R t)) = (2 : Cardinal)),
    ∃ O : (Proj (grading k n)).Opens, Nonempty O ∧
      ∀ (a : Fin (n + 1) → k) (ha : a ≠ 0), coefficientPoint a ha ∈ O →
        ∀ t (ψ : R t →ₐ[k] k),
          letI : Algebra (R t) k := ψ.toRingHom.toAlgebra
          coordinateBaseChange (B := k) (Fintype.linearCombination (R t)
            (fun l ↦ (f t l, KaehlerDifferential.D k (R t) (f t l)))) (a ∘ ULift.down) ≠ 0

/-- The standard coordinates cover and carry the specified canonical P07 frames. -/
def existsProjectiveTwistType : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    ∃ (h : Nonempty (PolynomialPieces (Base k) n)),
      let P := Classical.choice h
      ∃ (G : Gluing P.algebra (projectiveOver P)),
        ProjTwistingLine.gluingModel P.algebra = some G ∧
        Nonempty (TwistingData G (twisting (Base k) P.algebra)) ∧
        (⨆ j, ambientChart G j) = ⊤

/-- The inverse image of each coordinate chart is affine for a closed embedding. -/
def chart_isAffineOpenType : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {P : PolynomialPieces (Base k) n}
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) [IsClosedImmersion i]
    (j : Fin (n + 1)), IsAffineOpen (i ⁻¹ᵁ ambientChart G j)

def chartPresentation_surjectiveType : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {P : PolynomialPieces (Base k) n}
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left) [IsClosedImmersion i]
    (j : Fin (n + 1)), Function.Surjective (chartPresentation G i j)

/-- For an embedded integral surface, a single nonempty open of the dual
projective space gives nonzero local equations and nonzero residue
differentials at all their rational zeros on all nonempty coordinate charts. -/
def existsSurfaceAvoidanceOpenType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {P : PolynomialPieces (Base k) n}
    (G : Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ (projectiveOver P).left)
    [IsClosedImmersion i], topologicalKrullDim Y = (2 : WithBot ℕ∞) →
    ∃ O : (Proj (grading k n)).Opens, Nonempty O ∧
      (∀ j : Fin (n + 1), Nonempty (i ⁻¹ᵁ ambientChart G j) →
        let A := ChartRing G i j
        letI := chartAlgebra G i j
        Algebra.FiniteType k A ∧ ringKrullDim A = (2 : WithBot ℕ∞)) ∧
      ∀ (a : Fin (n + 1) → k) (ha : a ≠ 0), coefficientPoint a ha ∈ O →
        ∀ j : Fin (n + 1), Nonempty (i ⁻¹ᵁ ambientChart G j) →
          let A := ChartRing G i j
          letI := chartAlgebra G i j
          let s : A := i.appLE (ambientChart G j) _ le_rfl
            (chartRatio G (baseOpen k) (coordinate P j) (linearForm P a))
          s ≠ 0 ∧
            ∀ (ψ : A →ₐ[k] k), ψ s = 0 →
              letI : Algebra A k := ψ.toRingHom.toAlgebra
              (1 : k) ⊗ₜ[A] KaehlerDifferential.D k A s ≠ 0

end

end Specs.SchemeFoundations.SurfaceHyperplaneAvoidance
