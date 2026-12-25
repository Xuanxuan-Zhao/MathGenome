import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finset.Max

namespace JointGeometry.GroebnerCones

open MvPolynomial

/-- The data of the cone (h K[U]) in the polynomial ring on `Fin n`. -/
structure Cone (K : Type*) [Field K] (n : ℕ) where
  base : MvPolynomial (Fin n) K
  freeVars : Finset (Fin n)
  base_ne_zero : base ≠ 0
  base_homogeneous : base.IsHomogeneous base.totalDegree

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

/-- Inclusion of the polynomial ring on the cone's free variables. -/
noncomputable def Cone.includeVariables (C : Cone K n) :
    MvPolynomial (↥C.freeVars) K →ₐ[K] MvPolynomial (Fin n) K :=
  rename Subtype.val

/-- The vector space of products of the base with a polynomial in the free variables. -/
noncomputable def Cone.submodule (C : Cone K n) : Submodule K (MvPolynomial (Fin n) K) :=
  LinearMap.range ((LinearMap.mulLeft K C.base).comp C.includeVariables.toLinearMap)

/-- The dimension parameter counts the free variables. -/
def Cone.dimension (C : Cone K n) : ℕ := C.freeVars.card

/-- The total degree of the homogeneous base polynomial. -/
def Cone.baseDegree (C : Cone K n) : ℕ := C.base.totalDegree

/-- The family gives a finite internal direct sum with sum `W`. -/
def IsConeDecomposition [Fintype ι] (cones : ι → Cone K n)
    (W : Submodule K (MvPolynomial (Fin n) K)) : Prop :=
  iSupIndep (fun j => (cones j).submodule) ∧ (⨆ j, (cones j).submodule) = W

/-- Positive-dimensional cones occur at or above the starting degree.
All intermediate degrees must have a cone of at least the given dimension. -/
def IsStandard (s : ℕ) (cones : ι → Cone K n) : Prop :=
  ∀ j, 0 < (cones j).dimension →
    s ≤ (cones j).baseDegree ∧
      ∀ u, s ≤ u → u ≤ (cones j).baseDegree →
        ∃ k, (cones k).baseDegree = u ∧ (cones j).dimension ≤ (cones k).dimension

/-- At most one positive-dimensional cone starts at each degree. -/
def IsExact (cones : ι → Cone K n) : Prop :=
  ∀ j k, 0 < (cones j).dimension → 0 < (cones k).dimension →
    (cones j).baseDegree = (cones k).baseDegree → j = k

/-- At each dimension threshold `i = 1, …, n + 1`, the endpoint is one past the
greatest eligible base degree, with the starting degree as the empty-case value. -/
noncomputable def endpoint [Fintype ι] (s : ℕ) (cones : ι → Cone K n) (i : ℕ) : ℕ := by
  classical
  let degrees := (Finset.univ.filter (fun j => i ≤ (cones j).dimension)).image
    (fun j => (cones j).baseDegree)
  exact if h : degrees.Nonempty then degrees.max' h + 1 else s

end JointGeometry.GroebnerCones

namespace JointGeometry.GroebnerCones.Spec

open MvPolynomial

def ConeType := (K : Type*) → [Field K] → ℕ → Type _
abbrev coneValue := Cone
def submoduleType := ∀ {K : Type*} [Field K] {n : ℕ},
  Cone K n → Submodule K (MvPolynomial (Fin n) K)
def dimensionType := ∀ {K : Type*} [Field K] {n : ℕ}, Cone K n → ℕ
def baseDegreeType := ∀ {K : Type*} [Field K] {n : ℕ}, Cone K n → ℕ
set_option linter.checkUnivs false in
def decompositionType := ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι],
  (ι → Cone K n) → Submodule K (MvPolynomial (Fin n) K) → Prop
set_option linter.checkUnivs false in
def standardType := ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*}, ℕ → (ι → Cone K n) → Prop
set_option linter.checkUnivs false in
def exactType := ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*}, (ι → Cone K n) → Prop
set_option linter.checkUnivs false in
def endpointType := ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι],
  ℕ → (ι → Cone K n) → ℕ → ℕ

def submoduleGraded : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} (C : Cone K n) {p : MvPolynomial (Fin n) K},
    p ∈ C.submodule → ∀ d, homogeneousComponent d p ∈ C.submodule

def endpointEmpty : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]
    (s : ℕ) (cones : ι → Cone K n) (i : ℕ),
    (∀ j, (cones j).dimension < i) → endpoint s cones i = s

def endpointAttained : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]
    (s : ℕ) (cones : ι → Cone K n) (i : ℕ),
    (∃ j, i ≤ (cones j).dimension) →
      ∃ k, i ≤ (cones k).dimension ∧ endpoint s cones i = (cones k).baseDegree + 1 ∧
        ∀ j, i ≤ (cones j).dimension → (cones j).baseDegree ≤ (cones k).baseDegree

def endpointLast : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]
    (s : ℕ) (cones : ι → Cone K n), endpoint s cones (n + 1) = s

end JointGeometry.GroebnerCones.Spec
