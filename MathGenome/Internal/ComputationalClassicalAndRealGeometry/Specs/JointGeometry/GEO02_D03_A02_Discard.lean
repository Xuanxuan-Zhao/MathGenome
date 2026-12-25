import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Accounting
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Cohomology
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.LocalCohomologyExactSequence

open CategoryTheory
open Specs.CommutativeAlgebraNotes.IdealTorsion
open Specs.CommutativeAlgebraNotes.LocalCohomologyExactSequence (boundary)

namespace Specs.JointGeometry.Discard

open Residual

universe u

noncomputable section

variable {K : Type u} [Field K] {n : ℕ}

/-- The support of the discarded intersection, viewed in the polynomial spectrum. -/
def supportIdeal (G : List (S K n)) (j : Fin G.length)
    (s : Finset (Ideal (B G j))) : Ideal (S K n) :=
  let π := Ideal.Quotient.mk (cutIdeal G j)
  (Module.annihilator (B G j) (C (π (t K n)) s)).comap π

def supportIdealType :=
  ∀ {K : Type u} [Field K] {n : ℕ} (G : List (S K n)) (j : Fin G.length),
    Finset (Ideal (B G j)) → Ideal (S K n)

/-- A closed subset of the residual spectrum is represented by an ideal in the
polynomial ring containing the residual ideal. Its height is taken in the residual ring. -/
def localCohomologyBound (G : List (S K n)) (i b : ℕ) : Prop :=
  ∀ (L : Ideal (S K n)), I G i ≤ L → t K n ∈ L.radical →
    ∀ q : ℕ, (q : ℕ∞) < (L.map (Ideal.Quotient.mk (I G i))).height →
      ∀ x : (localCohomology L (q : ℤ)).obj (ModuleCat.of (S K n) (A G i)),
        t K n ^ b • x = 0

def localCohomologyBoundType :=
  ∀ {K : Type u} [Field K] {n : ℕ}, List (S K n) → ℕ → ℕ → Prop

/-- The regular cut row, regarded as a row of polynomial-ring modules. -/
def cutComplex (G : List (S K n)) (j : Fin G.length) :
    ShortComplex (ModuleCat.{u} (S K n)) :=
  let π := Ideal.Quotient.mk (I G j.val)
  let f := LinearMap.mulLeft (S K n) (π (G.get j))
  let g := (Ideal.Quotient.factorₐ (S K n)
      (le_sup_left : I G j.val ≤ cutIdeal G j)).toLinearMap
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g (π (G.get j) * x) = 0
    change (Ideal.Quotient.factorₐ (S K n) (le_sup_left : I G j.val ≤ cutIdeal G j))
      (π (G.get j) * x) = 0
    rw [map_mul]
    have h : (Ideal.Quotient.mk (cutIdeal G j)) (G.get j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_right : Ideal.span {G.get j} ≤ cutIdeal G j) (Ideal.subset_span (Set.mem_singleton _)))
    change Ideal.Quotient.mk (cutIdeal G j) (G.get j) * _ = 0
    rw [h]
    exact zero_mul _)

def cutComplexType :=
  ∀ {K : Type u} [Field K] {n : ℕ} (G : List (S K n)), Fin G.length →
    ShortComplex (ModuleCat.{u} (S K n))

/-- The intersection of the isolated components is the supported-section
submodule for its own support. -/
def discardedSectionsType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, Admissible d V G → ∀ (j : Fin G.length)
    (s : Finset (Ideal (B G j))), IsDecomposition (cutIdeal G j) s →
    ∀ x : B G j, x ∈ C (Ideal.Quotient.mk (cutIdeal G j) (t K n)) s ↔
      x ∈ idealTorsion (supportIdeal G j s) (B G j)

def cutShortExactType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, Admissible d V G →
    ∀ j : Fin G.length, (cutComplex G j).ShortExact

/-- The connecting map embeds degree-zero cohomology of the cut into
degree-one cohomology of the preceding residual. -/
def discardedBoundaryInjectiveType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, Admissible d V G → ∀ (j : Fin G.length)
    (s : Finset (Ideal (B G j))), IsDecomposition (cutIdeal G j) s →
    ∃ h : (cutComplex G j).ShortExact,
      Function.Injective (boundary (supportIdeal G j s) h 0).hom

def discardedAnnihilatedType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, Admissible d V G → ∀ (j : Fin G.length)
    (s : Finset (Ideal (B G j))), IsDecomposition (cutIdeal G j) s →
    ∀ b : ℕ, localCohomologyBound G j.val b →
    let τ := Ideal.Quotient.mk (cutIdeal G j) (t K n)
    ∀ x ∈ C τ s, τ ^ b * x = 0

def residualIdealAnnihilatedType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, Admissible d V G → ∀ (j : Fin G.length), j.val < n →
    ∀ (s : Finset (Ideal (B G j))), IsDecomposition (cutIdeal G j) s →
    ∀ b : ℕ, localCohomologyBound G j.val b →
    let τ := Ideal.Quotient.mk (cutIdeal G j) (t K n)
    ∀ x ∈ P τ s, τ ^ (k (cutIdeal G j) s + b) * x = 0

def residualIdealAnnihilatedWithoutEmbeddedType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}, Admissible d V G → ∀ (j : Fin G.length), j.val < n →
    ∀ (s : Finset (Ideal (B G j))), IsDecomposition (cutIdeal G j) s →
    (∀ D ∈ s, IsIsolated s D) →
    let τ := Ideal.Quotient.mk (cutIdeal G j) (t K n)
    ∀ x ∈ P τ s, τ ^ k (cutIdeal G j) s * x = 0

end

end Specs.JointGeometry.Discard
