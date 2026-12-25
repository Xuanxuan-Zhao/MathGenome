import Mathlib.Algebra.DirectSum.Ring
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ComparisonPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressivePageIdentification

/-! The actual multiplicative pages in the comparison for GEO13-D01-A06. -/

noncomputable section

open CategoryTheory AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open scoped DirectSum TensorProduct

universe u

namespace JointGeometry.TransgressiveActualPages.Specs

open JointGeometry.ComparisonPages (Pages length)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (cup)
open JointGeometry.PathLayers.Specs (fiber)
open JointGeometry.PathSerre.Specs
open JointGeometry.FilteredPages.Specs (object FilteredPairing PagePairing)
open JointGeometry.TransgressiveBasis.Specs (Grade)
open JointGeometry.TransgressivePageIdentification.Specs (PageSuccessor)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
  {D : F03Specs.PageData F} {P : FilteredPairing F F F}

theorem length_nonneg (r : ℕ) : 0 ≤ length r := by unfold length; omega

section Graded

variable {R : Type} [CommRing R] {K : CochainComplex (ModuleCat.{u} R) ℤ}
  {G : Filtration K}

/-- The filtration and total-degree component on page `r+2`. -/
abbrev Component (D : F03Specs.PageData G) (r : ℕ) (i : ℤ × ℤ) : ModuleCat.{u} R :=
  object D (length r) i.1 i.2

abbrev Total (D : F03Specs.PageData G) (r : ℕ) :=
  ⨁ i : ℤ × ℤ, ↥(Component D r i)

/-- Canonical homogeneous inclusion in the actual direct sum. -/
abbrev includeGrade (D : F03Specs.PageData G) (r : ℕ) (i : ℤ × ℤ) :
    Component D r i →ₗ[R] Total D r :=
  DirectSum.lof R (ℤ × ℤ) (fun j => ↥(Component D r j)) i

theorem includeGrade_injective (D : F03Specs.PageData G) (r : ℕ) (i : ℤ × ℤ) :
    Function.Injective (includeGrade D r i) :=
  DirectSum.of_injective (β := fun j => ↥(Component D r j)) i

/-- A homogeneous bilinear family induces multiplication on the graded sum. -/
@[instance_reducible] def grading {A : (ℤ × ℤ) → ModuleCat.{u} R}
    (m : ∀ i j, A i →ₗ[R] A j →ₗ[R] A (i+j)) :
    DirectSum.GNonUnitalNonAssocSemiring (fun i => ↥(A i)) where
  mul {i j} x y := m i j x y
  mul_zero _ := map_zero _
  zero_mul _ := by rw [map_zero]; rfl
  mul_add _ _ _ := map_add _ _ _
  add_mul _ _ _ := by rw [map_add]; rfl

variable {D₀ : F03Specs.PageData G} {P₀ : FilteredPairing G G G}

/-- The actual homogeneous multiplication in filtration and total degree. -/
abbrev homogeneousMul (M : PagePairing P₀ D₀ D₀ D₀) (r : ℕ) (i j : ℤ × ℤ) :
    Component D₀ r i →ₗ[R] Component D₀ r j →ₗ[R] Component D₀ r (i+j) :=
  M.mul (length r) (length_nonneg r) i.1 i.2 j.1 j.2

def totalMul (M : PagePairing P₀ D₀ D₀ D₀) (r : ℕ) (a b : Total D₀ r) : Total D₀ r :=
  letI := grading (A := Component D₀ r) (homogeneousMul M r)
  a * b

/-- The shift of the differential is `(r+2,1)` in filtration and total degree. -/
abbrev homogeneousDifferential (D : F03Specs.PageData G) (r : ℕ) (i : ℤ × ℤ) :
    Component D r i →ₗ[R] Component D r (i + (length r, 1)) :=
  (D.differential (length r) (length_nonneg r) i.1 i.2).hom

def totalDifferential (D : F03Specs.PageData G) (r : ℕ) : Total D r →ₗ[R] Total D r :=
  DirectSum.toModule R (ℤ × ℤ) (Total D r) fun i =>
    (includeGrade D r (i + (length r, 1))).comp (homogeneousDifferential D r i)

end Graded

/-- The page-two coordinate map in filtration and total degrees. -/
abbrev secondPageTotal {M : PagePairing P D D D} (E : SecondPage D P M)
    (p q : ℕ) (x : Grade B.space p ⊗[F₂] Grade (fiber B) q) : Total D 0 :=
  includeGrade D 0 (p, ((p+q : ℕ) : ℤ)) (E.iso p q x)

/-- The additive comparison interface and its identifications with the actual
filtered cochain pages. -/
structure Adapter (D : F03Specs.PageData F) (C : PageCohomology.Data F D) where
  pages : Pages.{0,u} F₂
  component : ∀ r p q, pages.term r p q ≃ₗ[F₂] object D (length r) p (p+q)
  outgoing : ∀ r p q (a : pages.term r p q),
    HEq (component r (p+length r) (q+1-length r) (pages.outgoing r p q a))
      (D.differential (length r) (length_nonneg r) p (p+q) (component r p q a))
  successor : ∀ r p q (a : pages.term r p q) (b : pages.term (r+1) p q),
    let b' := (eqToHom (congrArg (fun t => object D t p (p+q))
      (show length (r+1) = length r + 1 by unfold length; omega))) (component (r+1) p q b)
    PageSuccessor C (length r) p (p+q) (length_nonneg r) (component r p q a) b' ↔
      ∃ z : pages.Cycles r p q, z.val = a ∧ pages.next r p q z = b
  originSuccessor : ∀ r, pages.term r 0 0 ≃ₗ[F₂] pages.term (r+1) 0 0
  origin_next : ∀ r (a : pages.term r 0 0),
    ∃ z : pages.Cycles r 0 0, z.val = a ∧ pages.next r 0 0 z = originSuccessor r a
  stable_zero : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) →
    ∃ s : ℕ, ∀ r : ℕ, s ≤ r → Subsingleton (pages.term r p q)
  stable_unit : ∃ s : ℕ, ∀ r : ℕ, s ≤ r →
    Nonempty (pages.term r 0 0 ≃ₗ[F₂] ULift.{u} F₂)

namespace Adapter

/-- The additive comparison grades embed in the same total algebra. -/
abbrev embed {C : PageCohomology.Data F D} (A : Adapter D C) (r : ℕ) (p q : ℤ) :
    A.pages.term r p q →ₗ[F₂] Total D r :=
  (includeGrade D r (p,p+q)).comp (A.component r p q).toLinearMap

theorem embed_injective {C : PageCohomology.Data F D} (A : Adapter D C) (r : ℕ) (p q : ℤ) :
    Function.Injective (A.embed r p q) :=
  (includeGrade_injective D r (p,p+q)).comp (A.component r p q).injective

end Adapter

/-- Algebra and transport laws for the actual total pages. -/
structure Laws (C : PageCohomology.Data F D) (M : PagePairing P D D D)
    (E : SecondPage D P M) : Prop where
  mul_homogeneous : ∀ (r : ℕ) (i j : ℤ × ℤ)
    (a : Component D r i) (b : Component D r j),
    totalMul M r (includeGrade D r i a) (includeGrade D r j b) =
      includeGrade D r (i+j) (homogeneousMul M r i j a b)
  differential_homogeneous : ∀ (r : ℕ) (i : ℤ × ℤ) (a : Component D r i),
    totalDifferential D r (includeGrade D r i a) =
      includeGrade D r (i + (length r,1))
        (homogeneousDifferential D r i a)
  mul_comm : ∀ r a b, totalMul M r a b = totalMul M r b a
  mul_assoc : ∀ r a b c, totalMul M r (totalMul M r a b) c = totalMul M r a (totalMul M r b c)
  add_mul : ∀ r a b c, totalMul M r (a+b) c = totalMul M r a c + totalMul M r b c
  mul_add : ∀ r a b c, totalMul M r a (b+c) = totalMul M r a b + totalMul M r a c
  leibniz : ∀ r a b, totalDifferential D r (totalMul M r a b) =
    totalMul M r (totalDifferential D r a) b + totalMul M r a (totalDifferential D r b)
  successor_closed : ∀ r p n (hr : 0 ≤ r) (a : object D r p n) (a' : object D (r+1) p n),
    PageSuccessor C r p n hr a a' → D.differential r hr p n a = 0
  successor_mul : ∀ r (hr : 1 ≤ r) p n s m
    (a : object D r p n) (a' : object D (r+1) p n)
    (b : object D r s m) (b' : object D (r+1) s m),
    PageSuccessor C r p n (by omega) a a' → PageSuccessor C r s m (by omega) b b' →
    PageSuccessor C r (p+s) (n+m) (by omega)
      (M.mul r (by omega) p n s m a b) (M.mul (r+1) (by omega) p n s m a' b')
  initial_mul : ∀ (p q s t : ℕ) (a : Grade B.space p) (b : Grade (fiber B) q)
      (c : Grade B.space s) (d : Grade (fiber B) t),
    totalMul M 0 (secondPageTotal E p q (a ⊗ₜ[F₂] b)) (secondPageTotal E s t (c ⊗ₜ[F₂] d)) =
      secondPageTotal E (p+s) (q+t)
        (cup F₂ B.space p s a c ⊗ₜ[F₂] cup F₂ (fiber B) q t b d)

structure Package (C : PageCohomology.Data F D) (M : PagePairing P D D D)
    (E : SecondPage D P M) where
  adapter : Adapter D C
  laws : Laws C M E

namespace Expected

def actualPages : Prop :=
  ∀ (B : BasedCW.{u}) {F : Filtration (pathCochains B)} (D : F03Specs.PageData F)
    (C : PageCohomology.Data F D) (P : FilteredPairing F F F)
    (M : PagePairing P D D D) (E : SecondPage D P M),
    FirstQuadrant D → SuccessiveProducts D C P M → PageAlgebra D P M → Abutment D →
    Nonempty (Package C M E)

end Expected
end JointGeometry.TransgressiveActualPages.Specs
