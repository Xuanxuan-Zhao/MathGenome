import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveActualPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveComparisonModel

/-! The additive monomial comparison on the actual path-fibration pages. -/

noncomputable section

open AdvancedHomologicalAlgebra
open scoped TensorProduct

universe u

namespace JointGeometry.TransgressiveMonomialComparison.Specs

open JointGeometry.ComparisonPages (Comparison length)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.PathLayers.Specs (fiber)
open JointGeometry.PathSerre.Specs (pathCochains SecondPage)
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object)
open JointGeometry.TransgressiveBasis.Specs (Cohomology)
open JointGeometry.TransgressiveActualPages.Specs
open JointGeometry.TransgressivePageIdentification.Specs
open JointGeometry.TransgressiveComparisonModel.Koszul

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
  {C : PageCohomology.Data F D} {P : FilteredPairing F F F} {M : PagePairing P D D D}
  {E : SecondPage D P M}

/-- Actual representatives of one pair of transgressive generators. -/
structure GeneratorPages (C : PageCohomology.Data F D) (E : SecondPage D P M)
    (d : ℕ) (x : Cohomology (fiber B) d) (y : Cohomology B.space (d+1)) where
  fiberClass : ∀ r : ℤ, object D r 0 d
  baseClass : ∀ r : ℤ, object D r ((d+1 : ℕ) : ℤ) ((d+1 : ℕ) : ℤ)
  fiber_initial : HEq (fiberClass 2) (E.iso 0 d (cupUnit B.space ⊗ₜ[F₂] x))
  base_initial : baseClass 2 = E.iso (d+1) 0 (y ⊗ₜ[F₂] cupUnit (fiber B))
  fiber_next : ∀ r (hr : 2 ≤ r), r < ((d+1 : ℕ) : ℤ) →
    PageSuccessor C r 0 d (by omega) (fiberClass r) (fiberClass (r+1))
  base_next : ∀ r (hr : 2 ≤ r),
    PageSuccessor C r ((d+1 : ℕ) : ℤ) ((d+1 : ℕ) : ℤ) (by omega)
      (baseClass r) (baseClass (r+1))
  transgresses : ∀ r (hr : 0 ≤ r), r = ((d+1 : ℕ) : ℤ) →
    HEq (D.differential r hr 0 d (fiberClass r)) (baseClass r)

abbrev GeneratorPages.baseTotal {d : ℕ} {x : Cohomology (fiber B) d}
    {y : Cohomology B.space (d+1)} (g : GeneratorPages C E d x y) (r : ℕ) : Total D r :=
  includeGrade D r (((d+1 : ℕ) : ℤ), ((d+1 : ℕ) : ℤ)) (g.baseClass (length r))

abbrev GeneratorPages.fiberTotal {d : ℕ} {x : Cohomology (fiber B) d}
    {y : Cohomology B.space (d+1)} (g : GeneratorPages C E d x y) (r : ℕ) : Total D r :=
  includeGrade D r (0, (d : ℤ)) (g.fiberClass (length r))

/-- The canonical model fold, evaluated in the actual total page algebra. -/
def monomialTotal (L : Laws C M E) {ι : Type u} [DecidableEq ι]
    {d : ι → ℕ} {x : ∀ i, Cohomology (fiber B) (d i)}
    {y : ∀ i, Cohomology B.space (d i+1)}
    (g : ∀ i, GeneratorPages C E (d i) (x i) (y i))
    (o : ∀ t : ℤ, object D t 0 0) (r : ℕ) (m : ι →₀ ℕ) (s : Finset ι) : Total D r :=
  letI : Std.Commutative (totalMul M r) := ⟨L.mul_comm r⟩
  letI : Std.Associative (totalMul M r) := ⟨L.mul_assoc r⟩
  foldMonomial (totalMul M r) (fun i => (g i).baseTotal r) (fun i => (g i).fiberTotal r)
    (includeGrade D r (0,0) (o (length r))) m s

namespace Expected

def monomialComparison : Prop :=
  ∀ {ι : Type u} [DecidableEq ι] (d : ι → ℕ)
    {B : BasedCW.{u}} {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    {C : PageCohomology.Data F D} {P : FilteredPairing F F F} {M : PagePairing P D D D}
    {E : SecondPage D P M} (K : ModelData d) (A : Package C M E)
    (x : ∀ i, Cohomology (fiber B) (d i)) (y : ∀ i, Cohomology B.space (d i+1)),
    (∀ i, NormalizedTransgression C E (d i) (x i) (y i)) → PersistentOrigin C E →
    ∃ (g : ∀ i, GeneratorPages C E (d i) (x i) (y i))
      (o : ∀ t : ℤ, object D t 0 0) (f : Comparison K.pages A.adapter.pages),
      (∀ i, (g i).fiberTotal 0 =
        secondPageTotal E 0 (d i) (cupUnit B.space ⊗ₜ[F₂] x i)) ∧
      (∀ i, (g i).baseTotal 0 =
        secondPageTotal E (d i+1) 0 (y i ⊗ₜ[F₂] cupUnit (fiber B))) ∧
      o 2 = E.iso 0 0 (cupUnit B.space ⊗ₜ[F₂] cupUnit (fiber B)) ∧
      (∀ t (ht : 2 ≤ t), o t ≠ 0 ∧ PageSuccessor C t 0 0 (by omega) (o t) (o (t+1))) ∧
      (∀ r p q (a : ModelIndex d r p q),
        A.adapter.embed r p q (f.app r p q (K.basis r p q a)) =
          monomialTotal A.laws g o r a.1 a.2.val) ∧
      (∀ r, A.adapter.component r 0 0 (f.app r 0 0 (K.basis r 0 0 (emptyIndex d r))) =
        o (length r))

end Expected
end JointGeometry.TransgressiveMonomialComparison.Specs
