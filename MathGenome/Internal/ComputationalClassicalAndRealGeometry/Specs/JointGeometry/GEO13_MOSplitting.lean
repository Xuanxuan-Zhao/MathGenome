import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PT
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FreeModule
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_WedgeMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace JointGeometry.MOSplitting.Specs

open EMSpaces.Specs (F₂)
open Spectra.Specs EM.Specs StableWedges.Specs WedgeMap.Specs
open StableExact.Specs (Cohomology)
open MOCoalgebra.Specs (StableModel Grade Total incl Restrictions ExteriorProducts BlockStages
  TensorDegree inclTensor comparison blockPullback)
open GradedModule (ConnectedAction Indecomposables quotientMap)
open P202Specs.AlexanderWhitney (Diagonal)
open _root_.Specs.JointGeometry.GEO13 (hilbertProduct steenrodParts)

/-- Generators indexed by the union of the degreewise bases of the
indecomposables, with finitely many generators in each degree. -/
abbrev Generator (r : ℕ → ℕ) := Σ d : ℕ, Fin (r d)

/-- The product assembly of the representing classes and its identification
with the wedge of the corresponding shifted Eilenberg–Mac Lane spectra. -/
def RealizesSplitting [Preadditive stableCategory.{0}] (W : StableModel)
    (S : ShiftModel.{0}) (r : ℕ → ℕ)
    (x : ∀ i : Generator r, Cohomology W.E (spectrum W.D) (i.1 : ℤ)) : Prop :=
  let e : Generator r → ℕ := Sigma.fst
  let T := summands W.D e
  let P := productSpectrum T
  FinitePerDegree e ∧ IsFreeBasis S W.D W.E e x ∧
    ∃ (C : Generator r → ConvenientSpectrum.{0}) (c : ∀ i, C i ⟶ T i)
      (h : convenientWedge C ⟶ P) (f : stableMap W.E P),
      (∀ i, CWReplacement.Specs.HasCWStructure (C i).obj) ∧
      (∀ i, convenientStableEquivalence (c i)) ∧
      (∀ i, convenientWedgeSummand C i ≫ h ≫ productProjection T i = c i) ∧
      (∀ i k, i ≠ k → ∀ n (z : (C i).obj.stage n),
        (convenientWedgeSummand C i ≫ h ≫ productProjection T k).hom.level n z =
          ((T k).obj.stage n).point) ∧
      convenientStableEquivalence h ∧ IsAssembly W.D W.E e x f ∧ IsIso f

/-- Realize the chosen lifts by maps to the corresponding shifts of the coefficient spectrum. -/
def RealizesLifts [Preadditive stableCategory.{0}] (W : StableModel) (S : ShiftModel.{0})
    (r : ℕ → ℕ) (lift : Generator r → Total W) : Prop :=
  ∃ x : ∀ i : Generator r, Cohomology W.E (spectrum W.D) (i.1 : ℤ),
    (∀ i : Generator r, incl W i.1 (x i) = lift i) ∧ RealizesSplitting W S r x ∧
    ∀ d : ℕ, Module.finrank F₂ (Bordism.N d) = r d

/-- The degreewise tensor decomposition of the free module and the graded
section used to lift its generators. -/
def GradedQuotientSplitting {A M : Type 1} [Ring A] [Bialgebra F₂ A]
    [AddCommGroup M] [Module F₂ M] [Module A M] [IsScalarTower F₂ A M]
    (Agrade : ℕ → Submodule F₂ A) (Mgrade : ℕ → Submodule F₂ M)
    (finish : (r : ℕ → ℕ) → (Generator r → M) → Prop) : Prop :=
  let Q := Indecomposables (M := M) Agrade
  let Qgrade (d : ℕ) := (Mgrade d).map (quotientMap (M := M) Agrade)
  ∃ (σ : Q →ₗ[F₂] M)
    (basis : ∀ d, Module.Basis (Fin (Module.finrank F₂ (Qgrade d))) F₂ (Qgrade d))
    (free : (A ⊗[F₂] Q) ≃ₗ[A] M),
    (∀ q : Q, quotientMap (M := M) Agrade (σ q) = q) ∧
    (∀ d (q : Qgrade d), σ q.val ∈ Mgrade d) ∧
    (∀ (a : A) (q : Q), free (a ⊗ₜ[F₂] q) = a • σ q) ∧
    (∀ d, ∃ φ : (⨁ i : Diagonal d, Agrade i.val.1 ⊗[F₂] Qgrade i.val.2) ≃ₗ[F₂] Mgrade d,
      ∀ i (a : Agrade i.val.1) (q : Qgrade i.val.2),
        (φ (DirectSum.of _ i (a ⊗ₜ[F₂] q))).val = free (a.val ⊗ₜ[F₂] q.val)) ∧
    finish (fun d => Module.finrank F₂ (Qgrade d)) (fun i => σ (basis i.1 i.2).val)

/-- The operation ring uses the multiplication of the graded semiring and
the existing additive group on the direct sum. -/
abbrev operationRing (S : ShiftModel.{0}) (D : Family.{0})
    [∀ d, AddCommGroup (OperationCoproduct.Specs.Grade S D d)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S D)] :
    Ring (OperationCoproduct.Specs.Total S D) :=
  { (inferInstance : Semiring (OperationCoproduct.Specs.Total S D)),
    (inferInstance : AddCommGroup (OperationCoproduct.Specs.Total S D)) with }

namespace Expected

set_option maxHeartbeats 2000000 in

/-- The free action on stable Thom cohomology and the resulting splitting
of the sequential real Thom spectrum. Both use the same Thom model, block
coproduct, stable operations and quotient by those of positive degree. -/
def moSplitting : Prop :=
  ∃ (W : StableModel) (S : ShiftModel.{0})
    (G : ∀ d : ℕ, AddCommGroup (OperationCoproduct.Specs.Grade S W.D d)),
    letI := W.preadditive
    letI := G
    ∃ (g : DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)),
      letI := g
      let A := OperationCoproduct.Specs.Total S W.D
      letI : Ring A := operationRing S W.D
      ∃ (B : Bialgebra F₂ A) (C : Coalgebra F₂ (Total W)),
        letI := B
        letI := C
        letI : Module F₂ A := Algebra.toModule
        ∃ (act : A →ₐ[F₂] Module.End F₂ (Total W))
          (Agrade : ℕ → Submodule F₂ A)
          (Mgrade : ℕ → Submodule F₂ (Total W))
          (r : Restrictions W) (cross : ExteriorProducts) (β : BlockStages W r)
          (δ : ∀ d, Grade W d →ₗ[F₂] TensorDegree W d),
          letI : Module A (Total W) := Module.compHom _ act.toRingHom
          letI : IsScalarTower F₂ A (Total W) := IsScalarTower.of_algebraMap_smul
            (fun t x => show act (algebraMap F₂ A t) x = t • x by
              rw [AlgHom.commutes]; rfl)
          let ι := DirectSum.of (OperationCoproduct.Specs.Grade S W.D)
          (∀ d a, a ∈ Agrade d ↔ ∃ b, ι d b = a) ∧
          (∀ d, Mgrade d = LinearMap.range (incl W d)) ∧
          ι 0 (operationUnit S W.D) = 1 ∧
          (∀ p q (a : OperationCoproduct.Specs.Grade S W.D p)
              (b : OperationCoproduct.Specs.Grade S W.D q),
            ι (p + q) (cast (congrArg (StableBasis.Specs.HClass S W.D) (Nat.cast_add p q).symm)
              (operationAction S W.D a b)) = ι p a * ι q b) ∧
          (∀ p q (a : OperationCoproduct.Specs.Grade S W.D p) (y : Grade W q),
            act (ι p a) (incl W q y) = incl W (p + q)
              ((shiftedClassEquiv S W.D W.E (p + q : ℕ)).symm
                (cast (congrArg (ShiftedClass S W.D W.E) (Nat.cast_add p q).symm)
                  (operationAction S W.D a (shiftedClassEquiv S W.D W.E q y))))) ∧
          (∀ d y, C.comul (incl W d y) = inclTensor W d (δ d y)) ∧
          (∀ d y n m N L, comparison r cross d n m N L (δ d y) =
            blockPullback r β.β d n m N L y) ∧
          ConnectedAction Agrade Mgrade (incl W 0 W.u) ∧
          (∀ d, FiniteDimensional F₂ (Agrade d) ∧ FiniteDimensional F₂ (Mgrade d)) ∧
          PowerSeries.mk (fun d => (Module.finrank F₂ (Agrade d) : ℤ)) =
            hilbertProduct steenrodParts ∧
          PowerSeries.mk (fun d => (Module.finrank F₂ (Mgrade d) : ℤ)) =
            hilbertProduct Set.univ ∧
          GradedQuotientSplitting (A := A) (M := Total W) Agrade Mgrade (RealizesLifts W S)

end Expected
end JointGeometry.MOSplitting.Specs
