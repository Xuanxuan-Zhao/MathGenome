import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveActualPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveComparisonModel

/-! Initial coordinates for the additive comparison of the model and path pages. -/

noncomputable section

open CategoryTheory AdvancedHomologicalAlgebra
open scoped DirectSum TensorProduct

universe u

namespace JointGeometry.TransgressiveInitialCoordinates.Specs

open ComparisonPages (Comparison)
open Spectra.Specs (BasedCW)
open EMSpaces.Specs (F₂)
open Homology.Specs (cup)
open PathLayers.Specs (fiber)
open PathSerre.Specs (pathCochains SecondPage)
open FilteredPages.Specs (FilteredPairing PagePairing object)
open TransgressiveBasis.Specs (Cohomology Grade Total squarefreeProduct)
open TransgressivePageIdentification.Specs (cupUnit)
open TransgressiveActualPages.Specs (Adapter Package secondPageTotal totalMul)
open TransgressiveComparisonModel.Koszul

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The ordinary cup ring is commutative over the field of two elements. -/
instance cupGradedCommSemiring (X : TopCat.{u}) : DirectSum.GCommSemiring (Grade X) where
  toGSemiring := (inferInstance : DirectSum.GRing (Grade X)).toGSemiring
  mul_comm := by
    rintro ⟨p, a⟩ ⟨q, b⟩
    let R := CohomologyRing.Specs.naturalRing.ring X
    have h := R.graded_commutative p q a b
    have hs : (-1 : F₂) = 1 := ZMod.neg_eq_self_mod_two 1
    rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one, hs,
      one_pow, one_smul] at h
    exact (congrArg (GradedMonoid.mk (A := Grade X) (p+q))
      (R.product_eq p q a b)).trans
        (h.trans (congrArg (GradedMonoid.mk (A := Grade X) (q+p))
          (R.product_eq q p b a)).symm)

def evaluate_type := ∀ {ι : Type u} {X : TopCat.{u}} {degree : ι → ℕ},
  (∀ i, Cohomology X (degree i)) → MvPolynomial ι F₂ →ₐ[F₂] Total X

/-- Evaluation at the specified classes in the ordinary graded cup ring. -/
def evaluate : evaluate_type.{u} :=
  fun {_ X degree} y => MvPolynomial.aeval (fun i => DirectSum.of (Grade X) (degree i) (y i))

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} {C : PageCohomology.Data F D}
    {P : FilteredPairing F F F} {M : PagePairing P D D D}
    {E : SecondPage D P M}

def secondPageIso (E : SecondPage D P M) (A : Adapter D C) (p q : ℕ) :
    (Grade B.space p ⊗[F₂] Grade (fiber B) q) ≃ₗ[F₂] A.pages.term 0 p q :=
  (E.iso p q).trans <|
    ((eqToIso (congrArg (object D 2 p) (Int.natCast_add p q))).toLinearEquiv).trans
      (A.component 0 p q).symm

/-- Tensoring with the degree-zero fiber scalar line. -/
def secondPageBaseEdge (E : SecondPage D P M) (A : Adapter D C)
    (g : F₂ ≃ₗ[F₂] Grade (fiber B) 0) (p : ℕ) :
    Grade B.space p ≃ₗ[F₂] A.pages.term 0 p 0 :=
  ((TensorProduct.rid F₂ (Grade B.space p)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl F₂ _) g)).trans (secondPageIso E A p 0)

/-- Tensoring with the degree-zero base scalar line. -/
def secondPageFiberEdge (E : SecondPage D P M) (A : Adapter D C)
    (g : F₂ ≃ₗ[F₂] Grade B.space 0) (q : ℕ) :
    Grade (fiber B) q ≃ₗ[F₂] A.pages.term 0 0 q :=
  ((TensorProduct.lid F₂ (Grade (fiber B) q)).symm.trans
    (TensorProduct.congr g (LinearEquiv.refl F₂ _))).trans (secondPageIso E A 0 q)

def secondPageTensor (E : SecondPage D P M) (A : Adapter D C)
    (a : F₂ ≃ₗ[F₂] Grade B.space 0) (b : F₂ ≃ₗ[F₂] Grade (fiber B) 0)
    (p q : ℕ) :
    (A.pages.term 0 p 0 ⊗[F₂] A.pages.term 0 0 q) ≃ₗ[F₂] A.pages.term 0 p q :=
  (TensorProduct.congr (secondPageBaseEdge E A b p).symm
    (secondPageFiberEdge E A a q).symm).trans (secondPageIso E A p q)

variable {ι : Type u} [DecidableEq ι] {d : ι → ℕ}

/-- The concrete page-two monomial formula used as input to the comparison. -/
def InitialFormula (K : ModelData d) (A : Package C M E)
    (x : ∀ i, Cohomology (fiber B) (d i)) (y : ∀ i, Cohomology B.space (d i+1))
    (f : Comparison K.pages A.adapter.pages) : Prop :=
  letI : Std.Commutative (totalMul M 0) := ⟨A.laws.mul_comm 0⟩
  letI : Std.Associative (totalMul M 0) := ⟨A.laws.mul_assoc 0⟩
  ∀ (p q : ℕ) (i : ModelIndex d 0 p q),
    A.adapter.embed 0 p q (f.app 0 p q (K.basis 0 p q i)) =
      foldMonomial (totalMul M 0)
        (fun j => secondPageTotal E (d j+1) 0 (y j ⊗ₜ[F₂] cupUnit (fiber B)))
        (fun j => secondPageTotal E 0 (d j) (cupUnit B.space ⊗ₜ[F₂] x j))
        (secondPageTotal E 0 0 (cupUnit B.space ⊗ₜ[F₂] cupUnit (fiber B))) i.1 i.2.val

namespace Expected

def initialCoordinates : Prop :=
  ∀ {ι : Type u} [DecidableEq ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (B : BasedCW.{u}) {F : Filtration (pathCochains B)} (D : F03Specs.PageData F)
    (C : PageCohomology.Data F D) (P : FilteredPairing F F F)
    (M : PagePairing P D D D) (E : SecondPage D P M)
    (K : ModelData d) (A : Package C M E)
    (x : ∀ i, Cohomology (fiber B) (d i)) (y : ∀ i, Cohomology B.space (d i+1))
    (f : Comparison K.pages A.adapter.pages),
    InitialFormula K A x y f →
    ∃ (a : F₂ ≃ₗ[F₂] Grade B.space 0) (b : F₂ ≃ₗ[F₂] Grade (fiber B) 0),
      a 1 = cupUnit B.space ∧ b 1 = cupUnit (fiber B) ∧
      (∀ (p : ℕ) (i : ModelIndex d 0 p 0),
        DirectSum.of (Grade B.space) p
          ((secondPageBaseEdge E A.adapter b p).symm (f.app 0 p 0 (K.basis 0 p 0 i))) =
            evaluate y (MvPolynomial.monomial (initialBaseIndices d hd p i).val 1)) ∧
      (∀ (q : ℕ) (i : ModelIndex d 0 0 q),
        DirectSum.of (Grade (fiber B)) q
          ((secondPageFiberEdge E A.adapter a q).symm (f.app 0 0 q (K.basis 0 0 q i))) =
            squarefreeProduct d x (initialFiberIndices d hd q i).val) ∧
      ∃ T : f.TensorDescription,
        (∀ p q hp hq, T.source p q hp hq = K.initialTensor hd p q) ∧
        (∀ (p q : ℕ) hp hq, T.target p q hp hq = secondPageTensor E A.adapter a b p q)

end Expected
end JointGeometry.TransgressiveInitialCoordinates.Specs
