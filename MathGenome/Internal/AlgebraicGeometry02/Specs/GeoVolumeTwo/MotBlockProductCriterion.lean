import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockRetractions
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks
variable {n : ℕ} {C : SSet.{u+1}}

def projectAtom (i : Fin n) : atoms (⟨n⟩ : PointedArity.{u+2}) ⟶ single (inert.{u+2} n i) where
  run s := { k | i ∈ s }
  meet _ _ := rfl
  equivariant j s := by
    ext k
    change Fin 1 at k
    change (i ∈ s ∧ some i ≠ some j) ↔
      i ∈ s ∧ some k ≠ (if j = i then some 0 else none)
    rw [Subsingleton.elim k 0]
    by_cases h : j = i <;> simp [h, Ne.symm, eq_comm (a := i) (b := j)]

abbrev productIndex (n : ℕ) : SSet.{u+1} :=
  (CategoryTheory.Functor.const _).obj (ULift.{u+1} (Fin n))

def productFamily {D : SSet.{u+1}} (f : Fin n → (𝟙_ SSet ⟶ D)) :
    productIndex n ⟶ D where
  app l := ↾fun i => (f i.down).app l (toUnit (productIndex n) |>.app l i)
  naturality l m g := by
    ext i
    exact NatTrans.naturality_apply (toUnit (productIndex n) ≫ f i.down) g i

def productObjects (n : ℕ) : productIndex n ⟶ K.{u} n :=
  productFamily fun i => SSet.const (nerveEquiv.symm (single (inert.{u+2} n i)))

def productArrows (n : ℕ) : productIndex n ⟶ Mapping Δ[1] (K.{u} n) :=
  productFamily fun i => name (SSet.yonedaEquiv.symm (nerve.edgeMk (projectAtom i)).edge)

def ProductTest (n : ℕ) (p : K n ⟶ C) : Prop :=
  ∃ c : Vertex (cones (productObjects n ≫ p)),
    c.val.1 = p.app (op ⦋0⦌) (nerveEquiv.symm (atoms (⟨n⟩ : PointedArity.{u+2}))) ∧
    coneLegs _ c = productArrows n ≫ (ihom Δ[1]).map p ∧ IsLimit _ c

namespace Expected
def productTestType := type_of% (@ProductTest.{u})
def productCriterion : Prop :=
  ∀ {C : SSet.{u+1}} [C.Quasicategory] (n : ℕ) (p : K n ⟶ C),
    Terminal (p.app _ (root n)) →
    (RightExtension (toBasic n) ((Basic n).ι ≫ p) ↔ ProductTest n p)
end Expected
end GeoVolumeTwo.Mot.Based.Blocks
