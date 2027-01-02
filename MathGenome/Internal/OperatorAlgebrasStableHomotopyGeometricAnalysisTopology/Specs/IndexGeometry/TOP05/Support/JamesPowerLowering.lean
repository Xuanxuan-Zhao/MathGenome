import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesPowerColumns
noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.Lowering
open MilnorSpec
set_option maxHeartbeats 700000
variable {p k d m : ℕ}

/-- Each polynomial letter above level one leaves p copies of its predecessor. -/
def copies (p : ℕ) (t : List ℕ) := t.flatMap (List.replicate p)

def betaLetter (r : ℕ) := if r = 0 then ([] : List ℕ) else [r]

/-- At maximal positive power all polynomial letters must act. In the
exterior-only case the Bockstein replaces a single exterior letter. -/
def Step (m : ℕ) (l : Index p k) (z : Index p d) : Prop :=
  l.val.1.length = m ∧
  if m = 0 then
    ∃ a, l.val.2.Perm (a :: z.val.2) ∧ z.val.1 = betaLetter a
  else
    z.val.2 = l.val.2 ∧ ∃ r t, l.val.1 = List.replicate r 1 ++ t.map Nat.succ ∧
      z.val.1 = copies p t

abbrev Vec (p k : ℕ) := Index p k →₀ ZMod p

/-- Only support and nonvanishing are needed. In particular signs from
the choice of orientation or from permuting odd generators are immaterial. -/
def Pattern (m : ℕ) (l : Index p k) (b : Vec p d) :=
  (l.val.1.length = m → b ≠ 0) ∧ ∀ z ∈ b.support, Step m l z

end IndexGeometry.TOP05.JamesPowerOperations.Lowering

namespace IndexGeometry.TOP05.JamesPowerOperations.Lowering
open MilnorSpec MonoidalCategory ModOperationsSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {D : Type 1} [Category.{1} D] [MonoidalCategory D] [Preadditive D]
  {E X Y T : D} {S : ℤ → D} {p i k d : ℕ}

/-- An operation on the coefficient spectrum with its shift moved to
the source. Only the left tensor functor for this shift needs additivity. -/
def act (X : D) [(tensorLeft T).Additive] (a : S d ⟶ T ⊗ S k) (b : T ⊗ E ⟶ E) :
    (S k ⟶ E ⊗ X) →+ (S d ⟶ E ⊗ X) where
  toFun x := a ≫ (tensorLeft T).map x ≫ (α_ T E X).inv ≫ b ▷ X
  map_zero' := by rw [Functor.map_zero]; simp
  map_add' := by intros; rw [Functor.map_add]; simp [Preadditive.add_comp,Preadditive.comp_add]

/-- The part of the single-operation calculation needed on the actual
homology groups. There are no tests on the image in the dual Steenrod algebra. -/
def Rules (p i : ℕ) (E X : D) (S : ℤ → D)
    (v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X)) :=
    ∀ k, 0 < k → k ≤ i → ∀ l : Index p k,
      ∃ d < k, ∃ (T : D) (_ : (tensorLeft T).Additive)
        (a : S d ⟶ T ⊗ S k) (b : T ⊗ E ⟶ E) (w : Index p k → Vec p d),
        ∀ j : Index p k, j.val.1.length ≤ l.val.1.length →
          Pattern l.val.1.length j (w j) ∧
          act (S := S) X a b (v k j) = ∑ z ∈ (w j).support, (w j z).val • v d z

def ActionOn (p i : ℕ) (E X : D) (S : ℤ → D) :=
  ∃ v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X),
    (∀ l z, ∃ n : ℕ, z = n • v 0 l) ∧
    Rules p i E X S v

end IndexGeometry.TOP05.JamesPowerOperations.Lowering
namespace IndexGeometry.TOP05.JamesPowerOperations
namespace JamesPowerLoweringSpec
open TriangleSpec JamesPowerOperationsSpec ModOperationsSpec TheoriesSpec MonoidalCategory MilnorSpec
set_option maxHeartbeats 900000
def result : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (P : Presentation.{0}) [Preadditive Ho.{0}],
    letI := P.derived
    letI := P.braiding
    ∀ hF : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p)),
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hF))
    ∀ [M : MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
      derivedProduct P p hF M →
      Duality E S (field.{0} p) → presentation E S u m p a →
      ∀ i : ℕ, 0 < i →
        ∀ h : IsCGWH (JamesSplittingSpec.power (p*i) 1),
        let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
        let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
        Lowering.ActionOn p i E X S

end JamesPowerLoweringSpec
end IndexGeometry.TOP05.JamesPowerOperations
