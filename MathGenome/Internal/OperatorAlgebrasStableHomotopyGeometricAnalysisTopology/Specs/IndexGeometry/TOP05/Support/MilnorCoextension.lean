import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorGradedModel

noncomputable section
namespace IndexGeometry.TOP05.MilnorCoextensionSpec
open MilnorGradedModelSpec
open scoped Classical
variable {p : ℕ}
abbrev A (p : ℕ) := Vec p (B p)
def pol (x : B p) : B p := ⟨(x.val.1,0),x.property.1,by simp⟩
def oddPart (x : B p) : B p := ⟨(0,x.val.2),rfl,x.property.2⟩
def join (i j : B p) : B p := ⟨(i.val.1,j.val.2),i.property.1,j.property.2⟩
def unpack (x : A p) := ext (fun i => b p (pol i, oddPart i)) x
def rho (M : Model p) (q : B p → Prop) (x : A p) :=
  (ext M.comul x).filter (fun z => q z.2)
def fixed (M : Model p) (q : B p → Prop) (x : A p) :=
  rho M q x = ten x (b p (one p))
/-- Coassociativity after right restriction. The left side also expresses
the left A-comodule law on the equalizer when x is fixed. -/
def Mixed (M : Model p) (q : B p → Prop) : Prop :=
  ∀ x : A p, ext (fun z => ext (fun w => b p (w.1,w.2,z.2)) (M.comul z.1)) (rho M q x) =
    ext (fun z => ten (b p z.1) (rho M q (b p z.2))) (ext M.comul x)

/-- Coordinates in P tensor E, packed back into square-free indices. -/
def change (M : Model p) (x : A p) :=
  ext (fun z => if P z.1 then b p (join z.1 z.2) else 0) (rho M E x)

def Full (M : Model p) : Prop :=
  Mixed M E ∧
  (∀ i, M.mul (pol i) (oddPart i) = b p i) ∧
  Function.Bijective (change M) ∧
  (∀ i, homogeneous deg (deg i) (change M (b p i))) ∧
  (∀ j, unpack (change M (b p (t p j))) =
    ∑ i : Fin (j+1), ten (pow M.mul (polyGen p (j-i.val)) (p^i.val)) (b p (t p i.val))) ∧
  (∀ x, ext (fun z => ten (unpack (change M (b p z.1))) (b p z.2)) (rho M E x) =
    ext (fun z => ext (fun w => b p ((z.1,w.1),w.2)) (project₂ E (M.comul z.2)))
      (unpack (change M x))) ∧
  (∀ x, fixed M E x ↔ project P x = x) ∧
  (∀ x, fixed M E x → project₂ P (ext M.comul x) = ext M.comul x)

def liftOdd (M : Model p) (x : A p) := ext (fun i => M.mul i (t p 0)) x
/-- The graded cofree coordinates over E0 are two copies of the
equalizer, the second shifted by one. The regular coaction is specified
on both summands, with no square-zero assumption on the lift. -/
def First (M : Model p) : Prop :=
  Mixed M E0 ∧ fixed M E0 (b p (one p)) ∧ deg (t p 0) = 1 ∧
  (∀ n x, homogeneous deg n x → homogeneous deg (n+1) (liftOdd M x)) ∧
  (∀ x, fixed M E0 x →
    rho M E0 (liftOdd M x) = ten (liftOdd M x) (b p (one p)) + ten x (b p (t p 0))) ∧
  ∀ x : A p, ∃! yz : A p × A p,
    fixed M E0 yz.1 ∧ fixed M E0 yz.2 ∧ x = yz.1 + liftOdd M yz.2

def cofree : Prop := ∀ (p : ℕ), Nat.Prime p → ∀ M : Model p, GeneratorLaws M → Full M ∧ First M
end IndexGeometry.TOP05.MilnorCoextensionSpec
