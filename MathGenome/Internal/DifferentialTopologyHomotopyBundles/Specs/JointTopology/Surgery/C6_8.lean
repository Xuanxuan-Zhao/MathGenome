import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SWhiteheadMoves
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SIntegerMoves

noncomputable section
namespace JointTopology.TwoTerm
open CategoryTheory Set HandleData SurgeryData DiskCopies LayerData
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec Homotopy.HCover.Spec
open P202Specs.Topology P202Specs.ChainLES P202Specs.LocalOrientation
open P202Specs.SpheresDisks P202Specs.RelativeSingularChains DiskSpec
open Surgery.Whitehead KTheoryFoundations
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Each basis vector comes from an arbitrary lift of the parametrized core
disk, with either integral generator. The enumeration is part of the choice. -/
def coreBasis {B E I : Type} [TopologicalSpace E] (p : E → B) (V A : Set B)
    (k : ℕ) (core : I → (diskPair k).space → B) {n : ℕ}
    [Module ℤ[↥(deckGroup p)] (H (liftedPair p V A) k)]
    (a : Module.Basis (Fin n) ℤ[↥(deckGroup p)] (H (liftedPair p V A) k)) : Prop :=
  ∃ order : Fin n ≃ I, ∀ i,
    ∃ (c : diskPair k ⟶ liftedPair p V A) (z : H (diskPair k) k),
      (∀ x, p (c.map x).val = core (order i) x) ∧ IsGenerator ℤ z ∧
      a i = pushH k c z

def torsion : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k),
    ConnectedSpace C.W.X → IsHCobordism C → ∀ b : C.W.X,
    let p : Total b → C.W.X := SubgroupCover.endpoint ⊥
    let V := range (id : C.W.X → C.W.X)
    let D := range T.upper.old
    let A := T.upper.old '' range T.lower.old
    let S := liftedSequence p V (show A ⊆ D from image_subset_range _ _)
    let i : ℤ := ↑(k+1 : ℕ)
    let j : ℤ := k
    let U := H (liftedPair p V D) i
    let F := H (liftedPair p D A) j
    let R := MonoidAlgebra ℤ (deckGroup p)
    let n := T.upper.marks.length
    let upper := fun (m : {m // m ∈ blocks T.upper}) x =>
      m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))
    let lower := fun (m : {m // m ∈ blocks T.lower}) x =>
      T.upper.old (m.val.2 (axis k (d+1-k) (OneLayer.coord k x)))
    ∃ (e : Pi1 C.W.X b ≃* deckGroup p) (h : DegreewiseShortExact S)
      (mu : Module R U) (ml : Module R F),
      letI := mu
      letI := ml
      let δ := connecting h i j (by simp [i,j]) ≫ pushH j (Incidence.forgetOuter p A D)
      let σ := MonoidAlgebra.mapDomainRingEquiv ℤ e.symm
      (∀ g q, (e g).val q = prepend g q) ∧
      (∀ (r : R) (x : U), r • x = (rep (action p (MonoidHom.id _) V D) i).asAlgebraHom r x) ∧
      (∀ (r : R) (x : F), r • x = (rep (action p (MonoidHom.id _) D A) j).asAlgebraHom r x) ∧
      let choices := fun (a : Module.Basis (Fin n) R U) (c : Module.Basis (Fin n) R F) =>
        coreBasis p V D (k+1) upper a ∧ coreBasis p D A k lower c
      let rows := fun (a : Module.Basis (Fin n) R U) (c : Module.Basis (Fin n) R F) =>
        Matrix.of fun r s => σ (c.repr (δ (a r)) s)
      (∃ a c, choices a c) ∧
      ∀ a c, choices a c →
      ∃ X : FiniteGL (MonoidAlgebra ℤ (Pi1 C.W.X b)) n, X.val = rows a c ∧
        (∀ Y : Stage (Pi1 C.W.X b), reduction ⟨n,X⟩ Y → matrixClass X = matrixClass Y.2) ∧
        (reducesToIdentity X → matrixClass X = 1) ∧
        ∀ a' c', choices a' c' →
        ∃ Y P Q : FiniteGL (MonoidAlgebra ℤ (Pi1 C.W.X b)) n,
          Y.val = rows a' c' ∧
          P.val = Matrix.of (fun r s => σ (a.repr (a' r) s)) ∧
          Q.val = Matrix.of (fun r s => σ (c.repr (c' r) s)) ∧
          matrixClass P = 1 ∧ matrixClass Q = 1 ∧ P * X = Y * Q ∧
          matrixClass X = matrixClass Y

def statement : Prop := torsion ∧ Expected.MoveInvariant.{0} ∧
  Expected.ReductionInvariant.{0} ∧ Expected.Vanishing.{0} ∧
  Expected.IntegerReduction.{0} ∧ Expected.TrivialGroupReduction.{0}

end JointTopology.TwoTerm
