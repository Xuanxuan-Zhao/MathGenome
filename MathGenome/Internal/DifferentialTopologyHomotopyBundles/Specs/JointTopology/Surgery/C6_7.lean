import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SEndLift

noncomputable section
namespace JointTopology.HAcyclic
open CategoryTheory Set HandleData SurgeryData DiskCopies
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec Homotopy.HCover.Spec
open P202Specs.Topology P202Specs.ChainLES
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev ends := Surgery.SEndLift.Spec.endLiftType.{0,0}

/-- Left modules use row coordinates. Both identities are stated before
identifying the two index sizes. -/
def inverseRows {R S M N : Type} [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (σ : R ≃+* S) (u l : ℕ) (f : M → N) : Prop :=
  Nonempty (Module.Basis (Fin u) R M) ∧ Nonempty (Module.Basis (Fin l) R N) ∧
  ∀ (a : Module.Basis (Fin u) R M) (b : Module.Basis (Fin l) R N),
    let D : Matrix (Fin u) (Fin l) S := Matrix.of fun i j => σ (b.repr (f (a i)) j)
    ∃ B : Matrix (Fin l) (Fin u) S, D * B = 1 ∧ B * D = 1

def matrix : Prop :=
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
    (∀ n, Subsingleton (S.X₂.homology n)) ∧
    T.upper.marks.length = T.lower.marks.length ∧
    ∃ (e : Pi1 C.W.X b ≃* deckGroup p) (h : DegreewiseShortExact S)
      (m : Module R U) (n : Module R F),
      letI := m
      letI := n
      let δ := connecting h i j (by simp [i,j]) ≫ pushH j (Incidence.forgetOuter p A D)
      (∀ g q, (e g).val q = prepend g q) ∧
      (∀ (r : R) (x : U), r • x = (rep (action p (MonoidHom.id _) V D) i).asAlgebraHom r x) ∧
      (∀ (r : R) (x : F), r • x = (rep (action p (MonoidHom.id _) D A) j).asAlgebraHom r x) ∧
      ∃ f : U ≃ₗ[R] F, (∀ x, f x = δ x) ∧
        inverseRows (MonoidAlgebra.mapDomainRingEquiv ℤ e.symm)
          T.upper.marks.length T.lower.marks.length f

end JointTopology.HAcyclic
