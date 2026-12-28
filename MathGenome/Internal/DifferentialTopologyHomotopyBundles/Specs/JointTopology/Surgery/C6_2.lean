import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTransport

namespace JointTopology.DualData
open HandleData SurgeryData QuadraticTransport SmoothManifolds OrientationData Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d}

/-- Exchange the actual marked faces on the same smooth body. -/
def turn (C : Cobordism L M) : Cobordism M L :=
  ⟨C.W, C.compact, C.outgoing, C.incoming, C.separate.symm, (union_comm _ _).trans C.cover⟩

/-- The second replacement uses the inverse on the unchanged complement
and reinstalls the original parametrized wall, including its rim. -/
def Restores {a : Framing L k q} (R : Replacement a M)
    (S : Replacement (exchanged R) L) : Prop :=
  S.insert = a.a ∧ ∀ x : complement a, ∃ h : R.keep x ∈ complement (exchanged R),
    S.keep ⟨R.keep x,h⟩ = x.val

def replacementType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} (R : Replacement a M),
    ∃ S, Restores R S

/-- Both markings are fixed. The dual presentation may choose fresh collars.
There is no positivity restriction on either disk dimension. -/
def dualType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C : Cobordism L M}
    (T : Trace a C), ∃ U : Trace (exchanged T.step.endMap) (turn C),
      Restores T.step.endMap U.step.endMap

def orientationType : Prop :=
  ∀ {d : ℕ} {A B : Oriented.{u} d} (C : Cobordism A.toClosed B.toClosed)
    (w : Orientation C.W.smooth), compatible (A := A) (B := B) C w →
      ∃ v : Orientation C.W.smooth, (∀ x, v.val x = -(w.val x)) ∧
        compatible (A := B) (B := A) (turn C) v

end JointTopology.DualData
