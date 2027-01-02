import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_3
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.HomotopicAttachments

noncomputable section
namespace IndexGeometry.TOP08.Surgery
open Geometry
variable {M : Space} {p q : ℕ} (A : Datum M p q)

abbrev Cell := Quot (glue (core A) edge)
def base : C(M, Cell A) :=
  ⟨fun x => Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩
def start : C(M, Trace A) :=
  ⟨incoming A, (continuous_quot_mk.comp continuous_inl).comp
    (continuous_id.prodMk continuous_const)⟩

def relativeCellType : Prop :=
  ∀ {M : Space} {p q : ℕ} (A : Datum M p q),
    Nonempty (P202.Attachments.RelativeEquivalence (start A) (base A))

/-- A splitting of the very same rounded body from its outgoing end.
The entire inserted face supplies the new framing, in swapped coordinates.
Both old boundary parametrizations are respected. -/
def dualHandleType : Prop :=
  ∀ {M : Space} {p q : ℕ} (A : Datum M p q) (G : Germs A) (P : Presentation A G),
    ∃ (B : Datum P.N q p) (H : Germs B) (Q : Presentation B H)
      (e : Diffeo Q.W P.W) (l : Diffeo Q.N M),
      (∀ z, B.a z = P.level (insertFace A z.swap)) ∧
      (∀ y, core B y = P.level (beltSphere A y)) ∧
      (∀ x, e (Q.body (incoming B (P.level x))) = P.body (outgoingMap A x)) ∧
      (∀ y, e (Q.body (outgoingMap B y)) = P.body (incoming A (l (Q.level y))))

end IndexGeometry.TOP08.Surgery
