import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Tubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD

noncomputable section
namespace IndexGeometry.TOP08.TubeTargetSpec
open KTheoryFoundations.RelativeObstructionStages KTheoryFoundations.EquivariantPrismChainsSpec
open P202.Cellular P202Specs.Topology P202.Topology.MappingCylinder
open JointTopology.Homotopy DeckSpec PDSpec
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y]

/-- In the quotient by the old cells each oriented edge has its own
free endpoint as boundary, with the lift determined by that edge. -/
def Cancellation (i : C(X,Y)) (r : C(Y,X)) (m : ℕ) : Prop :=
  ∃ T : Subcomplex Y, T.carrier = Set.range i ∧ ∀ b : X,
    ∃ D : BasedComplex (Pi1 X b), SimpleSpec.Presents T r b D ∧
    (∀ j, j ≠ 0 → j ≠ 1 → D.r j = 0) ∧
    (∃ (u : Fin m ≃ Fin (D.r 1)) (v : Fin m ≃ Fin (D.r 0)),
      ∀ a, D.d 0 (Pi.single (u a) 1) = Pi.single (v a) 1) ∧
    ∃ (L : D.Split) (P : BasedComplex.Presentation L), BasedComplex.value L P = 0

abbrev Hrel (A : Set X) (n : ℕ) := H (X := TopCat.of X) A n

/-- The old boundary with its original CW structure is the identified
boundary. The moved restriction has exactly the given simple map in
these coordinates. -/
def Moved (A : Subcomplex X) (B : Subcomplex Y) (i : C(X,Y)) (r : C(Y,X))
    {n : ℕ} (z : Hrel A.carrier n) (w : Hrel B.carrier n) : Prop :=
  ∀ {M : Type} [TopologicalSpace M] (S : Set M) [CWStructure S]
    (c : Hrel S n) (f : C(M,X)) (g : C(M,Y)) (d : C(S,A)),
    letI := subcomplexCWStructure A
    pairDegreeOne (X := TopCat.of M) (Y := TopCat.of X) (TopCat.ofHom f) c z →
    (∀ x : S, (d x).val = f x.val) → SimpleSpec.simple d →
    ∀ h : (i.comp f).Homotopy g, (∀ t x, x ∈ S → h (t,x) = i (f x)) →
    pairDegreeOne (X := TopCat.of M) (Y := TopCat.of Y) (TopCat.ofHom g) c w ∧
    SimpleSpec.simple d ∧ ∀ x : S, g x.val = i (d x).val ∧ r (g x.val) = (d x).val

def Transport (A : Subcomplex X) (B : Subcomplex Y) (i : C(X,Y)) (r : C(Y,X))
    (m k : ℕ) (z : Hrel A.carrier (2*k+1)) : Prop :=
  SimpleSpec.simple i ∧ SimpleSpec.simple r ∧ Cancellation i r m ∧
  (∀ b, Function.Bijective (inducedAt r b)) ∧
  (∀ x, r (i x) = x) ∧
  (∃ h : (ContinuousMap.id Y).Homotopy (i.comp r), ∀ t x, h (t,i x) = i x) ∧
  ∃ (e : A ≃ₜ B) (w : Hrel B.carrier (2*k+1)),
    (∀ a : A, (e a).val = i a.val) ∧
    pairDegreeOne (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom i) z w ∧
    pairDegreeOne (X := TopCat.of Y) (Y := TopCat.of X) (TopCat.ofHom r) w z ∧
    (∃ (u : Absolute (TopCat.of A) (2*k)) (v : Absolute (TopCat.of B) (2*k)),
      inducedBoundary (X := TopCat.of X) A.carrier z u ∧
      inducedBoundary (X := TopCat.of Y) B.carrier w v ∧
      degreeOne (X := TopCat.of A) (Y := TopCat.of B) (TopCat.ofHom (⟨e,e.continuous⟩ : C(A,B))) u v ∧
      orientedSpace.{0,0} (TopCat.of A) _ u ∧ orientedSpace.{0,0} (TopCat.of B) _ v) ∧
    SmoothPDSpec.simplePair B _ w ∧ Moved A B i r z w

def statement : Prop :=
  TubeSpec.extensionTorsion →
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [Finite (Σ n, Cell X n)] (A : Subcomplex X) (k : ℕ), 2 ≤ k →
    ∀ z : Hrel A.carrier (2*k+1), SmoothPDSpec.simplePair A _ z →
    ∀ (m : ℕ) [CWStructure (Fin m)] (x : X),
    let f : C(Fin m,X) := ContinuousMap.const _ x
    x ∈ skeleton X 0 →
    (∀ n, 0 < n → IsEmpty (Cell (Fin m) n)) →
    (∃ b : Fin m ≃ Cell (Fin m) 0, ∀ j, openCell (Fin m) 0 (b j) = {j}) →
    ∀ hf : IsCellular f, letI := Cells.cwStructure f hf
    Finite (Σ n, Cell (Space f) n) →
    ∀ B : Subcomplex (Space f), B.carrier = top f '' A.carrier →
    Transport A B (top f) (retract f) m k z

end IndexGeometry.TOP08.TubeTargetSpec
