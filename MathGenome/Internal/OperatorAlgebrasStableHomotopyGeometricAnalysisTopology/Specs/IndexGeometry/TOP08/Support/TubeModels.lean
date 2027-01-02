import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeAdapted

noncomputable section
namespace IndexGeometry.TOP08.TubeModelsSpec
open P202.Cellular P202Specs.Topology JointTopology.Homotopy
open KTheoryFoundations.RelativeObstructionStages KTheoryFoundations.EquivariantPrismChainsSpec
open SimpleMaps DeckSpec KernelSpec TubeSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] {b : Y}

abbrev Labels (X : Type) (b : Y) (C : Chains (Pi1 Y b)) :=
  ∀ n : ℕ, Fin (C.r n) → Disk n → X × HCover.Spec.Total b

structure Marked (M : Type) (b : Y) extends Arrow (Pi1 Y b) where
  source : Labels M b src
  target : Labels Y b dst

/-- Both blocks retain the actual characteristic disks, including the second
coordinate in the universal cover. The right block is a graded section. -/
def Matches {X : Type} {A C D : Chains (Pi1 Y b)} (s : Seq A C D)
    (a : Labels X b A) (c : Labels X b C) (d : Labels X b D) : Prop :=
  ∀ n : ℕ, (∀ i, ∃ j, s.e n (Pi.single i 1,0) = Pi.single j 1 ∧ a n i = c n j) ∧
    ∀ i, ∃ j, s.e n (0,Pi.single i 1) = Pi.single j 1 ∧ d n i = c n j

structure Triangle (L K R : Marked M b) extends Diagram L.toArrow K.toArrow R.toArrow where
  sources : Matches src L.source K.source R.source
  targets : Matches dst L.target K.target R.target

abbrev Orient := ∀ n, DiskOrientation.{0} n

/-- Unpack Relative so the diagram compares precisely the enumerations
used to compute the chain maps. -/
def Real {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Z] (ω : Orient) (i : C(X,M)) (p : C(Z,Y))
    (f : C(X,Z)) (A : Subcomplex X) (B : Subcomplex Z) (T : Marked M b) : Prop :=
  IsCellular f ∧ Set.MapsTo f A.carrier B.carrier ∧
  ∃ (l : Choices (p.comp f) b A) (k : Choices p b B)
    (_ : CWStructure (DeckSpec.Space (p.comp f) b)) (_ : CWStructure (DeckSpec.Space p b))
    (P : Frame (p.comp f) b A ω l) (Q : Frame p b B ω k)
    (e : Enumeration P T.src) (d : Enumeration Q T.dst)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Y b]] Rows b B n),
    inducedRows P Q f m ∧ (∀ (n : ℕ) u v,
      T.chain.app n (Pi.single u 1) v = m n (Finsupp.single (e.index n u) 1) (d.index n v)) ∧
    (∀ n u z, T.source n u z = (i (characteristic X n (e.index n u).val z),
      ((l n (e.index n u)).val z).val.2)) ∧
    ∀ n v z, T.target n v z = (p (characteristic Z n (d.index n v).val z),
      ((k n (d.index n v)).val z).val.2)

variable [CWStructure M] [CWStructure Y]
def inc (A : Subcomplex M) : C(A,M) := ⟨Subtype.val,continuous_subtype_val⟩

def Part (ω : Orient) (h : C(M,Y)) (A : Subcomplex M) (B : Subcomplex Y)
    (T : Marked M b) : Prop :=
  letI := subcomplexCWStructure A
  letI := subcomplexCWStructure B
  ∃ f : C(A,B), (∀ x, (f x).val = h x.val) ∧
    Real ω (inc A) (inc B) f (P202.Topology.emptySubcomplex A)
      (P202.Topology.emptySubcomplex B) T

def Exterior (ω : Orient) (h : C(M,Y)) (V : Subcomplex M) (S : Set M) (Q : Set Y)
    (T : Marked M b) : Prop :=
  letI := subcomplexCWStructure V
  ∃ (A : Subcomplex V) (B : Subcomplex Y), A.carrier = (inc V) ⁻¹' S ∧ B.carrier = Q ∧
    Real ω (inc V) (ContinuousMap.id Y) (h.comp (inc V)) A B T

structure System (U S V L : Subcomplex M) (Q B : Subcomplex Y) (b : Y) (h : C(M,Y)) where
  ω : Orient
  u : Marked M b
  k : Marked M b
  s : Marked M b
  v : Marked M b
  l : Marked M b
  r : Marked M b
  d : Marked M b
  tubes : Part ω h U Q u
  total : Real ω (ContinuousMap.id M) (ContinuousMap.id Y) h
    (P202.Topology.emptySubcomplex M) (P202.Topology.emptySubcomplex Y) k
  seam : Part ω h S Q s
  outside : Exterior ω h V ∅ ∅ v
  boundary : Part ω h L B l
  relative : Exterior ω h V S.carrier Q.carrier r
  excised : Real ω (ContinuousMap.id M) (ContinuousMap.id Y) h U Q r
  deleted : Exterior ω h V (S.carrier ∪ L.carrier) (Q.carrier ∪ B.carrier) d
  first : Triangle u k r
  second : Triangle s v r
  third : Triangle l r d

open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeAdaptedSpec

/-- The parameter g is the actual endpoint of expandedMove. All comparisons
are over the original subsets, so the prescribed tracks and marked disks
can be used without changing parametrizations. -/
structure Models {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
    (A : Adapted a) (Q B : Subcomplex Y) (b : Y) (g : C(N,Y)) where
  h : C(N,Y)
  H : g.Homotopy h
  fixed : ∀ t i z, H (t,attach (a i) z) = g (attach (a i) z)
  pair : ∀ t x, x ∈ bd N → H (t,x) ∈ B.carrier
  data : letI := A.pair.cw
         System A.U A.S A.V A.pair.sub Q B b h

def models : Prop :=
  ∀ {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
    (A : Adapted a) {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell Y n)] (Q B : Subcomplex Y) (b : Y) (g : C(N,Y)),
    Q.carrier ⊆ skeleton Y 0 → Disjoint Q.carrier B.carrier →
    Set.MapsTo g (unionTubes a) Q.carrier → Set.MapsTo g (bd N) B.carrier →
    Nonempty (Models A Q B b g)

end IndexGeometry.TOP08.TubeModelsSpec
