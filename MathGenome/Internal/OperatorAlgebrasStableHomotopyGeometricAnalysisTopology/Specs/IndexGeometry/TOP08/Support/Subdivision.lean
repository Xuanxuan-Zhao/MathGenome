import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SubdivisionTools

noncomputable section
namespace IndexGeometry.TOP08.Subdivision
open Set SimpleSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy SimpleMaps
open scoped unitInterval Manifold ContDiff

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y]

/-- Relative torsion agrees for all coefficient maps to spaces with the
specified universal cover. The coefficient map on the source is the composite. -/
def SameTorsion (A : Subcomplex X) (B : Subcomplex Y) (f : C(X,Y)) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (q : C(Y,Z)) (b : Z),
    P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))) →
    ∀ t, relative A (q.comp f) b t ↔ relative B q b t

def subdivisionSpec : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    (P : Tri X) (Q : Tri Y) (f : X ≃ₜ Y), Refines P Q f →
    ∀ (A : Subcomplex X) (B : Subcomplex Y), A.carrier = f ⁻¹' B.carrier →
    IsCellular f ∧ SameTorsion A B ⟨f,f.continuous⟩ ∧
    ∀ {Z : Type} [TopologicalSpace Z] (q : C(Y,Z)) (b : Z),
    P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))) →
    (∃ (U V : Chains (Pi1 Z b)) (a : SimpleMaps.Map U V), Lifted A B ⟨f,f.continuous⟩ q b a) ∧
    ∀ {U V : Chains (Pi1 Z b)} (a : SimpleMaps.Map U V),
      Lifted A B ⟨f,f.continuous⟩ q b a → SimpleMaps.torsion a 0

def prismComparisonSpec : Prop := prismSpec

def existenceSpec : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (S : Set M), Ends M S → Nonempty (SmoothPair M S)

open KTheoryFoundations.RelativeObstructionStages in
/-- Simplicity of the restriction, computed with the cells inherited
from the two triangulations. This includes the empty subcomplex. -/
def SimpleOn (A : Subcomplex X) (B : Subcomplex Y) (f : C(X,Y)) : Prop :=
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  ∃ k : C(A,B), (∀ x, (k x).val = f x.val) ∧ simple k

def Preserves {M N : Geometry.Space} {S : Set M} {T : Set N}
    (P : SmoothPair M S) (Q : SmoothPair N T) (f : C(M,N)) : Prop :=
  letI := P.cw
  letI := Q.cw
  simple f ∧ SameTorsion P.sub Q.sub f ∧ SimpleOn P.sub Q.sub f

/-- A PL homeomorphism in the given simplex coordinates, simple both on
the ambient complexes and on the chosen ends. The homotopy carries S
into T at every time. -/
def PLComparison {M N : Geometry.Space} {S : Set M} {T : Set N}
    (P : SmoothPair M S) (Q : SmoothPair N T) (f : C(M,N)) : Prop :=
  ∃ e : Structures.PLHomeomorphism P.K Q.K,
    let g := (P.h.symm.trans e.val).trans Q.h
    S = g ⁻¹' T ∧ Preserves P Q ⟨g,g.continuous⟩ ∧
      ∃ H : ContinuousMap.Homotopy (⟨g,g.continuous⟩ : C(M,N)) f,
        ∀ t, MapsTo (fun x => H (t,x)) S T

def pairComparisonSpec : Prop :=
  ∀ {M N : Geometry.Space} {S : Set M} {T : Set N}, Ends M S → Ends N T →
    ∀ (P : SmoothPair M S) (Q : SmoothPair N T) (f : Geometry.Diffeo M N),
      S = f ⁻¹' T → PLComparison P Q ⟨f,f.continuous⟩

def independenceSpec : Prop :=
  ∀ {M : Geometry.Space} {S : Set M}, Ends M S →
    ∀ P Q : SmoothPair M S, Preserves P Q (ContinuousMap.id M)

def diffeomorphismSpec : Prop :=
  ∀ {M N : Geometry.Space} {S : Set M} {T : Set N}, Ends M S → Ends N T →
    ∀ (P : SmoothPair M S) (Q : SmoothPair N T) (f : Geometry.Diffeo M N),
      S = f ⁻¹' T → Preserves P Q ⟨f,f.continuous⟩

def productSpec : Prop :=
  ∀ (B M : Geometry.Space), Geometry.ClosedSpace B →
    ∀ (e : M ≃ₜ B × I) (P : SmoothPair M {x | (e x).2 = 0}),
    ContMDiff M.model (B.model.prod 𝓘(ℝ)) ∞ (fun x => ((e x).1,(e x).2.val)) →
    (∃ g : B × ℝ → M, ContMDiffOn (B.model.prod 𝓘(ℝ)) M.model ∞ g (univ ×ˢ Icc 0 1) ∧
      ∀ x : B × I, g (x.1,x.2.val) = e.symm x) →
    letI := P.cw
    ZeroRelative P.sub
end IndexGeometry.TOP08.Subdivision
