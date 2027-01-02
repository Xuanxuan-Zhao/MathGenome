import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftRealization

noncomputable section
namespace IndexGeometry.TOP08.Subdivision
open Set Structures SimpleSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy DeckSpec SimpleMaps
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped unitInterval Manifold ContDiff

/-- A finite triangulation realizing the given CW decomposition. -/
structure Tri (X : Type) [TopologicalSpace X] [CWStructure X] where
  V : Type
  K : Structures.Complex V
  finite : K.faces.Finite
  h : Triangulation K X
  cells : ∀ n, Cell X n ≃ {s : Finset V // s ∈ K.faces ∧ s.card = n+1}
  interiors : ∀ n c, openCell X n c =
    {x | (h.symm x).val ∈ faceSet (cells n c).val ∧
      ∀ v ∈ (cells n c).val, 0 < (h.symm x).val v}

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y]

/-- The homeomorphism goes from the old complex to its subdivision. -/
def Refines (P : Tri X) (Q : Tri Y) (f : X ≃ₜ Y) : Prop :=
  ∀ s ∈ Q.K.faces, ∃ t ∈ P.K.faces, ∃ a : (Q.V → ℝ) →ᵃ[ℝ] (P.V → ℝ),
    ∀ y : Y, (Q.h.symm y).val ∈ faceSet s →
      (P.h.symm (f.symm y)).val ∈ faceSet t ∧ a (Q.h.symm y).val = (P.h.symm (f.symm y)).val

/-- Compute the subdivision map on the relative skeletal layers, leaving
the pulled-back covering coordinate fixed. -/
def Lifted (A : Subcomplex X) (B : Subcomplex Y) (f : C(X,Y)) (q : C(Y,Z)) (b : Z)
    {U V : Chains (Pi1 Z b)} (a : SimpleMaps.Map U V) : Prop :=
  ∃ (orient : ∀ n, DiskOrientation.{0} n) (l : Choices (q.comp f) b A) (k : Choices q b B)
    (_ : CWStructure (DeckSpec.Space (q.comp f) b)) (_ : CWStructure (DeckSpec.Space q b))
    (P : Frame (q.comp f) b A orient l) (Q : Frame q b B orient k)
    (e : Enumeration P U) (d : Enumeration Q V)
    (F : CellularMap (DeckSpec.Space (q.comp f) b) (DeckSpec.Space q b))
    (h : MapsTo F.map P.B.carrier Q.B.carrier),
    (∀ w, (F.map w).val = (f w.val.1,w.val.2)) ∧ Transport.Realizes e d a F h

def ZeroRelative (A : Subcomplex X) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (p : C(X,Z)) (b : Z),
    P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))) → relative A p b 0

def prismSpec : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    (P : Tri X) (Q : Tri Y) (e : Y ≃ₜ X × I) (A : Subcomplex Y),
    A.carrier = {y | (e y).2 = 0} →
    (∀ s ∈ Q.K.faces, ∃ t ∈ P.K.faces, ∃ a : (Q.V → ℝ) →ᵃ[ℝ] ((P.V → ℝ) × ℝ),
      ∀ y : Y, (Q.h.symm y).val ∈ faceSet s →
        (P.h.symm (e y).1).val ∈ faceSet t ∧
        a (Q.h.symm y).val = ((P.h.symm (e y).1).val,(e y).2.val)) →
    ZeroRelative A

/-- Any union of boundary components, including the empty set. -/
def Ends (M : Geometry.Space) (S : Set M) : Prop :=
  S ⊆ M.model.boundary M ∧ IsClopen (Subtype.val ⁻¹' S : Set ↥(M.model.boundary M))


/-- Coordinate data for extension of scalars, with a signed change of lift
and a permutation in each degree. -/
structure IntegralChange {H G : Type} [Group H] [Group G]
    (φ : H →* G) (A : BasedComplex H) (K : BasedComplex G) where
  idx : ∀ i, Fin (A.r i) ≃ Fin (K.r i)
  w : ∀ i, Fin (A.r i) → Transport.Weight G
  bd : ∀ i j k,
    Transport.unit (w (i+1) j) * K.d i (Pi.single (idx (i+1) j) 1) (idx i k) =
      MonoidAlgebra.mapDomainRingHom ℤ φ (A.d i (Pi.single j 1) k) * Transport.unit (w i k)

/-- Build up a finite filtration one extension at a time. A leaf is
a complex extended from the trivial group, allowing weights on the lifts. -/
inductive IntegralFiltration {G : Type} [Group G] : BasedComplex G → Prop where
  | integral {H : Type} [Group H] [Subsingleton H] {K : BasedComplex G}
      (A : BasedComplex H) (φ : H →* G) (a : IntegralChange φ A K) :
      IntegralFiltration K
  | extension {A K B : BasedComplex G} (e : BasedComplex.Extension A K B)
      (he : e.Based) (ha : IntegralFiltration A) (hb : IntegralFiltration B) :
      IntegralFiltration K

/-- Remaining geometric step in the subdivision comparison. -/
def filteredCones : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    (P : Tri X) (Q : Tri Y) (f : X ≃ₜ Y), Refines P Q f →
    ∀ (A : Subcomplex X) (B : Subcomplex Y), A.carrier = f ⁻¹' B.carrier →
    ∀ {Z : Type} [TopologicalSpace Z] (q : C(Y,Z)) (b : Z),
    P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))) →
    ∀ {U V : Chains (Pi1 Z b)} (a : SimpleMaps.Map U V),
      Lifted A B ⟨f,f.continuous⟩ q b a →
      ∃ K : BasedComplex (Pi1 Z b), Nonempty (Cone a K) ∧ IntegralFiltration K

/-- A common linear refinement compatible with the specified subspaces. -/
def CommonPair (P : Tri X) (Q : Tri Y) (f : X ≃ₜ Y)
    (_A : Subcomplex X) (B : Subcomplex Y) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CWStructure Z) (R : Tri Z) (g : Y ≃ₜ Z)
    (D : Subcomplex Z), Refines P R (f.trans g) ∧ Refines Q R g ∧ B.carrier = g ⁻¹' D.carrier

open KTheoryFoundations.RelativeObstructionStages in
def commonRefinement : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    (P : Tri X) (Q : Tri Y) (f : X ≃ₜ Y),
    (∃ e : PLHomeomorphism P.K Q.K, ∀ x : X, Q.h (e.val (P.h.symm x)) = f x) →
    ∀ (A : Subcomplex X) (B : Subcomplex Y), A.carrier = f ⁻¹' B.carrier →
    CommonPair P Q f A B ∧
    ∀ y : Y, ∃ (C : Subcomplex X) (D : Subcomplex Y),
      D.carrier = connectedComponent y ∧ C.carrier = f ⁻¹' D.carrier ∧
      let := subcomplexCWStructure C
      let := subcomplexCWStructure D
      ∃ (U : Tri C) (V : Tri D) (e : C ≃ₜ D), (∀ x, (e x).val = f x.val) ∧
      ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CWStructure Z) (R : Tri Z) (g : D ≃ₜ Z),
        Refines U R (e.trans g) ∧ Refines V R g

open scoped Manifold
def productTriangulation : Prop :=
  ∀ (B M : Geometry.Space), Geometry.ClosedSpace B →
    ∀ (e : M ≃ₜ B × I), CompactSpace M →
    ContMDiff M.model (B.model.prod 𝓘(ℝ)) ∞ (fun x => ((e x).1,(e x).2.val)) →
    (∃ g : B × ℝ → M, ContMDiffOn (B.model.prod 𝓘(ℝ)) M.model ∞ g (univ ×ˢ Icc 0 1) ∧
      ∀ x : B × I, g (x.1,x.2.val) = e.symm x) →
    Ends M {x | (e x).2 = 0} ∧
    ∃ (P : SmoothPair B ∅) (Q : SmoothPair M {x | (e x).2 = 0}),
      ∀ s ∈ Q.K.faces, ∃ t ∈ P.K.faces, ∃ a : (Q.V → ℝ) →ᵃ[ℝ] ((P.V → ℝ) × ℝ),
        ∀ y : M, (Q.h.symm y).val ∈ faceSet s →
          (P.h.symm (e y).1).val ∈ faceSet t ∧
          a (Q.h.symm y).val = ((P.h.symm (e y).1).val,(e y).2.val)

def smoothTransport : Prop :=
  ∀ {M N : Geometry.Space} {S : Set M} (P : SmoothPair M S) (f : Geometry.Diffeo M N),
    SmoothTriangulation (patches N.presentation.smoothStructure.val) P.K
      (P.h.trans f.toHomeomorph)


namespace ToolsSpec
open BasedComplex

def finiteCells : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X], Tri X → Finite (Σ n, Cell X n)

def cellular : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {P : Tri X} {Q : Tri Y} {f : X ≃ₜ Y}, Refines P Q f → IsCellular f

def zero : Prop :=
  ∀ {G : Type} [Group G] {K : BasedComplex G}, IntegralFiltration K →
    ∀ (L : K.Split) (P : Presentation L), value L P = 0

def coneZero : Prop :=
  ∀ {G : Type} [Group G] {U V : Chains G} {a : SimpleMaps.Map U V}
    {K : BasedComplex G}, Cone a K → IntegralFiltration K → SimpleMaps.torsion a 0

def relativeZero : Prop :=
  ∀ {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure X]
    {A : Subcomplex X} {p : C(X,Z)} {b : Z} {K : BasedComplex (Pi1 Z b)},
    Presents A p b K → IntegralFiltration K → relative A p b 0

def realizeTri : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {V : Type} [T2Space X] (K : Structures.Complex V),
    K.faces.Finite → ∀ h : Triangulation K X,
    ∃ (c : CWStructure X) (cells : ∀ n, c.toCellStructure.Cell n ≃
      {s : Finset V // s ∈ K.faces ∧ s.card = n+1}),
      let := c
      ∀ n j, openCell X n j = {x | (h.symm x).val ∈ faceSet (cells n j).val ∧
        ∀ i ∈ (cells n j).val, 0 < (h.symm x).val i}

def carrierOfCells : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] (S : Set X), IsClosed S →
    (∀ n j, (openCell X n j ∩ S).Nonempty → openCell X n j ⊆ S) →
    ∃ A : Subcomplex X, A.carrier = S

def subcomplex : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] (P : Tri X) (D : Set X), IsClosed D →
    ∀ L : Structures.Complex P.V,
    (∀ x : ↥(realization P.K), x.val ∈ realization L ↔ P.h x ∈ D) →
    ∀ S : Set X, S ⊆ D → IsClopen (Subtype.val ⁻¹' S : Set ↥D) →
    ∃ A : Subcomplex X, A.carrier = S

end ToolsSpec
end IndexGeometry.TOP08.Subdivision
