import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_1

noncomputable section
namespace IndexGeometry.TOP08.SimpleMaps
open P202.Cellular P202Specs.Topology P202.Topology.MappingCylinder
open JointTopology.Homotopy DeckSpec
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped MonoidAlgebra
universe u

variable {G : Type u} [Group G]

/-- Bounded based free chains, without an exactness assumption. -/
structure Chains (G : Type u) [Group G] where
  r : ℤ → ℕ
  bounded : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0
  d : ∀ i : ℤ, (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G])
  dd : ∀ i x, d i (d (i+1) x) = 0

abbrev Chains.V (C : Chains G) (i : ℤ) := Fin (C.r i) → ℤ[G]

structure Map (C D : Chains G) where
  app : ∀ i, C.V i →ₗ[ℤ[G]] D.V i
  comm : ∀ i x, D.d i (app (i+1) x) = app i (C.d i x)

variable {C D E : Chains G}
def identity (C : Chains G) : Map C C := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
def comp (g : Map D E) (f : Map C D) : Map C E :=
  ⟨fun i => (g.app i).comp (f.app i), by
    intro i x
    simp only [LinearMap.comp_apply, g.comm, f.comm]⟩

def Homotopic (f g : Map C D) : Prop :=
  ∃ h : ∀ i, C.V i →ₗ[ℤ[G]] D.V (i+1),
    ∀ i x, g.app (i+1) x = f.app (i+1) x + D.d (i+1) (h (i+1) x) + h i (C.d i x)

def Equivalence (f : Map C D) : Prop :=
  ∃ g : Map D C, Homotopic (comp g f) (identity C) ∧ Homotopic (comp f g) (identity D)

/-- Degree i+1 has the ordered bases of D in degree i+1 and C in degree i,
interleaved in any order. -/
structure Cone (f : Map C D) (K : BasedComplex G) where
  e : ∀ i, (D.V (i+1) × C.V i) ≃ₗ[ℤ[G]] K.V (i+1)
  basis : ∀ i, ∃ σ : (Fin (D.r (i+1)) ⊕ Fin (C.r i)) ≃ Fin (K.r (i+1)),
    (∀ j, e i (Pi.single j 1,0) = Pi.single (σ (.inl j)) 1) ∧
    ∀ j, e i (0,Pi.single j 1) = Pi.single (σ (.inr j)) 1
  boundary : ∀ i y x, K.d (i+1) (e (i+1) (y,x)) =
    e i (D.d (i+1) y + f.app (i+1) x,-C.d i x)

def torsion (f : Map C D) (t : Wh G) : Prop :=
  ∃ (K : BasedComplex G) (_ : Cone f K) (L : K.Split) (P : BasedComplex.Presentation L),
    BasedComplex.value L P = t

def ChainExistence : Prop := ∀ {G : Type u} [Group G] {C D : Chains G} (f : Map C D),
  Equivalence f → ∃! t, torsion f t

def ChainHomotopy : Prop := ∀ {G : Type u} [Group G] {C D : Chains G} (f g : Map C D),
  Homotopic f g → ∀ t, torsion f t ↔ torsion g t

def ChainComposition : Prop := ∀ {G : Type u} [Group G] {C D E : Chains G}
  (f : Map C D) (g : Map D E) (s t : Wh G),
  torsion f s → torsion g t → torsion (comp g f) (t+s)

def ChainInverse : Prop := ∀ {G : Type u} [Group G] {C D : Chains G} (f : Map C D) (g : Map D C),
  Homotopic (comp g f) (identity C) → Homotopic (comp f g) (identity D) →
    torsion f 0 → torsion g 0

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] [CWStructure Z]

/-- Enumerations of the lifted cellular bases of an absolute complex. -/
structure Enumeration {p : C(X,Z)} {b : Z} {A : Subcomplex X}
    [CWStructure (DeckSpec.Space p b)] {ω : ∀ n, DiskOrientation.{u} n} {l : Choices p b A}
    (P : Frame p b A ω l) (C : Chains (Pi1 Z b)) where
  negative : ∀ i, i < 0 → C.r i = 0
  index : ∀ n : ℕ, Fin (C.r n) ≃ RelCell A n
  diff : ∀ (n : ℕ) i j, C.d n (Pi.single i 1) j =
    P.diff n (Finsupp.single (index (n+1) i) 1) (index n j)

def lifted (f : C(X,Y)) (b : Y) {C D : Chains (Pi1 Y b)} (a : Map C D) : Prop :=
  ∃ (A : Subcomplex X) (B : Subcomplex Y), A.carrier = ∅ ∧ B.carrier = ∅ ∧
  ∃ (ω : ∀ n, DiskOrientation.{u} n) (l : Choices f b A) (k : Choices (ContinuousMap.id Y) b B)
    (_ : CWStructure (DeckSpec.Space f b)) (_ : CWStructure (IdSpace b))
    (P : Frame f b A ω l) (R : Frame (ContinuousMap.id Y) b B ω k)
    (e : Enumeration P C) (d : Enumeration R D)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Y b]] Rows b B n),
    inducedRows P R f m ∧ ∀ (n : ℕ) i j,
      a.app n (Pi.single i 1) j = m n (Finsupp.single (e.index n i) 1) (d.index n j)

def Cylinder : Prop := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : ContinuousMap.HomotopyEquiv X Y) (hf : IsCellular f.toFun) (b : Y),
    letI := Cells.cwStructure f.toFun hf
    (∃ (C D : Chains (Pi1 Y b)) (a : Map C D), lifted f.toFun b a) ∧
    ∀ {C D : Chains (Pi1 Y b)} (a : Map C D), lifted f.toFun b a →
      Equivalence a ∧ ∀ t, (SimpleSpec.relative (bottomSubcomplex f.toFun hf)
        (retract f.toFun) b t ↔ torsion a t) ∧ (torsion a t ↔ SimpleSpec.torsion f.toFun b t)

def Existence : Prop := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : ContinuousMap.HomotopyEquiv X Y) (b : Y), ∃! t, SimpleSpec.torsion f.toFun b t

def Invariance : Prop := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (f g : C(X,Y)), f.Homotopic g →
    ∀ b t, SimpleSpec.torsion f b t ↔ SimpleSpec.torsion g b t

def Composition : Prop := ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CWStructure X] [CWStructure Y] [CWStructure Z]
    (f : C(X,Y)) (g : C(Y,Z)) (b : Y) (s : Wh (Pi1 Y b)) (t : Wh (Pi1 Z (g b))),
    SimpleSpec.torsion f b s → SimpleSpec.torsion g (g b) t →
      SimpleSpec.torsion (g.comp f) (g b) (t + Wh.map (inducedAt g b) s)

def Inverse : Prop := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (f : ContinuousMap.HomotopyEquiv X Y),
    SimpleSpec.simple f.toFun → SimpleSpec.simple f.invFun

end IndexGeometry.TOP08.SimpleMaps
