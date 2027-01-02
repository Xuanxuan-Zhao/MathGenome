import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SimpleMaps

noncomputable section
namespace IndexGeometry.TOP08.KernelSpec
open SimpleMaps DeckSpec P202.Cellular P202Specs.Topology JointTopology.Homotopy
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {C D K A B : Chains G}

def Standard {a b c : ℕ}
    (e : ((Fin a → ℤ[G]) × (Fin b → ℤ[G])) ≃ₗ[ℤ[G]] (Fin c → ℤ[G])) :=
  ∃ σ : (Fin a ⊕ Fin b) ≃ Fin c,
    (∀ j, e (Pi.single j 1,0) = Pi.single (σ (.inl j)) 1) ∧
    ∀ j, e (0,Pi.single j 1) = Pi.single (σ (.inr j)) 1

/-- The differential on the desuspension is minus the cone differential. -/
structure Fiber (f : Map C D) (K : Chains G) where
  e : ∀ i, (D.V (i+1) × C.V i) ≃ₗ[ℤ[G]] K.V i
  basis : ∀ i, Standard (e i)
  bd : ∀ i y x, K.d i (e (i+1) (y,x)) =
    e i (-(D.d (i+1) y + f.app (i+1) x), C.d i x)

def ExistsFiber : Prop := ∀ {G : Type u} [Group G] {C D : Chains G} (f : Map C D),
  ∃ K, Nonempty (Fiber f K)

/-- The same coordinates read as right columns. -/
def col {n : ℕ} (x : Fin n → ℤ[G]) := fun i => bar (x i)

def Columns : Prop := ∀ {G : Type u} [Group G] {n m : ℕ}
    (a : (Fin n → ℤ[G]) →ₗ[ℤ[G]] (Fin m → ℤ[G])) (x : Fin n → ℤ[G]),
    (∀ g : G, ∀ j, col (MonoidAlgebra.single g⁻¹ (1 : ℤ) • x) j =
      col x j * MonoidAlgebra.single g 1) ∧
    ∀ j, col (a x) j = ∑ i, bar (a (Pi.single i 1) j) * col x i

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y]

/-- Take both subcomplexes empty for absolute chains. The map p permits
restriction to a boundary component with the ambient coefficients. -/
def Relative (f : C(X,Y)) (p : C(Y,Z)) (b : Z) (A : Subcomplex X) (B : Subcomplex Y)
    {U V : Chains (Pi1 Z b)} (a : Map U V) (K : Chains (Pi1 Z b)) : Prop :=
  Nonempty (Fiber a K) ∧
  ∃ (ω : ∀ n, DiskOrientation.{u} n) (l : Choices (p.comp f) b A) (k : Choices p b B)
    (_ : CWStructure (DeckSpec.Space (p.comp f) b)) (_ : CWStructure (DeckSpec.Space p b))
    (P : Frame (p.comp f) b A ω l) (Q : Frame p b B ω k)
    (e : Enumeration P U) (d : Enumeration Q V)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n),
    inducedRows P Q f m ∧ ∀ (n : ℕ) i j,
      a.app n (Pi.single i 1) j = m n (Finsupp.single (e.index n i) 1) (d.index n j)

def Lifted : Prop := ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CWStructure X] [CWStructure Y] [CWStructure Z] [ConnectedSpace Z]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : C(X,Y)) (p : C(Y,Z)) (b : Z) (A : Subcomplex X) (B : Subcomplex Y),
    IsCellular f → Set.MapsTo f A.carrier B.carrier →
    ∃ (U V : Chains (Pi1 Z b)) (a : Map U V) (K : Chains (Pi1 Z b)), Relative f p b A B a K

/-- A based short exact sequence, expressed in graded splitting coordinates. -/
structure Seq (A C B : Chains G) where
  e : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] C.V i
  basis : ∀ i, Standard (e i)
  inc : ∀ i x, C.d i (e (i+1) (x,0)) = e i (A.d i x,0)
  proj : ∀ i x y, ((e i).symm (C.d i (e (i+1) (x,y)))).2 = B.d i y

def Seq.quot (S : Seq A C B) : Map C B :=
  ⟨fun i => LinearMap.snd _ _ _ ∘ₗ (S.e i).symm.toLinearMap, by
    intro i z
    obtain ⟨⟨x,y⟩,rfl⟩ := (S.e (i+1)).surjective z
    simpa using (S.proj i x y).symm⟩

/-- Apply to the cellular sequences of (X,A) or (A,B) ⊂ (X,B) with quotient (X,A). -/
def Sequences : Prop := ∀ {G : Type u} [Group G] {A C B U D V L K R : Chains G}
    (S : Seq A C B) (T : Seq U D V) (a : Map A U) (f : Map C D) (b : Map B V),
    (∀ i x, f.app i (S.e i (x,0)) = T.e i (a.app i x,0)) →
    (∀ i x y, ((T.e i).symm (f.app i (S.e i (x,y)))).2 = b.app i y) →
    ∀ (l : Fiber a L) (k : Fiber f K) (r : Fiber b R),
    ∃ E : Seq L K R, ∀ i u x v y, E.e i (l.e i (u,x),r.e i (v,y)) =
      k.e i (T.e (i+1) (u,v), S.e i (x,y))

def Deletion : Prop := ∀ {G : Type u} [Group G] {C D L K R : Chains G}
    (f : Map C D), torsion f 0 → Fiber f L → ∀ S : Seq L K R, torsion S.quot 0

/-- Relative interval product in endpoint and prism bases. With E the
suspended base chains, the endpoint is E[i+1] and the reversed prism E[i]. -/
def Product : Prop := ∀ {G : Type u} [Group G] {E D C K : Chains G},
    Fiber (identity E) D → ∀ (f : Map C D) (k : Fiber f K),
    ∃ q : Map K C, torsion q 0 ∧ ∀ i y x, q.app i (k.e i (y,x)) = x

end IndexGeometry.TOP08.KernelSpec
