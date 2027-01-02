import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SimpleMaps
noncomputable section
namespace IndexGeometry.TOP08.SimpleMaps
open scoped MonoidAlgebra
universe u
open P202.Cellular P202Specs.Topology P202.Topology
open JointTopology.Homotopy JointTopology.CellComparison JointTopology.CellChains
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open CategoryTheory DeckSpec SubgroupCover
namespace GeometryRows
open DeckSpec JointTopology.CellChains JointTopology.Homotopy
open KTheoryFoundations.EquivariantPrismChainsSpec
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {b : Z} {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{u} n} {l : Choices p b A}
    [CWStructure (DeckSpec.Space p b)]
def readRows {n k : ℕ} (idx : Fin k ≃ RelCell A n) :
    Rows b A n ≃ₗ[ℤ[Pi1 Z b]] (Fin k → ℤ[Pi1 Z b]) := by
  letI : Finite (RelCell A n) := Finite.of_equiv _ idx
  exact (Finsupp.linearEquivFunOnFinite _ _ _).trans (LinearEquiv.funCongrLeft _ _ idx)

end GeometryRows
namespace Transport
variable {G H : Type u} [Group G] [Group H]
abbrev Weight (H : Type u) := ℤˣ × H
def unit (w : Weight H) : ℤ[H] := MonoidAlgebra.single w.2 (w.1 : ℤ)

def Monomial {C D : Chains G} (a : SimpleMaps.Map C D) : Prop :=
  ∃ (e : ∀ i, Fin (C.r i) ≃ Fin (D.r i)) (w : ∀ i, Fin (C.r i) → Weight G),
    ∀ i j, a.app i (Pi.single j 1) = Transport.unit (w i j) • Pi.single (e i j) 1

variable {X Y Z : Type u} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X,Y)} {q : C(X,Z)} {b : Y} {c : Z}
    {A : Subcomplex X} {ω η : ∀ n, DiskOrientation.{u} n}
    {l : Choices p b A} {k : Choices q c A}

structure Over (p : C(X,Y)) (q : C(X,Z)) (b : Y) (c : Z) (φ : Pi1 Y b →* Pi1 Z c) where
  map : C(DeckSpec.Space p b,DeckSpec.Space q c)
  base : ∀ x, (map x).val.1 = x.val.1
  equiv : ∀ g x, map (move g x) = move (φ g) (map x)

variable {φ : Pi1 Y b →* Pi1 Z c}
section
variable [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q c)]
    (P : Frame p b A ω l) (Q : Frame q c A η k)
    (F : Over p q b c φ)


open Set in
def Over.cell : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q c) :=
  ⟨F.map,by
    intro d x hx
    obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,z,hz⟩ := mem_iUnion.mp h
    obtain ⟨u,rfl⟩ := (P.allCells n).surjective i
    obtain ⟨a,ha⟩ := u.property
    have hq : F.map x ∈ ⋃ (m : ℕ) (j : Cell (DeckSpec.Space q c) m),
        openCell (DeckSpec.Space q c) m j := by rw [CWStructure.cover]; trivial
    obtain ⟨m,j,y,hy⟩ := mem_iUnion₂.mp hq
    obtain ⟨v,rfl⟩ := (Q.allCells m).surjective j
    obtain ⟨a',ha'⟩ := v.property
    have eq : (⟨m,a'⟩ : Σ k, Cell X k) = ⟨n,a⟩ := by
      unfold interiorMap at hz hy
      rw [P.charts] at hz
      rw [Q.charts] at hy
      apply CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x.val.1
      · exact ⟨y,(ha' _).symm.trans ((congrArg (DeckSpec.projection q c) hy).trans (F.base x))⟩
      · exact ⟨z,(ha _).symm.trans (congrArg (DeckSpec.projection p b) hz)⟩
    exact mem_iUnion₂.mpr ⟨m,(show n = m from congrArg Sigma.fst eq.symm) ▸ hn,
      mem_iUnion.mpr ⟨_,y,hy⟩⟩⟩

theorem Over.stable : Set.MapsTo (Over.cell P Q F).map P.B.carrier Q.B.carrier := by
  intro x hx
  rw [P.carrier] at hx
  rw [Q.carrier]
  change (F.map x).val.1 ∈ A.carrier
  rw [F.base]
  exact hx

def push (n : ℕ) := layerPush P.B Q.B (Over.cell P Q F) (Over.stable P Q F) n
end
open GeometryRows
set_option backward.isDefEq.respectTransparency false
section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {q : C(Y,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y}
    {l : Choices p b A} {k : Choices q b B}
    {ω η : ∀ n, DiskOrientation.{u} n}
    {P : Frame p b A ω l} {Q : Frame q b B η k}
    {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)

def coord (n : ℕ) : group P.B ℤ ℤ n ≃+ U.V n :=
  (P.coord n).trans (readRows (e.index n)).toAddEquiv

def Realizes (a : SimpleMaps.Map U V) (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : Set.MapsTo F.map P.B.carrier Q.B.carrier) : Prop :=
  ∀ (n : ℕ) x, a.app n (coord e n x) = coord d n (layerPush P.B Q.B F h n x)
end
end Transport
open GeometryRows Transport
open KTheoryFoundations.EquivariantPrismChainsSpec

def readRows_singleSpec : Prop :=
  ∀ {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure X] {b : Z} {A : Subcomplex X}
    {n k : ℕ} (idx : Fin k ≃ RelCell A n) (j : Fin k),
    readRows (b := b) idx (Finsupp.single (idx j) 1) = Pi.single j 1

def enumerateSpec : Prop :=
  ∀ {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure X]
    {p : C(X,Z)} {b : Z} {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{u} n} {l : Choices p b A}
    [CWStructure (DeckSpec.Space p b)]
    [Finite (Σ n, Cell X n)] (P : Frame p b A ω l),
    ∃ C : Chains (Pi1 Z b), Nonempty (Enumeration P C)

def enumBoundarySpec : Prop :=
  ∀ {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure X]
    {p : C(X,Z)} {b : Z} {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{u} n} {l : Choices p b A}
    [CWStructure (DeckSpec.Space p b)] {U : Chains (Pi1 Z b)} {P : Frame p b A ω l}
    (e : Enumeration P U) (n : ℕ) (x : Rows b A (n+1)),
    U.d n (readRows (e.index (n+1)) x) = readRows (e.index n) (P.diff n x)

def frameExistsSpec : Prop :=
  ∀ {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure X]
    (p : C(X,Z)) (b : Z) (A : Subcomplex X)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (ω : ∀ n, DiskOrientation.{u} n),
    ∃ (_ : CWStructure (DeckSpec.Space p b)) (l : Choices p b A), Nonempty (Frame p b A ω l)

def enumAppSpec : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {b : Z} {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{u} n} {l : Choices p b A}
    [CWStructure (DeckSpec.Space p b)]
    {U V : Chains (Pi1 Z b)} {P : Frame p b A ω l}
    {q : C(Y,Z)} {B : Subcomplex Y} {k : Choices q b B}
    [CWStructure (DeckSpec.Space q b)]
    {η : ∀ n, DiskOrientation.{u} n} {R : Frame q b B η k} (e : Enumeration P U) (d : Enumeration R V)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n)
    (a : SimpleMaps.Map U V)
    (ha : ∀ (n : ℕ) i j, a.app n (Pi.single i 1) j =
      m n (Finsupp.single (e.index n i) 1) (d.index n j))
    (n : ℕ) (x : Rows b A n), a.app n (readRows (e.index n) x) = readRows (d.index n) (m n x)

def generatorSpec : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X,Y)} {q : C(X,Z)} {b : Y} {c : Z}
    {A : Subcomplex X} {ω η : ∀ n, DiskOrientation.{u} n}
    {l : Choices p b A} {k : Choices q c A}
    {φ : Pi1 Y b →* Pi1 Z c}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q c)]
    (P : Frame p b A ω l) (Q : Frame q c A η k)
    (F : Over p q b c φ)
    (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Z c))))
    (n : ℕ) (i : RelCell A n),
    ∃ w : Weight (Pi1 Z c),
      Q.coord n (Transport.push P Q F n ((P.coord n).symm (Finsupp.single i 1))) =
        Finsupp.single i (Transport.unit w)

def monoEquivSpec : Prop :=
  ∀ {G : Type u} [Group G] {C D : Chains G}
    (f : Map C D) (e : ∀ i, Fin (C.r i) ≃ Fin (D.r i))
    (w : ∀ i, Fin (C.r i) → Weight G)
    (h : ∀ i j, f.app i (Pi.single j 1) = Transport.unit (w i j) • (Pi.single (e i j) 1 : D.V i)),
    Equivalence f

def realizeSpec : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {q : C(Y,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y}
    {l : Choices p b A} {k : Choices q b B}
    {ω η : ∀ n, DiskOrientation.{u} n}
    {P : Frame p b A ω l} {Q : Frame q b B η k}
    {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)
    (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : Set.MapsTo F.map P.B.carrier Q.B.carrier)
    (hf : ∀ g x, F.map (move g x) = move g (F.map x)),
    ∃ a, Realizes e d a F h

def realizeHomotopySpec : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {q : C(Y,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y}
    {l : Choices p b A} {k : Choices q b B}
    {ω η : ∀ n, DiskOrientation.{u} n}
    {P : Frame p b A ω l} {Q : Frame q b B η k}
    {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)
    {a c : SimpleMaps.Map U V}
    {F H : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b)}
    {h : Set.MapsTo F.map P.B.carrier Q.B.carrier} {j : Set.MapsTo H.map P.B.carrier Q.B.carrier}
    (ha : Realizes e d a F h) (hc : Realizes e d c H j)
    (K : P202Specs.PrismHomotopy.PairHomotopy (onTotal P.B Q.B F h) (onTotal P.B Q.B H j))
    (he : ∀ g t x, K.homotopy (t,(P.action.act g).map x) =
      (Q.action.act g).map (K.homotopy (t,x))), Homotopic a c

def overMonomialSpec : Prop :=
  ∀ {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    [CWStructure X] {p q : C(X,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {l : Choices p b A} {k : Choices q b A}
    {ω η : ∀ n, DiskOrientation.{u} n}
    {P : Frame p b A ω l} {Q : Frame q b A η k}
    {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)
    (F : Over p q b b (MonoidHom.id _))
    (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Z b)))),
    ∃ a, Realizes e d a (Over.cell P Q F) (Over.stable P Q F) ∧ Monomial a

def realizeEntriesSpec : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {q : C(Y,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y}
    {l : Choices p b A} {k : Choices q b B}
    {ω η : ∀ n, DiskOrientation.{u} n}
    {P : Frame p b A ω l} {Q : Frame q b B η k}
    {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)
    (a : SimpleMaps.Map U V)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n)
    (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : Set.MapsTo F.map P.B.carrier Q.B.carrier)
    (hm : ∀ n x, m n (P.coord n x) = Q.coord n (layerPush P.B Q.B F h n x))
    (ha : ∀ (n : ℕ) i j, a.app n (Pi.single i 1) j =
      m n (Finsupp.single (e.index n i) 1) (d.index n j)), Realizes e d a F h

def realizeCompSpec : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {q : C(Y,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y}
    {l : Choices p b A} {k : Choices q b B}
    {ω η : ∀ n, DiskOrientation.{u} n}
    {P : Frame p b A ω l} {Q : Frame q b B η k}
    {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)
    {W : Type u} [TopologicalSpace W] [CWStructure W] {r : C(W,Z)}
    [CWStructure (DeckSpec.Space r b)] {J : Subcomplex W} {s : Choices r b J}
    {δ : ∀ n, DiskOrientation.{u} n} {T : Frame r b J δ s} {L : Chains (Pi1 Z b)}
    (j : Enumeration T L) {a : SimpleMaps.Map U V} {c : SimpleMaps.Map V L}
    {F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b)}
    {H : CellularMap (DeckSpec.Space q b) (DeckSpec.Space r b)}
    {h : Set.MapsTo F.map P.B.carrier Q.B.carrier}
    {k' : Set.MapsTo H.map Q.B.carrier T.B.carrier}
    (ha : Realizes e d a F h) (hc : Realizes d j c H k'),
    Realizes e j (SimpleMaps.comp c a) (H.comp F) (k'.comp h)
end IndexGeometry.TOP08.SimpleMaps
