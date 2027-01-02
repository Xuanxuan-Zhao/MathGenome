import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ConeSwitch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CutExteriorCap

noncomputable section
namespace IndexGeometry.TOP08.SeamTopSpec
open SimpleMaps KernelSpec Preferred KernelGeneratorsSpec TubeSpec
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages
open P202Specs.RelativeSingularChains P202Specs.SingularChains CategoryTheory
open DualCells
open KernelDualitySpec (readFace)
open scoped Classical MonoidAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {k m : ℕ}

def inc {A B C : Chains G} (r : Seq A B C) : SimpleMaps.Map A B :=
  ⟨fun i => (r.e i).toLinearMap.comp (LinearMap.inl _ _ _), r.inc⟩

/-- A simple map from the direct sum of the two based stalks.
The order in degree k is meridians followed by longitudes. -/
structure Product (K : Chains G) (k m : ℕ) where
  T : Chains G
  H : Chains G
  sum : Chains G
  top : Stalk T (2*k)
  mid : Stalk H k
  topIndex : Fin m ≃ Fin (T.r (2*k))
  midIndex : Fin (m+m) ≃ Fin (H.r k)
  split : Seq T sum H
  zero : ∀ i, sum.d i = 0
  map : SimpleMaps.Map sum K
  simple : torsion map 0

namespace Product
variable {K : Chains G} (c : Product K k m)

def inTop : SimpleMaps.Map c.T K := SimpleMaps.comp c.map (inc c.split)

def fund (i : Fin m) : K.V (2*k) :=
  c.inTop.app (2*k) (Pi.single (c.topIndex i) 1)

def middle : (Fin (m+m) → ℤ[G]) →ₗ[ℤ[G]] K.V k :=
  (c.map.app k).comp ((c.split.e k).toLinearMap.comp
    ((LinearMap.inr _ _ _).comp (LinearMap.funLeft _ _ c.midIndex.symm)))

end Product

/-- Generator in integral homology relative to the empty set, with either orientation. -/
def Generator {Z : Type} [TopologicalSpace Z] {n : ℕ} (z : ZChain Z n) : Prop :=
  let F : Pair := ⟨TopCat.of Z, ∅⟩
  let L := (relativeFunctor (chainFunctor ℤ ℤ)).obj F
  relCycle ∅ z ∧ ∃ (u : L.cycles n) (o : ℤ ≃ₗ[ℤ] L.homology n),
    L.iCycles n u = (P202Specs.RelativeSingularChains.projection (chainFunctor ℤ ℤ) F).f n z ∧
    L.homologyπ n u = o 1

/-- Read the product and its two axes on the given seam, all on the sheet
marked by the prescribed vertex disk. No product CW structure is required. -/
def Geometric {M : Manifold} [CWStructure M] {Y : Type} [TopologicalSpace Y]
    [CWStructure Y] {b : Y} {s : Arrow (Pi1 Y b)}
    (a : Fin m → Tube M (k+1) (k+1)) (S : Subcomplex M) (ω : Orientations)
    (h : C(M,Y)) (γ : Bases M b s) (c : Product s.ker k m)
    (v : Fin m → Y) (idx : Fin m ≃ Fin (s.dst.r 0)) : Prop :=
  letI := subcomplexCWStructure S
  let p := h.comp (TubeSpec.Conclusion.inclusion S)
  let O := P202.Topology.emptySubcomplex S
  let H := CoreSpec.Sphere (k+1)
  let W := DeckSpec.Space p b
  ∃ (u : Choices p b O) (_ : CWStructure W)
    (P : Frame p b O ω u) (r : Enumeration P s.src),
    (∀ n j z, γ.1 n j z = ((characteristic S n (r.index n j).val z).val,
      ((u n (r.index n j)).val z).val.2)) ∧
    let read := fun (n : ℕ) (z : ZChain W n) (j : Fin (s.src.r n)) =>
      z.sum fun t g => g • readFace (X := TopCat.of S) (Y := TopCat.of Y) r n t j
    ∀ i, ∃ (w : HCover.Spec.Total b) (L : C(H × H,W))
      (o : H) (gm gl : ZChain H k) (z : ZChain (H × H) (2*k)),
      (∀ t, γ.2 0 (idx i) t = (v i,w)) ∧
      (∀ t, ((L t).val.1.val,(L t).val.2) = (attach (a i) (t.1,rim t.2),w)) ∧
      Generator gm ∧ Generator gl ∧ Generator z ∧
      let mer : C(H,H × H) := ⟨fun x => (o,x), continuous_const.prodMk continuous_id⟩
      let lon : C(H,H × H) := ⟨fun x => (x,o), continuous_id.prodMk continuous_const⟩
      c.middle (Pi.single (Fin.castAdd m i) 1) =
        s.model.e k (0,read k (SmoothPDSpec.push (L.comp mer) k gm)) ∧
      c.middle (Pi.single (Fin.natAdd m i) 1) =
        s.model.e k (0,read k (SmoothPDSpec.push (L.comp lon) k gl)) ∧
      c.fund i = s.model.e (2*k) (0, reindex s.src (by omega : ((2*k : ℕ) : ℤ) = 2*k)
        (read (2*k) (SmoothPDSpec.push L (2*k) z)))

/-- A split model D ⊕ T^∨[2k+1] for the full shifted dual of B.
The comparison goes from the dual to the split model. -/
structure Switch (T B D : Chains G) (k : ℕ) where
  E : Chains G
  F : Chains G
  W : Chains G
  dual : Preferred.Dual (2*k+1) B E
  vertices : Preferred.Dual (2*k+1) T F
  split : Seq D W F
  bd : ∀ i x y, W.d i (split.e (i+1) (x,y)) = split.e i (D.d i x,0)
  toSplit : SimpleMaps.Map E W
  simple : torsion toSplit 0
  equiv : SimpleMaps.Equivalence toSplit

def sign (i : ℤ) : ℤ := (-1 : ℤ)^((i%2).toNat)

def ev {a b : ℕ} (I : Fin a ≃ Fin b) (u : Fin b → ℤ[G]) (x : Fin a → ℤ[G]) :=
  ∑ j, u (I j) * DeckSpec.bar (x j)

namespace Switch
variable {T B D : Chains G} (a : Switch T B D k)

def proj (i : ℤ) (x : a.E.V i) : D.V i := ((a.split.e i).symm (a.toSplit.app i x)).1

def lastMap : SimpleMaps.Map a.E a.F := SimpleMaps.comp a.split.quot a.toSplit

/-- A homotopy on the entire dual, including the shifted target coordinate. -/
def adjoint (t : SimpleMaps.Map T B) : Prop :=
  ∃ u : SimpleMaps.Map a.E a.F, SimpleMaps.Homotopic a.lastMap u ∧
    ∀ (i j : ℤ) (h : i+j=2*k+1) x y,
      ev (a.vertices.index i j h) (u.app j y) x = ev (a.dual.index i j h) y (t.app i x)

end Switch

section Boundary
variable {s B R L D : Arrow G} {T Z : Chains G}

/-- A pure functional on the fibre evaluates on the source coordinate alone.
Normalize the conversion from the signed front-cap dual to the unsigned
dual at cochain degree k. -/
def Pure (a : Switch T B.ker D.ker k) (p : SmoothPDSpec.Dual (2*k+1) B.src Z)
    (i j : ℤ) (h : i+j=2*k+1) (X : Z.V j) (u : a.E.V j) : Prop :=
  out a.E j u = 0 ∧ ∀ y x,
    ev (a.dual.index i j h) u (B.model.e i (y,x)) =
      sign ((i+1)/2 - ((k : ℤ)+1)/2) • ev (p.index i j (by omega)) X x

/-- The closed row on the absolute target is part of the conclusion. -/
def Corrected (a : Switch T B.ker D.ker k) (p : SmoothPDSpec.Dual (2*k+1) B.src Z)
    (cap : SimpleMaps.Map Z D.src) (X : Z.V ((k : ℤ)+1)) (u : a.E.V ((k : ℤ)+1)) : Prop :=
  ∃ (y : B.dst.V k) (Y : Z.V ((k : ℤ)+1)) (w : D.src.V ((k : ℤ)+1+1)),
    (∀ l, (∑ j, y j * DeckSpec.bar (B.dst.d k (Pi.single l 1) j)) = 0) ∧
    (∀ i, Y (p.index k ((k : ℤ)+1) (by omega) i) =
      ∑ j, y j * DeckSpec.bar (B.chain.app k (Pi.single i 1) j)) ∧
    ((D.model.e ((k : ℤ)+1)).symm (a.proj ((k : ℤ)+1) u)).2 =
      cap.app ((k : ℤ)+1) (X+Y) + D.src.d ((k : ℤ)+1) w

/-- Project to the marked vertex after lifting the relative cap. The minus
sign comes from the defect of the absolute lift on closed cochains. -/
def residue (q : Diagram s B R) (z : B.src.V 1) : s.dst.V 0 :=
  ((q.dst.e 0).symm (-(B.chain.app 0 (B.src.d 0 z)))).1

def CapBoundary (q : Diagram s B R) (l : Diagram L R D)
    (c : Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0)) (a : Switch c.T B.ker D.ker k)
    (p : SmoothPDSpec.Dual (2*k+1) B.src Z) (cap : SimpleMaps.Map Z D.src) : Prop :=
  (∀ X : Z.V ((k : ℤ)+1), Z.d k X = 0 →
    (∃ u, Pure a p k ((k : ℤ)+1) (by omega) X u) ∧
    ∀ u, Pure a p k ((k : ℤ)+1) (by omega) X u → Corrected a p cap X u) ∧
  ∃ δ : Fin m → ℤ,
    let I := a.vertices.index (2*k) 1 (by omega)
    (∀ X : Z.V 1, Z.d 0 X = 0 →
      ∃ u, Pure a p (2*k) 1 (by omega) X u ∧
        ∀ z : B.src.V 1, l.src.quot.app 1 (q.src.quot.app 1 z) = cap.app 1 X →
          ∀ i, a.lastMap.app 1 u (I (c.topIndex i)) = sign (δ i) • residue q z (idx i)) ∧
    ∀ u : a.E.V 1, a.E.d 0 u = 0 → ∀ i,
      a.lastMap.app 1 u (I (c.topIndex i)) =
        ev (a.dual.index (2*k) 1 (by omega)) u
          (B.model.e (2*k) (q.dst.e (2*k+1) (((s.model.e (2*k)).symm (c.fund i)).1,0),
            q.src.e (2*k) (((s.model.e (2*k)).symm (c.fund i)).2,0)))

end Boundary

/-- The absolute and relative readings use the same cover of V and
the given lifted disks. The fundamental cycle restricts from P.z. -/
def CapData {X : TopCat.{0}} {ξ : Oriented X}
    {Y : Type} [TopologicalSpace Y] [CWStructure Y] {b : Y} {s B R L D : Arrow (Pi1 Y b)}
    (P : Representative (2*k+1) ξ) [CWStructure P.M] (U S V old : Subcomplex P.M)
    (ω : Orientations) (h : C(P.M,Y)) (δ : Bases P.M b B) (σ : Bases P.M b D)
    (q : Diagram s B R) (l : Diagram L R D) (c : Product s.ker k m)
    (idx : Fin m ≃ Fin (s.dst.r 0)) (a' : Switch c.T B.ker D.ker k) : Prop :=
  letI := subcomplexCWStructure V
  let n := 2*k+1
  let F := h.comp (TubeSpec.Conclusion.inclusion V)
  ∃ (O K : Subcomplex V), O.carrier = ∅ ∧
    K.carrier = (TubeSpec.Conclusion.inclusion V) ⁻¹' (S.carrier ∪ old.carrier) ∧
    ∃ (x : PDSpec.cycles (X := TopCat.of V) K.carrier n)
      (w : ZChain (DeckSpec.Space F b) n) (u : Choices F b O) (v : Choices F b K)
      (_ : CWStructure (DeckSpec.Space F b)) (M : Frame F b O ω u)
      (C : Frame F b K ω v) (r0 : Enumeration M B.src) (d : Enumeration C D.src)
      (Z : Chains (Pi1 Y b)) (p : SmoothPDSpec.Dual n B.src Z) (cap : SimpleMaps.Map Z D.src),
      CutExteriorClassSpec.Restricts P U V K x ∧
      SmoothPDSpec.push (⟨projection F b, continuous_fst.comp continuous_subtype_val⟩ :
        C(DeckSpec.Space F b,V)) n w = x.val ∧
      (∀ i j z, δ.1 i j z = ((characteristic V i (r0.index i j).val z).val,
        ((u i (r0.index i j)).val z).val.2)) ∧
      (∀ i j z, σ.1 i j z = ((characteristic V i (d.index i j).val z).val,
        ((v i (d.index i j)).val z).val.2)) ∧
      torsion cap 0 ∧
      (∀ i j (e : i+j=n) t l',
        cap.app j (Pi.single (p.index i j (by omega) t) 1) l' =
          w.sum fun z g => g • (DeckSpec.bar
            (readFace (X := TopCat.of V) (Y := TopCat.of Y) r0 i (front e z) t) *
            readFace (X := TopCat.of V) (Y := TopCat.of Y) d j (back e z) l')) ∧
      CapBoundary q l c idx a' p cap

section MiddleDegree
variable {K B R D T : Chains G}

/-- The chosen representative in R maps to the specified D-class, and
its lifted boundary gives u in the ordered seam coordinates. -/
def Connects (r : Seq K B R) (d : SimpleMaps.Map R D) (c : Product K k m)
    (x : D.V ((k : ℤ)+1)) (y : R.V ((k : ℤ)+1)) (u : Fin (m+m) → ℤ[G]) : Prop :=
  R.d k y = 0 ∧
  (∃ w, d.app ((k : ℤ)+1) y = x + D.d ((k : ℤ)+1) w) ∧
  ∃ v, ((r.e k).symm (B.d k (r.e ((k : ℤ)+1) (0,y)))).1 = c.middle u + K.d k v

/-- Every middle class occurs. One boundary sign works simultaneously
for all lifts and all arguments of the hyperbolic pairing. -/
def Middle (r : Seq K B R) (d : SimpleMaps.Map R D) (c : Product K k m)
    (a : Switch c.T B D k) : Prop :=
  (∀ x : D.V ((k : ℤ)+1), D.d k x = 0 →
    ∃ ξ y u w, a.E.d k ξ = 0 ∧ a.proj ((k : ℤ)+1) ξ = x + D.d ((k : ℤ)+1) w ∧
      Connects r d c x y u) ∧
  ∃ δ : ℤ, ∀ ξ : a.E.V ((k : ℤ)+1), a.E.d k ξ = 0 →
    ∀ y u, Connects r d c (a.proj ((k : ℤ)+1) ξ) y u →
    ∀ z : Fin (m+m) → ℤ[G],
      (Quadratic.hyperbolic G k m).pairing (KernelSpec.col u) (KernelSpec.col z) =
        sign δ • ev (a.dual.index k ((k : ℤ)+1) (by omega)) ξ ((inc r).app k (c.middle z))

def TopIso (t : SimpleMaps.Map T B) (k : ℕ) : Prop :=
  ∃ e : homology T (2*k) ≃ₗ[ℤ[G]] homology B (2*k),
    ∀ x : cycles T (2*k), ∃ y : cycles B (2*k), y.val = t.app (2*k) x.val ∧
      e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y

/-- The cone of t is a based complex, with no acyclicity hypothesis. -/
structure TopCone (t : SimpleMaps.Map T B) (C : Chains G) where
  e : ∀ i, (B.V (i+1) × T.V i) ≃ₗ[ℤ[G]] C.V (i+1)
  basis : ∀ i, KernelSpec.Standard (e i)
  bd : ∀ i y x, C.d (i+1) (e (i+1) (y,x)) =
    e i (B.d (i+1) y + t.app (i+1) x,-T.d i x)

/-- The simple comparison after deletion restricts along B → Cone(t)
to the inclusion of D in the split dual, up to chain homotopy. -/
def Deleted (t : SimpleMaps.Map T B) (a : Switch T B D k) : Prop :=
  ∃ (C J : Chains G) (c : TopCone t C) (p : Preferred.Dual (2*k+1) C J)
    (f : SimpleMaps.Map D J) (u : SimpleMaps.Map J a.E),
    (∀ (i j : ℤ) (h : i+1+j=2*k+1) x y,
      ev (a.dual.index (i+1) j h) (u.app j y) x =
        ev (p.index (i+1) j h) y (c.e i (x,0))) ∧
    (∀ i : ℤ, i ≠ k → Subsingleton (homology C i)) ∧
    SimpleMaps.Equivalence f ∧ torsion f 0 ∧
    SimpleMaps.Homotopic (SimpleMaps.comp a.toSplit (SimpleMaps.comp u f)) (inc a.split)

end MiddleDegree

abbrev ProductType := ∀ {G : Type} [Group G], Chains G → ℕ → ℕ → Type
abbrev SwitchType := ∀ {G : Type} [Group G], Chains G → Chains G → Chains G → ℕ → Type

abbrev GeometricType := ∀ {k m : ℕ} {M : Manifold} [CWStructure M] {Y : Type}
    [TopologicalSpace Y] [CWStructure Y] {b : Y} {s : Arrow (Pi1 Y b)},
    (Fin m → Tube M (k+1) (k+1)) → Subcomplex M → Orientations → C(M,Y) →
    Bases M b s → Product s.ker k m → (Fin m → Y) → (Fin m ≃ Fin (s.dst.r 0)) → Prop

abbrev CapBoundaryType := ∀ {G : Type} [Group G] {k m : ℕ}
    {s B R L D : Arrow G} {Z : Chains G}, Diagram s B R → Diagram L R D →
    ∀ c : Product s.ker k m, (Fin m ≃ Fin (s.dst.r 0)) → Switch c.T B.ker D.ker k →
    SmoothPDSpec.Dual (2*k+1) B.src Z → SimpleMaps.Map Z D.src → Prop

abbrev CapDataType := ∀ {k m : ℕ} {X : TopCat.{0}} {ξ : Oriented X}
    {Y : Type} [TopologicalSpace Y] [CWStructure Y] {b : Y} {s B R L D : Arrow (Pi1 Y b)}
    (P : Representative (2*k+1) ξ) [CWStructure P.M],
    Subcomplex P.M → Subcomplex P.M → Subcomplex P.M → Subcomplex P.M →
    Orientations → C(P.M,Y) → Bases P.M b B → Bases P.M b D → Diagram s B R → Diagram L R D →
    ∀ c : Product s.ker k m, (Fin m ≃ Fin (s.dst.r 0)) → Switch c.T B.ker D.ker k → Prop

abbrev MiddleType := ∀ {G : Type} [Group G] {k m : ℕ} {K B R D : Chains G},
    Seq K B R → SimpleMaps.Map R D → ∀ c : Product K k m, Switch c.T B D k → Prop

abbrev ProductValue : ProductType := @SeamTopSpec.Product
abbrev SwitchValue : SwitchType := @SeamTopSpec.Switch
abbrev GeometricValue : GeometricType := @SeamTopSpec.Geometric
abbrev CapBoundaryValue : CapBoundaryType := @SeamTopSpec.CapBoundary
abbrev CapDataValue : CapDataType := @SeamTopSpec.CapData
abbrev MiddleValue : MiddleType := @SeamTopSpec.Middle

abbrev StatementType : Type := Prop

def statement : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell Y n)] {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ},
    2 ≤ k → 0 < m →
    ∀ (A Q : Subcomplex Y) (z : FundamentalClass A.carrier (2*k+1)),
    SmoothPDSpec.simplePair A _ z → Disjoint Q.carrier A.carrier →
    Q.carrier ⊆ skeleton Y 0 →
    ∀ (P : Representative (2*k+1) ξ) (a : Fin m → Tube P.M (k+1) (k+1))
      (v : Fin m → Y), Function.Injective v → Q.carrier = Set.range v →
    Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2) →
    ∀ (g h : C(P.M,Y)), (∀ i x, g (attach (a i) x) = v i) →
    PDSpec.pairDegreeOne (X := space P.M) (Y := TopCat.of Y) (TopCat.ofHom g) P.z z →
    ∀ J : g.Homotopy h, (∀ t i x, J (t,attach (a i) x) = g (attach (a i) x)) →
    (∀ t x, x ∈ bd P.M → J (t,x) ∈ A.carrier) →
    ∀ T : SimpleSpec.SmoothPair P.M (bd P.M), letI := T.cw
    Finite (Σ n, Cell P.M n) →
    ∀ (U S V : Subcomplex P.M), U.carrier = unionTubes a → S.carrier = seam a →
    V.carrier = exterior a →
    ∀ (b : Y) (ω : Orientations) (s B R L D : Arrow (Pi1 Y b))
      (γ : Bases P.M b s) (δ : Bases P.M b B) (ρ : Bases P.M b R)
      (ε : Bases P.M b L) (σ : Bases P.M b D)
      (q : Diagram s B R) (l : Diagram L R D),
    Restriction ω h S Q γ → ExteriorMap ω h V ∅ ∅ δ →
    ExteriorMap ω h V S.carrier Q.carrier ρ → Restriction ω h T.sub A ε →
    ExteriorMap ω h V (S.carrier ∪ T.sub.carrier) (Q.carrier ∪ A.carrier) σ →
    TubeSpec.Conclusion.Compatible q γ δ ρ → TubeSpec.Conclusion.Compatible l ε ρ σ →
    ∀ (r : Seq s.ker B.ker R.ker) (j : Seq L.ker R.ker D.ker),
    Induced q r → Induced l j → torsion j.quot 0 →
    (∀ i : ℤ, i ≤ k → Subsingleton (homology D.ker i)) →
    (∀ i : ℤ, i < k → Subsingleton (homology B.ker i)) →
    ∃ (c : SeamTopSpec.Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0))
      (a' : Switch c.T B.ker D.ker k),
      Geometric a S ω h γ c v idx ∧
      CapData P U S V T.sub ω h δ σ q l c idx a' ∧
      a'.adjoint (SimpleMaps.comp (inc r) c.inTop) ∧
      Middle r j.quot c a' ∧
      TopIso (SimpleMaps.comp (inc r) c.inTop) k ∧
      Deleted (SimpleMaps.comp (inc r) c.inTop) a' ∧
      ConeSwitch.Groups B.ker D.ker k m

end IndexGeometry.TOP08.SeamTopSpec
