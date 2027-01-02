import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Subdivision
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Excision
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMarkedDisk
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RelativeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelGenerators

noncomputable section
namespace IndexGeometry.TOP08.TubeSpec
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec
open SimpleMaps KernelSpec

def framed : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} (k : ℕ), 2 ≤ k →
    ∀ (R : Representative (2*k+1) A) (m : ℕ) (c : Fin m → ClassData R (k+1)),
    ∃ (a : Fin m → Tube R.M (k+1) (k+1)) (O : Set R.M),
      IsOpen O ∧ bd R.M ⊆ O ∧ (∀ i p, attach (a i) p ∉ O) ∧
      Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2) ∧
      ∀ i, ∃ (l : ℕ) (D : Triv (target R) (c i).g l),
        Nonempty (Extension (c i) D (a i))

variable {G : Type} [Group G] {A K R : Chains G}

/-- Index by the degree immediately below the cycle. -/
def Fills (C : Chains G) (i : ℤ) : Prop :=
  ∀ x, C.d i x = 0 → ∃ w, C.d (i+1) w = x

def Onto (s : Seq A K R) (i : ℤ) : Prop :=
  ∀ x, K.d i x = 0 → ∃ a w, A.d i a = 0 ∧ x = s.e (i+1) (a,0) + K.d (i+1) w

/-- R is the relative kernel before the boundary cone L is deleted. -/
def ranges : Prop :=
  ∀ {G : Type} [Group G] {U K R S B L D C E : Chains G}
    (k : ℤ) (u : Seq U K R) (_ : Seq S B R) (f : Map C E) (_ : Fiber f L)
    (del : Seq L R D), torsion f 0 →
    (∀ i, i+1 < k → Fills U i) → (∀ i, i+1 < k → Fills S i) →
    (∀ i, i+1 < k → Fills K i) → (∀ i, i+1 = k → Onto u i) →
    torsion del.quot 0 ∧ (∀ i, i+1 ≤ k → Fills D i) ∧ (∀ i, i+1 < k → Fills B i)

open JointTopology.Homotopy HRel.Spec C1_2.Spec KernelGeneratorsSpec
open P202.Topology.MappingCylinder
open scoped MonoidAlgebra

/-- Retain the marked lift into the cylinder before retraction. -/
def Represents {X : TopCat.{0}} {ξ : Oriented X} {k n : ℕ} {P : Representative n ξ}
    {x : P.M} (d : HMarkedDisk.Spec.Chart k)
    (a : relativeCube k _ (base P.f x)) (c : ClassData P (k+1)) : Prop :=
  (∀ z, c.g z = retract P.f (HMarkedDisk.Spec.forget d a z)) ∧
  ∀ z, bottom P.f (c.e z) = HMarkedDisk.Spec.forget d a (rim z)

def generatingDisks : Prop :=
  ∀ {X : TopCat.{0}} {ξ : Oriented X} (k : ℕ) (P : Representative (2*k+1) ξ)
    (x : P.M) {G : Type} [Group G] (K : Chains G)
    (e : relativePi k _ (base P.f x) ≃ homology K k),
    Module.Finite ℤ[G] (homology K k) →
    ∃ (m : ℕ) (d : HMarkedDisk.Spec.Chart k)
      (a : Fin m → relativeCube k _ (base P.f x))
      (c : Fin m → ClassData P (k+1)),
      0 < m ∧ HMarkedDisk.Spec.good d ∧
      Submodule.span ℤ[G] (Set.range fun i => e (cls (a i))) = ⊤ ∧
      ∀ i, Represents d (a i) (c i)

/-- Follow the attaching homotopy backwards, traverse the specified
filling disk radially, then move along the chosen path. -/
def Follows {X Y : TopCat.{0}} {ξ : Oriented X} {n q r l : ℕ} {P : Representative n ξ}
    {c : ClassData P q} {D : Triv (target P) c.g l} {a : Tube P.M q r}
    (E : Extension c D a) (j : C(X,Y)) {y : Y} (p : Path (j (c.g (center q))) y)
    (track : Time × Face q r → Y) : Prop :=
  let m := (j.comp P.f).comp (c.e.comp (ContinuousMap.fst : C(Face q r,CoreSpec.Sphere q)))
  let b := ContinuousMap.const (Face q r) (j (c.g (center q)))
  let f := j.comp (P.f.comp (⟨attach a,a.embedded.continuous⟩ : C(Face q r,P.M)))
  ∃ (h : m.Homotopy f) (d : b.Homotopy m) (w : b.Homotopy (ContinuousMap.const _ y)),
    (∀ z, h z = j (P.f (E.H z))) ∧
    (∀ z, ∃ u : Disk q, u.val = z.1.val • z.2.1.val ∧ d z = j (c.g u)) ∧
    (∀ z, w z = p z.1) ∧ ∀ z, track z = (h.symm.trans (d.symm.trans w)) z

def contract : Prop :=
  ∀ {X Y : TopCat.{0}} {ξ : Oriented X} {n q r l : ℕ} {P : Representative n ξ}
    {c : ClassData P q} {D : Triv (target P) c.g l} {a : Tube P.M q r}
    (E : Extension c D a) (j : C(X,Y)) (y : Y) (p : Path (j (c.g (center q))) y),
    ∃ H : (j.comp (P.f.comp (⟨attach a,a.embedded.continuous⟩ : C(Face q r,P.M)))).Homotopy
      (ContinuousMap.const _ y), Follows E j p H

open P202.Cellular

/-- Attach all free intervals simultaneously. The bottom labels are the
new vertices, the prisms their edges and the top labels the old cells. -/
def expansion : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [Finite (Σ n, Cell X n)] (A : Subcomplex X) (m : ℕ),
    ∃ (F : CWStructure (Fin m)) (x : X),
      letI := F
      let f : C(Fin m,X) := ContinuousMap.const _ x
      x ∈ skeleton X 0 ∧
      (∀ n, 0 < n → IsEmpty (Cell (Fin m) n)) ∧
      (∃ b : Fin m ≃ Cell (Fin m) 0, ∀ i, openCell (Fin m) 0 (b i) = {i}) ∧
      ∃ hf : IsCellular f, letI := Cells.cwStructure f hf
      Finite (Σ n, Cell (Space f) n) ∧
      (∃ B : Subcomplex (Space f), B.carrier = top f '' A.carrier) ∧
      (bottomSubcomplex f hf).carrier = Set.range (bottom f) ∧
      Function.Injective (bottom f) ∧ Disjoint (Set.range (bottom f)) (Set.range (top f)) ∧
      (∀ u, retract f (top f u) = u) ∧
      (∀ t u, slide f (t,top f u) = top f u) ∧
      (∀ z, slide f (1,z) = top f (retract f z)) ∧
      ∀ (u : X) (i : Fin m), Nonempty (Path (top f u) (bottom f i))


def unionTubes {M : Manifold} {m q r : ℕ} (a : Fin m → Tube M q r) : Set M :=
  Set.range (fun z : Fin m × Face q r => attach (a z.1) z.2)

def seam {M : Manifold} {m q r : ℕ} (a : Fin m → Tube M q r) : Set M :=
  Set.range (fun z : Fin m × CoreSpec.Sphere q × CoreSpec.Sphere r => attach (a z.1) (z.2.1,rim z.2.2))

def exterior {M : Manifold} {m q r : ℕ} (a : Fin m → Tube M q r) : Set M :=
  closure ((unionTubes a)ᶜ)

/-- The exterior meets each tube precisely in its sphere bundle. -/
def pieces : Prop :=
  ∀ {M : Manifold} {m k r : ℕ} (a : Fin m → Tube M (k+1) r), M.dim = k+r → 1 ≤ k+r →
    Function.Injective (fun z : Fin m × Face (k+1) r => attach (a z.1) z.2) →
    IsClosed (unionTubes a) ∧ IsClosed (exterior a) ∧
    unionTubes a ∪ exterior a = Set.univ ∧ unionTubes a ∩ exterior a = seam a ∧
    frontier (unionTubes a) = seam a ∧ bd M ⊆ exterior a ∧ Disjoint (bd M) (unionTubes a) ∧
    ∀ i (p : Face (k+1) r), attach (a i) p ∈ exterior a ↔ dist p.2.val 0 = 1

def centres {M : Manifold} {m q r : ℕ} (a : Fin m → Tube M q r) : Set M :=
  Set.range (fun z : Fin m × CoreSpec.Sphere q => attach (a z.1) (z.2,center r))

def radialRetraction : Prop :=
  ∀ {M : Manifold} {m k r : ℕ} (a : Fin m → Tube M (k+1) r), M.dim = k+r → 1 ≤ k+r →
    Function.Injective (fun z : Fin m × Face (k+1) r => attach (a z.1) z.2) →
    exterior a ⊆ (centres a)ᶜ ∧
    ∃ H : C(Time × ↥((centres a)ᶜ),M),
      (∀ x, H (0,x) = x.val) ∧ (∀ x, H (1,x) ∈ exterior a) ∧
      (∀ t x, H (t,x) ∉ centres a) ∧ (∀ t x, x.val ∈ exterior a → H (t,x) = x.val) ∧
      ∀ t x i p, x.val = attach (a i) p → ∃ q, H (t,x) = attach (a i) q

section Excision
open P202Specs.SingularChains P202Specs.RelativeSingularChains

/-- Excision on the pulled-back cover followed by a deformation of pairs
over the target. B may be empty or the whole original boundary. -/
def coverExcision : Prop :=
  ∀ {M : Manifold} {m k r : ℕ} (a : Fin m → Tube M (k+1) r), M.dim = k+r → 1 ≤ k+r →
    Function.Injective (fun z : Fin m × Face (k+1) r => attach (a z.1) z.2) →
    ∀ {Y : Type} [TopologicalSpace Y] (g : C(M,Y)) (b : Y),
    (∀ i p q, g (attach (a i) p) = g (attach (a i) q)) →
    ∀ B : Set M, B ⊆ bd M →
    let π := DeckSpec.projection g b
    let P : Pair := ⟨TopCat.of (DeckSpec.Space g b), π ⁻¹' (unionTubes a ∪ B)⟩
    let Z := π ⁻¹' centres a
    ∃ (sub : Z ⊆ P.subspace) (cl : closure Z ⊆ interior P.subspace),
      let D : P202Specs.Excision.Data := ⟨P,Z,sub,cl⟩
      (∀ (R : Type) [CommRing R] (n : ℕ), CategoryTheory.IsIso
        (HomologicalComplex.homologyMap (relativeMap (chainFunctor R R) D.inclusion) n)) ∧
      exterior a ⊆ (centres a)ᶜ ∧ exterior a ∩ (unionTubes a ∪ B) = seam a ∪ B ∧
      ∃ H : C(Time × ↥(Zᶜ),DeckSpec.Space g b),
        (∀ x, H (0,x) = x.val) ∧ (∀ x, π (H (1,x)) ∈ exterior a) ∧
        (∀ t x, H (t,x) ∉ Z) ∧ (∀ t x, π x.val ∈ exterior a → H (t,x) = x.val) ∧
        (∀ t x, x.val ∈ P.subspace → H (t,x) ∈ P.subspace) ∧
        (∀ t x, (H (t,x)).val.2 = x.val.val.2) ∧
        ∀ t x y, π x.val = π y.val → π (H (t,x)) = π (H (t,y))
end Excision

/-- Relative extension on the full tubes, fixed on the old boundary. The entire tracks, including the choice of whiskers,
are prescribed. -/
def extendTracks : Prop :=
  ∀ {M : Manifold} [CompactSpace M] {Y : Type} [TopologicalSpace Y]
    {m q r : ℕ} (a : Fin m → Tube M q r),
    Function.Injective (fun z : Fin m × Face q r => attach (a z.1) z.2) →
    ∀ (f : C(M,Y)) (y : Fin m → Y)
    (h : ∀ i, (f.comp (⟨attach (a i),(a i).embedded.continuous⟩ : C(Face q r,M))).Homotopy
      (ContinuousMap.const _ (y i))),
    ∃ (g : C(M,Y)) (H : f.Homotopy g),
      (∀ t x, x ∈ bd M → H (t,x) = f x) ∧
      (∀ t i p, H (t,attach (a i) p) = h i (t,p)) ∧
      (∀ i p, g (attach (a i) p) = y i) ∧
      (Nonempty (Face q r) → g '' unionTubes a = Set.range y)

open P202Specs.Topology DeckSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- An auxiliary cellular model retains the additive and loop-action
identities for the ordered relative classes realized by the tubes. -/
def realizeGenerators : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] [Finite (Σ i, Cell X i)] {ξ : Oriented X} (n : ℕ), let k := n+1; 2 ≤ k →
    ∀ (P : Representative (2*k+1) ξ),
    relativeConnected k (Set.range (bottom P.f)) →
    ∃ (x : P.M) (U V : Type) (_ : TopologicalSpace U) (_ : TopologicalSpace V)
      (_ : CWStructure U) (_ : CWStructure V)
      (_ : Finite (Σ i, Cell U i)) (_ : Finite (Σ i, Cell V i))
      (u : ContinuousMap.HomotopyEquiv P.M U) (v : ContinuousMap.HomotopyEquiv X V)
      (g : C(U,V)), IsCellular g ∧ (g.comp u.toFun).Homotopic (v.toFun.comp P.f) ∧
      let y := v.toFun (P.f x)
      Function.Bijective (inducedAt v.toFun (P.f x)) ∧
      ∃ (C D K : Chains (Pi1 V y)) (b : Map C D), lifted g y b ∧ Nonempty (Fiber b K) ∧
        (∀ i : ℤ, i < k → Subsingleton (homology K i)) ∧
        ∃ (e : relativePi k _ (base P.f x) ≃ homology K k)
          (L : Group (relativePi k _ (base P.f x))), letI := L
          laws L ∧ (∀ a b, e (a*b) = e a + e b) ∧
          (∀ (p : Path x x) (a b : relativeCube k _ (base P.f x)), along p a b →
            e (cls a) = MonoidAlgebra.single
              (inducedAt v.toFun (P.f x) (inducedAt P.f x (loopClass p))) (1 : ℤ) • e (cls b)) ∧
          ∃ (m : ℕ) (d : HMarkedDisk.Spec.Chart k)
            (a : Fin m → relativeCube k _ (base P.f x))
            (c : Fin m → ClassData P (k+1)) (t : Fin m → Tube P.M (k+1) (k+1)),
            0 < m ∧ HMarkedDisk.Spec.good d ∧
            Submodule.span ℤ[Pi1 V y] (Set.range fun i => e (cls (a i))) = ⊤ ∧
            (∀ i, Represents d (a i) (c i)) ∧
            Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (t z.1) z.2) ∧
            ∀ i, ∃ (l : ℕ) (T : Triv (target P) (c i).g l),
              Nonempty (Extension (c i) T (t i))

/-- A simultaneous relative homotopy, with frames in the bundle pulled
back along the specified retraction. -/
def moveTubes : Prop :=
  ∀ {X Y : TopCat.{0}} {ξ : Oriented X} {n q r m : ℕ} (P : Representative n ξ)
    (a : Fin m → Tube P.M q r),
    Function.Injective (fun z : Fin m × Face q r => attach (a z.1) z.2) →
    ∀ (j : C(X,Y)) (ρ : C(Y,X)), (∀ x, ρ (j x) = x) →
    ∀ (y : Fin m → Y) (c : Fin m → ClassData P q) (l : Fin m → ℕ)
      (D : ∀ i, Triv (target P) (c i).g (l i))
      (E : ∀ i, Extension (c i) (D i) (a i))
      (p : ∀ i, Path (j ((c i).g (center q))) (y i)),
      ∃ (g : C(P.M,Y)) (H : (j.comp P.f).Homotopy g),
        (∀ t x, x ∈ bd P.M → H (t,x) = j (P.f x)) ∧
        (∀ i p, g (attach (a i) p) = y i) ∧
        (Nonempty (Face q r) → g '' unionTubes a = Set.range y) ∧
        (∀ i, Follows (E i) j (p i) (fun z => H (z.1,attach (a i) z.2))) ∧
        ∀ i, ∃ T : Triv (target P)
          (fun z : Time × Face q r => ρ (H (z.1,attach (a i) z.2))) (l i),
          ∀ p v, (target P).point _ (T.coord (0,p) v) =
            (target P).point _ ((E i).last.coord p v)

/-- A lifted cellular map and an actual based model for its homotopy fibre. -/
structure Arrow (G : Type) [Group G] where
  src : Chains G
  dst : Chains G
  chain : Map src dst
  ker : Chains G
  model : Fiber chain ker

/-- The two short exact sequences before taking fibres. -/
structure Diagram (L M N : Arrow G) where
  src : Seq L.src M.src N.src
  dst : Seq L.dst M.dst N.dst
  left : ∀ i x, M.chain.app i (src.e i (x,0)) = dst.e i (L.chain.app i x,0)
  right : ∀ i x y, ((dst.e i).symm (M.chain.app i (src.e i (x,y)))).2 = N.chain.app i y

def Induced {L M N : Arrow G} (d : Diagram L M N) (s : Seq L.ker M.ker N.ker) : Prop :=
  ∀ i u x v y, s.e i (L.model.e i (u,x),N.model.e i (v,y)) =
    M.model.e i (d.dst.e (i+1) (u,v),d.src.e i (x,y))

/-- Check generator images in the source coordinate of the original
map. The tube map to the vertices is zero on these positive degree
cycles, so no filling chain in the target is needed. -/
def CenterImages {U K R : Arrow G} (u : Diagram U K R) (j : ℤ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → U.src.V (j+1)) (z : Fin m → cycles K.ker (j+1)),
    (∀ i, U.src.d j (c i) = 0 ∧ U.chain.app (j+1) (c i) = 0 ∧
      (z i).val = K.model.e (j+1) (0,u.src.e (j+1) (c i,0))) ∧
    Submodule.span ℤ[G] (Set.range fun i =>
      (Submodule.Quotient.mk (z i) : homology K.ker (j+1))) = ⊤

/-- A based cone of the inclusion, without any acyclicity requirement. -/
structure InclusionCone (s : Seq A K R) (C : Chains G) where
  e : ∀ i, (K.V (i+1) × A.V i) ≃ₗ[ℤ[G]] C.V (i+1)
  basis : ∀ i, Standard (e i)
  boundary : ∀ i y x, C.d (i+1) (e (i+1) (y,x)) =
    e i (K.d (i+1) y + s.e (i+1) (x,0),-A.d i x)

def SimpleTriangle (s : Seq A K R) {D : Chains G} (p : Map R D) : Prop :=
  ∃ (C : Chains G) (c : InclusionCone s C) (q : Map C R),
    (∀ i y x, q.app (i+1) (c.e i (y,x)) = s.quot.app (i+1) y) ∧
    torsion q 0 ∧ torsion (SimpleMaps.comp p q) 0

def coneComparison : Prop :=
  ∀ {G : Type} [Group G] {A K R D : Chains G} (s : Seq A K R) (p : Map R D),
    torsion p 0 → SimpleTriangle s p

/-- Additivity for maps on an adapted pair of split cellular sequences. -/
def extensionTorsion : Prop :=
  ∀ {G : Type} [Group G] {A C B U D V : Chains G}
    (s : Seq A C B) (t : Seq U D V) (a : Map A U) (f : Map C D) (b : Map B V),
    (∀ i x, f.app i (s.e i (x,0)) = t.e i (a.app i x,0)) →
    (∀ i x y, ((t.e i).symm (f.app i (s.e i (x,y)))).2 = b.app i y) →
    ∀ v w, torsion a v → torsion b w → torsion f (v+w)

def basedSequences : Prop :=
  ∀ {G : Type} [Group G] {U K R S B L D : Arrow G} (j : ℤ)
    (u : Diagram U K R) (s : Diagram S B R) (b : Diagram L R D),
    torsion L.chain 0 → CenterImages u j →
    (∀ i, i < j+1 → Subsingleton (homology U.ker i)) →
    (∀ i, i < j+1 → Subsingleton (homology S.ker i)) →
    (∀ i, i < j+1 → Subsingleton (homology K.ker i)) →
    ∃ (p : Seq U.ker K.ker R.ker) (q : Seq S.ker B.ker R.ker)
      (r : Seq L.ker R.ker D.ker),
      Induced u p ∧ Induced s q ∧ Induced b r ∧ Onto p j ∧ torsion r.quot 0 ∧
      SimpleTriangle p r.quot ∧ SimpleTriangle q r.quot ∧
      (∀ i, i ≤ j+1 → Subsingleton (homology D.ker i)) ∧
      (∀ i, i < j+1 → Subsingleton (homology B.ker i))

/-- Simultaneous move to the actual free vertices. The last condition is stated on the exterior
boundary sets so that the relative chain map has its correct target. -/
def expandedMove : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] [Finite (Σ i, Cell X i)]
    {ξ : Oriented X} {n k r m : ℕ} (P : Representative n ξ)
    (A : Subcomplex X), Set.MapsTo P.f (bd P.M) A.carrier →
    ∀ (a : Fin m → Tube P.M (k+1) r),
    Function.Injective (fun z : Fin m × Face (k+1) r => attach (a z.1) z.2) →
    ∀ (c : Fin m → ClassData P (k+1)) (l : Fin m → ℕ)
      (D : ∀ i, Triv (target P) (c i).g (l i)) (E : ∀ i, Extension (c i) (D i) (a i)),
    ∃ (F : CWStructure (Fin m)) (x : X),
      letI := F
      let f : C(Fin m,X) := ContinuousMap.const _ x
      x ∈ skeleton X 0 ∧
      (∀ n, 0 < n → IsEmpty (Cell (Fin m) n)) ∧
      (∃ b : Fin m ≃ Cell (Fin m) 0, ∀ i, openCell (Fin m) 0 (b i) = {i}) ∧
      ∃ hf : IsCellular f, letI := Cells.cwStructure f hf
      Finite (Σ n, Cell (Space f) n) ∧
      ∃ (B : Subcomplex (Space f)) (p : ∀ i, Path (top f ((c i).g (center (k+1)))) (bottom f i))
        (g : C(P.M,Space f)) (H : ((top f).comp P.f).Homotopy g),
        let Q := (bottomSubcomplex f hf).carrier
        B.carrier = top f '' A.carrier ∧ Q = Set.range (bottom f) ∧
        Function.Injective (bottom f) ∧ Disjoint Q (Set.range (top f)) ∧
        (∀ t u, u ∈ bd P.M → H (t,u) = top f (P.f u)) ∧
        (∀ i z, g (attach (a i) z) = bottom f i) ∧ g '' unionTubes a = Q ∧
        (∀ i, Follows (Y:=TopCat.of (Space f)) (E i) (top f) (p i)
          (fun z => H (z.1,attach (a i) z.2))) ∧
        (∀ i, ∃ T : Triv (target P)
          (fun z : Time × Face (k+1) r => retract f (H (z.1,attach (a i) z.2))) (l i),
          ∀ z v, (target P).point _ (T.coord (0,z) v) =
            (target P).point _ ((E i).last.coord z v)) ∧
        Set.MapsTo g (seam a ∪ bd P.M) (Q ∪ B.carrier)

end IndexGeometry.TOP08.TubeSpec

end

noncomputable section
namespace IndexGeometry.TOP08.TubeSpec.Conclusion
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec SimpleMaps KernelSpec KernelGeneratorsSpec
open P202.Cellular P202Specs.Topology P202.Topology.MappingCylinder DeckSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages KTheoryFoundations.EquivariantPrismChainsSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

/-- The relative group in degree k+1 uses k horizontal cube coordinates.
Generation is intrinsic, using all subgroups closed under changing whiskers. -/
def Generates {N X : Type} [TopologicalSpace N] [TopologicalSpace X] {f : C(N,X)}
    {x : N} {n m : ℕ} (a : Fin m → relativeCube (n+1) _ (base f x)) : Prop :=
  ∃ L : Group (relativePi (n+1) _ (base f x)), letI := L
    laws L ∧ ∀ S : Subgroup (relativePi (n+1) _ (base f x)),
      (∀ i, cls (a i) ∈ S) →
      (∀ (p : Path x x) (u v : relativeCube (n+1) _ (base f x)),
        along p u v → cls v ∈ S → cls u ∈ S) → ∀ z, z ∈ S

section Coordinates
variable {N Y : Type} [TopologicalSpace N] [TopologicalSpace Y] {b : Y}

/-- A basis index records the entire lifted characteristic map in ambient coordinates. -/
abbrev Disks (M : Type) (b : Y) (C : Chains (Pi1 Y b)) :=
  ∀ n : ℕ, Fin (C.r n) → P202.Cellular.Disk n → M × HCover.Spec.Total b

abbrev Bases (N : Type) (b : Y) (C : Arrow (Pi1 Y b)) :=
  Disks N b C.src × Disks Y b C.dst

abbrev Orientations := ∀ n, DiskOrientation.{0} n

/-- Relative cellular coordinates, retaining the disks used to compute each matrix. -/
def PresentsMap {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
    [CWStructure W] [CWStructure Z] (ω : Orientations) (i : C(W,N)) (j : C(Z,Y))
    (f : C(W,Z)) (A : Subcomplex W) (B : Subcomplex Z)
    {T : Arrow (Pi1 Y b)} (α : Bases N b T) : Prop :=
  IsCellular f ∧ Set.MapsTo f A.carrier B.carrier ∧
  ∃ (l : Choices (j.comp f) b A) (r : Choices j b B)
    (_ : CWStructure (DeckSpec.Space (j.comp f) b)) (_ : CWStructure (DeckSpec.Space j b))
    (P : DeckSpec.Frame (j.comp f) b A ω l) (Q : DeckSpec.Frame j b B ω r)
    (e : Enumeration P T.src) (d : Enumeration Q T.dst)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Y b]] Rows b B n),
    inducedRows P Q f m ∧ (∀ (n : ℕ) u v,
      T.chain.app n (Pi.single u 1) v = m n (Finsupp.single (e.index n u) 1) (d.index n v)) ∧
    (∀ n u z, α.1 n u z = (i (characteristic W n (e.index n u).val z),
      ((l n (e.index n u)).val z).val.2)) ∧
    ∀ n v z, α.2 n v z = (j (characteristic Z n (d.index n v).val z),
      ((r n (d.index n v)).val z).val.2)

/-- Each block is the literal sublist of the middle basis, including its lifts. -/
def Sublist {W : Type} {C D E : Chains (Pi1 Y b)} (s : Seq C D E)
    (c : Disks W b C) (d : Disks W b D) (e : Disks W b E) : Prop :=
  ∀ n : ℕ, (∀ i, ∃ j, s.e n (Pi.single i 1,0) = Pi.single j 1 ∧ c n i = d n j) ∧
    ∀ i, ∃ j, s.e n (0,Pi.single i 1) = Pi.single j 1 ∧ e n i = d n j

def Compatible {C D E : Arrow (Pi1 Y b)} (s : Diagram C D E)
    (c : Bases N b C) (d : Bases N b D) (e : Bases N b E) : Prop :=
  Sublist s.src c.1 d.1 e.1 ∧ Sublist s.dst c.2 d.2 e.2

variable [CWStructure N] [CWStructure Y]
abbrev inclusion (A : Subcomplex N) : C(A,N) := ⟨Subtype.val,continuous_subtype_val⟩

def Restriction (ω : Orientations) (h : C(N,Y)) (A : Subcomplex N) (B : Subcomplex Y)
    {T : Arrow (Pi1 Y b)} (α : Bases N b T) : Prop :=
  letI := subcomplexCWStructure A
  letI := subcomplexCWStructure B
  ∃ f : C(A,B), (∀ x, (f x).val = h x.val) ∧
    PresentsMap ω (inclusion A) (inclusion B) f (P202.Topology.emptySubcomplex A)
      (P202.Topology.emptySubcomplex B) α

def ExteriorMap (ω : Orientations) (h : C(N,Y)) (V : Subcomplex N) (S : Set N) (Q : Set Y)
    {T : Arrow (Pi1 Y b)} (α : Bases N b T) : Prop :=
  letI := subcomplexCWStructure V
  ∃ (A : Subcomplex V) (B : Subcomplex Y), A.carrier = (inclusion V) ⁻¹' S ∧ B.carrier = Q ∧
    PresentsMap ω (inclusion V) (ContinuousMap.id Y) (h.comp (inclusion V)) A B α

open P202Specs.RelativeSingularChains P202Specs.SingularChains CategoryTheory in
/-- Read an oriented sphere generator at the zero section in the prescribed basis.
The lift has constant second coordinate on the whole sphere. -/
def CoreCycles {M : Manifold} [CWStructure M] {k m : ℕ}
    (a : Fin m → Tube M (k+1) (k+1)) (U : Subcomplex M)
    (ω : Orientations) (h : C(M,Y)) {C : Chains (Pi1 Y b)} (α : Disks M b C)
    (c : Fin m → C.V k) : Prop :=
  letI := subcomplexCWStructure U
  let p := h.comp (inclusion U)
  let B := P202.Topology.emptySubcomplex U
  let F : Pair := ⟨TopCat.of (CoreSpec.Sphere (k+1)), ∅⟩
  let L := (relativeFunctor (chainFunctor ℤ ℤ)).obj F
  ∃ (l : Choices p b B) (_ : CWStructure (DeckSpec.Space p b))
    (P : DeckSpec.Frame p b B ω l) (e : Enumeration P C),
    (∀ n j z, α n j z = (inclusion U (characteristic U n (e.index n j).val z),
      ((l n (e.index n j)).val z).val.2)) ∧
    ∀ i, ∃ (w : HCover.Spec.Total b) (v : C(CoreSpec.Sphere (k+1),DeckSpec.Space p b))
      (hv : Set.MapsTo v (∅ : Set (CoreSpec.Sphere (k+1))) P.B.carrier)
      (z : L.cycles k) (o : ℤ ≃ₗ[ℤ] L.homology k),
      (∀ x, ((v x).val.1.val,(v x).val.2) = (attach (a i) (x,center (k+1)),w)) ∧
      L.homologyπ k z = o 1 ∧
      let t := ((relativeFunctor (chainFunctor ℤ ℤ)).map
        (⟨TopCat.ofHom v,hv⟩ : F ⟶ JointTopology.CellChains.total P.B)).f k (L.iCycles k z)
      ∀ j, c i j = P.coord k (P.cmp.e.inv.f k t) (e.index k j)

end Coordinates

section Kernels
variable {G : Type} [Group G] {U K R S B L D : Arrow G}

/-- A simple model on precisely the ordered centres, and the span of
those same cycles under the map of the first triangle. -/
def CentreBasis (u : Diagram U K R) {m k : ℕ} (c : Fin m → U.src.V k) : Prop :=
  (∀ i, out U.src k (c i) = 0 ∧ U.chain.app k (c i) = 0) ∧
  (∃ (F : Chains G) (f : Map F U.ker) (e : Fin m ≃ Fin (F.r k)),
    (∀ i, i ≠ (k : ℤ) → F.r i = 0) ∧ (∀ i, F.d i = 0) ∧
    (∀ i, f.app k (Pi.single (e i) 1) = U.model.e k (0,c i)) ∧ torsion f 0) ∧
  ∃ z : Fin m → cycles K.ker k,
    (∀ i, (z i).val = K.model.e k (0,u.src.e k (c i,0))) ∧
    Submodule.span ℤ[G] (Set.range fun i =>
      (Submodule.Quotient.mk (z i) : homology K.ker k)) = ⊤

/-- Both based triangles factor through the same R. Only the old boundary
kernel is deleted on passing from R to D. The indices here are homological. -/
def Triangles (k : ℕ) (u : Diagram U K R) (s : Diagram S B R) (l : Diagram L R D) : Prop :=
  torsion L.chain 0 ∧
  ∃ (p : Seq U.ker K.ker R.ker) (q : Seq S.ker B.ker R.ker) (r : Seq L.ker R.ker D.ker),
    Induced u p ∧ Induced s q ∧ Induced l r ∧ Onto p ((k : ℤ)-1) ∧ torsion r.quot 0 ∧
    SimpleTriangle p r.quot ∧ SimpleTriangle q r.quot ∧
    (∀ i : ℤ, i ≤ k → Subsingleton (homology D.ker i)) ∧
    (∀ i : ℤ, i < k → Subsingleton (homology B.ker i))
end Kernels

section Geometry
variable {M : Manifold} {m k : ℕ} {Y : Type} [TopologicalSpace Y] [CWStructure Y]

/-- A single cellular approximation for all the pairs. The same relative
arrow R occurs on both sides of excision with the same lifted labels. -/
def CellularCut (a : Fin m → Tube M (k+1) (k+1)) [CWStructure M]
    (U S V L : Subcomplex M) (Q B : Subcomplex Y) (b : Y) (g : C(M,Y)) : Prop :=
  ∃ (h : C(M,Y)) (J : g.Homotopy h),
    (∀ t i z, J (t,attach (a i) z) = g (attach (a i) z)) ∧
    (∀ t x, x ∈ bd M → J (t,x) ∈ B.carrier) ∧
    ∃ (ω : Orientations) (u f s v l r d : Arrow (Pi1 Y b))
      (α : Bases M b u) (β : Bases M b f) (γ : Bases M b s) (δ : Bases M b v)
      (ε : Bases M b l) (ρ : Bases M b r) (σ : Bases M b d)
      (p : Diagram u f r) (q : Diagram s v r) (w : Diagram l r d),
      Restriction ω h U Q α ∧
      PresentsMap ω (ContinuousMap.id M) (ContinuousMap.id Y) h
        (P202.Topology.emptySubcomplex M) (P202.Topology.emptySubcomplex Y) β ∧
      Restriction ω h S Q γ ∧ ExteriorMap ω h V ∅ ∅ δ ∧ Restriction ω h L B ε ∧
      ExteriorMap ω h V S.carrier Q.carrier ρ ∧
      PresentsMap ω (ContinuousMap.id M) (ContinuousMap.id Y) h U Q ρ ∧
      ExteriorMap ω h V (S.carrier ∪ L.carrier) (Q.carrier ∪ B.carrier) σ ∧
      Compatible p α β ρ ∧ Compatible q γ δ ρ ∧ Compatible w ε ρ σ ∧
      (∃ c : Fin m → u.src.V k, CoreCycles a U ω h α.1 c ∧ CentreBasis p c) ∧
      (∀ i : ℤ, i < k → Subsingleton (homology f.ker i)) ∧ Triangles k p q w

def Cut (a : Fin m → Tube M (k+1) (k+1)) (Q B : Subcomplex Y) (g : C(M,Y)) : Prop :=
  ∃ P : SimpleSpec.SmoothPair M (bd M), letI := P.cw
    Finite (Σ n, Cell M n) ∧
    ∃ U S V : Subcomplex M,
      U.carrier = unionTubes a ∧ S.carrier = seam a ∧ V.carrier = exterior a ∧
      U.carrier ∪ V.carrier = Set.univ ∧ U.carrier ∩ V.carrier = S.carrier ∧
      P.sub.carrier ⊆ V.carrier ∧ Disjoint P.sub.carrier U.carrier ∧
      ∀ b : Y, CellularCut a U S V P.sub Q B b g

/-- The boundary has the simple structure induced by a smooth triangulation
of the given source. This includes the empty boundary. -/
def SimpleBoundary (B : Subcomplex Y) (g : C(M,Y)) : Prop :=
  ∃ P : SimpleSpec.SmoothPair M (bd M), letI := P.cw
    Subdivision.SimpleOn P.sub B g

/-- Carry the stabilized target bundle over the entire motion using the
collapse as coefficient map. Both end identifications on the old boundary
are literally the original one. -/
def Carries {X : Type} [TopologicalSpace X] (W : PlaneBundle ℝ X)
    (f : C(M,X)) (h : C(Time × M,X)) : Prop :=
  ∃ e : (W.pullback (f.comp ContinuousMap.snd)).Iso (W.pullback h),
    ∀ z : Time × M, z.1 = 0 ∨ z.2 ∈ bd M → ∀ v,
      W.point (h z) (e.hom.linear z v) = W.point (f z.2) v

variable {X : TopCat.{0}} [CWStructure X] {ξ : Oriented X}

abbrev FundamentalClass {Z : Type} [TopologicalSpace Z] (A : Set Z) (n : ℕ) :=
  PDSpec.H (X := TopCat.of Z) A n

/-- The complex of the expanded target relative to its old cells cancels
one edge against its own free vertex. The fundamental classes of the
pairs and the induced boundary orientations are identified by inclusion. -/
def ExpandedPair (A : Subcomplex X) (B : Subcomplex Y) (i : C(X,Y)) (r : C(Y,X))
    (m k : ℕ) (z : FundamentalClass A.carrier (2*k+1))
    (w : FundamentalClass B.carrier (2*k+1)) : Prop :=
  SimpleSpec.simple i ∧ SimpleSpec.simple r ∧
  (∀ b, Function.Bijective (inducedAt r b)) ∧ (∀ x, r (i x) = x) ∧
  (∃ H : (ContinuousMap.id Y).Homotopy (i.comp r), ∀ t x, H (t,i x) = i x) ∧
  (∃ T : Subcomplex Y, T.carrier = Set.range i ∧ ∀ b : X,
    ∃ C : BasedComplex (Pi1 X b), SimpleSpec.Presents T r b C ∧
      (∀ s, s ≠ 0 → s ≠ 1 → C.r s = 0) ∧
      (∃ (u : Fin m ≃ Fin (C.r 1)) (v : Fin m ≃ Fin (C.r 0)),
        ∀ a, C.d 0 (Pi.single (u a) 1) = Pi.single (v a) 1) ∧
      ∃ (L : C.Split) (P : BasedComplex.Presentation L), BasedComplex.value L P = 0) ∧
  SmoothPDSpec.simplePair B _ w ∧
  PDSpec.pairDegreeOne (X := X) (Y := TopCat.of Y) (TopCat.ofHom i) z w ∧
  PDSpec.pairDegreeOne (X := TopCat.of Y) (Y := X) (TopCat.ofHom r) w z ∧
  ∃ (e : A ≃ₜ B) (u : PDSpec.Absolute (TopCat.of A) (2*k))
    (v : PDSpec.Absolute (TopCat.of B) (2*k)),
    (∀ a : A, (e a).val = i a.val) ∧
    PDSpec.inducedBoundary (X := X) A.carrier z u ∧
    PDSpec.inducedBoundary (X := TopCat.of Y) B.carrier w v ∧
    PDSpec.degreeOne (X := TopCat.of A) (Y := TopCat.of B)
      (TopCat.ofHom (⟨e,e.continuous⟩ : C(A,B))) u v ∧
    PDSpec.orientedSpace.{0,0} (TopCat.of A) _ u ∧ PDSpec.orientedSpace.{0,0} (TopCat.of B) _ v

/-- Place the contraction of each framed tube at its own free endpoint.
All geometric and algebraic conclusions use this one map of pairs. -/
def MovedCut (A : Subcomplex X) (z : FundamentalClass A.carrier (2*k+1))
    (P : Representative (2*k+1) ξ) (a : Fin m → Tube P.M (k+1) (k+1))
    (c : Fin m → ClassData P (k+1)) (l : Fin m → ℕ)
    (D : ∀ i, Triv (target P) (c i).g (l i))
    (E : ∀ i, Extension (c i) (D i) (a i)) : Prop :=
  ∃ (F : CWStructure (Fin m)) (x : X), letI := F
    let f : C(Fin m,X) := ContinuousMap.const _ x
    x ∈ skeleton X 0 ∧
    (∀ n, 0 < n → IsEmpty (Cell (Fin m) n)) ∧
    (∃ b : Fin m ≃ Cell (Fin m) 0, ∀ i, openCell (Fin m) 0 (b i) = {i}) ∧
    ∃ hf : IsCellular f, letI := Cells.cwStructure f hf
      let Q := bottomSubcomplex f hf
      ConnectedSpace (Space f) ∧ Finite (Σ n, Cell (Space f) n) ∧
      ∃ (B : Subcomplex (Space f)) (w : FundamentalClass B.carrier (2*k+1))
        (p : ∀ i, Path (top f ((c i).g (center (k+1)))) (bottom f i))
        (g : C(P.M,Space f)) (H : ((top f).comp P.f).Homotopy g),
        B.carrier = top f '' A.carrier ∧ Q.carrier = Set.range (bottom f) ∧
        Q.carrier ⊆ skeleton (Space f) 0 ∧ Function.Injective (bottom f) ∧
        Disjoint Q.carrier (Set.range (top f)) ∧ ExpandedPair A B (top f) (retract f) m k z w ∧
        PDSpec.pairDegreeOne (X := space P.M) (Y := TopCat.of (Space f)) (TopCat.ofHom g) P.z w ∧
        SimpleBoundary (M := P.M) B g ∧
        (∀ t u, u ∈ bd P.M → H (t,u) = top f (P.f u)) ∧
        (∀ i v, g (attach (a i) v) = bottom f i) ∧ g '' unionTubes a = Q.carrier ∧
        Set.MapsTo g (seam a ∪ bd P.M) (Q.carrier ∪ B.carrier) ∧
        (∀ i, Follows (Y := TopCat.of (Space f)) (E i) (top f) (p i)
          (fun v => H (v.1,attach (a i) v.2))) ∧
        (∀ i, ∃ T : Triv (target P)
          (fun v : Time × Face (k+1) (k+1) => retract f (H (v.1,attach (a i) v.2))) (l i),
          ∀ v u, (target P).point _ (T.coord (0,v) u) =
            (target P).point _ ((E i).last.coord v u)) ∧
        Carries (M := P.M) (target P) P.f ((retract f).comp H.toContinuousMap) ∧
        Cut a Q B g
end Geometry

/-- TOP-08, 4.A17 through the two exactness ranges. With k = n+1 the
lower bound covers precisely all k ≥ 2. The list is nonempty even when
the middle relative group is zero. -/
def statement : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] {ξ : Oriented X}
    (n : ℕ), let k := n+1
    2 ≤ k → ∀ (A : Subcomplex X) (z : FundamentalClass A.carrier (2*k+1)),
    SmoothPDSpec.simplePair A _ z → ∀ P : Representative (2*k+1) ξ,
    PDSpec.pairDegreeOne (X := space P.M) (Y := X) (TopCat.ofHom P.f) P.z z →
    SimpleBoundary (M := P.M) A P.f → relativeConnected k (Set.range (bottom P.f)) →
    ∃ (x : P.M) (m : ℕ) (d : HMarkedDisk.Spec.Chart k)
      (a : Fin m → relativeCube k _ (base P.f x)) (c : Fin m → ClassData P (k+1))
      (t : Fin m → Tube P.M (k+1) (k+1)) (l : Fin m → ℕ)
      (D : ∀ i, Triv (target P) (c i).g (l i))
      (E : ∀ i, Extension (c i) (D i) (t i)),
      0 < m ∧ Generates a ∧ HMarkedDisk.Spec.good d ∧ (∀ i, Represents d (a i) (c i)) ∧
      Function.Injective (fun v : Fin m × Face (k+1) (k+1) => attach (t v.1) v.2) ∧
      MovedCut A z P t c l D E

/-- Specialize the construction to any ordered generating family of
relative representatives. Adjoin one zero exactly in the empty case. -/
def prescribed : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] {ξ : Oriented X}
    {n m : ℕ}, let k := n+1
    2 ≤ k → ∀ (A : Subcomplex X) (z : FundamentalClass A.carrier (2*k+1)),
    SmoothPDSpec.simplePair A _ z → ∀ P : Representative (2*k+1) ξ,
    PDSpec.pairDegreeOne (X := space P.M) (Y := X) (TopCat.ofHom P.f) P.z z →
    SimpleBoundary (M := P.M) A P.f → relativeConnected k (Set.range (bottom P.f)) →
    ∀ (x : P.M) (a : Fin m → relativeCube k _ (base P.f x)), Generates a →
    let r := max m 1
    ∃ (b : Fin r → relativeCube k _ (base P.f x))
      (d : HMarkedDisk.Spec.Chart k) (c : Fin r → ClassData P (k+1))
      (t : Fin r → Tube P.M (k+1) (k+1)) (l : Fin r → ℕ)
      (D : ∀ i, Triv (target P) (c i).g (l i))
      (E : ∀ i, Extension (c i) (D i) (t i)),
      (∀ i, b (Fin.castLE (le_max_left m 1) i) = a i) ∧
      (m = 0 → ∀ i, cls (b i) = constantClass _ _ _) ∧
      Generates b ∧ HMarkedDisk.Spec.good d ∧ (∀ i, Represents d (b i) (c i)) ∧
      Function.Injective (fun v : Fin r × Face (k+1) (k+1) => attach (t v.1) v.2) ∧
      MovedCut A z P t c l D E

end IndexGeometry.TOP08.TubeSpec.Conclusion
