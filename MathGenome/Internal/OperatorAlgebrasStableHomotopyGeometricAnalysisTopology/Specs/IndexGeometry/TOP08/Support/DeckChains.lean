import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.PrismHomotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chains
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.EquivariantPrismChains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellComparison
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Covering

noncomputable section
namespace IndexGeometry.TOP08.DeckSpec
open JointTopology.Homotopy HCover.Spec P202.Cellular P202Specs.Topology
open SubgroupCover CoveringSpec
universe u v

variable {X : Type u} [TopologicalSpace X] [CWStructure X]
  {Y : Type v} [TopologicalSpace Y]

abbrev projection (f : C(X,Y)) (b : Y) :=
  fun z : Pull f (endpoint (⊥ : Subgroup (Pi1 Y b))) => z.val.1

abbrev RelCell (A : Subcomplex X) (n : ℕ) :=
  JointTopology.CellQuotients.Index A n

abbrev Lift (f : C(X,Y)) (b : Y) {n : ℕ} (c : Cell X n) :=
  {l : C(Disk n, Pull f (endpoint (⊥ : Subgroup (Pi1 Y b)))) //
    ∀ z, projection f b (l z) = characteristic X n c z}

abbrev RelLift (f : C(X,Y)) (b : Y) (A : Subcomplex X) (n : ℕ) :=
  Σ c : RelCell A n, Lift f b c.val

def coordinates : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
    {Y : Type v} [TopologicalSpace Y] (f : C(X,Y)) (b : Y),
    Covering (endpoint (⊥ : Subgroup (Pi1 Y b))) →
    ∀ (A : Subcomplex X) (n : ℕ),
    (∀ c : RelCell A n, Nonempty (Lift f b c.val)) ∧
    ∀ l : ∀ c : RelCell A n, Lift f b c.val,
    ∃ (e : RelCell A n × Pi1 Y b ≃ RelLift f b A n)
      (r : (RelLift f b A n →₀ ℤ) ≃+ (RelCell A n →₀ groupRing b)),
      (∀ c g, (e (c,g)).1 = c) ∧
      (∀ c g z, ((e (c,g)).2.val z).val.2 = prepend g ((l c).val z).val.2) ∧
      (∀ x c g, (r x c).coeff g = x (e (c,g))) ∧
      ∀ g x c h, (r.symm (MonoidAlgebra.single g (1 : ℤ) • r x)) (e (c,h)) =
        x (e (c,g⁻¹ * h))

abbrev RingOf (G : Type v) := MonoidAlgebra ℤ G

def bar {G : Type v} [Group G] : RingOf G ≃+ RingOf G :=
  MonoidAlgebra.mapDomainAddEquiv ℤ (Equiv.inv G)

def conversion : Prop :=
  ∀ {G : Type v} [Group G],
    (∀ x : RingOf G, bar (bar x) = x) ∧
    (∀ (g : G) (a : ℤ), bar (MonoidAlgebra.single g a) = MonoidAlgebra.single g⁻¹ a) ∧
    (∀ (g : G) (x : RingOf G),
      bar (MonoidAlgebra.single g⁻¹ 1 * x) = bar x * MonoidAlgebra.single g 1) ∧
    ∀ {I : Type u} [Fintype I] {J : Type u} (M : Matrix I J (RingOf G))
      (x : I → RingOf G) (j : J),
      bar ((Matrix.vecMul x M) j) = ∑ i, bar (M i j) * bar (x i)


open JointTopology.CellComparison JointTopology.CellQuotients JointTopology.CellChains

abbrev Space (f : C(X,Y)) (b : Y) := Pull f (endpoint (⊥ : Subgroup (Pi1 Y b)))

def move {f : C(X,Y)} {b : Y} (g : Pi1 Y b) (x : Space f b) : Space f b :=
  ⟨(x.val.1,prepend g x.val.2),x.property⟩

def comparison : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
    {Y : Type v} [TopologicalSpace Y] (f : C(X,Y)) (b : Y),
    Covering (endpoint (⊥ : Subgroup (Pi1 Y b))) →
    ∀ A : Subcomplex X,
    ∃ (_ : CWStructure (Space f b)) (B : Subcomplex (Space f b))
      (a : Action (Pi1 Y b) B),
      B.carrier = projection f b ⁻¹' A.carrier ∧
      (∀ g x, (a.act g).map x = move g x) ∧
      Nonempty (Comparison a) ∧
      ∀ n, ∃ (i : RelLift f b A n ≃ Index B n)
        (d : Module.Basis (Index B n) ℤ (group B ℤ ℤ n)),
        (∀ k, characteristic (Space f b) n (i k).val = k.2.val) ∧
        ∀ g k, leftC a g n (d k) = d (a.perm n g k)

open P202Specs.RelativeSingularChains P202Specs.CellularChains

def oriented {Z : Type u} [TopologicalSpace Z] [CWStructure Z] (B : Subcomplex Z)
    (n : ℕ) (d : Module.Basis (Index B n) ℤ (group B ℤ ℤ n)) : Prop :=
  ∃ t : ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ),
    ∀ k, d k = (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (diskMap B n k) (t 1)

def based : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
    {Y : Type v} [TopologicalSpace Y] (f : C(X,Y)) (b : Y),
    Covering (endpoint (⊥ : Subgroup (Pi1 Y b))) →
    ∀ A : Subcomplex X,
    ∃ (_ : CWStructure (Space f b)) (B : Subcomplex (Space f b))
      (a : Action (Pi1 Y b) B)
      (i : ∀ n, RelLift f b A n ≃ Index B n)
      (d : ∀ n, Module.Basis (Index B n) ℤ (group B ℤ ℤ n)),
      B.carrier = projection f b ⁻¹' A.carrier ∧
      (∀ g x, (a.act g).map x = move g x) ∧
      Nonempty (Comparison a) ∧
      (∀ n k, characteristic (Space f b) n (i n k).val = k.2.val) ∧
      (∀ n, oriented B n (d n)) ∧
      ∀ (l : ∀ n (c : RelCell A n), Lift f b c.val) (ε : ∀ n, RelCell A n → ℤˣ),
      ∃ (r : ∀ n, group B ℤ ℤ n ≃+ (RelCell A n →₀ groupRing b))
        (δ : ∀ n, (RelCell A (n+1) →₀ groupRing b) →ₗ[groupRing b]
          (RelCell A n →₀ groupRing b)),
        (∀ n c, r n ((ε n c : ℤ) • d n (i n ⟨c,l n c⟩)) = Finsupp.single c 1) ∧
        (∀ n g x, r n (leftC a g n x) = MonoidAlgebra.single g (1 : ℤ) • r n x) ∧
        (∀ n x, δ n (r (n+1) x) = r n (boundary B ℤ ℤ n x)) ∧
        ∀ n x, δ n (δ (n+1) x) = 0

section
variable {R : Type v} [Ring R]
  {U V W U' V' W' : Type u}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
  [Module R U] [Module R V] [Module R W]
  [Module R U'] [Module R V'] [Module R W']

/-- One degree of the differential, with U the suspended source term. -/
def coneD (d : U →ₗ[R] U') (e : V →ₗ[R] V') (f : U →ₗ[R] V') :
    V × U →ₗ[R] V' × U' :=
  ((e.comp (LinearMap.fst _ _ _)) + f.comp (LinearMap.snd _ _ _)).prod
    (-(d.comp (LinearMap.snd _ _ _)))

def shear (h : U →ₗ[R] V) : (V × U) ≃ₗ[R] (V × U) where
  toFun p := (p.1 - h p.2,p.2)
  invFun p := (p.1 + h p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [sub_add_sub_comm]
  map_smul' t p := by simp [smul_sub]

def homotopyShear : Prop :=
  ∀ {R : Type v} [Ring R] {U V U' V' : Type u}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup U'] [AddCommGroup V']
    [Module R U] [Module R V] [Module R U'] [Module R V']
    (d : U →ₗ[R] U') (e : V →ₗ[R] V') (f : U →ₗ[R] V')
    (h : U →ₗ[R] V) (k : U' →ₗ[R] V') (p : V × U),
    coneD d e (f + e.comp h + k.comp d) (shear h p) = shear k (coneD d e f p)

def doubleD (d : U →ₗ[R] U') (e : V →ₗ[R] V') (b : V' →ₗ[R] W')
    {Z : Type u} [AddCommGroup Z] [Module R Z]
    (a : W →ₗ[R] Z) (f : U →ₗ[R] V') (g : V' →ₗ[R] Z)
    (p : (V × U) × (W × V')) : (V' × U') × (Z × W') :=
  ((e p.1.1 + f p.1.2 - p.2.2, -d p.1.2),coneD b a g p.2)

def splitCoords (f : U →ₗ[R] V') (g : V →ₗ[R] W) :
    ((V × U) × (W × V')) ≃ₗ[R] ((W × U) × (V × V')) where
  toFun p := ((p.2.1 + g p.1.1,p.1.2),(p.1.1,p.2.2 - f p.1.2))
  invFun p := ((p.2.1,p.1.2),(p.1.1 - g p.2.1,p.2.2 + f p.1.2))
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [sub_add_sub_comm,add_add_add_comm]
  map_smul' t p := by simp [smul_sub]

def cylinders : Prop :=
  ∀ {R : Type v} [Ring R] {U V W U' V' W' T : Type u}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module R U] [Module R V] [Module R W] [Module R T]
    [Module R U'] [Module R V'] [Module R W']
    (d : U →ₗ[R] U') (e : V →ₗ[R] V') (b : V' →ₗ[R] T) (a : W →ₗ[R] W')
    (f : U →ₗ[R] V') (f' : U' →ₗ[R] T) (g : V →ₗ[R] W) (g' : V' →ₗ[R] W'),
    (∀ x, b (f x) = f' (d x)) → (∀ y, a (g y) = g' (e y)) →
    (∀ p, doubleD d e b a f g' (p,0) = (coneD d e f p,0)) ∧
    (∀ p, (doubleD d e b a f g' p).2 = coneD b a g' p.2) ∧
    ∀ p, splitCoords f' g' (doubleD d e b a f g' p) =
      (coneD d a (g'.comp f) (splitCoords f g p).1,
        coneD b e (-LinearMap.id) (splitCoords f g p).2)
end

def extension : Prop :=
  ∀ {G H : Type v} [Group G] [Group H] (φ : G →* H),
    let ρ := MonoidAlgebra.mapDomainRingHom ℤ φ
    (∀ g z, ρ (MonoidAlgebra.single g z) = MonoidAlgebra.single (φ g) z) ∧
    ∀ {I J K : Type u} [Fintype J] (M : Matrix I J (RingOf G))
      (N : Matrix J K (RingOf G)) (x : J → RingOf G),
      (M * N).map ρ = M.map ρ * N.map ρ ∧
      (fun k => ρ (Matrix.vecMul x N k)) = Matrix.vecMul (ρ ∘ x) (N.map ρ)

open KTheoryFoundations.CoverHomologySpec KTheoryFoundations.EquivariantPrismChainsSpec
def projMap (f : C(X,Y)) (b : Y) : C(Space f b,X) :=
  ⟨DeckSpec.projection f b, continuous_fst.comp continuous_subtype_val⟩

def charts : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
    {Y : Type v} [TopologicalSpace Y] (f : C(X,Y)) (b : Y),
    Covering (endpoint (⊥ : Subgroup (Pi1 Y b))) →
    ∃ a : Pi1 Y b →* deck (projMap f b),
      (∀ g x, (a g).val x = move g x) ∧
      IsRegular (Y := TopCat.of X) (E := TopCat.of (Space f b)) (projMap f b) a ∧
      ∀ (A : Subcomplex X) (l : ∀ n (c : RelCell A n), Lift f b c.val)
        (ω : ∀ n, DiskOrientation.{max u v} n),
      ∃ K : ChartBases (Y := TopCat.of X) (E := TopCat.of (Space f b)) (projMap f b) a A,
        K.orientation = ω ∧ ∀ n c, K.lift n c = (l n c).val

def prisms : Prop :=
  CylinderSubcomplexes.{u} ∧ PrismOrientation.{max u v} ∧
    EquivariantPrismDifferential.{u,max u v,v} ∧
    EquivariantRelativePrismChains.{u,max u v,v}

/-- Degreewise quotient of target plus cylinder by the bottom and the
graph relation at the top. In degree zero take the prism summand zero. -/
def glue {R : Type v} [Ring R] {D C P : Type u}
    [AddCommGroup D] [AddCommGroup C] [AddCommGroup P]
    [Module R D] [Module R C] [Module R P] (f : C →ₗ[R] D) :
    (D × C × C × P) →ₗ[R] (D × P) where
  toFun z := (z.1 + f z.2.2.1,z.2.2.2)
  map_add' z w := by simp [add_add_add_comm]
  map_smul' t z := by simp [smul_add]

def gluing : Prop :=
  ∀ {R : Type v} [Ring R] {D C P : Type u}
    [AddCommGroup D] [AddCommGroup C] [AddCommGroup P]
    [Module R D] [Module R C] [Module R P] (f : C →ₗ[R] D),
    Function.Surjective (glue (P := P) f) ∧
    (∀ z : D × C × C × P, glue f z = 0 ↔ ∃ b t, z = (-f t,b,t,0)) ∧
    ∀ {D' P' : Type u} [AddCommGroup D'] [AddCommGroup P']
      [Module R D'] [Module R P']
      (e : D →ₗ[R] D') (d : C →ₗ[R] P) (k : P →ₗ[R] P') (g : P →ₗ[R] D'),
      (∀ x, e (f x) = g (d x)) → ∀ y b t x,
        glue g (e y,d b - x,d t + x,-k x) = coneD k e g (glue f (y,b,t,x))


abbrev inducedAt (f : C(X,Y)) (x : X) :=
  (⟨f,rfl⟩ : PointedMap X Y x (f x)).induced

abbrev IdSpace (x : X) := Space (ContinuousMap.id X) x

def pathLift : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {Y : Type v} [TopologicalSpace Y] (f : C(X,Y)) (x : X),
    ∃ F : C(IdSpace x, Space f (f x)),
      (∀ z, (F z).val.1 = z.val.1) ∧
      (∀ g z, F (move g z) = move (inducedAt f x g) (F z)) ∧
      ∀ (w : X) (p : PathClass x w),
        (F ⟨(w,mkClass ⊥ p),rfl⟩).val.2 = mkClass ⊥ (p.map f)

section
variable {Z : Type u} [TopologicalSpace Z]
abbrev Choices (f : C(X,Z)) (b : Z) (A : Subcomplex X) :=
  ∀ n (c : RelCell A n), Lift f b c.val

/-- Coordinates on the geometric skeletal homology groups, with a common
orientation generator for comparing different covers. -/
structure Frame (f : C(X,Z)) (b : Z) (A : Subcomplex X)
    (ω : ∀ n, DiskOrientation.{u} n) (l : Choices f b A)
    [CWStructure (Space f b)] where
  B : Subcomplex (Space f b)
  carrier : B.carrier = DeckSpec.projection f b ⁻¹' A.carrier
  allCells : ∀ n, HCellCover.Spec.Lifts (DeckSpec.projection f b) n ≃ Cell (Space f b) n
  charts : ∀ n k, characteristic (Space f b) n (allCells n k) = k.val
  action : Action (Pi1 Z b) B
  acts : ∀ g x, (action.act g).map x = move g x
  cmp : Comparison action
  idx : ∀ n, RelLift f b A n ≃ Index B n
  chart : ∀ n k, characteristic (Space f b) n (idx n k).val = k.2.val
  coord : ∀ n, group B ℤ ℤ n ≃+ (RelCell A n →₀ groupRing b)
  gen : ∀ n c, coord n ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
    (diskMap B n (idx n ⟨c,l n c⟩)) (ω n 1)) = Finsupp.single c 1
  equivariant : ∀ n g y, coord n (leftC action g n y) =
    MonoidAlgebra.single g (1 : ℤ) • coord n y
  diff : ∀ n, (RelCell A (n+1) →₀ groupRing b) →ₗ[groupRing b] (RelCell A n →₀ groupRing b)
  boundary_eq : ∀ n y, diff n (coord (n+1) y) = coord n (boundary B ℤ ℤ n y)

def frames : Prop :=
  ∀ {X Z : Type u} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Z]
    (f : C(X,Z)) (b : Z), Covering (endpoint (⊥ : Subgroup (Pi1 Z b))) →
    ∃ _ : CWStructure (Space f b), ∀ (A : Subcomplex X)
      (ω : ∀ n, DiskOrientation.{u} n) (l : Choices f b A), Nonempty (Frame f b A ω l)

def baseChange : Prop :=
  ∀ {X Z : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [TopologicalSpace Z] (f : C(X,Z)) (x : X),
    Covering (endpoint (⊥ : Subgroup (Pi1 Z (f x)))) →
    ∀ (A : Subcomplex X) (ω : ∀ n, DiskOrientation.{u} n)
      (l : Choices (ContinuousMap.id X) x A),
    ∃ (_ : CWStructure (IdSpace x)) (_ : CWStructure (Space f (f x)))
      (k : Choices f (f x) A)
      (P : Frame (ContinuousMap.id X) x A ω l) (Q : Frame f (f x) A ω k)
      (F : CellularMap (IdSpace x) (Space f (f x))) (h : Set.MapsTo F.map P.B.carrier Q.B.carrier),
      (∀ z, (F.map z).val.1 = z.val.1) ∧
      (∀ g z, F.map (move g z) = move (inducedAt f x g) (F.map z)) ∧
      (∀ n c, F.map.comp (l n c).val = (k n c).val) ∧
      let ρ := MonoidAlgebra.mapDomainRingHom ℤ (inducedAt f x)
      (∀ n y c, Q.coord n (layerPush P.B Q.B F h n y) c = ρ (P.coord n y c)) ∧
      ∀ n i j, Q.diff n (Finsupp.single i 1) j = ρ (P.diff n (Finsupp.single i 1) j)
end

open KTheoryFoundations.RelativeObstructionStages TOP05.Chains
open CategoryTheory

def diskClass (A : Subcomplex X) (n : ℕ) (k : Index A n) (t : DiskOrientation.{u} n) :=
  (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (diskMap A n k) (t 1)

def triples : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (A B : Subcomplex X)
    (h : A.carrier ⊆ B.carrier),
    letI := subcomplexCWStructure B
    ∃ (D : Subcomplex B) (hd : D.carrier = (Subtype.val : B → X) ⁻¹' A.carrier)
      (i : CCell D ⟶ CCell A) (q : CCell A ⟶ CCell B),
      let hi : Set.MapsTo (cellInclusion B).map D.carrier A.carrier :=
        fun _ hx => show _ ∈ (Subtype.val : B → X) ⁻¹' A.carrier from hd ▸ hx
      (∀ n, i.f n = layerPush D A (cellInclusion B) hi n) ∧
      (∀ n, q.f n = layerPush A B (CellularMap.id X) h n) ∧
      ∀ n (t : DiskOrientation.{u} n),
      ∃ E : (group D ℤ ℤ n × group B ℤ ℤ n) ≃+ group A ℤ ℤ n,
        (∀ z, E (z,0) = i.f n z) ∧
        (∀ z, q.f n (E z) = z.2) ∧
        (∀ k : Index B n, ∃ j : Index A n, j.val = k.val ∧
          E (0,diskClass B n k t) = diskClass A n j t) ∧
        (∀ k : Index D n, ∃ j : Index A n, j.val = (show B.cells n from k.val).val ∧
          E (diskClass D n k t,0) = diskClass A n j t) ∧
        ∀ {G : Type v} [Group G] (a : Action G A) (b : Action G B),
          (∀ g x, (a.act g).map x = (b.act g).map x) →
          (∀ g y, leftC a g n (E (0,y)) = E (0,leftC b g n y)) ∧
          (∀ g y, q.f n (leftC a g n y) = leftC b g n (q.f n y))


universe w
def cellularHomotopy : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
    {G : Type v} [Group G] {H : Type w} [Group H]
    (a : Action G A) (b : Action H B) (φ : G →* H)
    (f g : CellularMap X Y) (hf : Set.MapsTo f.map A.carrier B.carrier)
    (hg : Set.MapsTo g.map A.carrier B.carrier)
    (K : P202Specs.PrismHomotopy.PairHomotopy (onTotal A B f hf) (onTotal A B g hg)),
    (∀ r t x, K.homotopy (t,(a.act r).map x) = (b.act (φ r)).map (K.homotopy (t,x))) →
    ∃ (F L : CCell A ⟶ CCell B) (k : Homotopy L F),
      (∀ n, F.f n = layerPush A B f hf n) ∧ (∀ n, L.f n = layerPush A B g hg n) ∧
      ∀ r i j, leftC a r i ≫ k.hom i j = k.hom i j ≫ leftC b (φ r) j

open P202.Topology.MappingCylinder

/-- Choose the lifts on the mapping cylinder by holding each source lift
constant in the interval direction. -/
def cylinderBasis : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsCellular f)
    (p : C(Y,Z)) (b : Z), Covering (endpoint (⊥ : Subgroup (Pi1 Z b))) →
    ∀ (l : ∀ n (c : Cell X n), Lift (p.comp f) b c)
      (k : ∀ n (c : Cell Y n), Lift p b c) (ω : ∀ n, DiskOrientation.{u} n),
    letI := Cells.cwStructure f hf
    let A := bottomSubcomplex f hf
    let q := p.comp (retract f)
    ∃ (t : ∀ n, Cell Y n → RelCell A n) (r : ∀ n, Cell X n → RelCell A (n+1))
      (s : Choices q b A) (_ : CWStructure (DeckSpec.Space q b)),
      Nonempty (Frame q b A ω s) ∧
      Function.Bijective (t 0) ∧
      (∀ n, Function.Bijective (Sum.elim (t (n+1)) (r n))) ∧
      (∀ n c, (t n c).val = CellLabel.top c) ∧
      (∀ n c, (r n c).val = CellLabel.prism c) ∧
      (∀ n c z, ((s n (t n c)).val z).val.2 = ((k n c).val z).val.2) ∧
      ∀ n c z, ((s (n+1) (r n c)).val z).val.2 =
        ((l n c).val (P202.Topology.DiskCylinder.parametrization n z).1).val.2

def cylinderTop : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsCellular f)
    (p : C(Y,Z)) (b : Z) (D : Subcomplex Y), D.carrier = ∅ →
    letI := Cells.cwStructure f hf
    let A := bottomSubcomplex f hf
    let q := p.comp (retract f)
    ∀ [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
      (ω : ∀ n, DiskOrientation.{u} n) (k : Choices p b D) (s : Choices q b A)
      (P : Frame p b D ω k) (Q : Frame q b A ω s)
      (t : ∀ n, Cell Y n → RelCell A n),
      (∀ n c, (t n c).val = CellLabel.top c) →
      (∀ n (c : RelCell D n) z, ((s n (t n c.val)).val z).val.2 = ((k n c).val z).val.2) →
      ∃ (T : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
        (h : Set.MapsTo T.map P.B.carrier Q.B.carrier) (i : CCell P.B ⟶ CCell Q.B),
        (∀ z, (T.map z).val = (top f z.val.1,z.val.2)) ∧
        (∀ n, i.f n = layerPush P.B Q.B T h n) ∧
        (∀ n g, leftC P.action g n ≫ i.f n = i.f n ≫ leftC Q.action g n) ∧
        ∀ n (c : RelCell D n), Q.coord n
          (i.f n ((P.coord n).symm (Finsupp.single c 1))) = Finsupp.single (t n c.val) 1


open scoped unitInterval
/-- A homotopy which raises the relative skeletal filtration by one. -/
structure Track {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (A : Subcomplex X) (B : Subcomplex Y) where
  path : C(I × X,Y)
  ends : Bool → CellularMap X Y
  stable : ∀ b, Set.MapsTo (ends b).map A.carrier B.carrier
  endpoint_eq : ∀ b x, path (P202.Topology.CellularApproximation.Cylinder.endpoint b,x) =
    (ends b).map x
  raises : ∀ n t x, x ∈ stage A n → path (t,x) ∈ stage B (n+1)

def cellularPrism : Prop :=
  ∀ (ω : ∀ n, DiskOrientation.{u} n),
    ∃ η : ∀ n, DiskOrientation.{u} (n+1),
    ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
      (H : Track A B),
    ∃ p : ∀ n, group A ℤ ℤ n ⟶ group B ℤ ℤ (n+1),
      let e : ∀ b : Bool, ∀ n, group A ℤ ℤ n ⟶ group B ℤ ℤ n := fun b n => layerPush A B (H.ends b) (H.stable b) n
      (∀ n x, boundary B ℤ ℤ (n+1) (p (n+1) x) =
        e true (n+1) x - e false (n+1) x - p n (boundary A ℤ ℤ n x)) ∧
      (∀ x, boundary B ℤ ℤ 0 (p 0 x) = e true 0 x - e false 0 x) ∧
      ∀ n (i : Index A n) (j : Index B (n+1)),
        (∀ z, let v := P202.Topology.DiskCylinder.parametrization n z
              H.path (v.2,characteristic X n i.val v.1) = characteristic Y (n+1) j.val z) →
        p n (diskClass A n i (ω n)) = diskClass B (n+1) j (η n)


abbrev component {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
    (i : CCell A ⟶ CCell B) (n : ℕ) : group A ℤ ℤ n ⟶ group B ℤ ℤ n := i.f n

/-- The source prism and target inclusion in the actual lifted cylinder.
The bottom face is killed, so the two displayed differential formulas
are the cone differential on the two families of generators. -/
def liftedCone : Prop :=
  ∃ ω : ∀ n, DiskOrientation.{u} n,
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsCellular f)
    (p : C(Y,Z)) (b : Z) (C₀ : Subcomplex X) (D₀ : Subcomplex Y),
    C₀.carrier = ∅ → D₀.carrier = ∅ →
    letI := Cells.cwStructure f hf
    let A := bottomSubcomplex f hf
    let q := p.comp (retract f)
    ∀ [CWStructure (DeckSpec.Space (p.comp f) b)] [CWStructure (DeckSpec.Space p b)]
      [CWStructure (DeckSpec.Space q b)]
      (l : Choices (p.comp f) b C₀) (k : Choices p b D₀) (s : Choices q b A)
      (P : Frame (p.comp f) b C₀ ω l) (R : Frame p b D₀ ω k) (Q : Frame q b A ω s)
      (t : ∀ n, Cell Y n → RelCell A n) (r : ∀ n, Cell X n → RelCell A (n+1)),
      (∀ n c, (t n c).val = CellLabel.top c) →
      (∀ n c, (r n c).val = CellLabel.prism c) →
      (∀ n (c : RelCell D₀ n) z, ((s n (t n c.val)).val z).val.2 = ((k n c).val z).val.2) →
      (∀ n (c : RelCell C₀ n) z, ((s (n+1) (r n c.val)).val z).val.2 =
        ((l n c).val (P202.Topology.DiskCylinder.parametrization n z).1).val.2) →
      ∃ (F : CellularMap (DeckSpec.Space (p.comp f) b) (DeckSpec.Space p b))
        (h : Set.MapsTo F.map P.B.carrier R.B.carrier)
        (a : CCell P.B ⟶ CCell R.B) (i : CCell R.B ⟶ CCell Q.B)
        (v : ∀ n, group P.B ℤ ℤ n ⟶ group Q.B ℤ ℤ (n+1)),
        (∀ z, (F.map z).val = (f z.val.1,z.val.2)) ∧
        (∀ n, a.f n = layerPush P.B R.B F h n) ∧
        (∀ n g, leftC P.action g n ≫ a.f n = a.f n ≫ leftC R.action g n) ∧
        (∀ n g, leftC R.action g n ≫ i.f n = i.f n ≫ leftC Q.action g n) ∧
        (∀ n g, leftC P.action g n ≫ v n = v n ≫ leftC Q.action g (n+1)) ∧
        (∀ n (c : RelCell D₀ n), Q.coord n
          (i.f n ((R.coord n).symm (Finsupp.single c 1))) = Finsupp.single (t n c.val) 1) ∧
        (∀ n (c : RelCell C₀ n), Q.coord (n+1)
          (v n ((P.coord n).symm (Finsupp.single c 1))) = Finsupp.single (r n c.val) 1) ∧
        (∀ n y x, boundary Q.B ℤ ℤ (n+1) (component i (n+2) y + v (n+1) x) =
          component i (n+1) (boundary R.B ℤ ℤ (n+1) y + component a (n+1) x) - v n (boundary P.B ℤ ℤ n x)) ∧
        ∀ y x, boundary Q.B ℤ ℤ 0 (component i 1 y + v 0 x) =
          component i 0 (boundary R.B ℤ ℤ 0 y + component a 0 x)


abbrev Rows (b : Y) (A : Subcomplex X) (n : ℕ) := RelCell A n →₀ groupRing b

section Rows
variable {V W : Type u} [TopologicalSpace V] [CWStructure V] [TopologicalSpace W]
  {p : C(X,W)} {q : C(V,W)} {b : W} {A : Subcomplex X} {B : Subcomplex V}
  {ω : ∀ n, DiskOrientation.{u} n} {l : Choices p b A} {s : Choices q b B}
  [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]

/-- Row matrices of a lift that leaves the covering-space coordinate fixed. -/
def inducedRows (P : Frame p b A ω l) (Q : Frame q b B ω s)
    (f : C(X,V)) (a : ∀ n, Rows b A n →ₗ[groupRing b] Rows b B n) : Prop :=
  (∃ (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : Set.MapsTo F.map P.B.carrier Q.B.carrier),
    (∀ w, (F.map w).val = (f w.val.1,w.val.2)) ∧
    ∀ n x, a n (P.coord n x) = Q.coord n (layerPush P.B Q.B F h n x)) ∧
  ∀ n x, Q.diff n (a (n+1) x) = a n (P.diff n x)
end Rows

/- The isomorphisms send standard rows to the specified oriented lifts.
Degree zero has no suspended summand. -/
set_option maxHeartbeats 2000000 in
def coneCoordinates : Prop :=
  ∃ ω : ∀ n, DiskOrientation.{u} n,
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsCellular f)
    (p : C(Y,Z)) (b : Z) (C₀ : Subcomplex X) (D₀ : Subcomplex Y),
    Covering (endpoint (⊥ : Subgroup (Pi1 Z b))) → C₀.carrier = ∅ → D₀.carrier = ∅ →
    letI := Cells.cwStructure f hf
    let A := bottomSubcomplex f hf
    let q := p.comp (retract f)
    ∀ [CWStructure (DeckSpec.Space (p.comp f) b)] [CWStructure (DeckSpec.Space p b)]
      (l : Choices (p.comp f) b C₀) (k : Choices p b D₀)
      (P : Frame (p.comp f) b C₀ ω l) (R : Frame p b D₀ ω k),
    ∃ (_ : CWStructure (DeckSpec.Space q b)) (s : Choices q b A) (Q : Frame q b A ω s)
      (t : ∀ n, RelCell D₀ n → RelCell A n) (r : ∀ n, RelCell C₀ n → RelCell A (n+1))
      (a : ∀ n, Rows b C₀ n →ₗ[groupRing b] Rows b D₀ n)
      (e₀ : Rows b D₀ 0 ≃ₗ[groupRing b] Rows b A 0)
      (e : ∀ n, (Rows b D₀ (n+1) × Rows b C₀ n) ≃ₗ[groupRing b] Rows b A (n+1)),
      inducedRows P R f a ∧
      (∀ n c, (t n c).val = CellLabel.top c.val) ∧
      (∀ n c, (r n c).val = CellLabel.prism c.val) ∧
      (∀ n c w, ((s n (t n c)).val w).val.2 = ((k n c).val w).val.2) ∧
      (∀ n c w, ((s (n+1) (r n c)).val w).val.2 =
        ((l n c).val (P202.Topology.DiskCylinder.parametrization n w).1).val.2) ∧
      (∀ c, e₀ (Finsupp.single c 1) = Finsupp.single (t 0 c) 1) ∧
      (∀ n c, e n (Finsupp.single c 1,0) = Finsupp.single (t (n+1) c) 1) ∧
      (∀ n c, e n (0,Finsupp.single c 1) = Finsupp.single (r n c) 1) ∧
      (∀ y x, e₀.symm (Q.diff 0 (e 0 (y,x))) = R.diff 0 y + a 0 x) ∧
      ∀ n y x, (e n).symm (Q.diff (n+1) (e (n+1) (y,x))) =
        (R.diff (n+1) y + a (n+1) x,-P.diff n x)

/- Successive cylinders modulo the first bottom. The inner bottom is
the seam, whose contribution is the negative unsuspended Y row. -/
set_option maxHeartbeats 3000000 in
def successiveCoordinates : Prop :=
  ∃ ω : ∀ n, DiskOrientation.{u} n,
  ∀ {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [CWStructure X] [CWStructure Y] [CWStructure Z]
    (f : C(X,Y)) (_ : IsCellular f) (g : C(Y,Z)) (hg : IsCellular g)
    (p : C(Z,W)) (b : W) (C₀ : Subcomplex X) (D₀ : Subcomplex Y) (E₀ : Subcomplex Z),
    Covering (endpoint (⊥ : Subgroup (Pi1 W b))) →
    C₀.carrier = ∅ → D₀.carrier = ∅ → E₀.carrier = ∅ →
    letI := Cells.cwStructure g hg
    let m := (bottom g).comp f
    ∃ hm : IsCellular m,
    letI := Cells.cwStructure m hm
    let A := bottomSubcomplex m hm
    let q := (p.comp (retract g)).comp (retract m)
    let d := p.comp g
    let a := d.comp f
    ∀ [CWStructure (DeckSpec.Space a b)] [CWStructure (DeckSpec.Space d b)]
      [CWStructure (DeckSpec.Space p b)]
      (l : Choices a b C₀) (k : Choices d b D₀) (j : Choices p b E₀)
      (P : Frame a b C₀ ω l) (R : Frame d b D₀ ω k) (S : Frame p b E₀ ω j),
    ∃ (_ : CWStructure (DeckSpec.Space q b)) (s : Choices q b A) (Q : Frame q b A ω s)
      (y : ∀ n, RelCell D₀ n → RelCell A n) (x : ∀ n, RelCell C₀ n → RelCell A (n+1))
      (z : ∀ n, RelCell E₀ n → RelCell A n) (v : ∀ n, RelCell D₀ n → RelCell A (n+1))
      (α : ∀ n, Rows b C₀ n →ₗ[groupRing b] Rows b D₀ n)
      (β : ∀ n, Rows b D₀ n →ₗ[groupRing b] Rows b E₀ n)
      (e₀ : (Rows b D₀ 0 × Rows b E₀ 0) ≃ₗ[groupRing b] Rows b A 0)
      (e : ∀ n, ((Rows b D₀ (n+1) × Rows b C₀ n) ×
        (Rows b E₀ (n+1) × Rows b D₀ n)) ≃ₗ[groupRing b] Rows b A (n+1)),
      inducedRows P R f α ∧ inducedRows R S g β ∧
      (∀ n c, (y n c).val = CellLabel.top (CellLabel.bottom c.val)) ∧
      (∀ n c, (x n c).val = CellLabel.prism c.val) ∧
      (∀ n c, (z n c).val = CellLabel.top (CellLabel.top c.val)) ∧
      (∀ n c, (v n c).val = CellLabel.top (CellLabel.prism c.val)) ∧
      (∀ n c w, ((s n (y n c)).val w).val.2 = ((k n c).val w).val.2) ∧
      (∀ n c w, ((s n (z n c)).val w).val.2 = ((j n c).val w).val.2) ∧
      (∀ n c w, ((s (n+1) (x n c)).val w).val.2 =
        ((l n c).val (P202.Topology.DiskCylinder.parametrization n w).1).val.2) ∧
      (∀ n c w, ((s (n+1) (v n c)).val w).val.2 =
        ((k n c).val (P202.Topology.DiskCylinder.parametrization n w).1).val.2) ∧
      (∀ c, e₀ (Finsupp.single c 1,0) = Finsupp.single (y 0 c) 1) ∧
      (∀ c, e₀ (0,Finsupp.single c 1) = Finsupp.single (z 0 c) 1) ∧
      (∀ n c, e n ((Finsupp.single c 1,0),0) = Finsupp.single (y (n+1) c) 1) ∧
      (∀ n c, e n ((0,Finsupp.single c 1),0) = Finsupp.single (x n c) 1) ∧
      (∀ n c, e n (0,(Finsupp.single c 1,0)) = Finsupp.single (z (n+1) c) 1) ∧
      (∀ n c, e n (0,(0,Finsupp.single c 1)) = Finsupp.single (v n c) 1) ∧
      (∀ y' x' z' v', e₀.symm (Q.diff 0 (e 0 ((y',x'),(z',v')))) =
        (R.diff 0 y' + α 0 x' - v', S.diff 0 z' + β 0 v')) ∧
      ∀ n y' x' z' v', (e n).symm (Q.diff (n+1) (e (n+1) ((y',x'),(z',v')))) =
        ((R.diff (n+1) y' + α (n+1) x' - v',-P.diff n x'),
         (S.diff (n+1) z' + β (n+1) v',-R.diff n v'))


/-- The first term of the triple carries the restriction of the same
deck action, and its chain inclusion is equivariant. -/
def restrictedAction : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (A B : Subcomplex X),
    letI := subcomplexCWStructure B
    ∀ (D : Subcomplex B) (hd : D.carrier = (Subtype.val : B → X) ⁻¹' A.carrier)
      {G : Type v} [Group G] (a : Action G A) (b : Action G B),
      (∀ g x, (a.act g).map x = (b.act g).map x) →
      let hi : Set.MapsTo (cellInclusion B).map D.carrier A.carrier :=
        fun _ hx => show _ ∈ (Subtype.val : B → X) ⁻¹' A.carrier from hd ▸ hx
      ∃ d : Action G D, Nonempty (Comparison d) ∧
        (∀ g x, ((d.act g).map x).val = (a.act g).map x.val) ∧
        ∀ g n, leftC d g n ≫ layerPush D A (cellInclusion B) hi n =
          layerPush D A (cellInclusion B) hi n ≫ leftC a g n

/-- A homotopy of cellular pair maps lifts from the canonical first
map. The transported endpoint uses the same source covering. -/
def homotopyLift : Prop :=
  ∀ {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [CWStructure X] [CWStructure Y] (f g : C(X,Y)) (_ : IsCellular f) (_ : IsCellular g)
    (p : C(Y,W)) (b : W) (A : Subcomplex X) (B : Subcomplex Y)
    (H : ContinuousMap.Homotopy f g),
    Covering (endpoint (⊥ : Subgroup (Pi1 W b))) →
    (∀ t x, x ∈ A.carrier → H (t,x) ∈ B.carrier) →
    ∀ [CWStructure (DeckSpec.Space (p.comp f) b)] [CWStructure (DeckSpec.Space p b)]
      (ω : ∀ n, DiskOrientation.{u} n) (l : Choices (p.comp f) b A) (s : Choices p b B)
      (P : Frame (p.comp f) b A ω l) (Q : Frame p b B ω s),
    ∃ (F G : CellularMap (DeckSpec.Space (p.comp f) b) (DeckSpec.Space p b))
      (hF : Set.MapsTo F.map P.B.carrier Q.B.carrier) (hG : Set.MapsTo G.map P.B.carrier Q.B.carrier)
      (K : P202Specs.PrismHomotopy.PairHomotopy (onTotal P.B Q.B F hF) (onTotal P.B Q.B G hG)),
      (∀ z, (F.map z).val = (f z.val.1,z.val.2)) ∧
      (∀ z, (G.map z).val.1 = g z.val.1) ∧
      (∀ t z, (K.homotopy (t,z)).val.1 = H (t,z.val.1)) ∧
      ∀ r t z, K.homotopy (t,(P.action.act r).map z) =
        (Q.action.act r).map (K.homotopy (t,z))


/-- Involuting the coefficients converts lifted chains to right-module
columns. The sum uses finite support even for an infinite set of cells. -/
def rightColumns : Prop :=
  ∀ {X W : Type u} [TopologicalSpace X] [TopologicalSpace W] [CWStructure X]
    (p : C(X,W)) (b : W) [CWStructure (DeckSpec.Space p b)]
    (A : Subcomplex X) (ω : ∀ n, DiskOrientation.{u} n) (l : Choices p b A)
    (P : Frame p b A ω l),
    ∃ col : ∀ n, group P.B ℤ ℤ n ≃+ Rows b A n,
      (∀ n x i, col n x i = bar (P.coord n x i)) ∧
      (∀ n (g : Pi1 W b) x i, col n (leftC P.action g⁻¹ n x) i =
        col n x i * MonoidAlgebra.single g (1 : ℤ)) ∧
      (∀ n x j, P.coord n (boundary P.B ℤ ℤ n x) j =
        ∑ i ∈ (P.coord (n+1) x).support,
          P.coord (n+1) x i * P.diff n (Finsupp.single i 1) j) ∧
      ∀ n x j, col n (boundary P.B ℤ ℤ n x) j =
        ∑ i ∈ (P.coord (n+1) x).support,
          bar (P.diff n (Finsupp.single i 1) j) * col (n+1) x i

end IndexGeometry.TOP08.DeckSpec
