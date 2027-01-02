import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ForgetBundle

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12
namespace IndexGeometry.TOP05.BordismSpec

inductive StructureGroup
  | O | SO | U | framed

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Time := Set.Icc (0 : ℝ) 1
variable {g : StructureGroup} {r s d e q p n m : ℕ}

/-- Adjacent real coordinates are the real and imaginary parts. -/
def complexPlane (P : Submodule ℝ (V q)) : Prop :=
  Even q ∧ ∀ v ∈ P, ∀ w : V q,
    (∀ i j : Fin q, Even i.val → j.val = i.val + 1 →
      w i = -v j ∧ w j = v i) → w ∈ P

/-- Finite Grassmannian model. A frame sign is retained in dimension zero.
In the framed case the target is the single standard plane. -/
structure Grass (g : StructureGroup) (r q : ℕ) where
  space : Submodule ℝ (V q)
  rank : Module.finrank ℝ space = r
  unitary : g = .U → Even r ∧ complexPlane space
  standard : g = .framed → q = r ∧ space = ⊤
  sign : Module.Basis (Fin r) ℝ space → ℝ
  oriented : g = .SO → ∀ a b, |sign a| = 1 ∧
    sign b = (if 0 < (a.toMatrix b).det then 1 else -1) * sign a
  unsigned : g ≠ .SO → ∀ a, sign a = 1

/-- The target fiber is literally the tautological fiber at the classifying point. -/
structure Datum (g : StructureGroup) (r d q : ℕ) where
  normal : Submodule ℝ (V d)
  plane : Grass g r q
  iso : normal ≃ₗ[ℝ] plane.space

/-- Local lifts to pairs of frames describe the Grassmannian topology and
joint continuity of the isomorphism and its inverse in these subbundles. -/
def Family {B : Type} [TopologicalSpace B] (F : B → Datum g r d q) : Prop :=
  ∀ x : B, ∃ U : Set B, IsOpen U ∧ ∃ hx : x ∈ U,
    ∃ b : ∀ y : U, Module.Basis (Fin r) ℝ (F y.val).normal,
      (∀ i, Continuous (fun y : U => ((b y i).val : V d))) ∧
      (∀ i, Continuous (fun y : U => ((F y.val).iso (b y i)).val)) ∧
      ∀ y : U, (F y.val).plane.sign ((b y).map (F y.val).iso) =
        (F x).plane.sign ((b ⟨x,hx⟩).map (F x).iso)

def Embedded (M : Manifold) (f : M → V d) : Prop :=
  ContMDiff M.model 𝓘(ℝ, V d) ∞ f ∧ Topology.IsEmbedding f ∧
  ∀ x, Function.Injective (mfderiv M.model 𝓘(ℝ, V d) f x)

def NormalAt (M : Manifold) (f : M → V d) (x : M) (a : Datum g r d q) : Prop :=
  ∀ v : V d, v ∈ a.normal ↔ ∀ u : Tangent M x,
    ∑ i, v i * (mfderiv M.model 𝓘(ℝ, V d) f x u : V d) i = 0

structure Cycle (g : StructureGroup) (n : ℕ) (X : Type*) [TopologicalSpace X] where
  M : Manifold
  dim : M.dim = n
  closed : GEO12.Closed M
  label : C(M,X)
  r : ℕ
  d : ℕ
  q : ℕ
  size : d = n + r
  /-- The finite classifying stage must exist even when the base is empty. -/
  fits : r ≤ q
  unitaryStage : g = .U → Even r ∧ Even q
  framedStage : g = .framed → q = r
  emb : M → V d
  embedded : Embedded M emb
  data : M → Datum g r d q
  normal : ∀ x, NormalAt M emb x (data x)
  regular : Family data

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def resize (h : d = e) (v : V d) : V e := v ∘ Fin.cast h.symm

/-- Positive tangent frames are tested with the tangent columns first. -/
def TangentFirst (A : Cycle .SO n X) (o : GEO12.Orientation A.M) : Prop :=
  ∀ x (b : Frame A.M x) (c : Module.Basis (Fin A.r) ℝ (A.data x).normal),
    let cols := Fin.append
      (fun i => (mfderiv A.M.model 𝓘(ℝ, V A.d) A.emb x (b i) : V A.d))
      (fun j => (c j).val)
    let mat : Matrix (Fin A.d) (Fin A.d) ℝ :=
      fun i j => cols (Fin.cast (A.size.trans (congrArg (· + A.r) A.dim.symm)) j) i
    o.sign x b * (A.data x).plane.sign (c.map (A.data x).iso) =
      if 0 < mat.det then 1 else -1

variable {t f l : ℕ}

def orient (a : Datum g r d q) (b : Module.Basis (Fin r) ℝ a.normal) :=
  a.plane.sign (b.map a.iso)

/-- Compare by specified coordinate inclusions, including the oriented lift. -/
def Carries (a : Datum g r d q) (b : Datum g s e p)
    (i : V d → V e) (j : V q → V p) : Prop :=
  r = s ∧
  (∀ v : a.normal, ∃ w : b.normal, w.val = i v.val ∧ (b.iso w).val = j (a.iso v).val) ∧
  ∀ u : Module.Basis (Fin r) ℝ a.normal,
    ∃ v : Module.Basis (Fin s) ℝ b.normal, orient b v = orient a u ∧
      ∃ h : s = r, ∀ k, (v k).val = i (u (Fin.cast h k)).val

def OrderedSum (a : Datum g r d q) (b : Datum g s e p) (c : Datum g t f l)
    (hd : d + e = f) (hq : q + p = l) : Prop :=
  t = r + s ∧
  (∀ v : a.normal, ∀ w : b.normal, ∃ z : c.normal,
    z.val = resize hd (Fin.append v.val w.val) ∧
    (c.iso z).val = resize hq (Fin.append (a.iso v).val (b.iso w).val)) ∧
  ∀ u : Module.Basis (Fin r) ℝ a.normal, ∀ v : Module.Basis (Fin s) ℝ b.normal,
    ∃ w : Module.Basis (Fin t) ℝ c.normal, orient c w = orient a u * orient b v ∧
      ∃ h : t = r + s, ∀ k, (w k).val = resize hd
        (Fin.append (fun i => Fin.append (u i).val (0 : V e))
          (fun j => Fin.append (0 : V d) (v j).val) (Fin.cast h k))

def Standard (a : Datum g r r r) : Prop :=
  a.normal = ⊤ ∧ (∀ v : a.normal, (a.iso v).val = v.val) ∧
  (g = .SO → ∀ b : Module.Basis (Fin r) ℝ a.normal,
    orient a b = if 0 < Matrix.det (fun i j : Fin r => (b j).val i) then 1 else -1)

def Param (A B : Cycle g n X) (u : A.M ≃ B.M) : Prop :=
  Smooth A.M B.M u ∧ Smooth B.M A.M u.symm ∧ ∀ x, B.label (u x) = A.label x

def Stabilizes (A B : Cycle g n X) : Prop :=
  ∃ u : A.M ≃ B.M, Param A B u ∧
  ∃ k : ℕ, ∃ a : Datum g k k k, Standard a ∧
  ∃ hd : A.d + k = B.d, ∃ hq : A.q + k = B.q, ∀ x,
    B.emb (u x) = resize hd (Fin.append (A.emb x) (0 : V k)) ∧
    OrderedSum (A.data x) a (B.data (u x)) hd hq

/-- Enlarge only the finite classifying stage. -/
def Enlarges (A B : Cycle g n X) : Prop :=
  ∃ u : A.M ≃ B.M, Param A B u ∧
  ∃ hd : A.d = B.d, ∃ k : ℕ, ∃ hq : A.q + k = B.q, A.r = B.r ∧ ∀ x,
    B.emb (u x) = resize hd (A.emb x) ∧
    Carries (A.data x) (B.data (u x)) (resize hd)
      (fun v => resize hq (Fin.append v (0 : V k)))

/-- A smooth isotopy (possibly stationary) with a continuous homotopy of
the actual normal isomorphisms, in a common finite stage. -/
structure Deformation (A B : Cycle g n X) where
  u : A.M ≃ B.M
  param : Param A B u
  hd : A.d = B.d
  hq : A.q = B.q
  hr : A.r = B.r
  path : ℝ × A.M → V A.d
  smooth : ContMDiffOn ((𝓘(ℝ, ℝ)).prod A.M.model) 𝓘(ℝ, V A.d) ∞ path
    (Set.Icc 0 1 ×ˢ Set.univ)
  slices : ∀ z : Time, Embedded A.M (fun x => path (z.val,x))
  data : Time × A.M → Datum g A.r A.d A.q
  regular : Family data
  normal : ∀ z x, NormalAt A.M (fun y => path (z.val,y)) x (data (z,x))
  start : ∀ x, path (0,x) = A.emb x ∧ data (0,x) = A.data x
  finish : ∀ x, resize hd (path (1,x)) = B.emb (u x) ∧
    Carries (data (1,x)) (B.data (u x)) (resize hd) (resize hq)

/-- Witnesses for comparisons at seams, retaining the paths themselves. -/
inductive Comparison {X : Type u} [TopologicalSpace X] : Cycle g n X → Cycle g n X → Type (max 1 u)
  | refl (A) : Comparison A A
  | add {A B} : Stabilizes A B → Comparison A B
  | includeStage {A B} : Enlarges A B → Comparison A B
  | deform {A B} : Deformation A B → Comparison A B
  | reverse {A B} : Comparison A B → Comparison B A
  | compose {A B C} : Comparison A B → Comparison B C → Comparison A C

def Stable (A B : Cycle g n X) : Prop := Nonempty (Comparison A B)

def StableCycle (g : StructureGroup) (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  Quot (Stable (g := g) (n := n) (X := X))

/-- Height is the final coordinate. -/
structure Trace (g : StructureGroup) (n : ℕ) (X : Type*) [TopologicalSpace X] where
  W : Manifold
  dim : W.dim = n + 1
  compact : CompactSpace W
  label : C(W,X)
  r : ℕ
  d : ℕ
  q : ℕ
  size : d = n + r
  /-- The finite classifying stage must exist even when the base is empty. -/
  fits : r ≤ q
  unitaryStage : g = .U → Even r ∧ Even q
  framedStage : g = .framed → q = r
  space : W → V d
  height : W → ℝ
  interval : ∀ w, height w ∈ Set.Icc (0 : ℝ) 1
  boundary : ∀ w, w ∈ W.model.boundary W ↔ height w = 0 ∨ height w = 1
  embedded : Embedded W (fun w => Fin.snoc (space w) (height w))
  data : W → Datum g r (d+1) q
  normal : ∀ w, NormalAt W (fun y => Fin.snoc (space y) (height y)) w (data w)
  regular : Family data

/-- An entire end slab of the embedded manifold is the product with the
end embedding. The normal vector acquires a zero height component. -/
def Collar (T : Trace g n X) (A : Cycle g n X) (z : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
  ∃ hd : A.d = T.d, ∃ hq : A.q = T.q, A.r = T.r ∧
  ∀ h ∈ Set.Icc (0 : ℝ) 1, |h - z| < ε →
    (∀ w, T.height w = h → ∃ x, T.space w = resize hd (A.emb x)) ∧
    ∀ x, ∃ w, T.height w = h ∧ T.space w = resize hd (A.emb x) ∧
      T.label w = A.label x ∧
      Carries (A.data x) (T.data w) (fun v => Fin.snoc (resize hd v) 0) (resize hq)

structure Bordism (A B : Cycle g n X) where
  trace : Trace g n X
  incoming : Cycle g n X
  outgoing : Cycle g n X
  left : Comparison A incoming
  right : Comparison B outgoing
  bottom : Collar trace incoming 0
  top : Collar trace outgoing 1

def Bordant (A B : Cycle g n X) := Nonempty (Bordism A B)

/-- A summand in common ambient coordinates. -/
def Component (A C : Cycle g n X) (i : A.M → C.M) : Prop :=
  GEO12.Embedding A.M C.M i ∧
  ∃ hd : A.d = C.d, ∃ hq : A.q = C.q, A.r = C.r ∧ ∀ x,
    C.emb (i x) = resize hd (A.emb x) ∧ C.label (i x) = A.label x ∧
    Carries (A.data x) (C.data (i x)) (resize hd) (resize hq)

/-- Graph of disjoint union. Translations to separate the images are
available as deformations. -/
def Union (A B C : Cycle g n X) : Prop :=
  ∃ A' B', Stable A A' ∧ Stable B B' ∧
    ∃ i : A'.M → C.M, ∃ j : B'.M → C.M, Component A' C i ∧ Component B' C j ∧
      Function.Bijective (Sum.elim i j)

def Empty (A : Cycle g n X) : Prop := IsEmpty A.M

/-- Graph of external product on even stages. The coordinates are in
ambient block order. Moving the first normal block past the second
tangent block is even, and the normal frames remain in factor order. -/
def ProductAt (A : Cycle g n X) (B : Cycle g m Y) (C : Cycle g (n+m) (X × Y)) : Prop :=
  Even A.r ∧ Even B.r ∧ C.r = A.r + B.r ∧
  ∃ hd : A.d + B.d = C.d, ∃ hq : A.q + B.q = C.q,
  ∃ u : (A.M × B.M) ≃ C.M,
    ContMDiff (A.M.model.prod B.M.model) C.M.model ∞ u ∧
    ContMDiff C.M.model (A.M.model.prod B.M.model) ∞ u.symm ∧
    ∀ x y, C.emb (u (x,y)) = resize hd (Fin.append (A.emb x) (B.emb y)) ∧
      C.label (u (x,y)) = (A.label x, B.label y) ∧
      OrderedSum (A.data x) (B.data y) (C.data (u (x,y))) hd hq

def Product (A : Cycle g n X) (B : Cycle g m Y) (C : Cycle g (n+m) (X × Y)) : Prop :=
  ∃ A' B', Stabilizes A A' ∧ Stabilizes B B' ∧ ProductAt A' B' C

def StructureGroupType := BundleSpec.signature (@StructureGroup)
def StructureGroupValue := @StructureGroup

def VType := BundleSpec.signature (@V)
def VValue := @V

def TimeType := BundleSpec.signature (@Time)
def TimeValue := @Time

def complexPlaneType := BundleSpec.signature (@complexPlane)
def complexPlaneValue := @complexPlane

def GrassType := BundleSpec.signature (@Grass)
def GrassValue := @Grass

def DatumType := BundleSpec.signature (@Datum)
def DatumValue := @Datum

def FamilyType := BundleSpec.signature (@Family)
def FamilyValue := @Family

def EmbeddedType := BundleSpec.signature (@Embedded)
def EmbeddedValue := @Embedded

def NormalAtType := BundleSpec.signature (@NormalAt)
def NormalAtValue := @NormalAt

def CycleType := BundleSpec.signature (@Cycle)
def CycleValue := @Cycle

def resizeType := BundleSpec.signature (@resize)
def resizeValue := @resize

def TangentFirstType := BundleSpec.signature (@TangentFirst)
def TangentFirstValue := @TangentFirst

def orientType := BundleSpec.signature (@orient)
def orientValue := @orient

def CarriesType := BundleSpec.signature (@Carries)
def CarriesValue := @Carries

def OrderedSumType := BundleSpec.signature (@OrderedSum)
def OrderedSumValue := @OrderedSum

def StandardType := BundleSpec.signature (@Standard)
def StandardValue := @Standard

def ParamType := BundleSpec.signature (@Param)
def ParamValue := @Param

def StabilizesType := BundleSpec.signature (@Stabilizes)
def StabilizesValue := @Stabilizes

def EnlargesType := BundleSpec.signature (@Enlarges)
def EnlargesValue := @Enlarges

def DeformationType := BundleSpec.signature (@Deformation)
def DeformationValue := @Deformation

def ComparisonType := BundleSpec.signature (@Comparison)
def ComparisonValue := @Comparison

def StableType := BundleSpec.signature (@Stable)
def StableValue := @Stable

def StableCycleType := BundleSpec.signature (@StableCycle)
def StableCycleValue := @StableCycle

def TraceType := BundleSpec.signature (@Trace)
def TraceValue := @Trace

def CollarType := BundleSpec.signature (@Collar)
def CollarValue := @Collar

def BordismType := BundleSpec.signature (@Bordism)
def BordismValue := @Bordism

def BordantType := BundleSpec.signature (@Bordant)
def BordantValue := @Bordant

def ComponentType := BundleSpec.signature (@Component)
def ComponentValue := @Component

def UnionType := BundleSpec.signature (@Union)
def UnionValue := @Union

def EmptyType := BundleSpec.signature (@Empty)
def EmptyValue := @Empty

def ProductAtType.{u,v} := BundleSpec.signature (@ProductAt.{u,v})
def ProductAtValue.{u,v} := @ProductAt.{u,v}

def ProductType.{u,v} := BundleSpec.signature (@Product.{u,v})
def ProductValue.{u,v} := @Product.{u,v}

end IndexGeometry.TOP05.BordismSpec
