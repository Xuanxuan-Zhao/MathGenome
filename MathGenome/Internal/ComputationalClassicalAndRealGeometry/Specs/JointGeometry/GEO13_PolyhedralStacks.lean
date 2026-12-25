import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Complexes

namespace Specs.JointGeometry.GEO13_PolyhedralStacks

open Set GEO13_Complexes
open scoped BigOperators

noncomputable section

universe u

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

abbrev Face (K : FiniteSimplicialComplex F n) := {s // s ∈ K.faces}

def FaceLE {K : FiniteSimplicialComplex F n} (t s : Face K) : Prop :=
  t.val ⊆ s.val

def closedBase {K : FiniteSimplicialComplex F n} (s : Face K) : Set (Fin n → F) :=
  convexHull F (s.val : Set (Fin n → F))

def openBase {K : FiniteSimplicialComplex F n} (s : Face K) : Set (Fin n → F) :=
  openSimplex s.val

def barycenter {K : FiniteSimplicialComplex F n} (s : Face K) : Fin n → F :=
  (s.val.card : F)⁻¹ • ∑ x ∈ s.val, x

/-- Zero-based ranks, with a monotone restriction from each face to each subface. -/
structure FaceRanks (K : FiniteSimplicialComplex F n) where
  count : Face K → ℕ
  restrict : ∀ {t s : Face K}, FaceLE t s → Fin (count s) → Fin (count t)
  monotone : ∀ {t s : Face K} (h : FaceLE t s), Monotone (restrict h)
  restrict_id : ∀ (s : Face K) (i : Fin (count s)), restrict (t := s) (s := s) (by
    intro x hx
    exact hx) i = i
  restrict_comp : ∀ {r t s : Face K} (hrt : FaceLE r t) (hts : FaceLE t s)
    (i : Fin (count s)), restrict hrt (restrict hts i) =
      restrict (t := r) (s := s) (fun _ hx => hts (hrt hx)) i

def segmentPoint {V : Type*} [Add V] [SMul F V] (a b : V) (t : F) : V :=
  (1 - t) • a + t • b

variable {K : FiniteSimplicialComplex F n}

def rationalPoint {m : ℕ} (x : Fin m → F) : Prop :=
  ∀ j, ∃ q : ℚ, (q : F) = x j

/-- Piecewise-affine section values in the barycentric subdivision. Values of the
total functions outside their respective closed base simplices are immaterial. -/
structure SectionModel (R : FaceRanks K) where
  height : (s : Face K) → Fin (R.count s) → (Fin n → F) → F
  at_center : ∀ s i, height s i (barycenter s) = (i.val : F)
  agrees : ∀ {t s} (h : FaceLE t s) i x, x ∈ closedBase t →
    height s i x = height t (R.restrict h i) x
  strict_order : ∀ s x, x ∈ openBase s → StrictMono (fun i => height s i x)
  weak_order : ∀ s x, x ∈ closedBase s → Monotone (fun i => height s i x)
  along_ray : ∀ s i y, y ∈ closedBase s \ openBase s → ∀ t ∈ Icc (0 : F) 1,
    height s i (segmentPoint (barycenter s) y t) =
      segmentPoint (i.val : F) (height s i y) t
  continuous : letI := Preorder.topology F
    letI := GEO13_RCF.coordinateTopology F n
    ∀ s i, ContinuousOn (height s i) (closedBase s)
  on_flag : ∀ s i (T : Finset (Face K)), (∀ t ∈ T, FaceLE t s) →
    (∀ a ∈ T, ∀ b ∈ T, FaceLE a b ∨ FaceLE b a) →
    (fun x => (Fin.snoc x (height s i x) : Fin (n + 1) → F)) ''
        convexHull F (barycenter '' (T : Set (Face K))) =
      convexHull F ((fun t => (Fin.snoc (barycenter t) (height s i (barycenter t)) : Fin (n + 1) → F)) ''
        (T : Set (Face K)))
  rational_data : ∀ {t s} (h : FaceLE t s) i,
    rationalPoint ((Fin.snoc (barycenter t) (height s i (barycenter t)) : Fin (n + 1) → F))

/-- Equal indices describe a graph, consecutive indices an intervening band. -/
structure Cell (R : FaceRanks K) where
  face : Face K
  lower : Fin (R.count face)
  upper : Fin (R.count face)
  adjacent : upper.val = lower.val ∨ upper.val = lower.val + 1

variable {R : FaceRanks K}

def closedCell (M : SectionModel R) (c : Cell R) : Set (Fin (n + 1) → F) :=
  {p | Fin.init p ∈ closedBase c.face ∧
    M.height c.face c.lower (Fin.init p) ≤ p (Fin.last n) ∧
    p (Fin.last n) ≤ M.height c.face c.upper (Fin.init p)}

def openCell (M : SectionModel R) (c : Cell R) : Set (Fin (n + 1) → F) :=
  {p | Fin.init p ∈ openBase c.face ∧
    if c.lower = c.upper then p (Fin.last n) = M.height c.face c.lower (Fin.init p)
    else M.height c.face c.lower (Fin.init p) < p (Fin.last n) ∧
      p (Fin.last n) < M.height c.face c.upper (Fin.init p)}

def cellBoundary (M : SectionModel R) (c : Cell R) : Set (Fin (n + 1) → F) :=
  closedCell M c \ openCell M c

def cellLevel (c : Cell R) : ℕ :=
  c.face.val.card + if c.lower = c.upper then 0 else 1

def cellCenter (M : SectionModel R) (c : Cell R) : Fin (n + 1) → F :=
  Fin.snoc (barycenter c.face) (((c.lower.val : F) + c.upper.val) / 2)

def buildSectionModelStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} {K : FiniteSimplicialComplex F n}, K.HasRationalVertices →
    ∀ R : FaceRanks K, Nonempty (SectionModel R)

def cellBoundaryStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
    (M : SectionModel R) (c : Cell R),
    cellBoundary M c =
      ⋃ d ∈ {d : Cell R | cellLevel d < cellLevel c ∧ openCell M d ⊆ cellBoundary M c},
        openCell M d

def cellRaysStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
    (M : SectionModel R) (c : Cell R),
    cellCenter M c ∈ openCell M c ∧
    (∀ y ∈ cellBoundary M c, ∀ t : F, 0 ≤ t →
      (segmentPoint (cellCenter M c) y t ∈ closedCell M c ↔ t ∈ Icc (0 : F) 1) ∧
      (segmentPoint (cellCenter M c) y t ∈ cellBoundary M c ↔ t = 1)) ∧
    ∀ p ∈ closedCell M c, p ≠ cellCenter M c →
      ∃! q : (Fin (n + 1) → F) × F, q.1 ∈ cellBoundary M c ∧
        q.2 ∈ Ioc (0 : F) 1 ∧ p = segmentPoint (cellCenter M c) q.1 q.2

/-- Compatibility is with every open graph and band, including those on proper
faces. The flags describe iterated cones on the lower-dimensional cells. -/
def stackTriangulationStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
    (M : SectionModel R), K.HasRationalVertices →
    ∃ L : FiniteSimplicialComplex F (n + 1), L.HasRationalVertices ∧
      L.realization = ⋃ c : Cell R, closedCell M c ∧
      (∀ c : Cell R, ∃ S ⊆ L.faces, openFaceUnion S = openCell M c) ∧
      ∀ s, s ∈ L.faces ↔ ∃ T : Finset (Cell R), T.Nonempty ∧
        (∀ a ∈ T, ∀ b ∈ T, a = b ∨ closedCell M a ⊆ cellBoundary M b ∨
          closedCell M b ⊆ cellBoundary M a) ∧
        (s : Set (Fin (n + 1) → F)) = cellCenter M '' (T : Set (Cell R))

end

end Specs.JointGeometry.GEO13_PolyhedralStacks
