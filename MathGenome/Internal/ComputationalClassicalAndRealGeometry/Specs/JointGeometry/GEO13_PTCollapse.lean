import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BordismGroup
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Tube
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeEmbedding

/-! The forward Pontryagin–Thom construction for unoriented bordism over a point. -/

namespace JointGeometry.PTCollapse.Specs

open JointGeometry.Smooth JointGeometry.UniversalBundle JointGeometry.Spectra.Specs
open JointGeometry.MO.Specs
open _root_.Specs.JointGeometry.GEO13_Bordism
open _root_.Specs.JointGeometry.GEO13_BordismGroup
open _root_.Specs.JointGeometry.GEO13_Tube
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.EuclideanTubularData (NormalTotal normalAddition)
open Matrix CategoryTheory Limits Set
open scoped unitInterval

noncomputable section

/-- An embedded closed manifold in the specified codimension. -/
structure Embedded (d n : ℕ) where
  carrier : Set (Euclidean (d + n))
  manifold : Manifold d .euclidean carrier
  compact : IsCompact carrier
  ambient : Manifold (d + n) .euclidean (Euclidean (d + n))
  standard : euclideanChart (d + n) ∈ ambient.smoothStructure.val
  embedding : IsSmoothEmbedding manifold ambient Subtype.val

/-- The normal Gauss map in orthogonal projector coordinates. -/
structure GaussMap {d n : ℕ} (E : Embedded d n) where
  toContinuousMap : C(E.carrier, Grassmannian n (d + n))
  plane_eq : ∀ x, plane (toContinuousMap x) =
    JointGeometry.Smooth.normalFiber E.manifold Subtype.val x

/-- A choice of isometric bundle map to the tautological bundle at a finite
stage, expressed by a partial isometry on the ambient coordinates. -/
structure NormalMap {d n : ℕ} {E : Embedded d n} (G : GaussMap E) (N : ℕ) where
  classifying : C(E.carrier, Grassmannian n N)
  matrix : C(E.carrier, Matrix (Fin N) (Fin (d + n)) ℝ)
  initial : ∀ x, (matrix x)ᵀ * matrix x = (G.toContinuousMap x).val
  final : ∀ x, matrix x * (matrix x)ᵀ = (classifying x).val

/-- The closed disk used for collapse lies strictly inside the given open tube
and strictly inside the source cube in Euclidean coordinates. -/
structure Placement {d n : ℕ} (E : Embedded d n) where
  tube : UniformTube E.manifold E.ambient
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < tube.radius
  extent : ℝ
  extent_pos : 0 < extent
  inside : ∀ z : NormalTotal E.manifold Subtype.val,
    squaredLength z.val.2 ≤ radius ^ 2 →
    ∀ i, |normalAddition E.manifold Subtype.val z i| < extent

/-- Coordinates on the cube whose boundary represents the source basepoint. -/
def cubePoint {q : ℕ} (L : ℝ) (x : Fin q → I) : Euclidean q :=
  fun i => L * (2 * (x i : ℝ) - 1)

/-- On the closed disk the collapse records the normalized normal vector.
On the complement of the open disk bundle it takes the basepoint value.
The two prescriptions agree on the boundary sphere of the tube. -/
def IsCollapse {d n N : ℕ} {E : Embedded d n} {G : GaussMap E}
    (U : Placement E) (A : NormalMap G N) (f : CubicalLoop (d + n) (thomStage n)) : Prop :=
  (∀ (x : Fin (d + n) → I) (z : NormalTotal E.manifold Subtype.val),
    squaredLength z.val.2 ≤ U.radius ^ 2 →
    cubePoint U.extent x = normalAddition E.manifold Subtype.val z →
    ∃ p : Disk n (Fin N),
      p.val.val.1 = A.classifying z.val.1 ∧
      p.val.val.2 = U.radius⁻¹ • (A.matrix z.val.1 *ᵥ z.val.2) ∧
      f x = finiteToUniversalThom n N (diskClass onSphere p)) ∧
  (∀ x : Fin (d + n) → I,
    (¬ ∃ z : NormalTotal E.manifold Subtype.val,
      squaredLength z.val.2 < U.radius ^ 2 ∧
      cubePoint U.extent x = normalAddition E.manifold Subtype.val z) →
    f x = (thomStage n).point)

/-- The stage representative with the normal bundle retained in its original ambient coordinates. -/
def IsGaussCollapse {d n : ℕ} (E : Embedded d n)
    (f : CubicalLoop (d + n) (thomStage n)) : Prop :=
  ∃ (G : GaussMap E) (U : Placement E) (A : NormalMap G (d + n)),
    (∀ x, A.classifying x = G.toContinuousMap x ∧ A.matrix x = (G.toContinuousMap x).val) ∧
    IsCollapse U A f

/-- All permitted choices of tube and finite isometric normal bundle map. -/
def IsEmbeddedCollapse {d n : ℕ} (E : Embedded d n)
    (f : CubicalLoop (d + n) (thomStage n)) : Prop :=
  ∃ (G : GaussMap E) (U : Placement E) (N : ℕ) (A : NormalMap G N), IsCollapse U A f

def IsRealization {d n : ℕ} (E : Embedded d n) (M : FiniteManifold) : Prop :=
  Nonempty (M.Diffeomorph (onePiece E.manifold))

/-- Include a cubical representative into the specified tail used for stable homotopy. -/
def stableClass {d n : ℕ} (maps : StructureMaps) (hn : tailStart (d : ℤ) ≤ n)
    (f : CubicalLoop (d + n) (thomStage n)) : stablePi (thomSpectrum maps) (d : ℤ) := by
  let k := n - tailStart (d : ℤ)
  have hstage : tailStart (d : ℤ) + k = n := by dsimp [k]; omega
  have hdegree : excessDegree (d : ℤ) + k + 2 = d + n := by
    have h := tail_degree (d : ℤ) k
    rw [hstage] at h
    omega
  refine (colimit.ι (stablePiDiagram (thomSpectrum maps) (d : ℤ)) k).hom ?_
  have q : HomotopyGroup.Pi (d + n) (thomStage n) (thomStage n).point :=
    Quotient.mk'' f
  change Additive (HomotopyGroup.Pi (excessDegree (d : ℤ) + k + 2)
    (thomStage (tailStart (d : ℤ) + k)) (thomStage (tailStart (d : ℤ) + k)).point)
  rw [hstage, hdegree]
  exact Additive.ofMul q

def gaussMapExistsType : Prop :=
  ∀ {d n : ℕ} (E : Embedded d n), Nonempty (GaussMap E)

def placementExistsType : Prop :=
  ∀ {d n : ℕ} (E : Embedded d n), Nonempty (Placement E)

def collapseExistsType : Prop :=
  ∀ {d n : ℕ} {E : Embedded d n} {G : GaussMap E}
    (U : Placement E) {N : ℕ} (A : NormalMap G N),
    ∃ f : CubicalLoop (d + n) (thomStage n), IsCollapse U A f

def gaussCollapseExistsType : Prop :=
  ∀ {d n : ℕ} (E : Embedded d n),
    ∃ f : CubicalLoop (d + n) (thomStage n), IsGaussCollapse E f

/-- Tube, placement and finite-stage isometric normal-map choices can be
compared already in the universal Thom space of the same rank. -/
def tubeAndNormalIndependenceType : Prop :=
  ∀ {d n : ℕ} {E : Embedded d n} {f g : CubicalLoop (d + n) (thomStage n)},
    IsEmbeddedCollapse E f → IsEmbeddedCollapse E g → GenLoop.Homotopic f g

/-- The embedding with one last ambient coordinate set equal to zero. -/
def IsZeroStabilization {d n : ℕ} (E : Embedded d n) (E' : Embedded d (n + 1)) : Prop :=
  let j : Euclidean (d + n) → Euclidean (d + (n + 1)) := fun x => Fin.snoc x 0
  E'.carrier = j '' E.carrier ∧
  ∃ e : JointGeometry.Smooth.Diffeomorph E.manifold E'.manifold,
    ∀ x : E.carrier, (e.toEquiv x).val = j x.val

def stabilizationType : Prop :=
  ∀ {d n : ℕ} (maps : StructureMaps), UsesLineStabilization maps →
    ∀ {E : Embedded d n} {E' : Embedded d (n + 1)}, IsZeroStabilization E E' →
    ∀ {f : CubicalLoop (d + n) (thomStage n)} {g : CubicalLoop (d + (n + 1)) (thomStage (n + 1))},
      IsEmbeddedCollapse E f → IsEmbeddedCollapse E' g →
      GenLoop.Homotopic (mapLoop (maps n) (suspendLoop f)) g

def embeddingIndependenceType : Prop :=
  ∀ {d n m : ℕ} (maps : StructureMaps), UsesLineStabilization maps →
    ∀ (hn : tailStart (d : ℤ) ≤ n) (hm : tailStart (d : ℤ) ≤ m)
      {E : Embedded d n} {F : Embedded d m},
      Nonempty (JointGeometry.Smooth.Diffeomorph E.manifold F.manifold) →
      ∀ {f : CubicalLoop (d + n) (thomStage n)} {g : CubicalLoop (d + m) (thomStage m)},
        IsEmbeddedCollapse E f → IsEmbeddedCollapse F g →
        stableClass maps hn f = stableClass maps hm g

def bordismInvarianceType : Prop :=
  ∀ {d n m : ℕ} (maps : StructureMaps), UsesLineStabilization maps →
    ∀ (hn : tailStart (d : ℤ) ≤ n) (hm : tailStart (d : ℤ) ≤ m)
      {E : Embedded d n} {F : Embedded d m},
      HasBordism d (onePiece E.manifold) (onePiece F.manifold) →
      ∀ {f : CubicalLoop (d + n) (thomStage n)} {g : CubicalLoop (d + m) (thomStage m)},
        IsEmbeddedCollapse E f → IsEmbeddedCollapse F g →
        stableClass maps hn f = stableClass maps hm g

def additivityType : Prop :=
  ∀ {d n m k : ℕ} (maps : StructureMaps), UsesLineStabilization maps →
    ∀ (hn : tailStart (d : ℤ) ≤ n) (hm : tailStart (d : ℤ) ≤ m)
      (hk : tailStart (d : ℤ) ≤ k)
      {E : Embedded d n} {F : Embedded d m} {H : Embedded d k},
      IsRealization H (disjointUnion (onePiece E.manifold) (onePiece F.manifold)) →
      ∀ {f : CubicalLoop (d + n) (thomStage n)} {g : CubicalLoop (d + m) (thomStage m)}
        {h : CubicalLoop (d + k) (thomStage k)},
        IsEmbeddedCollapse E f → IsEmbeddedCollapse F g → IsEmbeddedCollapse H h →
        stableClass maps hk h = stableClass maps hn f + stableClass maps hm g

/-- Descent with the canonical operations on the quotient specified by their
values on the empty representative and disjoint union. -/
def descendsType : Prop :=
  ∀ (d : ℕ) (maps : StructureMaps), UsesLineStabilization maps →
    ∃ pt : NValue d → stablePi (thomSpectrum maps) (d : ℤ),
      pt (classOfValue (emptyValue d)) = 0 ∧
      (∀ A B : Representative d,
        pt (classOfValue (sumValue A B)) = pt (classOfValue A) + pt (classOfValue B)) ∧
      ∀ A : Representative d,
        (∃ (n : ℕ) (hn : tailStart (d : ℤ) ≤ n) (E : Embedded d n)
          (f : CubicalLoop (d + n) (thomStage n)),
           IsRealization E A.manifold ∧ IsGaussCollapse E f ∧
           pt (classOfValue A) = stableClass maps hn f) ∧
        ∀ (n : ℕ) (hn : tailStart (d : ℤ) ≤ n) (E : Embedded d n)
          (f : CubicalLoop (d + n) (thomStage n)),
          IsRealization E A.manifold → IsEmbeddedCollapse E f →
          pt (classOfValue A) = stableClass maps hn f

end

end JointGeometry.PTCollapse.Specs
