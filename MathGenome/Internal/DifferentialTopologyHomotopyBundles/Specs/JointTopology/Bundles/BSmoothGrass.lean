import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjection

noncomputable section
namespace JointTopology.Bundles.SmoothGrass
open Grass Frames SmoothManifolds.ModelData SmoothManifolds.BundleData SmoothFrames
open scoped Matrix
variable {K : Type} [RCLike K] {r N d : ℕ}

abbrev Mat (K : Type) (N r : ℕ) := Matrix (Fin N) (Fin r) K

def entries (a : Stiefel K r ↑N) : Mat K N r :=
  Matrix.of fun i j => columns a j i.val

def imageSpace (A : Mat K N r) : Submodule K (ℕ → K) :=
  (LinearMap.range A.mulVecLin).map
    ({ toFun := fun v i => if h : i < N then v ⟨i,h⟩ else 0
       map_add' := by intros; ext; simp; split <;> simp
       map_smul' := by intros; ext; simp } : Std K N →ₗ[K] (ℕ → K))

def pivot (I : Fin r ↪ Fin N) (A : Mat K N r) := A.submatrix I id

def normalized (I : Fin r ↪ Fin N) (A : Mat K N r) :=
  A * (pivot I A)⁻¹

def patch (I : Fin r ↪ Fin N) : Set (Plane K r ↑N) :=
  {p | ∃ a : Stiefel K r ↑N, spanMap a = p ∧ (pivot I (entries a)).det ≠ 0}

/-- The section at the identity has the successive spans of the projected
coordinate axes. Signs, including the orientation adjustment, do not affect these. -/
def Projected (I : Fin r ↪ Fin N) (a : Stiefel K r ↑N) : Prop :=
  ∀ k : ℕ, Submodule.span K {v | ∃ j : Fin r, j.val < k ∧ v = (entries a).col j} =
    Submodule.span K {v | ∃ j : Fin r, j.val < k ∧
      v = (Projection.ortho (entries a)).col (I j)}

variable {X T G : Type} [TopologicalSpace X] [TopologicalSpace T]
  [Group G] [TopologicalSpace G]

structure Charts (S : Manifold d .euclidean X) (π : Stiefel K r ↑N → X)
    (under : X → Plane K r ↑N) (ρ : G →* isometryGroup K r)
    (base : T → X) (vec : T → ℕ → K) where
  groupModel : MatrixModel ((isometryGroup K r).subtype.comp ρ)
  bundle : Principal groupModel S (Stiefel K r ↑N)
  projection : bundle.proj = π
  action : ∀ a g, bundle.action.act a g = Grass.right a (ρ g)
  test : ∀ {m : ℕ} {Y : Type} [TopologicalSpace Y] (M : Manifold m .euclidean Y)
    (f : Y → Stiefel K r ↑N), IsSmooth M bundle.totalManifold f ↔
      ∀ i j, SmoothOnBase M (fun y => entries (f y) i j) Set.univ
  projected : ∀ I (x : X), under x ∈ patch I →
    ∃ c ∈ bundle.charts, ∃ _h : x ∈ c.baseSet,
      c.baseSet ⊆ under ⁻¹' patch I ∧ ∀ y : c.baseSet,
        Projected I (c.trivialization.symm (y,1)).val
  taut : (Fin r ↪ Fin N) → OpenPartialHomeomorph T (X × Std K r)
  source : ∀ I, (taut I).source = base ⁻¹' (under ⁻¹' patch I)
  target : ∀ I, (taut I).target = (under ⁻¹' patch I) ×ˢ Set.univ
  formula : ∀ I t, under (base t) ∈ patch I →
    taut I t = (base t, fun j => vec t (I j).val)
  linear : ∀ I x, under x ∈ patch I →
    ∃ e : (under x).space ≃ₗ[K] Std K r, ∀ v j, e v j = v.val (I j).val
  transition : ∀ I J v, SmoothOnBase S
    (fun x => (taut J ((taut I).symm (x,v))).2) (under ⁻¹' (patch I ∩ patch J))

abbrev dim (K : Type) [RCLike K] (N r : ℕ) := (N-r)*r*Module.finrank ℝ K

structure Geometry (K : Type) [RCLike K] (N r : ℕ) where
  model : Manifold (dim K N r) .euclidean (Plane K r ↑N)
  charts : Charts model spanMap id (MonoidHom.id (isometryGroup K r))
    Tautological.base (fun t => t.vector.val)
  cover : ∀ p : Plane K r ↑N, ∃ I, p ∈ patch I
  graph : ∀ I : Fin r ↪ Fin N,
    ∀ J : Fin (N-r) ↪ Fin N, Disjoint (Set.range I) (Set.range J) →
    ∃ (e : (Fin (N-r) → Fin r → K) ≃L[ℝ] Euclidean (dim K N r))
      (c : ModelChart (dim K N r) .euclidean (Plane K r ↑N)),
    c ∈ model.smoothStructure.val ∧
    c.source = patch I ∧ c.target = Set.univ ∧
    ∀ a : Stiefel K r ↑N, spanMap a ∈ patch I →
      (c (spanMap a)).val = e (fun i j => normalized I (entries a) (J i) j)
  image : ∀ {m : ℕ} {Y : Type} [TopologicalSpace Y] (M : Manifold m .euclidean Y)
    (A : Y → Mat K N r), (∀ i j, SmoothOnBase M (fun y => A y i j) Set.univ) →
    (∀ y, Function.Injective (A y).mulVec) →
    ∃ f, IsSmooth M model f ∧ ∀ y, (f y).space = imageSpace (A y)

structure OrientedGeometry (D : Geometry ℝ N r) where
  model : Manifold (dim ℝ N r) .euclidean (Oriented r ↑N)
  charts : Charts model orientedSpan forget (rotationGroup r).subtype
    OrientedTautological.base (fun t => t.vector.val)
  smooth : IsSmooth model D.model forget
  sheets : ∀ x, ∃ (c : ModelChart (dim ℝ N r) .euclidean (Oriented r ↑N))
      (b : ModelChart (dim ℝ N r) .euclidean (Plane ℝ r ↑N)),
    c ∈ model.smoothStructure.val ∧ b ∈ D.model.smoothStructure.val ∧ x ∈ c.source ∧
    c.target = b.target ∧ ∀ y ∈ c.source, forget y ∈ b.source ∧ c y = b (forget y)
  image : ∀ {m : ℕ} {Y : Type} [TopologicalSpace Y] (M : Manifold m .euclidean Y)
    (A : Y → Mat ℝ N r), (∀ i j, SmoothOnBase M (fun y => A y i j) Set.univ) →
    (∀ y, Function.Injective (A y).mulVec) →
    ∃ f, IsSmooth M model f ∧ ∀ y, (forget (f y)).space = imageSpace (A y) ∧
      ∃ a : Stiefel ℝ r ↑N, orientedSpan a = f y ∧ 0 < ((entries a)ᴴ * A y).det

def finiteModels : Prop := ∀ (N r : ℕ),
  Nonempty (Geometry ℂ N r) ∧ ∃ D : Geometry ℝ N r, Nonempty (OrientedGeometry D)

def zeroStage : Prop := ∀ N : ℕ,
  (∀ (K : Type) [RCLike K], Nonempty (Unique (Stiefel K 0 ↑N)) ∧
    Nonempty (Unique (Plane K 0 ↑N))) ∧ Nonempty (Unique (Oriented 0 ↑N))

def singleRow (i : Fin (N+1)) : Fin 1 ↪ Fin (N+1) :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

def affineAgreement : Prop :=
  ∀ {K : Type} [RCLike K] {n d : ℕ} (P : Projective.Geometry K n d)
    (i : Fin (n+1)), patch (K := K) (singleRow i) = Projective.domain i ∧
    ∀ a : Stiefel K 1 ↑(n+1 : ℕ), spanMap a ∈ Projective.domain i →
      P.coords.symm (P.chart i (spanMap a)).val =
        fun j => normalized (singleRow i) (entries a) (i.succAbove j) 0

def compatible : Prop :=
  ∀ {K : Type} [RCLike K] {n d : ℕ} (P : Projective.Geometry K n d)
    (D : Geometry K (n+1) 1),
    IsSmooth P.model D.model id ∧ IsSmooth D.model P.model id ∧
    ∀ i (t : Projective.Total K n), t.base ∈ Projective.domain i →
      (D.charts.taut (singleRow i) t).2 0 = (P.trivial i t).2

end JointTopology.Bundles.SmoothGrass
