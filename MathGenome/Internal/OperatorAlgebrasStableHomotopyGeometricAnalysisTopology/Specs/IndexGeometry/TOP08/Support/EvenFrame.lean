import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleImmersion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_5
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.Degree

noncomputable section
open scoped Manifold unitInterval InnerProductSpace Topology
open Set
namespace IndexGeometry.TOP08.EvenFrameSpec
set_option maxHeartbeats 1400000
open Columns P202Specs.SpheresDisks Submodule

/-- Stabilize the oriented transition function by identity blocks.
A nullhomotopy in GL suffices. -/
def StablyNull {n : ℕ} (a : C(sphere n, GroupSpace (n+1) true)) : Prop :=
  ∃ r : ℕ, let W := E (n+1) × E r
           ∃ H : I × sphere n → W ≃ₗ[ℝ] W,
             Continuous (fun p : (I × sphere n) × W => H p.1 p.2) ∧
             (∀ x v, H (0,x) v = (iso (a x).val v.1,v.2)) ∧
             ∀ x v, H (1,x) v = v

/-- Tangent transition in stereographic charts with the constant
reflection at p correcting the orientation of one chart. -/
def tau {n : ℕ} (p x : sphere n) : E (n+1) ≃ₗᵢ[ℝ] E (n+1) :=
  (ℝ ∙ p.val)ᗮ.reflection.trans (ℝ ∙ x.val)ᗮ.reflection

/-- Euler number in the section obstruction convention, the degree
of the transition applied to the constant unit section. -/
def clutching : Prop :=
  ∀ n : ℕ, 4 ≤ n+1 → Even (n+1) → ∀ (p : sphere n)
    (a : C(sphere n, GroupSpace (n+1) true)), StablyNull a →
    ∃ (f : C(sphere n,sphere n)) (m : ℤ) (b : C(sphere n, GroupSpace (n+1) true)),
      (∀ x, (f x).val = iso (a x).val p.val) ∧
      P202Specs.Degree.degree n (TopCat.ofHom f) = 2*m ∧
      (∀ x, iso (b x).val = tau p x ^ m) ∧ a.Homotopic b

/-- The critical stage and all subsequent stages, in last-axis coordinates. -/
def onto : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k → ∀ r : ℕ, k ≤ r →
    ∀ (v : JointTopology.Bundles.Stages.V ℝ (r+1) 1) (x : Fix true v),
      Function.Surjective (induced x k)

open JointTopology.Kink
/-- Two transverse zeros of either chosen sign in the local chart.
The fiber condition isolates one sheet even for a disjoint union of sources. -/
def kink : Prop :=
  ∀ {k : ℕ} [NeZero k], 4 ≤ k → Even k → ∀ {P M : Type}
    [TopologicalSpace P] [TopologicalSpace M] [T2Space P]
    (A : SmoothAtlas (X k) P) (B : SmoothAtlas (Y k) M) (f : P → M),
    immerses A B f → ∀ e ∈ A.charts, ∀ c ∈ B.charts, ∀ V : Set (Y k),
    IsOpen V → 0 ∈ V → V ⊆ c.source →
    (∀ x : X k, (x,0) ∈ V → x ∈ e.source) →
    (∀ z ∈ V, ∀ p, f p = c z ↔ z.2 = 0 ∧ p = e z.1) →
    ∀ s ∈ ({-1,1} : Set ℝ), ∃ b ∈ ({-1,1} : Set ℝ), surgery A B f e c V b s

open MiddleSpec
/-- Applies to both outputs of surgery on a convex chart ball.
The relative homotopy need only consist of continuous maps. -/
def update : Prop :=
  ∀ {k : ℕ} {P M Z : Type} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Z] {f : C(M,Z)} (a : Core P M Z f)
    (g : P → M) (A : SmoothAtlas (X k) P) (B : SmoothAtlas (Y k) M),
    immerses A B g → ∀ (c : OpenPartialHomeomorph (Y k) M) (V : Set (Y k)),
    IsOpen V → Convex ℝ V → V ⊆ c.source →
    (∀ x, g =ᶠ[𝓝 x] a.u ∨ (a.u x ∈ c '' V ∧ g x ∈ c '' V)) →
    ∃ (b : Core P M Z f) (h : a.u.Homotopy b.u) (D : C(I × I × P,Z)),
      (∀ x, b.u x = g x) ∧
      (∀ t x, a.u x ∉ c '' V → h (t,x) = a.u x) ∧
      (∀ t x, a.u x ∈ c '' V → h (t,x) ∈ c '' V) ∧
      (∀ r x, D (0,r,x) = a.disk (r,x)) ∧ (∀ r x, D (1,r,x) = b.disk (r,x)) ∧
      (∀ t x, D (t,0,x) = a.disk (0,x)) ∧ ∀ t x, D (t,1,x) = f (h (t,x))

open GEO12 NormalMapSpec TOP05.BordismSpec NormalSpec
def framed : Prop :=
  ∀ {k : ℕ} (hk : 4 ≤ k), Even k → ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*k) A) (S : Sphere k) (n : ℕ)
    (a : Fin n → Core S.P R.M Z R.f), Position S.P R.M (fun i => (a i).u) →
    ∃ b : Fin n → Core S.P R.M Z R.f, Position S.P R.M (fun i => (b i).u) ∧
      ∀ i, (∃ (h : (a i).u.Homotopy (b i).u) (D : C(I × I × S.P,Z)),
        (∀ r x, D (0,r,x) = (a i).disk (r,x)) ∧ (∀ r x, D (1,r,x) = (b i).disk (r,x)) ∧
        (∀ t x, D (t,0,x) = (a i).disk (0,x)) ∧ ∀ t x, D (t,1,x) = R.f (h (t,x))) ∧
      let F : Family R S.P := ⟨(b i).u,(b i).disk,(b i).rim⟩
      (∃ r, Nonempty (Triv R F r (fun _ _ => True))) ∧
      ∀ r (T : Triv R F r (fun _ _ => True)), ∃ L H, Actual R F L ∧ Stable T L H ∧
        ∀ x v, L x (radial S (by omega) x v 0) = derivative R.M R.b.emb (F.u x)
          (mfderiv S.P.model R.M.model F.u x v)
end IndexGeometry.TOP08.EvenFrameSpec
