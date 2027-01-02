import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ClaspThickening

noncomputable section
open scoped Manifold ContDiff Topology
open Filter IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec
namespace IndexGeometry.TOP08.ClaspOrientationSpec
open ClaspSpec ClaspThickeningSpec
set_option maxHeartbeats 1200000
variable {L : Level}

def rows (L : Level) (p : Point L) (D : Tangent L.S p.2 →ₗ[ℝ] V L)
    (v : V L) (a : Frame L.S p.2) (y : L.M) (b : Frame L.M y) :
    Fin (L.S.dim+1) → Fin (L.M.dim+1) → ℝ :=
  Fin.snoc (fun j => Fin.snoc (fun k => b.repr (D (a j)) k) 0)
    (Fin.snoc (fun k => b.repr v k) 1)

def orientationTest (r : Request L) (y : L.M)
    (D : Tangent L.S r.first.2 →ₗ[ℝ] V L) (v : V L)
    (E : Tangent L.S r.second.2 →ₗ[ℝ] V L) (w : V L) : Prop :=
  ∃ (a : Frame L.S r.first.2) (c : Frame L.S r.second.2) (b : Frame L.M y),
    L.oriented.sign _ a = 1 ∧ L.oriented.sign _ c = 1 ∧ L.ambient.sign y b = 1 ∧
    ∃ h : L.S.dim+1+(L.S.dim+1) = L.M.dim+1,
      let M : Matrix (Fin (L.M.dim+1)) (Fin (L.M.dim+1)) ℝ :=
        fun i j => Fin.append (rows L r.first D v a y b)
          (rows L r.second E w c y b) (Fin.cast h.symm i) j
      if r.positive then 0 < M.det else M.det < 0


def proj (L : Level) (g : C(ℝ,Total L.base)) (z : ℝ) : L.M := (g z).1

structure Marked (A : Config L) (r : Request L) (g : C(ℝ,Total L.base)) : Prop where
  depart : g 1 = A.lift r.second
  arrive : g 0 = prepend r.label⁻¹ (A.lift r.first)
  smooth : ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ (proj L g)
  inside : ∀ z, proj L g z ∈ L.M.model.interior L.M
  regular : ∀ z ∈ Set.Icc (-1 : ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ,ℝ) L.M.model (proj L g) z)
  inj : Set.InjOn (proj L g) (Set.Icc (-1 : ℝ) 1)
  hits : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ p, proj L g z = A.f p →
    (z = 1 ∧ p = r.second) ∨ (z = 0 ∧ p = r.first)

def EndGerm (A : Config L) (γ : ℝ → L.M) (φ : ℝ → ℝ) (p : Point L) (j : ℝ) : Prop :=
  let c := extChartAt L.M.model (A.f p)
  ∀ᶠ z in 𝓝 j, γ z = c.symm (c (A.f p) + A.frame p (fun _ => φ z - φ j))

structure Coord (L : Level) (p : L.S) (v : L.S → Block L) : Prop where
  origin : v p = 0
  smooth : ∀ᶠ x in 𝓝 p, ContMDiffAt L.S.model 𝓘(ℝ,Block L) ∞ v x
  inj : ∃ U ∈ 𝓝 p, Set.InjOn v U
  regular : Function.Bijective (mfderiv L.S.model 𝓘(ℝ,Block L) v p)

def spatial (A : Config L) (p : Point L) : Tangent L.S p.2 →ₗ[ℝ] V L :=
  (mfderiv L.S.model L.M.model (fun x => A.f (p.1,x)) p.2).toLinearMap

def de (L : Level) (e : Box L → L.M) : Box L →ₗ[ℝ] V L :=
  (mfderiv 𝓘(ℝ,Box L) L.M.model e 0).toLinearMap

def plane (L : Level) (e : Box L → L.M) (v : L.S → Block L) (p : L.S) :
    Tangent L.S p →ₗ[ℝ] V L :=
  (de L e).comp ((LinearMap.inr ℝ (Block L) (Block L × ℝ)).comp
    ((LinearMap.inl ℝ (Block L) ℝ).comp
      (mfderiv L.S.model 𝓘(ℝ,Block L) v p).toLinearMap))

structure LocalData (A : Config L) (r : Request L) where
  g : C(ℝ,Total L.base)
  marked : Marked A r g
  e : Box L → L.M
  smooth : ContMDiff 𝓘(ℝ,Box L) L.M.model ∞ e
  along : ∀ z ∈ Set.Icc (-1 : ℝ) 1, e (axis L z) = proj L g z
  regular : ∃ U : Set (Box L), IsOpen U ∧ Set.MapsTo (axis L) (Set.Icc (-1 : ℝ) 1) U ∧
    ∀ x ∈ U, Function.Bijective (mfderiv 𝓘(ℝ,Box L) L.M.model e x)
  u : L.S → Block L
  v : L.S → Block L
  first : Coord L r.first.2 u
  second : Coord L r.second.2 v
  stationary : ∀ᶠ x in 𝓝 r.first.2, A.f (r.first.1,x) = e (u x,0,0)
  moving : ∀ᶠ x in 𝓝 r.second.2, A.f (r.second.1,x) = e (0,v x,1)
  sign : orientationTest r (A.f r.first) (spatial A r.first) 0 (plane L e v r.second.2)
    (de L e (0,0,-4))

def orient : Prop :=
  ∀ (L : Level) (A : Config L) (r : Request L) (g : C(ℝ,Total L.base)) (φ : ℝ → ℝ),
    Marked A r g → ContDiff ℝ ∞ φ → φ 1 = 0 → φ 0 = 1 →
    (∀ z ∈ Set.Icc (-1 : ℝ) 1, deriv φ z < 0) →
    EndGerm A (proj L g) φ r.second 1 → EndGerm A (proj L g) φ r.first 0 →
    ∃ T : LocalData A r, T.g = g

end IndexGeometry.TOP08.ClaspOrientationSpec
