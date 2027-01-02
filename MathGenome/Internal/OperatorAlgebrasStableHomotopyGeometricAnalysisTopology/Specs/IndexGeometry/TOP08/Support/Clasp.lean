import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Smooth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Covering
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 P202Specs.Topology JointTopology.Homotopy.HCover.Spec
namespace IndexGeometry.TOP08.ClaspSpec
set_option maxHeartbeats 1200000

/-- Allow arbitrary closed oriented sources, in particular standard spheres. -/
structure Level where
  S : Manifold
  M : Manifold
  oriented : GEO12.Orientation S
  ambient : GEO12.Orientation M
  closed : GEO12.Closed S
  connected : ConnectedSpace M
  large : 2 ≤ S.dim
  dim : M.dim = 2*S.dim+1
  base : M
  count : ℕ

variable (L : Level)
abbrev Point := Fin L.count × L.S.carrier
abbrev V := Fin L.M.dim → ℝ
abbrev N := Fin (L.S.dim+1) → ℝ
abbrev Field := Point L → N L →ₗ[ℝ] V L

def split (f : Point L → L.M) (A : Field L) (p : Point L)
    (v : Tangent L.S p.2 × N L) : Tangent L.M (f p) :=
  mfderiv L.S.model L.M.model (fun x => f (p.1,x)) p.2 v.1 + @id (Tangent L.M (f p)) (A p v.2)

structure Slice where
  f : Point L → L.M
  inside : ∀ p, f p ∈ L.M.model.interior L.M
  lift : Point L → Total L.base
  covers : ∀ p, (lift p).1 = f p
  continuous : Continuous lift
  frame : Field L
  full : ∀ p, Function.Bijective (split L f frame p)
  smooth : ∀ i, Immersion L.S L.M (fun x => f (i,x))
  framed : ∀ i v, ContMDiff L.S.model (L.M.model.prod 𝓘(ℝ,V L)) ∞
    (fun x => (⟨f (i,x),frame (i,x) v⟩ : TangentBundle L.M.model L.M))

structure Config extends Slice L where
  disjoint : Function.Injective f
  embedded : ∀ i, Embedding L.S L.M (fun x => f (i,x))

structure Request where
  first : Point L
  second : Point L
  distinct : first ≠ second
  patch : Set (Point L)
  opened : IsOpen patch
  moving : second ∈ patch
  stationary : first ∉ closure patch
  label : Pi1 L.M L.base
  positive : Bool

abbrev Movie := ℝ → Slice L
variable {L}

/-- The full tangent-first isomorphism on the added core collar. This
retains the moving basepoint and the actual comparison on vectors. -/
def Collar (F : Movie L) : Prop :=
  ∀ i : Fin L.count, Continuous (fun z : ℝ × TangentBundle L.S.model L.S × N L =>
    let p := (i,z.2.1.proj)
    (⟨(F z.1).f p,split L (F z.1).f (F z.1).frame p (z.2.1.2,z.2.2)⟩ :
      TangentBundle L.M.model L.M))

def columns (F : Movie L) (t : ℝ) (p : Point L) (a : Frame L.S p.2)
    (y : L.M) (b : Frame L.M y) : Fin (L.S.dim+1) → Fin (L.M.dim+1) → ℝ :=
  Fin.snoc (fun j => Fin.snoc (fun k => b.repr
      (mfderiv L.S.model L.M.model (fun x => (F t).f (p.1,x)) p.2 (a j)) k) 0)
    (Fin.snoc (fun k => b.repr
      (mfderiv 𝓘(ℝ,ℝ) L.M.model (fun s => (F s).f p) t (1 : ℝ)) k) 1)

/-- Ordered tangent blocks of both tracks in positive product coordinates,
time last. Nonzero determinant is part of the strict sign test. -/
def Signed (F : Movie L) (r : Request L) (t : ℝ) : Prop :=
  let y := (F t).f r.first
  ∃ (a : Frame L.S r.first.2) (c : Frame L.S r.second.2) (b : Frame L.M y),
    L.oriented.sign _ a = 1 ∧ L.oriented.sign _ c = 1 ∧ L.ambient.sign y b = 1 ∧
    ∃ h : L.S.dim+1+(L.S.dim+1) = L.M.dim+1,
      let D : Matrix (Fin (L.M.dim+1)) (Fin (L.M.dim+1)) ℝ :=
        fun i j => Fin.append (columns F t r.first a y b)
          (columns F t r.second c y b) (Fin.cast h.symm i) j
      if r.positive then 0 < D.det else D.det < 0

structure Step (A B : Config L) (r : Request L) where
  F : Movie L
  smooth : ∀ i, ContMDiff (𝓘(ℝ,ℝ).prod L.S.model) L.M.model ∞
    (fun z : ℝ × L.S.carrier => (F z.1).f (i,z.2))
  framed : ∀ i v, ContMDiff (𝓘(ℝ,ℝ).prod L.S.model) (L.M.model.prod 𝓘(ℝ,V L)) ∞
    (fun z : ℝ × L.S.carrier => (⟨(F z.1).f (i,z.2),(F z.1).frame (i,z.2) v⟩ :
      TangentBundle L.M.model L.M))
  lifted : Continuous (fun z : ℝ × Point L => (F z.1).lift z.2)
  transport : Collar F
  fixed : ∀ t p, p ∉ r.patch → (F t).f p = A.f p ∧ (F t).frame p = A.frame p ∧
    (F t).lift p = A.lift p
  ends : ∃ δ : ℝ, 0 < δ ∧ (∀ t ≤ δ, F t = A.toSlice) ∧
    ∀ t ≥ 1-δ, F t = B.toSlice
  time : ℝ
  interior : time ∈ Set.Ioo (0 : ℝ) 1
  unique : ∀ t p q, p ≠ q → ((F t).f p = (F t).f q ↔ t = time ∧
    ((p = r.first ∧ q = r.second) ∨ (p = r.second ∧ q = r.first)))
  deck : (F time).lift r.first = prepend r.label ((F time).lift r.second)
  sign : Signed F r time

/-- Concatenation along literal product collars, including lifts and frames. -/
inductive Sequence : Config L → Config L → List (Request L) → Type
  | nil (A) : Sequence A A []
  | cons {A B C r rs} : Step A B r → Sequence B C rs → Sequence A C (r :: rs)

def realization : Prop :=
  ∀ (L : Level) (A : Config L) (rs : List (Request L)), ∃ B, Nonempty (Sequence A B rs)

end IndexGeometry.TOP08.ClaspSpec
