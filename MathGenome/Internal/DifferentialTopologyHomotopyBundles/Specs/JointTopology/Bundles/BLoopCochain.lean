import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Cellular
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_5
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace JointTopology.Bundles.Loop
open P202.Cellular P202Specs.Topology unitInterval CategoryTheory
open scoped Real
set_option backward.isDefEq.respectTransparency false
universe u
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
  {D : X → Type} [∀ x, TopologicalSpace (D x)]

def center (n : ℕ) : Disk n := ⟨0, by simp⟩

def positive (t : I) : Sphere 2 :=
  ⟨!₂[Real.cos (2 * π * t.val), Real.sin (2 * π * t.val)], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩

def around (f : C(Sphere 2,E)) : Path (f (positive 0)) (f (positive 0)) where
  toFun t := f (positive t)
  continuous_toFun := f.continuous.comp (by
    apply Continuous.subtype_mk
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun t : I => ![Real.cos (2 * π * t.val), Real.sin (2 * π * t.val)]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop)
  source' := rfl
  target' := by simp [positive]


variable (inc : ∀ x, D x → E)

def Simple (D : X → Type) [∀ x, TopologicalSpace (D x)] : Prop :=
  ∀ x, PathConnectedSpace (D x) ∧ ∀ a : D x, ∀ g h : FundamentalGroup (D x) a, g*h = h*g

/-- Jointly continuous identifications with the actual central fiber. -/
structure Chart {n : ℕ} (f : C(Disk n,X)) where
  e : ∀ z, D (f z) ≃ₜ D (f (center n))
  normalized : ∀ a, e (center n) a = a
  forward : ∀ {Z : Type} [TopologicalSpace Z] (z : C(Z,Disk n)) (v : ∀ t, D (f (z t))),
    Continuous (fun t => inc _ (v t)) → Continuous (fun t => e (z t) (v t))
  backward : ∀ {Z : Type} [TopologicalSpace Z] (z : C(Z,Disk n)) (v : C(Z,D (f (center n)))),
    Continuous (fun t => inc _ ((e (z t)).symm (v t)))

abbrev Coeff (L : LocalSystems.integral.{0,u} X) (x : X) := CellularSpec.Fiber x L

def cls {F : Type} [TopologicalSpace F] {a : F} (l : Path a a) : FundamentalGroup F a :=
  FundamentalGroup.fromPath ⟦l⟧

/-- A cylinder of loops over a path computes forward transport.
The basepoint of the moving loop need not be fixed. -/
structure Coefficients where
  L : LocalSystems.integral.{0,u} X
  identify : ∀ x (a : D x), FundamentalGroup (D x) a ≃* Multiplicative (Coeff L x)
  change : ∀ x {a b : D x} (p : Path a b) g,
    identify x b (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = identify x a g
  move : ∀ (p : C(I,X)) (a : ∀ t, D (p t)) (l : ∀ t, Path (a t) (a t)),
    Continuous (fun z : I × I => inc _ (l z.1 z.2)) →
    LocalSystems.transport (X := TopCat.of X) L
      ⟦(⟨p,rfl,rfl⟩ : Path (p 0) (p 1))⟧ (identify _ _ (cls (l 0))).toAdd =
        (identify _ _ (cls (l 1))).toAdd

variable [CWStructure X]
structure Section (n : ℕ) where
  val : ∀ x : skeletonLT X (n+1), D x.val
  cont : Continuous (fun x => inc _ (val x))

variable {inc}
def edge (s : Section inc 1) (c : Cell X 2)
    (T : Chart inc (characteristic X 2 c)) :
    C(Sphere 2, D (characteristic X 2 c (center 2))) :=
  ⟨fun z => T.e (boundaryInclusion 2 z) (s.val (attachingMap 2 c z)),
    T.forward ⟨boundaryInclusion 2,continuous_subtype_val.subtype_mk _⟩
      (fun z => s.val (attachingMap 2 c z)) (s.cont.comp (attachingMap 2 c).continuous)⟩

def value (M : Coefficients inc) (s : Section inc 1) (c : Cell X 2)
    (T : Chart inc (characteristic X 2 c)) :
    Coeff M.L (characteristic X 2 c (center 2)) :=
  (M.identify _ _ (cls (around (edge s c T)))).toAdd

def extendsToTwo (s : Section inc 1) : Prop :=
  ∃ t : Section inc 2, ∀ x, t.val (oldSkeletonInclusion X 2 x) = s.val x

def lifted (L : LocalSystems.integral.{0,u} X) {b x : X}
    (p : Path.Homotopic.Quotient b x) (v : Coeff L x) : Coeff L b :=
  (LocalSystems.transport (X := TopCat.of X) L p).symm v

def Result (inc : ∀ x, D x → E) : Prop :=
  (∀ n (f : C(Disk n,X)), Nonempty (Chart inc f)) ∧
  Nonempty (Section inc 1) ∧
  ∃ M : Coefficients inc, ∀ s : Section inc 1,
    ∃ w : ∀ c : Cell X 2, Coeff M.L (characteristic X 2 c (center 2)),
      (∀ c T, w c = value M s c T) ∧
      (∀ c (b : X) (g : Pi1 X b) (p : Path.Homotopic.Quotient b (characteristic X 2 c (center 2))),
        lifted M.L ((pathClass g).trans p) (w c) = CellularSpec.action M.L g (lifted M.L p (w c))) ∧
      ((∀ c, w c = 0) ↔ extendsToTwo s)

variable (V : VBundle ℝ X) (m : V.Metric)
abbrev UnitFiber (x : X) := {v : V.E x // Frames.normSq V m ⟨x,v⟩ = 1}
def unitInc (x : X) (v : UnitFiber V m x) : Frames.Sphere V m := ⟨⟨x,v.val⟩,v.property⟩

abbrev FrameFiber (k : ℕ) (x : X) :=
  {v : Fin k → V.E x // ∀ i j, m.inner x (v i) (v j) = if i = j then 1 else 0}
def frameInc (k : ℕ) (x : X) (v : FrameFiber V m k x) : X × (Fin k → V.Total) :=
  (x, fun i => ⟨x,v.val i⟩)

def sphereType : Prop := ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
  (V : VBundle ℝ X) (m : V.Metric), Simple (UnitFiber V m) → Result (unitInc V m)

def framesType : Prop := ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
  (V : VBundle ℝ X) (m : V.Metric) (k : ℕ), Simple (FrameFiber V m k) → Result (frameInc V m k)

end JointTopology.Bundles.Loop
