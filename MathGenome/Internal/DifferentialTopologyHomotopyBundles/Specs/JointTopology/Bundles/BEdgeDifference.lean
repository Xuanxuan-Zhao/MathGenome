import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLoopCochain

noncomputable section
namespace JointTopology.Bundles.Loop.Difference
open P202.Cellular unitInterval
set_option backward.isDefEq.respectTransparency false
universe u
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E] [CWStructure X]
  {D : X → Type} [∀ x, TopologicalSpace (D x)] {inc : ∀ x, D x → E}

def coord : Disk 1 ≃ₜ I where
  toFun x := ⟨(x.val 0+1)/2, by
    have h := (PiLp.norm_apply_le x.val 0).trans (mem_closedBall_zero_iff.mp x.property)
    rw [Real.norm_eq_abs, abs_le] at h
    constructor <;> linarith⟩
  invFun t := ⟨WithLp.toLp 2 (fun _ : Fin 1 => 2*t.val-1), by
    rw [mem_closedBall_zero_iff]
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    change |2*t.val-1| ≤ 1
    exact abs_le.mpr (by constructor <;> linarith [t.property.1,t.property.2])⟩
  left_inv x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i
    change 2*((x.val 0+1)/2)-1 = x.val 0
    ring
  right_inv t := by
    apply Subtype.ext
    change (2*t.val-1+1)/2 = t.val
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def run : Path (coord.symm 0) (coord.symm 1) := Path.id.map coord.symm.continuous

def diskMap (e : Cell X 1) : C(Disk 1,skeletonLT X 2) :=
  ⟨diskToSkeleton X CWStructure.boundary_lands 1 e,
    (characteristic X 1 e).continuous.subtype_mk _⟩

def traceMap (s : Section inc 1) (e : Cell X 1) (T : Chart inc (characteristic X 1 e)) :
    C(Disk 1,D (characteristic X 1 e (center 1))) :=
  ⟨fun z => T.e z (s.val (diskMap e z)),
    T.forward (.id _) (fun z => s.val (diskMap e z)) (s.cont.comp (diskMap e).continuous)⟩

def Agree (s t : Section inc 1) : Prop :=
  ∀ x, t.val (oldSkeletonInclusion X 1 x) = s.val (oldSkeletonInclusion X 1 x)

abbrev Cells (L : LocalSystems.integral.{0,u} X) (n : ℕ) :=
  ∀ c : Cell X n, Coeff L (characteristic X n c (center n))

def EdgeValues (M : Coefficients inc) (s t : Section inc 1) (b : Cells M.L 1) : Prop :=
  ∀ e (T : Chart inc (characteristic X 1 e)),
    let p := run.map (traceMap s e T).continuous
    let q := run.map (traceMap t e T).continuous
    ∃ (h : traceMap s e T (coord.symm 0) = traceMap t e T (coord.symm 0))
      (k : traceMap s e T (coord.symm 1) = traceMap t e T (coord.symm 1)),
      b e = (M.identify _ _ (cls ((q.cast h k).trans p.symm))).toAdd

def radius {n : ℕ} (z : Disk n) : Path (center n) z where
  toFun t := ⟨t.val • z.val,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans
      (mem_closedBall_zero_iff.mp z.property)⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp [center]
  target' := by apply Subtype.ext; simp

abbrev Integral (L : LocalSystems.integral.{0,u} X) :=
  ∀ p : C(I,skeletonLT X 2), Coeff L (p 0).val

/-- Evaluate a singular edge with a specified lift from a disk center. -/
def readAt {L : LocalSystems.integral.{0,u} X} (a : Integral L)
    {n : ℕ} (f : C(Disk n,X)) {x y : Disk n} (p : Path x y)
    (h : ∀ t, f (p t) ∈ skeletonLT X 2) : Coeff L (f (center n)) :=
  lifted L ⟦(radius (p 0)).map f.continuous⟧
    (a ⟨fun t => ⟨f (p t),h t⟩,(f.continuous.comp p.continuous).subtype_mk _⟩)

/-- Relative singular 1-cocycle, with the triangle identity tested in disk
coordinates so all three edges use the same lift. A singular triangle is
a disk, and the three paths need not be linear. -/
def Relative {L : LocalSystems.integral.{0,u} X} (a : Integral L) : Prop :=
  (∀ p : C(I,skeletonLT X 2), (∀ t, (p t).val ∈ skeletonLT X 1) → a p = 0) ∧
  ∀ n (f : C(Disk n,skeletonLT X 2)) (x y z : Disk n)
    (p : Path x y) (q : Path y z) (r : Path x z),
    let F : C(Disk n,X) := ⟨fun t => (f t).val,continuous_subtype_val.comp f.continuous⟩
    readAt a F p (fun t => (f (p t)).property) +
      readAt a F q (fun t => (f (q t)).property) =
      readAt a F r (fun t => (f (r t)).property)

def rim : Path (boundaryInclusion 2 (positive 0)) (boundaryInclusion 2 (positive 0)) :=
  around ⟨boundaryInclusion 2, continuous_subtype_val.subtype_mk _⟩

/-- Cellular connecting map by relative cocycle evaluation on the
oriented attaching circle. Both orientations of each lifted edge are recorded. -/
def Delta {L : LocalSystems.integral.{0,u} X} (b : Cells L 1) (w : Cells L 2) : Prop :=
  ∃ a : Integral L, Relative a ∧
    (∀ e, readAt a (characteristic X 1 e) run (fun t => (diskMap e (run t)).property) = b e ∧
      readAt a (characteristic X 1 e) run.symm
        (fun t => (diskMap e (run.symm t)).property) = -b e) ∧
    ∀ c, readAt a (characteristic X 2 c) rim
      (fun t => (attachingMap 2 c (positive t)).property) = w c

def Vertical (s t : Section inc 1) : Prop :=
  ∃ H : ∀ x : skeletonLT X 2, Path (s.val x) (t.val x),
    Continuous fun z : skeletonLT X 2 × I => inc _ (H z.1 z.2)

def Comparison (M : Coefficients inc) : Prop :=
  ∀ s t : Section inc 1, Agree s t →
    ∃ b : Cells M.L 1, EdgeValues M s t b ∧
      ∀ T : ∀ c, Chart inc (characteristic X 2 c),
        Delta b (fun c => value M t c (T c) - value M s c (T c))

def Realization (M : Coefficients inc) : Prop :=
  ∀ (s : Section inc 1) (b : Cells M.L 1), ∃ t, Agree s t ∧ EdgeValues M s t b

def Adjustment (M : Coefficients inc) : Prop :=
  ∀ s t : Section inc 1, ∃ r, Vertical s r ∧ Agree t r ∧
    ∀ c T, value M s c T = value M r c T

def result (inc : ∀ x, D x → E) : Prop :=
  ∀ M : Coefficients inc, Comparison M ∧ Realization M ∧ Adjustment M

def sphereType : Prop := ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
  (V : VBundle ℝ X) (m : V.Metric), Simple (UnitFiber V m) → result (unitInc V m)

def framesType : Prop := ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
  (V : VBundle ℝ X) (m : V.Metric) (k : ℕ), Simple (FrameFiber V m k) → result (frameInc V m k)


abbrev Q {Y : Type*} [TopologicalSpace Y] (x y : Y) := Path.Homotopic.Quotient x y
abbrev graph (X : Type u) [TopologicalSpace X] [CWStructure X] := ↥(skeletonLT X 2)
def forgetGraph : C(graph X,X) := ⟨Subtype.val,continuous_subtype_val⟩

def traverse (e : Cell X 1) := run.map (diskMap e).continuous

/-- A finite oriented edge decomposition up to homotopy in the graph. -/
inductive Word : {x y : graph X} → Q x y → Type u
  | stationary (x : graph X) : Word (.refl x)
  | forward (e : Cell X 1) : Word (.mk (traverse e))
  | reverse (e : Cell X 1) : Word (.mk (traverse e).symm)
  | join {x y z : graph X} {p : Q x y} {q : Q y z} :
      Word p → Word q → Word (p.trans q)

/-- Sum with multiplicities. At a join the next lift starts at the endpoint
of the preceding lifted path. On each traversal continue from its initial
endpoint to the characteristic center. -/
def Word.total {L : LocalSystems.integral.{0,u} X} (b : Cells L 1) {o : X}
    {x y : graph X} {p : Q x y} (d : Word p) (l : Q o x.val) : Coeff L o :=
  match d with
  | .stationary _ => 0
  | .forward e => lifted L (l.trans (.mk ((radius (coord.symm 0)).symm.map
      (characteristic X 1 e).continuous))) (b e)
  | .reverse e => -lifted L (l.trans (.mk ((radius (coord.symm 1)).symm.map
      (characteristic X 1 e).continuous))) (b e)
  | .join (p := r) a c => a.total b l + c.total b (l.trans (r.map forgetGraph))

def attaching (c : Cell X 2) := around (attachingMap 2 c)
def initialLift (c : Cell X 2) :=
  (radius (boundaryInclusion 2 (positive 0))).map (characteristic X 2 c).continuous

/-- Move the start to a vertex by a whisker. All decompositions give
the signed sum for every lift of the two-cell. -/
def signedType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (c : Cell X 2),
    let x := attachingMap 2 c (positive 0)
    let p : Q x x := .mk (attaching c)
    (∃ (v : graph X) (h : Q x v), v.val ∈ skeletonLT X 1 ∧
      Nonempty (Word ((h.symm.trans p).trans h))) ∧
    ∀ (L : LocalSystems.integral.{0,u} X) (b : Cells L 1) (w : Cells L 2), Delta b w →
      ∀ (v : graph X) (h : Q x v) (d : Word ((h.symm.trans p).trans h))
        (o : X) (l : Q o (characteristic X 2 c (center 2))),
        lifted L l (w c) =
          d.total b ((l.trans (.mk (initialLift c))).trans (h.map forgetGraph))
end JointTopology.Bundles.Loop.Difference
