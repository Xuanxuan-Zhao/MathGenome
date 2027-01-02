import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseTransverse

noncomputable section
open Set Topology JointTopology SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.CurveConnectionData
open scoped OnePoint
namespace IndexGeometry.TOP05.Nested
open CollapseSpec Transverse Thom PlaneBundle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {L B X : Type} [TopologicalSpace L] [TopologicalSpace B] [TopologicalSpace X]

def block (P Q : PlaneBundle ℝ L) (x : L) :
    (P.Fiber x × Q.Fiber x) ≃ₗ[ℝ] (P.sum Q).Fiber x :=
  (Assembly.fiberEquiv (P.rank.prodMk Q.rank)
    (fun i => (P.jointLeft Q i).sum (P.jointRight Q i)) x).toLinearEquiv

def components (P Q : PlaneBundle ℝ L) (z : (P.sum Q).Total) :=
  (block P Q _).symm ((P.sum Q).vector z)

def box (P Q : PlaneBundle ℝ L) (m : P.Metric) (n : Q.Metric) (z : (P.sum Q).Total) :=
  let x := (P.sum Q).proj z
  max (Real.sqrt (normSq P m (P.point x (components P Q z).1)))
    (Real.sqrt (normSq Q n (Q.point x (components P Q z).2)))

def radial : Prop :=
  ∀ {L : Type} [TopologicalSpace L] (P Q : PlaneBundle ℝ L)
    (m : P.Metric) (n : Q.Metric) (r : (P.sum Q).Metric),
    let S := P.sum Q
    ∃ (p : S.Total ≃ₜ {z // box P Q m n z < 1})
      (q : S.Total ≃ₜ {z // Real.sqrt (normSq S r z) < 1}),
      ∀ z, (p z).val = fiberScale S (1 + box P Q m n z)⁻¹ z ∧
        (q z).val = radialPoint S r z

variable {A : Normal L B} {D : Normal B X} {C : Normal L X}
abbrev SumOver (A : Normal L B) (V : PlaneBundle ℝ B) := A.P.sum (V.pullback A.i)

def Insertion {a : Tube A} {V : PlaneBundle ℝ B} (p : Lift a V)
    (k : (SumOver A V).Total → V.Total) : Prop :=
  IsOpenEmbedding k ∧ ∃ e : (SumOver A V).Total ≃ₜ (V.pullback p.origin).Total,
    k = p.e ∘ e ∧ ∀ x (u : A.P.Fiber x) (v : V.Fiber (A.i x)),
      let z := A.P.point x u
      e ((SumOver A V).point x (block A.P (V.pullback A.i) x (u,v))) =
        (V.pullback p.origin).point z (Eq.ndrec (motive := V.Fiber) v (p.base z).symm)

def lifts : Prop :=
  transportCollapse → ∀ {L B : Type} [TopologicalSpace L] [TopologicalSpace B]
    [CompactSpace B] {A : Normal L B} (a : Tube A) (V : PlaneBundle ℝ B),
    Nonempty (Lift a V)

def insertions : Prop :=
  ∀ {L B : Type} [TopologicalSpace L] [TopologicalSpace B]
    {A : Normal L B} {a : Tube A} {V : PlaneBundle ℝ B} (p : Lift a V),
    ∃ k, Insertion p k

def ClassOf (C : Normal L X) (x : L) (c : ℝ → X) (v : C.P.Fiber x) : Prop :=
  ∃ (h : c 0 = C.i x) (w : TangentSpace C.T (c 0)),
    HasVelocityWithinAt C.T c univ 0 w ∧ C.q x (shift C.T h w) = v

def Splitting (a : Tube A) (d : Tube D) (C : Normal L X)
    (s : ∀ x, C.P.Fiber x ≃ₗ[ℝ] (A.P.Fiber x × D.P.Fiber (A.i x))) : Prop :=
  ∀ x, (∀ u, ClassOf C x (fun t => D.i (a.j (A.P.point x (t • u)))) ((s x).symm (u,0))) ∧
    ∀ v, ClassOf C x (fun t => d.j (D.P.point (A.i x) (t • v))) ((s x).symm (0,v))

def Compare {U V W Z : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] [TopologicalSpace Z] (j : V → U) (k : W → V) (e : Z → U)
    (l : Z → W) : Prop :=
  IsHomeomorph l ∧ ∃ F G : C(OnePoint U,OnePoint W),
    ⇑F = OnePoint.map l ∘ collapse e ∧ ⇑G = collapse k ∘ collapse j ∧ F.HomotopicRel G {∞}

def totalLinear (P Q : PlaneBundle ℝ L) (s : ∀ x, P.Fiber x ≃ₗ[ℝ] Q.Fiber x)
    (z : P.Total) := Q.point (P.proj z) (s _ (P.vector z))

def comparison : Prop :=
  transverseChartComparison →
  ∀ {L B X : Type} [TopologicalSpace L] [TopologicalSpace B] [TopologicalSpace X]
    [CompactSpace L] [CompactSpace B] [CompactSpace X]
    {A : Normal L B} {D : Normal B X} {C : Normal L X},
    A.m = D.n → HEq A.T D.S → A.n = C.n → HEq A.S C.S →
    D.m = C.m → HEq D.T C.T → ∀ h : ∀ x, C.i x = D.i (A.i x),
    ∀ (a : Tube A) (d : Tube D) (c : Tube C),
    ∃ s, Splitting a d C s ∧
      (∀ p : Lift a D.P, ∃ k, Insertion p k ∧ Compare d.j k c.j
        (totalLinear C.P (SumOver A D.P) (fun x => (s x).trans (block A.P (D.P.pullback A.i) x)))) ∧
      ∀ (V : PlaneBundle ℝ X) (r : Lift d V) (p : Lift a (SumOver D V)) (t : Lift c V),
        ∃ j k e, Insertion r j ∧ Insertion p k ∧ Insertion t e ∧
          ∃ l : (SumOver C V).Total → (SumOver A (SumOver D V)).Total, Compare j k e l ∧
            ∀ x (w : C.P.Fiber x) (v : V.Fiber (C.i x)),
              l ((SumOver C V).point x (block C.P (V.pullback C.i) x (w,v))) =
                (SumOver A (SumOver D V)).point x (block A.P ((SumOver D V).pullback A.i) x
                  ((s x w).1, block D.P (V.pullback D.i) (A.i x) ((s x w).2, Eq.ndrec (motive := V.Fiber) v (h x))))
end IndexGeometry.TOP05.Nested
