import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductOperator
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpace
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

noncomputable section
namespace IndexGeometry.TOP05.KoszulSpec
open RelativeKSpec Thom
universe u

variable {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev Forms (V : Type) [AddCommGroup V] [Module ℂ V] :=
  ∀ n : ℕ, V [⋀^Fin n]→ₗ[ℂ] ℂ

def contract (v : V) (a : Forms V) : Forms V := fun n => (a (n+1)).curryLeft v

def wedge (l : Module.Dual ℂ V) (a : Forms V) : Forms V
  | 0 => 0
  | n+1 => AlternatingMap.alternatizeUncurryFin (l.smulRight (a n))

def symbol (v : V) (l : Module.Dual ℂ V) (a : Forms V) := contract v a + wedge l a

variable {X : Type u} [TopologicalSpace X] (E : PlaneBundle ℂ X) (g : E.Metric)

def flat (x : X) (v : E.Fiber x) : Module.Dual ℂ (E.Fiber x) where
  toFun w := E.inner g x w v
  map_add' := (g _).add _ v
  map_smul' := (g _).smul _ v

def sq (x : X) (v : E.Fiber x) := RCLike.re (E.inner g x v v)
def alpha (x : X) (v : E.Fiber x) := ((sq E g x v : ℂ)⁻¹) • flat E g x v

def algebraType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (E : PlaneBundle ℂ X) (g : E.Metric)
    (x : X) (v : E.Fiber x) (a : Forms (E.Fiber x)),
    contract v (contract v a) = 0 ∧
    (v ≠ 0 → alpha E g x v v = 1 ∧
      contract v (wedge (alpha E g x v) a) + wedge (alpha E g x v) (contract v a) = a) ∧
    symbol v (flat E g x v) (symbol v (flat E g x v) a) = (sq E g x v : ℂ) • a

def base : C(Disk E g,X) :=
  ⟨fun p => E.proj p.val, (show Continuous E.proj from
    continuous_sigma_iff.mpr fun n => continuous_subtype_val.comp
      (FiberBundle.continuous_proj (E.part n).F (E.part n).E)).comp continuous_subtype_val⟩

/-- A bundle realization of the total graded exterior dual. The metric is
characterized by the unit vacuum and adjointness for every creation operator. -/
structure Exterior where
  plus : PlaneBundle ℂ X
  minus : PlaneBundle ℂ X
  gp : plus.Metric
  gm : minus.Metric
  form : ∀ x, (plus.Fiber x × minus.Fiber x) ≃ₗ[ℂ] Forms (E.Fiber x)
  parity : ∀ x a b n, form x (a,-b) n = ((-1 : ℂ)^n) • form x (a,b) n
  evaluation : ∀ {T : Type u} [TopologicalSpace T] (x : C(T,X))
    (a : ∀ t, plus.Fiber (x t)) (b : ∀ t, minus.Fiber (x t)),
    Continuous (fun t => plus.point (x t) (a t)) ∧ Continuous (fun t => minus.point (x t) (b t)) ↔
    ∀ n (v : ∀ t, Fin n → E.Fiber (x t)),
      (∀ i, Continuous (fun t => E.point (x t) (v t i))) →
      Continuous (fun t => form (x t) (a t,b t) n (v t))
  vacuum : ∀ x a b, (∀ n : ℕ, form x (a,b) (n+1) = 0) →
    plus.inner gp x a a + minus.inner gm x b b =
      let c := form x (a,b) 0 Fin.elim0
      c * star c
  adj : ∀ x v a b,
    let m := fun (s t : plus.Fiber x × minus.Fiber x) =>
      plus.inner gp x s.1 t.1 + minus.inner gm x s.2 t.2
    m ((form x).symm (contract v (form x a))) b =
      m a ((form x).symm (wedge (flat E g x v) (form x b)))

def continuousOp (L : Exterior E g) (op : ∀ p : Disk E g,
    Forms (E.Fiber (base E g p)) → Forms (E.Fiber (base E g p))) : Prop :=
  let A := whitney (single (L.plus.pullback (base E g))) (single (L.minus.pullback (base E g)))
  Along A A (ContinuousMap.id _) (ContinuousMap.id _) fun p z =>
    let f := L.form (base E g p)
    f.symm (op p (f z))

structure Model where
  L : Exterior E g
  differential : continuousOp E g L (fun p => contract (E.vector p.val))
  creation : continuousOp E g L (fun p => wedge (flat E g _ (E.vector p.val)))
  D : OddFamily (L.plus.pullback (base E g)) (L.minus.pullback (base E g))
  evenMetric : D.g = pullbackMetric L.plus L.gp (base E g)
  oddMetric : D.k = pullbackMetric L.minus L.gm (base E g)
  formula : ∀ p a, L.form (base E g p) (operator D p a) =
    symbol (E.vector p.val) (flat E g _ (E.vector p.val)) (L.form (base E g p) a)
  inverse : InverseOn D (boundary E g)

variable {E g}
def Model.rep (A : Model E g) := ofOdd A.D A.inverse

def scale (E : PlaneBundle ℂ X) (t : ℝ) (p : E.Total) :=
  E.point (E.proj p) ((t : ℂ) • E.vector p)

def comparison {h : E.Metric} (A : Model E g) (B : Model E h) : Prop :=
  ∃ e : Disk E g ≃ₜ Disk E h,
    (∀ p, (e p).val = scale E (Real.sqrt (normSq E g p.val / normSq E h p.val)) p.val) ∧
    (∀ p, p ∈ boundary E g ↔ e p ∈ boundary E h) ∧
    ∃ he : Set.MapsTo e (boundary E g) (boundary E h),
      ∃ a, IsRestriction a B.rep ⟨e,e.continuous⟩ he ∧ RelativeKSpec.mk A.rep = RelativeKSpec.mk a

variable (E g) (F : PlaneBundle ℂ X) (h : F.Metric)
abbrev ProductDisk := {p : Disk E g × Disk F h // base E g p.1 = base F h p.2}
def faces : Set (ProductDisk E g F h) :=
  Subtype.val ⁻¹' ProductSpec.boundary (boundary E g) (boundary F h)

def join (x : X) : (E.Fiber x × F.Fiber x) ≃ₗ[ℂ] (E.sum F).Fiber x :=
  (PlaneBundle.Assembly.fiberEquiv (E.rank.prodMk F.rank)
    (fun j => (E.jointLeft F j).sum (E.jointRight F j)) x).toLinearEquiv

def combined (p : ProductDisk E g F h) : (E.sum F).Total :=
  (E.sum F).point (base E g p.val.1)
    (join E F _ (E.vector p.val.1.val,p.property.symm ▸
      (show F.Fiber (base F h p.val.2) from F.vector p.val.2.val)))

def orthogonal (k : (E.sum F).Metric) : Prop :=
  ∀ x v w, (E.sum F).inner k x (join E F x v) (join E F x w) =
    E.inner g x v.1 w.1 + F.inner h x v.2 w.2

variable {E g F h}
def multiplicative {k : (E.sum F).Metric} (A : Model E g) (B : Model F h)
    (C : Model (E.sum F) k) : Prop :=
  ∃ e : ProductDisk E g F h ≃ₜ Disk (E.sum F) k,
    (∀ p, (e p).val = scale (E.sum F)
      (Real.sqrt (max (normSq E g p.val.1.val) (normSq F h p.val.2.val) /
        normSq (E.sum F) k (combined E g F h p))) (combined E g F h p)) ∧
    (∀ p, p ∈ faces E g F h ↔ e p ∈ boundary (E.sum F) k) ∧
    ∃ (he : Set.MapsTo e (faces E g F h) (boundary (E.sum F) k))
      (s : ProductSpec.Seam (boundary E g) (boundary F h) A.D B.D)
      (a b : Triple (faces E g F h)),
      IsRestriction a C.rep ⟨e,e.continuous⟩ he ∧
      IsRestriction b (ProductSpec.triple A.D B.D s)
        ⟨Subtype.val,continuous_subtype_val⟩ (fun _ i => i) ∧ RelativeKSpec.mk a = RelativeKSpec.mk b

def bundleType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : PlaneBundle ℂ X) (g : E.Metric),
    CompactSpace (Disk E g) ∧ T2Space (Disk E g) ∧ IsClosed (boundary E g) ∧
    Nonempty (Model E g) ∧
    (∀ (h : E.Metric) (A : Model E g) (B : Model E h), comparison A B) ∧
    ∀ (F : PlaneBundle ℂ X) (h : F.Metric),
      CompactSpace (ProductDisk E g F h) ∧
      (∃ k, orthogonal E g F h k) ∧
      ∀ k, orthogonal E g F h k → ∀ (A : Model E g) (B : Model F h)
        (C : Model (E.sum F) k), multiplicative A B C

end IndexGeometry.TOP05.KoszulSpec
