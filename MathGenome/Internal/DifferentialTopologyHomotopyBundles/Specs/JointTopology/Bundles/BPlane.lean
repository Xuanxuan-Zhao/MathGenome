import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrtho

noncomputable section
namespace JointTopology.Bundles.Plane
universe u v
open scoped ComplexConjugate
open Complex

/-- The plane model uses the ordered real basis (1,i). -/
def dot (z w : ℂ) := (conj z * w).re
def area (z w : ℂ) := z.re * w.im - z.im * w.re

abbrev U := {g : ℂ ≃ₗ[ℂ] ℂ // ∀ z w, conj (g z) * g w = conj z * w}
abbrev SO := {g : ℂ ≃ₗ[ℝ] ℂ // ∀ z w, dot (g z) (g w) = dot z w ∧
    area (g z) (g w) = area z w}

instance : TopologicalSpace U := TopologicalSpace.induced (fun g : U => fun z => g.val z) inferInstance
instance : TopologicalSpace SO := TopologicalSpace.induced (fun g : SO => fun z => g.val z) inferInstance

def groupsStatement : Prop :=
  ∃ e : U ≃ₜ SO, (∀ g z, (e g).val z = g.val z) ∧
    ∀ g h k : U, (∀ z, k.val z = g.val (h.val z)) ↔
      ∀ z, (e k).val z = (e g).val ((e h).val z)

variable {X : Type u} [TopologicalSpace X] (V : JointTopology.VBundle ℝ X)

abbrev BasisAt (x : X) := ℂ ≃ₗ[ℝ] V.E x
abbrev Form (K : Type) := ∀ x, V.E x → V.E x → K
abbrev Action := ∀ x, ℂ → V.E x → V.E x

/-- Local continuous families of real bases, tested by evaluation. -/
def LocallyFramed (P : ∀ x, BasisAt V x → Prop) : Prop :=
  ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
    ∃ a : ∀ y : O, BasisAt V y.val, (∀ y, P y.val (a y)) ∧
      ∀ z, Continuous fun y => (⟨y.val,a y z⟩ : V.Total)

def Positive (m ω : Form V ℝ) (x : X) (a : BasisAt V x) : Prop :=
  ∀ z w, m x (a z) (a w) = dot z w ∧ ω x (a z) (a w) = area z w

def Unitary (h : Form V ℂ) (s : Action V) (x : X) (a : BasisAt V x) : Prop :=
  (∀ z w, h x (a z) (a w) = conj z * w) ∧ ∀ c z, s x c (a z) = a (c*z)

/-- Structures in local normal form on a fixed real vector bundle.
The orientation is specified by the metric unit area form. -/
@[ext] structure Oriented where
  metric : Form V ℝ
  volume : Form V ℝ
  charts : LocallyFramed V (Positive V metric volume)

/-- The local models transport the entire scalar action and Hermitian product. -/
@[ext] structure Hermitian where
  inner : Form V ℂ
  act : Action V
  charts : LocallyFramed V (Unitary V inner act)

structure Frame where
  base : X
  basis : BasisAt V base

instance : TopologicalSpace (Frame V) :=
  TopologicalSpace.induced (fun a : Frame V => fun z => (⟨a.base,a.basis z⟩ : V.Total)) inferInstance

abbrev UF (H : Hermitian V) := {a : Frame V // Unitary V H.inner H.act a.base a.basis}
abbrev PF (D : Oriented V) := {a : Frame V // Positive V D.metric D.volume a.base a.basis}

def Matches (H : Hermitian V) (D : Oriented V) : Prop :=
  ∀ x a b, (H.inner x a b).re = D.metric x a b ∧ (H.inner x a b).im = D.volume x a b

def correspondenceStatement : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] (W : JointTopology.VBundle ℝ B),
    ∃ e : Hermitian W ≃ Oriented W, ∀ H D, Matches W H D ↔ e H = D

def framesStatement : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] (W : JointTopology.VBundle ℝ B)
    (H : Hermitian W) (D : Oriented W), Matches W H D →
    (∃ e : UF W H ≃ₜ PF W D, ∀ a, (e a).val = a.val) ∧
    ∀ x a, Positive W D.metric D.volume x a →
      Unitary W H.inner H.act x a ∧ ∀ z, H.act x I (a z) = a ⟨-z.im,z.re⟩

def pullbackStatement : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] {Y : Type v} [TopologicalSpace Y]
    (W : JointTopology.VBundle ℝ B) (f : C(Y,B)) (H : Hermitian W) (D : Oriented W),
    Matches W H D →
    ∃ (K : Hermitian (W.pullback f)) (P : Oriented (W.pullback f)),
      Matches _ K P ∧ K.inner = (fun y => H.inner (f y)) ∧ K.act = (fun y => H.act (f y)) ∧
      P.metric = (fun y => D.metric (f y)) ∧ P.volume = (fun y => D.volume (f y)) ∧
      ∀ y a, (Unitary _ K.inner K.act y a ↔ Unitary W H.inner H.act (f y) a) ∧
        (Positive _ P.metric P.volume y a ↔ Positive W D.metric D.volume (f y) a)

def lineStatement : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] (L : JointTopology.VBundle ℂ B)
    (m : L.Metric), L.rank = 1 →
    ∃ H : Hermitian L.underlyingReal, H.inner = m.inner ∧
      H.act = fun x c (v : L.E x) => c • v

def rightStatement : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] (W : JointTopology.VBundle ℝ B)
    (H : Hermitian W) (D : Oriented W), Matches W H D →
    ∀ (a : UF W H) (g : U) (r : SO), (∀ z, r.val z = g.val z) →
      ∃ b : UF W H, Positive W D.metric D.volume b.val.base b.val.basis ∧
        b.val = ⟨a.val.base,r.val.trans a.val.basis⟩ ∧
        b.val = ⟨a.val.base,(g.val.restrictScalars ℝ).trans a.val.basis⟩

def isosStatement : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] (W Z : JointTopology.VBundle ℝ B)
    (H : Hermitian W) (D : Oriented W) (K : Hermitian Z) (P : Oriented Z),
    Matches W H D → Matches Z K P → ∀ t : W.Iso Z,
    ((∀ x a b, K.inner x (t.equiv x a) (t.equiv x b) = H.inner x a b) ∧
      (∀ x c a, t.equiv x (H.act x c a) = K.act x c (t.equiv x a))) ↔
    ∀ x a b, P.metric x (t.equiv x a) (t.equiv x b) = D.metric x a b ∧
      P.volume x (t.equiv x a) (t.equiv x b) = D.volume x a b

end JointTopology.Bundles.Plane
