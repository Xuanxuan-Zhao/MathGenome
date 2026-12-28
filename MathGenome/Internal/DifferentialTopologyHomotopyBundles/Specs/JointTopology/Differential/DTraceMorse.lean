import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_2

noncomputable section
namespace JointTopology.TraceMorse
open HandleData SurgeryData QuadraticData MorseData Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}

/-- The same normalized disk radius on both ends gives the same invariant
p, since the physical disk radius on either face is radius (-1) b times it. -/
def ray {n : ℕ} (v : Sphere n) (s : Ioc (0 : ℝ) 1) : Disk n :=
  ⟨s.val • v.val, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos s.property.1,
    v.property, mul_one]; exact s.property.2⟩

def Across (R : Replacement a M) (x : L.X) (y : M.X) : Prop :=
  (∃ z : complement a, z.val = x ∧ R.keep z = y) ∨
  ∃ (v : Sphere k) (w : Sphere q) (s : Ioc (0 : ℝ) 1),
    a.a (v,ray w s) = x ∧ R.insert (w,ray v s) = y

def bijectionType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} (R : Replacement a M),
    (∀ x, x ∉ attaching a ↔ ∃! y, Across R x y) ∧
    (∀ y, y ∉ beltSphere R ↔ ∃! x, Across R x y) ∧
    ∀ x y, Across R x y → x ∉ attaching a ∧ y ∉ beltSphere R

/-- Smoothness in both directions on the open complements, including
across the seam. The extreme cases only have the exterior product. -/
def SmoothAcross (R : Replacement a M) : Prop :=
  ∀ (n : ℕ) (s : Set (SmoothManifolds.ModelData.Euclidean n))
    (g : s → L.X) (h : s → M.X), (∀ t, Across R (g t) (h t)) →
    ∀ t, charts L.smooth s g t ↔ charts M.smooth s h t

def productType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
    {C : Cobordism L M} {b : ℝ} (G : Gluing a b C), SmoothAcross G.replacement

def extremesType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
    (R : Replacement a M), k = 0 ∨ q = 0 → SmoothAcross R

/-- The list is chronological, including repeated indices. The collar
equalities are required only on smaller strips of the given collars. -/
def Height {C : Cobordism L M} (D : Collared C) (ks : List ℕ) (h : C.W.X → ℝ) : Prop :=
  IsMorse C.W.smooth h ∧ (∀ x, h x ∈ Icc (0:ℝ) 1) ∧
  level h 0 = range C.incoming.map ∧ level h 1 = range C.outgoing.map ∧
  IsRegularLevel C.W.smooth h 0 ∧ IsRegularLevel C.W.smooth h 1 ∧
  (∃ ε : ℝ, 0 < ε ∧ ε < D.left.width ∧ ε < D.right.width ∧
    (∀ p, p.2.val < ε → h (D.left.j p) = p.2.val) ∧
    (∀ p, p.2.val < ε → h (D.right.j p) = 1 - p.2.val)) ∧
  ∃ c : Fin ks.length → C.W.X, StrictMono (h ∘ c) ∧
    (∀ i, HasIndex C.W.smooth h (c i) (ks.get i)) ∧
    ∀ x, IsCritical C.W.smooth h x ↔ x ∈ range c

def heightType : Prop :=
  ∀ {d : ℕ} {L M : Closed.{u} d} {C : Cobordism L M} (D : Collared C)
    (ks : List ℕ), relativePresentation D ks → ∃ h, Height D ks h

end JointTopology.TraceMorse
