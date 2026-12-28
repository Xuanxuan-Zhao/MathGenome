import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAttachTransport

noncomputable section
namespace JointTopology.Crossing
open HandleData SurgeryData AttachTransport Topology Filter Set
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M : Closed.{u} d}

/-- Coordinates on the ordinary unit sphere, tested in both directions. -/
def Chart (c : OpenPartialHomeomorph (Sphere (k+1)) (V k)) : Prop :=
  0 ∈ c.target ∧
  ∀ {m} {s : Set (SmoothManifolds.ModelData.Euclidean m)} (f : s → Sphere (k+1)) (x : s),
    ContinuousAt f x → f x ∈ c.source →
    (ambient Subtype.val s f x ↔ ambient c s f x)

def disk (v : V k) : Disk k :=
  if h : ‖v‖ ≤ 1 then ⟨v,h⟩ else ⟨0,by simp⟩

def NearSmooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) : Prop :=
  ∃ W, IsOpen W ∧ (0 : E) ∈ W ∧ ContDiffOn ℝ ∞ f W

/-- A smooth path of marked changes of the entire upper handle. -/
def Extension (R : unitInterval → Change (k+1) q) : Prop :=
  (∀ p, (R 0).block p = p) ∧
  (∀ t p, ((R t).block p).2 = p.2) ∧
  (∀ t p, ((R t).foot p).2 = p.2) ∧
  (∀ t p, ‖p.1.val‖ ≤ (1:ℝ)/2 → (R t).block p = p) ∧
  (∀ m (s : Set (SmoothManifolds.ModelData.Euclidean m))
    (f : s → unitInterval × Handle (k+1) q) (x : s),
    ambient (fun z => (z.1.val,z.2.1.val,z.2.2.val)) s f x →
    handlePlots (k+1) q s (fun y => (R (f y).1).block (f y).2) x)

def crossingType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k (q+1)}
    (B : Replacement a M) (F : Framing M (k+1) q),
    1 ≤ k → 1 ≤ q →
    ∀ (c : OpenPartialHomeomorph (Sphere (k+1)) (V k))
      (b : OpenPartialHomeomorph (Sphere (q+1)) (V q)),
    Chart c → Chart b →
    ∀ X : V k → V k, X 0 = 0 →
    (∀ᶠ u in 𝓝 (0 : V k), ∃ y, F.a (c.symm u,disk 0) = B.insert (y,disk (X u))) →
    F.a (c.symm 0,disk 0) = B.insert (b.symm 0,disk 0) →
    attaching F ∩ beltSphere B = {F.a (c.symm 0,disk 0)} →
    (∃ A : V k ≃L[ℝ] V k, HasFDerivAt X (A : V k →L[ℝ] V k) 0) →
    ∃ (e : OpenPartialHomeomorph (Sphere (k+1)) (V k))
      (P U : V k × V q → V k) (Y G : V k × V q → V q)
      (r : ℝ) (R : unitInterval → Change (k+1) q) (D : V k × V q → V k),
    Chart e ∧ e.symm 0 = c.symm 0 ∧
    (∀ᶠ u in 𝓝 (0 : V k), e (c.symm u) = X u) ∧
    NearSmooth P ∧ NearSmooth Y ∧ NearSmooth U ∧ NearSmooth G ∧
    P 0 = 0 ∧ Y 0 = 0 ∧ U 0 = 0 ∧ G 0 = 0 ∧
    (∀ᶠ p in 𝓝 (0 : V k × V q),
      F.a (e.symm p.1,disk p.2) = B.insert (b.symm (Y p),disk (P p)) ∧
      P (p.1,0) = p.1 ∧ P (U p,p.2) = p.1 ∧ G p = Y (U p,p.2)) ∧
    Function.Bijective (fderiv ℝ (fun z => G (0,z)) 0) ∧
    0 < r ∧ r ≤ 1 ∧ RadialPath F (fun _ => r) ∧ Extension R ∧
    ContDiff ℝ ∞ D ∧
    (∀ t : unitInterval, ∀ z : Disk q,
      (∀ x, ‖fderiv ℝ (fun w => D (w,(t.val*r) • z.val)) x‖ < 1) ∧
      (∀ x ∈ e.target, x + D (x,(t.val*r) • z.val) ∈ e.target ∧
        ((R t).foot (e.symm x,z)).1 = e.symm (x + D (x,(t.val*r) • z.val))) ∧
      (∀ w ∉ e.source, (R t).foot (w,z) = (w,z))) ∧
    (∀ᶠ x in 𝓝 (0 : V k), ∀ z : Disk q,
      (∀ t : unitInterval, x + D (x,(t.val*r) • z.val) = U (x,(t.val*r) • z.val)) ∧
      F.a (((R 1).foot (e.symm x,z)).1,disk (r • z.val)) =
        B.insert (b.symm (G (x,r • z.val)),disk x))

end JointTopology.Crossing
