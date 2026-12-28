import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCrossingChart

noncomputable section
namespace JointTopology.Crossing
open HandleData SurgeryData AttachTransport Topology Filter Set
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k (q+1)}

abbrev Coordinates (k : ℕ) := OpenPartialHomeomorph (Sphere (k+1)) (V k)

/-- On the entire central slab we specify both the map and all preimages. -/
def ProductPatch (B : Replacement a M) (N : Framing M (k+1) q)
    (e : Coordinates k) (j : Coordinates q) (r h : ℝ) : Prop :=
  0 < h ∧ 2*h < 1 ∧ (∀ z : Disk q, r • z.val ∈ j.target) ∧
  ∀ x : Disk k, ‖x.val‖ ≤ 2*h → x.val ∈ e.target ∧
    ∀ w : Sphere (k+1), ∀ z : Disk q, ∀ y : Sphere (q+1),
      N.a (w,z) = B.insert (y,x) ↔ w = e.symm x.val ∧ y = j.symm (r • z.val)

def SameTrace (F N : Framing M (k+1) q) : Prop :=
  ∀ {P : Closed.{u} d} {C : Cobordism M P} (T : Trace F C),
    ∃ (Q : Closed.{u} d) (D : Cobordism M Q) (S : Trace N D)
      (G : C.W.X → D.W.X) (g : P.X → Q.X),
      IsDiffeomorphism C.W.smooth D.W.smooth G ∧ IsDiffeomorphism P.smooth Q.smooth g ∧
      G ∘ C.outgoing.map = D.outgoing.map ∘ g ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : unitInterval), s.val < ε →
        G (T.step.glue.old (T.parametrization (x,s))) =
          S.step.glue.old (S.parametrization (x,s))

/-- Angular displacement in the chart labelled by the central disk. -/
def Angular (B : Replacement a M) (j : Coordinates q)
    (H : unitInterval × M.X → M.X) : Prop :=
  IsAmbientIsotopy M.smooth H ∧
  (∀ t y x, ∃ w, H (t,B.insert (y,x)) = B.insert (w,x)) ∧
  ∃ D : V q × V k → V q, ContDiff ℝ ∞ D ∧
    (∀ y, D (y,0) = 0) ∧
    (∀ x y, ‖fderiv ℝ (fun w => D (w,x)) y‖ < 1) ∧
    (∃ K, IsCompact K ∧ K ⊆ j.target ∧ ∀ y ∉ K, ∀ x, D (y,x) = 0) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x, δ ≤ ‖x‖ → ∀ y, D (y,x) = 0) ∧
    (∀ x : Disk k, ∀ y ∈ j.target,
      H (1,B.insert (j.symm y,x)) = B.insert (j.symm (y + D (y,x.val)),x)) ∧
    (∀ x y, y ∉ j.source → H (1,B.insert (y,x)) = B.insert (y,x))

def normalizeType : Prop :=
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
    ∃ (e : Coordinates k) (j : Coordinates q) (r h : ℝ)
      (R : unitInterval → Change (k+1) q) (H : unitInterval × M.X → M.X)
      (N : Framing M (k+1) q),
      Chart e ∧ e.symm 0 = c.symm 0 ∧ Chart j ∧ j.symm 0 = b.symm 0 ∧
      0 < r ∧ r ≤ 1 ∧ RadialPath F (fun _ => r) ∧ Crossing.Extension R ∧
      Angular B j H ∧
      (∀ z : Disk q, F.a (((R 1).foot (e.symm 0,z)).1,disk (r • z.val)) =
        B.insert (j.symm (r • z.val),disk 0)) ∧
      (∀ p, N.a p = H (1,F.a (((R 1).foot p).1,disk (r • p.2.val)))) ∧
      ProductPatch B N e j r h ∧ SameTrace F N

end JointTopology.Crossing
