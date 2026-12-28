import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_1

noncomputable section
namespace JointTopology.AttachTransport
open HandleData SurgeryData RimData Set
open scoped ContDiff
universe u
variable {d k q : ℕ} {L : Closed.{u} d}

def Isotopy (a : unitInterval → Framing L k q) : Prop :=
  Family L (r := 1) (fun t => (a t).a)

def extendType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} (a : unitInterval → Framing L k q),
    Isotopy a → ∀ U : Set L.X, IsOpen U → (∀ t p, (a t).a p ∈ U) →
    ∃ (H : unitInterval × L.X → L.X) (K : Set L.X),
      IsAmbientIsotopy L.smooth H ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ t x, x ∉ K → H (t,x) = x) ∧ ∀ t p, H (t,(a 0).a p) = (a t).a p

/-- A diffeomorphism of the handle with its attaching and free faces marked. -/
structure Change (k q : ℕ) where
  block : Handle k q ≃ₜ Handle k q
  foot : Wall k q ≃ₜ Wall k q
  blockSmooth : ∀ p, matchesAt (handlePlots k q) (handlePlots k q) block p
  footSmooth : ∀ p, matchesAt (wallPlots k q) (wallPlots k q) foot p
  onWall : ∀ p, block (wall p) = wall (foot p)
  onFree : ∀ p, block p ∈ freeFace k q ↔ p ∈ freeFace k q

/-- The comparison uses transported smoothing data. Both maps on the
summands commute with the comparison even in the rounded zone. -/
def transportType : Prop :=
  ∀ {d k q : ℕ} {A L M : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
    (c : Collared C) (a b : Framing L k q) (S : Step C.outgoing D.outgoing a),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ H, IsAmbientIsotopy L.smooth H → ∀ R : Change k q,
    (∀ p, H (1,a.a p) = b.a (R.foot p)) →
    ∃ (F : C.W.X → C.W.X) (χ : ℝ → unitInterval) (r δ : ℝ)
      (N : Closed.{u} d) (E : Cobordism A N) (T : Step C.outgoing E.outgoing b)
      (G : D.W.X → E.W.X) (g : M.X → N.X),
      IsDiffeomorphism C.W.smooth C.W.smooth F ∧
      ContDiff ℝ ∞ (fun s => (χ s).val) ∧ 0 < δ ∧ δ < r ∧ r < c.right.width ∧
      (∀ s ≤ δ, χ s = 1) ∧ (∀ s ≥ r, χ s = 0) ∧
      (∀ x s, F (c.right.j (x,s)) = c.right.j (H (χ s.val,x),s)) ∧
      (∀ x, x ∉ range c.right.j → F x = x) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x s, s.val < ε → F (c.left.j (x,s)) = c.left.j (x,s)) ∧
      T.glue.old ∘ C.incoming.map = E.incoming.map ∧
      IsDiffeomorphism D.W.smooth E.W.smooth G ∧ IsDiffeomorphism M.smooth N.smooth g ∧
      G ∘ D.outgoing.map = E.outgoing.map ∘ g ∧
      G ∘ S.glue.old = T.glue.old ∘ F ∧ G ∘ S.glue.block = T.glue.block ∘ R.block

/-- Radial diffeomorphism onto a concentric subdisk, written using
the squared radius. The radial eigenvalue is positive up to the rim. -/
def Radial (f : ℝ → ℝ) : Prop :=
  (∃ U, IsOpen U ∧ Icc (0:ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ f U) ∧
  f 1 ≤ 1 ∧ ∀ s ∈ Icc (0:ℝ) 1, 0 < f s ∧ 0 < f s + 2*s*deriv f s

def RadialPath (a : Framing L k q) (f : ℝ → ℝ) : Prop :=
  ∃ b : unitInterval → Framing L k q, Isotopy b ∧ b 0 = a ∧
    ∀ t p, ∃ y : Disk q, y.val = (1-t.val+t.val*f (‖p.2.val‖^2)) • p.2.val ∧
      (b t).a p = a.a (p.1,y)

def radialType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} (a : Framing L k q) (f : ℝ → ℝ),
    Radial f → RadialPath a f

def shrinkType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} (a : Framing L k q) (c : ℝ),
    0 < c → c ≤ 1 → RadialPath a (fun _ => c)

def traceType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {C : Cobordism L M}
    (a : unitInterval → Framing L k q), Isotopy a → ∀ T : Trace (a 0) C,
    ∀ (b : Framing L k q) (R : Change k q), (∀ p, (a 1).a p = b.a (R.foot p)) →
    ∃ (N : Closed.{u} d) (D : Cobordism L N) (S : Trace b D)
      (G : C.W.X → D.W.X) (g : M.X → N.X),
      IsDiffeomorphism C.W.smooth D.W.smooth G ∧ IsDiffeomorphism M.smooth N.smooth g ∧
      G ∘ C.outgoing.map = D.outgoing.map ∘ g ∧
      G ∘ T.step.glue.block = S.step.glue.block ∘ R.block ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : unitInterval), s.val < ε →
        G (T.step.glue.old (T.parametrization (x,s))) =
          S.step.glue.old (S.parametrization (x,s))

end JointTopology.AttachTransport
