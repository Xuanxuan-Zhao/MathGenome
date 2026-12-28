import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAttachTransport

noncomputable section
namespace JointTopology.QuadraticTransport
open HandleData SurgeryData QuadraticData AttachTransport Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d}

/-- In the outgoing version exchange the two factors and negate height.
In either order the first coordinate stays nonzero. -/
def Travels (b : ℝ) (z w : Plane k q) : Prop :=
  -1 ≤ f z ∧ f z ≤ 1 ∧ ∃ γ : ℝ → Plane k q, γ (f z) = z ∧ γ (-1) = w ∧
    ∀ t ∈ Icc (-1) (f z), γ t ∈ block k q b ∧ f (γ t) = t ∧
      r (γ t) = r z ∧ (coords (γ t)).1 = (coords z).1 ∧
      0 < ‖(γ t).1‖ ∧ HasDerivAt γ
        ((2 * (‖(γ t).1‖^2 + ‖(γ t).2‖^2))⁻¹ • (-(γ t).1, (γ t).2)) t

/-- The sphere radius squared is A+B*s and the disk scale is D,
where s is the squared radius in the unit parameter disk. -/
def FaceMatch {X : Type u} (a : Framing L k q) (b A B D : ℝ)
    (endPoint : L.X → X) (placed : Plane k q → X → Prop) : Prop :=
  ∃ g : ℝ → ℝ, Radial g ∧
    (∀ s ∈ Icc (0:ℝ) 1, let v := (radius (-1) b * g s)^2 * s;
                          v * (1 + v) = D^2 * s * (A + B*s)) ∧
    ∃ h : unitInterval → Framing L k q, Isotopy h ∧ h 0 = a ∧
      ∀ p : Wall k q, ∃ y : Disk q, y.val = g (‖p.2.val‖^2) • p.2.val ∧
        (h 1).a p = a.a (p.1,y) ∧
        placed (bottom b (p.1,y)) (endPoint ((h 1).a p)) ∧
        Travels b (Real.sqrt (A+B*‖p.2.val‖^2) • p.1.val, D • p.2.val)
          (bottom b (p.1,y))

def exchanged {a : Framing L k q} (R : Replacement a M) : Framing M q k :=
  ⟨by rw [Nat.add_comm]; exact a.dim, R.insert, R.inserted, R.insertSmooth⟩

def transportType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C : Cobordism L M}
    {b : ℝ} (G : Gluing a b C) (ε δ : ℝ), 0 < δ → δ^2 < ε → ε < 1 →
    δ^2 * (ε + δ^2) < b →
    FaceMatch a b ε (δ^2) δ C.incoming.map (fun z x => ∃ w, w.val = z ∧ G.inside w = x) ∧
    FaceMatch (exchanged G.replacement) b (δ^2) 0 (Real.sqrt (ε + δ^2))
      C.outgoing.map (fun z x => ∃ w, w.val = z.swap ∧ G.inside w = x) ∧
    ∀ x : complement a, (∀ t : Time, G.height (G.outside (x,t)) = t.val) ∧
      G.outside (x,⟨-1,le_rfl,by norm_num⟩) = C.incoming.map x.val ∧
      G.outside (x,⟨1,by norm_num,le_rfl⟩) = C.outgoing.map (G.replacement.keep x)

end JointTopology.QuadraticTransport
