import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace

noncomputable section
namespace JointTopology.Surgery.ModelRadialLift
open HandleData SurgeryData QuadraticData Set
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M E : Closed.{u} d} {a : Framing L k q}
  {b : ℝ} {C : Cobordism L M}

def lowTime : Time := ⟨-1, le_rfl, by norm_num⟩
def highTime : Time := ⟨1, by norm_num, le_rfl⟩

def AtRadius (G : Gluing a b C) (t : Time) (p : Rim k q) (v : ℝ) (w : C.W.X) : Prop :=
  (0 < v ∧ v ≤ b ∧ ∃ z : block k q b, z.val = recover (dirs p,t.val,v) ∧ G.inside z = w) ∨
  ∃ h : v - b ∈ Ico 0 G.width, G.outside (G.collar (p,⟨v-b,h⟩),t) = w

def Lift (G : Gluing a b C) (i : E.X → C.W.X) (t : Time) (m : ℝ → ℝ) : Prop :=
  ∃ (g : E.X ≃ₜ E.X) (H J : unitInterval × E.X → E.X),
    IsAmbientIsotopy E.smooth H ∧ IsAmbientIsotopy E.smooth J ∧
    (∀ x, H (1,x) = g x) ∧ (∀ x, J (1,g x) = x) ∧
    (∀ x z, i x = G.inside z → r z.val = 0 → g x = x) ∧
    (∀ p v, 0 < v → v < b + G.width →
      0 < m v ∧ m v < b + G.width ∧ (∃ x, AtRadius G t p v (i x)) ∧
      ∀ x, AtRadius G t p v (i x) → AtRadius G t p (m v) (i (g x))) ∧
    (∀ x y, i x = G.outside (y,t) → y ∉ range G.collar → g x = x)

def liftEndsType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
    {b : ℝ} {C : Cobordism L M} (G : Gluing a b C), 0 < k → 0 < q →
    ∀ c : ℝ, 0 < c → c < G.width → ∀ m : ℝ → ℝ, ContDiff ℝ ∞ m →
    m 0 = 0 → (∀ v ≥ 0, 0 < deriv m v) → (∀ v ≥ b+c, m v = v) →
    Lift G C.incoming.map lowTime m ∧ Lift G C.outgoing.map highTime m

end JointTopology.Surgery.ModelRadialLift
