import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace

noncomputable section
namespace JointTopology.Surgery.ModelOrbits
open HandleData SurgeryData QuadraticData Set Topology
open scoped ContDiff
universe u

def R {k q : ℕ} (z : Plane k q) (t : ℝ) : Plane k q :=
  recover ((coords z).1,t,r z)

def lowerProductType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {b : ℝ}
    {C : Cobordism L M} (G : Gluing a b C), 0 < k → 0 < q →
    ∀ {ε : ℝ} (_ : 0 < ε) (_ : ε < 1/2)
      (W : Body.{u} (d+1)) (i : W.X → C.W.X), IsEmbedding i →
    (∀ w, matchesAt (charts W.smooth) (charts C.W.smooth) i w) →
    range i = {x | G.height x ≤ -ε} →
    ∃ j : L.X × unitInterval → W.X, initialProduct L W j ∧
      (∀ x, i (j (x,0)) = C.incoming.map x) ∧
      (∀ x t, G.height (i (j (x,t))) = -1 + (1-ε)*t.val) ∧
      (∀ x z, C.incoming.map x = G.inside z →
        ∃ v, i (j (x,1)) = G.inside v ∧ v.val = R z.val (-ε)) ∧
      ∀ x : complement a, ∃ t : Time, t.val = -ε ∧ i (j (x.val,1)) = G.outside (x,t)

def absorbGraphType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {b : ℝ}
    {C : Cobordism L M} (G : Gluing a b C), 0 < k → 0 < q →
    ∀ {ε : ℝ} (_ : 0 < ε) (_ : ε < 1/2) (h : ℝ → ℝ), ContDiff ℝ ∞ h →
    (∀ s ∈ Icc 0 b, h s ∈ Icc (-ε) 1) → h 0 = ε/4 →
    (∃ c < b, ∀ s ≥ c, h s = -ε) →
    ∀ (W : Body.{u} (d+1)) (i : W.X → C.W.X), IsEmbedding i →
    (∀ w, matchesAt (charts W.smooth) (charts C.W.smooth) i w) →
    (∀ z, G.inside z ∈ range i ↔ f z.val ≤ h (r z.val)) →
    (∀ x t, G.outside (x,t) ∈ range i ↔ t.val ≤ -ε) →
    ∃ e : W.X ≃ₜ C.W.X, (∀ w, matchesAt (charts W.smooth) (charts C.W.smooth) e w) ∧
      (∀ w, G.height (i w) = -1 → e w = i w) ∧
      (∀ w z, i w = G.inside z → f z.val = h (r z.val) →
        ∃ v, e w = G.inside v ∧ v.val = R z.val 1) ∧
      ∀ w x t, i w = G.outside (x,t) → t.val = -ε →
        e w = G.outside (x,⟨1,by norm_num,le_rfl⟩)

end JointTopology.Surgery.ModelOrbits
