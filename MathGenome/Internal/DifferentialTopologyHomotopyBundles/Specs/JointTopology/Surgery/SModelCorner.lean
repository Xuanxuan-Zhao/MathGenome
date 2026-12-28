import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SModelRadii

noncomputable section
namespace JointTopology.Surgery.ModelCorner
open HandleData SurgeryData QuadraticData SmoothHandle
universe u

def Projects {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
    {b : ℝ} {C : Cobordism L M} (G : QuadraticData.Gluing a b C)
    (ε : ℝ) {ρ s : ℝ} (B : Profile ρ s) (y : C.W.X) (m : M.X) : Prop :=
  (∃ v v' : block k q b, y = G.inside v ∧ C.outgoing.map m = G.inside v' ∧
    v'.val = recover ((coords v.val).1,1,r v.val) ∧
    let n := HandleBlock.normals ε v.val
    n.1 + n.2 = B.φ (n.1 - n.2)) ∨
  ∃ (x : complement a) (t : Time), t.val = -ε ∧ y = G.outside (x,t) ∧
    C.outgoing.map m = G.outside (x,⟨1,by norm_num,le_rfl⟩)

def markedCornerType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
    {b : ℝ} {C : Cobordism L M} (G : QuadraticData.Gluing a b C), 0 < k → 0 < q →
    ∀ z : block k q b, z.val = 0 →
    ∀ P : HandleBlock.LocalModel C.W.smooth G.height (G.inside z) k q,
    (∀ w ∈ P.e.target, ∃ v, v.val = w ∧ G.inside v = P.e.symm w) →
    ∀ {ε : ℝ}, Input P ε (1/2) → 4*ε^2 < b →
    ∀ K₀ : Cut P ε, K₀.s < 1/2-ε → ModelRadii.Balanced K₀.graph →
    ∃ (K : Cut P ε) (D : Stages P ε K) (H : Attached P ε D)
      (j : L.X × unitInterval → D.A.body.X) (g : M.X ≃ₜ M.X) (J : unitInterval × M.X → M.X),
      initialProduct L D.A.body j ∧ IsAmbientIsotopy M.smooth J ∧
      (∀ y, J (1,g y) = y) ∧ (∀ p, j (a.a p,1) = H.foot p) ∧
      (∀ x, D.W.i (H.step.old (j (x,0))) = C.incoming.map x) ∧
      (∀ x : complement a, Projects G ε K.graph (D.W.i (H.step.old (j (x.val,1))))
        (g (G.replacement.keep x))) ∧
      ∀ p : Wall q k, Projects G ε K.graph (D.W.i (H.step.block (free p)))
        (g (G.replacement.insert p))
end JointTopology.Surgery.ModelCorner
