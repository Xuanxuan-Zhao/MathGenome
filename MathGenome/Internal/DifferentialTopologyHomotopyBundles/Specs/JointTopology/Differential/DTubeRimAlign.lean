import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.BallTube
open HandleData SurgeryData Set
universe u

def alignRimPiecesType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A M N L : Closed.{u} d}
    {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
    {a : Framing M 1 d} (S : Step D.outgoing E.outgoing a)
    (B : Step D.outgoing C.outgoing a),
    S.glue.old ∘ D.incoming.map = E.incoming.map →
    B.glue.old ∘ D.incoming.map = C.incoming.map →
    let P := S.glue
    let Q := B.glue
    let R := P.rounding
    let T := Q.rounding
    let b := D.outgoing.map ∘ a.a
    ∀ (i : Rim 1 d × Ico (0:ℝ) R.radius → Wall 1 d)
      (j : Rim 1 d × Ico (0:ℝ) T.radius → Wall 1 d),
    openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))) (wallPlots 1 d) i →
    (∀ p, p.2.val = 0 → i p = rim p.1) →
    (∀ p, P.old (b (i p)) = R.chart (p.1,R.change
      ⟨(0,p.2.val),⟨by simpa using R.pos.trans R.small,by
        change |p.2.val| < R.radius
        rw [abs_of_nonneg p.2.property.1]
        exact p.2.property.2⟩,Or.inl le_rfl⟩)) →
    openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))) (wallPlots 1 d) j →
    (∀ p, p.2.val = 0 → j p = rim p.1) →
    (∀ p, Q.old (b (j p)) = T.chart (p.1,T.change
      ⟨(0,p.2.val),⟨by simpa using T.pos.trans T.small,by
        change |p.2.val| < T.radius
        rw [abs_of_nonneg p.2.property.1]
        exact p.2.property.2⟩,Or.inl le_rfl⟩)) →
    ∃ (φ : Wall 1 d ≃ₜ Wall 1 d) (l : D.W.X ≃ₜ D.W.X) (r : Handle 1 d ≃ₜ Handle 1 d),
      (∀ z, matchesAt (wallPlots 1 d) (wallPlots 1 d) φ z) ∧
      (∀ x, matchesAt (charts D.W.smooth) (charts D.W.smooth) l x) ∧
      (∀ y, matchesAt (handlePlots 1 d) (handlePlots 1 d) r y) ∧
      (∀ z, l (b z) = b (φ z)) ∧ (∀ z, r (wall z) = wall (φ z)) ∧
      (∃ U : Set D.W.X, IsOpen U ∧ range D.incoming.map ⊆ U ∧ EqOn l id U) ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ min R.radius T.radius ∧
        (∀ z (p : leftHalf R.radius) (v : leftHalf T.radius),
          p.val ∈ square t → p.val = v.val → l (R.left (z,p)) = T.left (z,v)) ∧
        (∀ z (p : quadrant R.radius) (v : quadrant T.radius),
          p.val ∈ square t → p.val = v.val → r (R.right (z,p)) = T.right (z,v))

end JointTopology.BallTube
