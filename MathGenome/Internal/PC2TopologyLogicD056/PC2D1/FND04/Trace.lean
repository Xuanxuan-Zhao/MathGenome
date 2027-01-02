import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Trace
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

namespace PC2D1.FND04.Trace
open FirstOrder PC2D1.FND04.FOL PC2D1.FND04.Sequents
universe u v
variable {L : Language.{u,v}} {G D : Context L}

theorem Below.step {s t : Sign} {A B : Pure L} (h : Below G D s A)
    (e : SignedInstance s A t B) : Below G D t B := by
  obtain ⟨r, F, hr, path⟩ := h
  exact ⟨r, F, hr, SubProof.trans path e⟩

variable [DecidableEq (Pure L)]

theorem Side.add {P : Sign → Pure L → Prop} {s : Sign} {Γ : Context L} {A : Pure L}
    (h : Side P s Γ) (ha : P s A) : Side P s (insert A Γ) := by
  intro B hb
  rcases Finset.mem_insert.mp hb with rfl | hm
  · exact ha
  · exact h B hm

private theorem traceLK {Γ Δ : Context L} (d : LK false Γ Δ)
    (l : Side (Below G D) .neg Γ) (r : Side (Below G D) .pos Δ) :
    throughoutLK (Below G D) d := by
  induction d <;> rw [throughoutLK] <;> refine ⟨⟨l, r⟩, ?_⟩
  case leaf => trivial
  case conjL h p ih =>
    exact ih ((l.add ((l _ h).step (.conjR .root))).add ((l _ h).step (.conjL .root))) r
  case conjR h p q ip iq =>
    exact ⟨ip l (r.add ((r _ h).step (.conjL .root))),
           iq l (r.add ((r _ h).step (.conjR .root)))⟩
  case disjL h p q ip iq =>
    exact ⟨ip (l.add ((l _ h).step (.disjL .root))) r,
           iq (l.add ((l _ h).step (.disjR .root))) r⟩
  case disjR h p ih =>
    exact ih l ((r.add ((r _ h).step (.disjR .root))).add ((r _ h).step (.disjL .root)))
  case impL h p q ip iq =>
    exact ⟨ip l (r.add ((l _ h).step (.impL .root))),
           iq (l.add ((l _ h).step (.impR .root))) r⟩
  case impR h p ih =>
    exact ih (l.add ((r _ h).step (.impL .root))) (r.add ((r _ h).step (.impR .root)))
  case allL h t p ih => exact ih (l.add ((l _ h).step (.all t .root))) r
  case allR h a _ p ih => exact ih l (r.add ((r _ h).step (.all (.var a) .root)))
  case exL h a _ p ih => exact ih (l.add ((l _ h).step (.ex (.var a) .root))) r
  case exR h t p ih => exact ih l (r.add ((r _ h).step (.ex t .root)))
  case cut allowed _ _ _ _ _ => cases allowed

private theorem traceLJ {Γ : Context L} {C : Pure L} (d : LJ false Γ C)
    (l : Side (Below G D) .neg Γ) (r : Below G D .pos C) :
    throughoutLJ (Below G D) d := by
  induction d <;> rw [throughoutLJ] <;> refine ⟨⟨l, r⟩, ?_⟩
  case leaf => trivial
  case conjL h p ih =>
    exact ih ((l.add ((l _ h).step (.conjR .root))).add ((l _ h).step (.conjL .root))) r
  case conjR p q ip iq =>
    exact ⟨ip l (r.step (.conjL .root)), iq l (r.step (.conjR .root))⟩
  case disjL h p q ip iq =>
    exact ⟨ip (l.add ((l _ h).step (.disjL .root))) r,
           iq (l.add ((l _ h).step (.disjR .root))) r⟩
  case disjR₁ p ih => exact ih l (r.step (.disjL .root))
  case disjR₂ p ih => exact ih l (r.step (.disjR .root))
  case impL h p q ip iq =>
    -- The first target comes from the negative implication, the second is retained.
    exact ⟨ip l ((l _ h).step (.impL .root)), iq (l.add ((l _ h).step (.impR .root))) r⟩
  case impR p ih => exact ih (l.add (r.step (.impL .root))) (r.step (.impR .root))
  case allL h t p ih => exact ih (l.add ((l _ h).step (.all t .root))) r
  case allR a _ p ih => exact ih l (r.step (.all (.var a) .root))
  case exL h a _ p ih => exact ih (l.add ((l _ h).step (.ex (.var a) .root))) r
  case exR t p ih => exact ih l (r.step (.ex t .root))
  case cut allowed _ _ _ _ _ => cases allowed

theorem lk {Γ Δ : Context L} (d : LKFree Γ Δ) : throughoutLK (Below Γ Δ) d :=
  traceLK d (fun A h => ⟨.neg, A, h, .root⟩) (fun A h => ⟨.pos, A, h, .root⟩)

theorem lj {Γ : Context L} {C : Pure L} (d : LJFree Γ C) : throughoutLJ (Below Γ {C}) d :=
  traceLJ d (fun A h => ⟨.neg, A, h, .root⟩) ⟨.pos, C, Finset.mem_singleton_self C, .root⟩

end PC2D1.FND04.Trace
