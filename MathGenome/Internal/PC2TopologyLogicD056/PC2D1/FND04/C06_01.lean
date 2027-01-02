import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_01

namespace PC2D1.FND04.Intuitionistic.C06_01
universe u v
variable {P : Type u} {W : Type v} [Preorder W]

theorem interUpward {H U : Set W} (hH : Upward H) (hU : Upward U) :
    Upward (H ∩ U) := by
  intro w v hwv h
  exact ⟨hH hwv h.1, hU hwv h.2⟩

theorem implicationUpward (U V : Set W) : Upward (implication U V) := by
  intro w v hwv h t hvt
  exact h t (le_trans hwv hvt)

theorem adjunction {H U V : Set W} (hH : Upward H) (_hU : Upward U) (_hV : Upward V) :
    H ∩ U ⊆ V ↔ H ⊆ implication U V := by
  constructor
  · intro f w hw v hwv hv
    exact f ⟨hH hwv hw, hv⟩
  · intro f w hw
    exact f hw.1 w le_rfl hw.2

variable [Nonempty W] (V : Valuation P W)

theorem persistent (A : Formula P) : Upward (forcing V A) := by
  induction A with
  | atom p => exact V.upward p
  | bot => exact fun _ _ _ h => h
  | conj _ _ ha hb => exact interUpward ha hb
  | disj _ _ ha hb =>
    intro w v hwv h
    exact Or.imp (ha hwv) (hb hwv) h
  | imp A B _ _ => exact implicationUpward (forcing V A) (forcing V B)

private theorem extend {Γ : Context P} {i : Nat} {A : Formula P} {w : W}
    (ha : w ∈ forcing V A) (hΓ : ∀ h ∈ Γ, w ∈ forcing V h.2) :
    ∀ h ∈ (i,A)::Γ, w ∈ forcing V h.2 := by
  intro h hh
  rcases List.mem_cons.mp hh with rfl | hm
  · exact ha
  · exact hΓ h hm

theorem checksSound {Γ : Context P} {p : Tree P} {A : Formula P}
    (d : Checks Γ p A) :
    ∀ w : W, (∀ h ∈ Γ, w ∈ forcing V h.2) → w ∈ forcing V A := by
  induction d with
  | hyp hm => exact fun _ h => h _ hm
  | pair _ _ hp hq => exact fun w h => ⟨hp w h, hq w h⟩
  | fst _ hp => exact fun w h => (hp w h).1
  | snd _ hp => exact fun w h => (hp w h).2
  | inl _ hp => exact fun w h => Or.inl (hp w h)
  | inr _ hp => exact fun w h => Or.inr (hp w h)
  | split _ _ _ _ _ hd hp hq =>
    intro w h
    rcases hd w h with ha | hb
    · exact hp w (extend V ha h)
    · exact hq w (extend V hb h)
  | lam _ _ hp =>
    intro w h v hwv ha
    exact hp v (extend V ha fun x hx => persistent V x.2 hwv (h x hx))
  | app _ _ hp hq => exact fun w h => hp w h w le_rfl (hq w h)
  | abort _ hp => exact fun w h => False.elim (hp w h)

theorem sound {S : Set (Formula P)} {A : Formula P} (d : Derives S A) :
    LocalConsequence V S A := by
  obtain ⟨Γ, hΓ, _, p, hp⟩ := d
  intro w hw
  exact checksSound V hp w fun x hx => hw x.2 (hΓ x hx)

end PC2D1.FND04.Intuitionistic.C06_01
