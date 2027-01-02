import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuSemantics

namespace PC2D1.FND04.Mu

universe u

def Interface.den := @PC2D1.FND04.Mu.den

variable (M : Modal.Model.{u})

private theorem update_mono (A : Formula) (ρ τ : Env M) (x : Var)
    (h : ∀ z ∈ A.fv.erase x, ρ z ⊆ τ z) {S T : Set M.W} (hst : S ⊆ T) :
    ∀ z ∈ A.fv, update M ρ x S z ⊆ update M τ x T z := by
  intro z hz
  by_cases e : z = x
  · simpa only [update, ite_eq_left e] using hst
  · simpa only [update, ite_eq_right e] using h z (Finset.mem_erase.mpr ⟨e, hz⟩)

/-- At a binder, increasing the parameters shrinks the family of
prefixed sets and enlarges the family of postfixed sets. -/
theorem den_mono (A : Formula) (ρ τ : Env M)
    (h : ∀ x ∈ A.fv, ρ x ⊆ τ x) : den M A ρ ⊆ den M A τ := by
  induction A generalizing ρ τ with
  | atom | negAtom | bot | top => exact Set.Subset.rfl
  | var x => exact h x (by simp [Formula.fv])
  | conj A B ha hb | disj A B ha hb =>
    rw [Formula.fv] at h
    have a := ha ρ τ fun z hz => h z (Finset.mem_union.mpr (.inl hz))
    have b := hb ρ τ fun z hz => h z (Finset.mem_union.mpr (.inr hz))
    first | exact Set.inter_subset_inter a b | exact Set.union_subset_union a b
  | box A ih =>
    exact fun _ hw v hv => ih ρ τ h (hw v hv)
  | dia A ih =>
    rintro w ⟨v, hv, ha⟩
    exact ⟨v, hv, ih ρ τ h ha⟩
  | mu x A ih =>
    rw [den, den]
    apply sInf_le_sInf
    intro S hs
    exact Set.Subset.trans (ih _ _ (update_mono M A ρ τ x h (Set.Subset.refl S))) hs
  | nu x A ih =>
    rw [den, den]
    apply sSup_le_sSup
    intro S hs
    exact Set.Subset.trans hs (ih _ _ (update_mono M A ρ τ x h (Set.Subset.refl S)))

theorem den_local (A : Formula) (ρ τ : Env M)
    (h : ∀ x ∈ A.fv, ρ x = τ x) : den M A ρ = den M A τ :=
  Set.Subset.antisymm (den_mono M A ρ τ fun x hx => (h x hx).le)
    (den_mono M A τ ρ fun x hx => (h x hx).ge)

theorem body_mono (A : Formula) (ρ : Env M) (x : Var) :
    Monotone (fun S => den M A (update M ρ x S)) :=
  fun _ _ h => den_mono M A _ _ (update_mono M A ρ ρ x (fun _ _ => Set.Subset.rfl) h)

def bodyOp (A : Formula) (ρ : Env M) (x : Var) : Set M.W →o Set M.W :=
  ⟨fun S => den M A (update M ρ x S), body_mono M A ρ x⟩

theorem mu_fixed (A : Formula) (ρ : Env M) (x : Var) :
    den M A (update M ρ x (den M (.mu x A) ρ)) = den M (.mu x A) ρ :=
  (bodyOp M A ρ x).map_lfp

theorem nu_fixed (A : Formula) (ρ : Env M) (x : Var) :
    den M A (update M ρ x (den M (.nu x A) ρ)) = den M (.nu x A) ρ :=
  (bodyOp M A ρ x).map_gfp

theorem mu_le (A : Formula) (ρ : Env M) (x : Var) (S : Set M.W)
    (h : den M A (update M ρ x S) ⊆ S) : den M (.mu x A) ρ ⊆ S :=
  (bodyOp M A ρ x).lfp_le h

theorem le_nu (A : Formula) (ρ : Env M) (x : Var) (S : Set M.W)
    (h : S ⊆ den M A (update M ρ x S)) : S ⊆ den M (.nu x A) ρ :=
  (bodyOp M A ρ x).le_gfp h

end PC2D1.FND04.Mu
