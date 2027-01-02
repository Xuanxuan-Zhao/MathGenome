import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.InverseFixed
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BisimPullback

namespace PC2D1.FND04.Mu
universe u v

theorem den_preimage : Expected.den_preimage.{u,v} := by
  intro M N π preserve lift atoms A ρ σ free
  induction A generalizing ρ σ with
  | atom p => exact atoms p
  | negAtom p => rw [den, den, atoms]; rfl
  | bot | top => rfl
  | var x => exact free x (by simp [Formula.fv])
  | conj A B ha hb | disj A B ha hb =>
    rw [Formula.fv] at free
    have hA := ha ρ σ fun z hz => free z (Finset.mem_union.mpr (.inl hz))
    have hB := hb ρ σ fun z hz => free z (Finset.mem_union.mpr (.inr hz))
    rw [den, den, hA, hB]
    rfl
  | box A ih =>
    rw [den, den, ih ρ σ free]
    apply Set.ext
    intro a
    constructor
    · intro h y hy
      obtain ⟨b, hb, rfl⟩ := lift a y hy
      exact h b hb
    · exact fun h b hb => h (π b) (preserve a b hb)
  | dia A ih =>
    rw [den, den, ih ρ σ free]
    apply Set.ext
    intro a
    constructor
    · rintro ⟨b, hb, h⟩
      exact ⟨π b, preserve a b hb, h⟩
    · rintro ⟨y, hy, h⟩
      obtain ⟨b, hb, rfl⟩ := lift a y hy
      exact ⟨b, hb, h⟩
  | mu x A ih | nu x A ih =>
    have comm : ∀ S, π ⁻¹' (bodyOp N A σ x S) = bodyOp M A ρ x (π ⁻¹' S) := by
      intro S
      symm
      apply ih (update M ρ x (π ⁻¹' S)) (update N σ x S)
      intro z hz
      by_cases e : z = x
      · simp [update, e]
      · simp only [update, if_neg e]
        exact free z (Finset.mem_erase.mpr ⟨e, hz⟩)
    first
    | exact (preimage_lfp π (bodyOp N A σ x) (bodyOp M A ρ x) comm).symm
    | exact (preimage_gfp π (bodyOp N A σ x) (bodyOp M A ρ x) comm).symm

open BisimPullback in
theorem closed_bisim : Expected.closed_bisim.{u,v} := by
  intro M N Z bis a b hab A closed ρ σ
  have ne : ∃ x y, Z x y := ⟨a,b,hab⟩
  have h : Modal.Model.Bisimulation (Set.univ ∩ Set.univ) M N Z := by
    simpa using bis
  let P := pairModel Set.univ Set.univ M N Z ne
  let w : P.W := ⟨(a,b), hab⟩
  let τ : Env P := fun _ => ∅
  have L := den_preimage P M (fun z => z.val.1)
    (leftPreserves _ _ M N Z ne h) (leftLifts _ _ M N Z ne h)
    (fun p => leftVal _ _ M N Z ne h p (Set.mem_univ p))
    A τ ρ (by simp [show A.fv = ∅ from closed])
  have R := den_preimage P N (fun z => z.val.2)
    (rightPreserves _ _ M N Z ne h) (rightLifts _ _ M N Z ne h)
    (fun p => rightVal _ _ M N Z ne h p (Set.mem_univ p))
    A τ σ (by simp [show A.fv = ∅ from closed])
  exact Set.ext_iff.mp (L.symm.trans R) w

end PC2D1.FND04.Mu
