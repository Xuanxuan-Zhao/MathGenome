import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoWandering
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicFatou

open Function Set

namespace YeChenExp

/-- A nonzero exponential map with all periodic points repelling has Julia set
equal to the entire plane. -/
theorem julia_eq_univ_of_all_periodic_repelling (c : ℂ) (hc : c ≠ 0)
    (hrep : ∀ (n : ℕ) (p : ℂ), PeriodicPoint c n p → Repelling c n p) :
    J c = univ := by
  refine eq_univ_of_forall fun z => ?_
  change z ∉ Fatou c
  intro hz
  have hforward : MapsTo (f c) (Fatou c) (Fatou c) :=
    fun x hx => (Set.ext_iff.mp (preimage_fatou c hc) x).mpr hx
  let U (j : ℕ) := fatouComponent c ((f c)^[j] z)
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ U i = U j := by
    obtain ⟨i, j, heq, hne⟩ := not_injective_iff.mp (no_wandering c z hc hz)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  let x := (f c)^[i] z
  let g := (f c)^[j - i]
  have hx : x ∈ Fatou c := hforward.iterate i hz
  have hg : MapsTo g (Fatou c) (Fatou c) := hforward.iterate (j - i)
  have hgx : g x = (f c)^[j] z := by
    dsimp [g, x]
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le]
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun y =>
    (hasDerivAt_iterate c (j - i) y).continuousAt
  have hreturn : MapsTo g (U i) (U j) := by
    intro y hy
    have hmem := hcont.continuousOn.mapsTo_connectedComponentIn hx hy
    have himage : g '' Fatou c ⊆ Fatou c := hg.image_subset
    have htarget := connectedComponentIn_mono (g x) himage hmem
    simpa only [U, fatouComponent, hgx] using htarget
  rw [← heq] at hreturn
  exact no_periodic_fatou_component c hc hrep x hx (j - i) (Nat.sub_pos_of_lt hij) hreturn

end YeChenExp
