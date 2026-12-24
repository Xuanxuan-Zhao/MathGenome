import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPeriodLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CActive
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel
import Batteries.Tactic.OpenPrivate

open Function Set

namespace YeChenExp

open Specs.YeChenExp.CPeriodLift
open private homeomorphOfPair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel

private theorem central_zero_mem {c : ℂ} {Γ : Set ℂ} {N m : ℕ}
    (hN : CentralPrefix c Γ N) (hm : m ≤ N) : 0 ∈ centralPiece c Γ m :=
  mem_connectedComponentIn (hN m hm)

private theorem central_nested_of_prefix {c : ℂ} {Γ : Set ℂ} {N m n : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hN : CentralPrefix c Γ N) (hmn : m ≤ n) (hn : n ≤ N) :
    centralPiece c Γ n ⊆ centralPiece c Γ m :=
  puzzlePiece_nested hΓ hmn ⟨0, central_zero_mem hN hn, central_zero_mem hN (hmn.trans hn)⟩

private theorem orbit_add (c : ℂ) (i j : ℕ) :
    (f c)^[i] (a c j) = a c (i + j) :=
  (iterate_add_apply (f c) i j 0).symm

private theorem iterate_cover_of_step {c : ℂ} {U V W : Set ℂ} {g : ℂ → ℂ} {i : ℕ}
    (hc : c ≠ 0) (hp : D12Complex.BiholomorphicPair U V (f c) g)
    (hq : PlaneHolomorphicCover V W ((f c)^[i])) :
    PlaneHolomorphicCover U W ((f c)^[i + 1]) := by
  obtain ⟨hW, _, ⟨hm, hs, hcov⟩, _⟩ := hq
  let e := homeomorphOfPair hp
  rw [iterate_succ]
  have he : MapsTo (f c) U V := hp.2.2.1
  refine Cover.plane_cover_of_noncritical hW ⟨⟨hp.1.1, ?_⟩, ?_⟩ (hm.comp he) ?_ ?_
  · rw [← iterate_succ]
    exact fun z hz => (iterate_conformal hc _).1.2 z (mem_univ z)
  · rw [← iterate_succ]
    exact fun z hz => (iterate_conformal hc _).2 z (mem_univ z)
  · exact hs.comp e.surjective
  · exact hcov.comp_homeomorph e

theorem leastPeriod_block_cover : leastPeriod_block_cover_type := by
  intro c Γ L d hΓ hd hdL hp hret
  change leastPeriod c Γ L = d at hp
  change a c d ∈ centralPiece c Γ (L + 1 - d) at hret
  let V := centralPiece c Γ
  have hretAvoid := connectedComponentIn_subset _ _ hret
  change (f c)^[L + 1 - d] (a c d) ∉ Γ at hretAvoid
  rw [orbit_add, Nat.sub_add_cancel (show d ≤ L + 1 by omega)] at hretAvoid
  have hprefix : CentralPrefix c Γ (L + 1) := centralPrefix_of_avoids hΓ hretAvoid
  have hpmin := (leastPeriod_spec c Γ L (by omega)
    (fun j hj => hprefix j (by omega))).2.2
  let U (i : ℕ) := puzzlePiece c Γ (L - d + i) (a c (d - i))
  have hdef (i : ℕ) (hi : i ≤ d) : PuzzlePieceDefined c Γ (L - d + i) (a c (d - i)) := by
    change (f c)^[L - d + i] (a c (d - i)) ∉ Γ
    rw [orbit_add, show L - d + i + (d - i) = L by omega]
    exact hprefix L (by omega)
  have htarget : U 0 = V (L - d) := by
    have hmem := central_nested_of_prefix hΓ hprefix
      (show L - d ≤ L + 1 - d by omega) (show L + 1 - d ≤ L + 1 by omega) hret
    rw [show U 0 = puzzlePiece c Γ (L - d) (a c d) by simp [U]]
    exact (connectedComponentIn_eq hmem).symm
  have hlast : U d = V L := by
    change puzzlePiece c Γ (L - d + d) (a c (d - d)) = puzzlePiece c Γ L 0
    rw [Nat.sub_add_cancel hdL, Nat.sub_self]
    rfl
  have homit (i : ℕ) (hi : 0 < i) (hid : i < d) : 0 ∉ U i := by
    intro h0
    have hmark : a c (d - i) ∈ U i := mem_connectedComponentIn (hdef i hid.le)
    have heq : U i = V (L - d + i) := connectedComponentIn_eq h0
    rw [heq] at hmark
    have hperiod : PuzzlePeriod c Γ L (d - i) :=
      ⟨by omega, by omega, by rwa [show L - (d - i) = L - d + i by omega]⟩
    have hle := hpmin (d - i) hperiod
    rw [hp] at hle
    omega
  have hstep (i : ℕ) (hi : i < d) :
      (0 ∉ U i → ∃ g, D12Complex.BiholomorphicPair (U (i + 1)) (U i) (f c) g) ∧
      (0 ∈ U i → U (i + 1) = f c ⁻¹' U i ∧ IsSimplyConnected (U (i + 1)) ∧
        PlaneHolomorphicCover (U (i + 1)) (U i \ {0}) (f c)) := by
    have hstep' := puzzlePiece_step hΓ
      (show PuzzlePieceDefined c Γ ((L - d + i) + 1) (a c (d - (i + 1))) from
        hdef (i + 1) (by omega))
    have he : Specs.YeChenExp.Exp.f c (a c (d - (i + 1))) = a c (d - i) := by
      change f c (a c (d - (i + 1))) = a c (d - i)
      rw [← iterate_one (f c), orbit_add, show 1 + (d - (i + 1)) = d - i by omega]
    simp only [Nat.add_assoc, he] at hstep'
    exact hstep'
  have hcover (i : ℕ) (hi : i + 1 ≤ d) :
      PlaneHolomorphicCover (U (i + 1)) (V (L - d) \ {0}) ((f c)^[i + 1]) := by
    induction i with
    | zero =>
      have h0 : 0 ∈ U 0 := htarget ▸ central_zero_mem hprefix (by omega)
      simpa only [htarget, Nat.zero_add, iterate_one] using ((hstep 0 hd).2 h0).2.2
    | succ i ih =>
      obtain ⟨g, hg⟩ := (hstep (i + 1) (by omega)).1 (homit (i + 1) (by omega) (by omega))
      exact iterate_cover_of_step hΓ.1 hg (ih (by omega))
  have hcov : PlaneHolomorphicCover (V L) (V (L - d) \ {0}) ((f c)^[d]) := by
    simpa only [show d - 1 + 1 = d by omega, hlast] using hcover (d - 1) (by omega)
  have hdom (m : ℕ) (hm : m ≤ L + 1) :=
    puzzlePiece_domain hΓ (z := 0) (show PuzzlePieceDefined c Γ m 0 from hprefix m hm)
  obtain ⟨hU, hUsc, hUpr⟩ := hdom (L - d) (by omega)
  obtain ⟨hD, hDsc, _⟩ := hdom (L + 1 - d) (by omega)
  have hVsc := (hdom L (by omega)).2.1
  refine ⟨hprefix, hVsc, hcov, ?_⟩
  let P := V L ∩ ((f c)^[d]) ⁻¹' (V (L + 1 - d) \ {0})
  have hconn : IsConnected P :=
    punctured_preimage_connected hU.2.1 hUsc hUpr hD.2.1 hDsc (central_zero_mem hprefix (by omega))
      (central_nested_of_prefix hΓ hprefix (by omega) (by omega)) hVsc hcov
  have h0P : 0 ∈ P :=
    ⟨central_zero_mem hprefix (by omega), hret, iterate_ne_zero hΓ.1 hd _⟩
  apply Subset.antisymm
  · refine hconn.isPreconnected.subset_connectedComponentIn h0P ?_
    intro z hz
    have hz' := connectedComponentIn_subset _ _ (show (f c)^[d] z ∈ V (L + 1 - d) from hz.2.1)
    change (f c)^[L + 1 - d] ((f c)^[d] z) ∉ Γ at hz'
    rw [← iterate_add_apply, Nat.sub_add_cancel (show d ≤ L + 1 by omega)] at hz'
    exact hz'
  · have heq : V (L + 1 - d) = puzzlePiece c Γ (L + 1 - d) (a c d) :=
      connectedComponentIn_eq hret
    have hdepth : L + 1 - d + d = L + 1 := by omega
    have hm := puzzlePiece_mapsTo (n := L + 1 - d) (k := d)
      (show PuzzlePieceDefined c Γ (L + 1 - d + d) 0 by rw [hdepth]; exact hprefix _ le_rfl)
    rw [hdepth, ← a, ← heq] at hm
    intro z hz
    exact ⟨central_nested_of_prefix hΓ hprefix (by omega) le_rfl hz,
      hm hz, iterate_ne_zero hΓ.1 hd _⟩

theorem leastPeriod_return_lift : leastPeriod_return_lift_type := by
  intro c Γ n d s k hΓ hn hprefix hpd hps hds hsum hkd hk hlevels
  change leastPeriod c Γ (n - 1) = d at hpd
  change leastPeriod c Γ n = s at hps
  change a c d ∈ centralPiece c Γ (n - d)
  have hspecd := leastPeriod_spec c Γ (n - 1) (by omega)
    (fun j hj => hprefix j (by omega))
  rw [hpd] at hspecd
  have hd : 1 ≤ d := by
    rcases hspecd.1 with h | h
    · omega
    · exact h.1
  have hperiodD : PuzzlePeriod c Γ (n - 1) d := hspecd.1.resolve_left (by omega)
  have hspecs := (leastPeriod_spec c Γ n (by omega) hprefix).1
  rw [hps] at hspecs
  have hperiodS : PuzzlePeriod c Γ n s := hspecs.resolve_left (by omega)
  have hlift (r : ℕ) (hr : r < k) : a c ((k - r) * d) ∈ centralPiece c Γ (n - (k - r) * d) := by
    induction r with
    | zero =>
      rw [Nat.sub_zero, ← hkd]
      exact hperiodS.2.2
    | succ r ih =>
      let j := k - (r + 1)
      have hj : 1 ≤ j := by dsimp [j]; omega
      have hjk : j < k := by dsimp [j]; omega
      have hindex : k - r = j + 1 := by dsimp [j]; omega
      have hmul : (j + 1) * d ≤ s := hkd ▸ Nat.mul_le_mul_right d (by omega : j + 1 ≤ k)
      rw [Nat.succ_mul] at hmul
      let L := n - 1 - j * d
      have hL : d ≤ L := by dsimp [L]; omega
      have hret : a c d ∈ centralPiece c Γ (L + 1 - d) := by
        apply central_nested_of_prefix hΓ hprefix _ _ hperiodD.2.2
        · dsimp [L]
          have := Nat.le_mul_of_pos_left d (show 0 < j from hj)
          omega
        · omega
      have heq := (leastPeriod_block_cover hΓ hd hL (hlevels j hj hjk) hret).2.2.2
      change centralPiece c Γ L ∩ ((f c)^[d]) ⁻¹' (centralPiece c Γ (L + 1 - d) \ {0}) =
        centralPiece c Γ (L + 1) at heq
      have hjmem : a c (j * d) ∈ centralPiece c Γ L :=
        PuzzlePeriod.orbit_mul_mem hΓ hperiodD hj (by omega)
      have hnext := ih (by omega)
      rw [hindex, Nat.succ_mul, Nat.add_comm (j * d) d] at hnext
      have hmem : (f c)^[d] (a c (j * d)) ∈ centralPiece c Γ (L + 1 - d) := by
        rw [orbit_add, show L + 1 - d = n - (d + j * d) by dsimp [L]; omega]
        exact hnext
      change a c (j * d) ∈ centralPiece c Γ (n - j * d)
      rw [show n - j * d = L + 1 by dsimp [L]; omega, ← heq]
      exact ⟨hjmem, hmem, iterate_ne_zero hΓ.1 hd _⟩
  simpa only [show k - (k - 1) = 1 by omega, Nat.one_mul] using hlift (k - 1) (by omega)

end YeChenExp
