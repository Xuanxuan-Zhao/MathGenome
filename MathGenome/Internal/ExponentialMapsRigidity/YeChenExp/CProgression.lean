import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CProgression
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPeriods
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergyDef
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Asymptotics.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter
open scoped ENNReal Topology

open Classical

namespace YeChenExp

open Specs.YeChenExp.CProgression
open Specs.YeChenExp.CSpacing (greenReturnTime)
open Specs.YeChenExp.CShiftData
open Specs.YeChenExp.CEnergyDef
open Specs.YeChenExp.CPuzzleDef
open Specs.YeChenExp.CHeightDef
open Specs.YeChenExp.Geometry
open Specs.YeChenExp.Exp (f a)
open Specs.YeChenExp.Base (unitDisk)

private theorem central_subset {c : ℂ} {Γ : Set ℂ} {k n N : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hp : CentralPrefix c Γ N) (hkn : k ≤ n)
    (hn : n ≤ N) : centralPiece c Γ n ⊆ centralPiece c Γ k :=
  puzzlePiece_nested hΓ hkn
    ⟨0, mem_connectedComponentIn (hp n hn), mem_connectedComponentIn (hp k (hkn.trans hn))⟩

private theorem puzzle_riemann {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}
    (hΓ : PuzzleBoundary c Γ) (hz : PuzzlePieceDefined c Γ n z) :
    IsRiemannComponent (puzzlePiece c Γ n z) z := by
  obtain ⟨ho, hs, hne⟩ := puzzlePiece_domain hΓ hz
  exact isRiemannComponent_of_domain ho.2.1 hs hne (mem_connectedComponentIn hz)

private theorem puzzle_component_eq {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}
    (hΓ : PuzzleBoundary c Γ) (hz : PuzzlePieceDefined c Γ n z) :
    connectedComponentIn (puzzlePiece c Γ n z) z = puzzlePiece c Γ n z := by
  have hs := (puzzlePiece_domain hΓ hz).2.1
  exact (connectedComponentIn_subset _ _).antisymm
    (hs.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn hz) subset_rfl)

private theorem maxHeight_le_sigma {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hdef : PuzzlePieceDefined c Γ (s.m + s.hi) 0) :
    intervalMaxHeight c Γ s.x s.q s.m s.lo s.hi ≤ shiftSigma c Γ s := by
  have hp := centralPrefix_of_avoids hs.1 hdef
  have ha : PuzzlePieceDefined c Γ (s.m + s.lo) 0 := hp _ (by have := hs.2.2.2.1; omega)
  have hR := conformalRadius_comp_le (f := id) (puzzle_riemann hs.1 hdef)
    (puzzle_riemann hs.1 ha)
  rw [show id (0 : ℂ) = 0 by rfl, puzzle_component_eq hs.1 hdef,
    puzzle_component_eq hs.1 ha] at hR
  have hm := hR ⟨(puzzle_riemann hs.1 hdef).1, fun _ _ => differentiableAt_id⟩
    (central_subset hs.1 hp (by have := hs.2.2.2.1; omega) le_rfl)
  change ‖deriv id (0 : ℂ)‖ * centralRadius c Γ (s.m+s.hi) ≤
    centralRadius c Γ (s.m+s.lo) at hm
  rw [deriv_id, norm_one, one_mul] at hm
  have hpos := conformalRadius_pos (puzzle_riemann hs.1 hdef)
  have hpos' := conformalRadius_pos (puzzle_riemann hs.1 ha)
  show _ ≤ _ + _
  apply le_add_of_nonneg_right
  exact le_min (Real.log_nonneg ((le_div_iff₀ hpos).2 (by rw [one_mul]; exact hm)))
    (div_nonneg hpos'.le hs.2.2.2.2.2.1.le)

private theorem positive_green_mem {U : Set ℂ} {z : ℂ}
    (h : 0 < (green U 0 z).toReal) : z ∈ U := by
  by_contra hn
  unfold YeChenExp.green Specs.YeChenExp.Geometry.green at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i hm
        exact hn (connectedComponentIn_subset U 0 hm.2)
      · simp at h

private theorem positive_return {c : ℂ} {Γ : Set ℂ} {n T : ℕ} {ε : ℝ}
    (h : greenReturnTime c Γ n ε = (T : ℕ∞)) : 0 < T := by
  have hle : (1 : ℕ∞) ≤ greenReturnTime c Γ n ε :=
    le_iInf (fun t => by exact_mod_cast t.property.1)
  rw [h] at hle
  exact_mod_cast hle

private theorem constant_period {c : ℂ} {Γ : Set ℂ} {L H T : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hp : CentralPrefix c Γ H) (hLH : L ≤ H)
    (hL : 2 * T < L) (hT : 0 < T) (hret : a c T ∈ centralPiece c Γ H) :
    let d := leastPeriod c Γ L
    0 < d ∧ d ∣ T ∧ ∀ n, L ≤ n → n ≤ H → leastPeriod c Γ n = d := by
  have hperiod (n : ℕ) (hn : L ≤ n) (hnH : n ≤ H) : PuzzlePeriod c Γ n T :=
    ⟨hT, by omega, central_subset hΓ hp (by omega) le_rfl hret⟩
  have hspec (n : ℕ) (hn : L ≤ n) (hnH : n ≤ H) :=
    leastPeriod_spec c Γ n (by omega) (fun k hk => hp k (by omega))
  have hbound (n : ℕ) (hn : L ≤ n) (hnH : n ≤ H) : leastPeriod c Γ n ≤ T :=
    (hspec n hn hnH).2.2 T (hperiod n hn hnH)
  have hpos : 0 < leastPeriod c Γ L := by
    rcases (hspec L le_rfl hLH).1 with h | h
    · omega
    · exact h.1
  refine ⟨hpos, leastPeriod_dvd hΓ (by omega) (fun k hk => hp k (by omega))
    (hperiod L le_rfl hLH) (by change T + leastPeriod c Γ L ≤ L + 1; have := hbound L le_rfl hLH; omega), ?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hnH
    by_cases he : L = n
    · rw [← he]
    have hprev := ih (n - 1) (by omega) (by omega) (by omega)
    have hmono := (leastPeriods_nested hΓ (show 1 ≤ n by omega)
      (fun k hk => hp k (by omega))).1 (n - 1) (by omega) (by omega)
    rw [← hprev]
    refine hmono.antisymm' (le_of_not_gt (fun hlt => ?_))
    have hj := leastPeriod_jump hΓ (show 2 ≤ n by omega)
      (fun k hk => hp k (by omega)) hlt
    change n < leastPeriod c Γ (n - 1) + leastPeriod c Γ n at hj
    have := hbound n hn hnH
    have := hbound (n - 1) (by omega) (by omega)
    omega

private theorem enumerate_progression (B : Finset ℕ) (hB : B.Nonempty) (d : ℕ)
    (hgap : ∀ x ∈ B, ∀ y ∈ B, x < y → (∀ z ∈ B, ¬ (x < z ∧ z < y)) → y - x = d) :
    ∃ t₀ N : ℕ, (∀ i ≤ N, t₀ + i * d ∈ B) ∧
      ∀ t ∈ B, ∃ i ≤ N, t₀ + i * d = t := by
  let N := B.card - 1
  have hcard : B.card = N + 1 := by have := Finset.card_pos.mpr hB; omega
  let e := B.orderEmbOfFin hcard
  have hmem (i : Fin (N+1)) : e i ∈ B := Finset.orderEmbOfFin_mem _ _ _
  have hrange (t : ℕ) (ht : t ∈ B) : ∃ i, e i = t := by
    change t ∈ Set.range e
    rwa [Finset.range_orderEmbOfFin]
  let t₀ := e ⟨0, by omega⟩
  have hstep (i : ℕ) (hi : i + 1 ≤ N) :
      e ⟨i + 1, by omega⟩ = e ⟨i, by omega⟩ + d := by
    have hlt : e ⟨i, by omega⟩ < e ⟨i+1, by omega⟩ := e.strictMono (by exact Nat.lt_succ_self i)
    have h := hgap _ (hmem ⟨i, by omega⟩) _ (hmem ⟨i+1, by omega⟩) hlt
      (fun z hz hbet => by
        obtain ⟨j, rfl⟩ := hrange z hz
        have h₁ : i < j.val := e.lt_iff_lt.mp hbet.1
        have h₂ : j.val < i+1 := e.lt_iff_lt.mp hbet.2
        omega)
    omega
  have he (i : ℕ) (hi : i ≤ N) : e ⟨i, by omega⟩ = t₀ + i*d := by
    induction i with
    | zero => simp [t₀]
    | succ i ih => rw [hstep i hi, ih (by omega), Nat.succ_mul, Nat.add_assoc]
  refine ⟨t₀, N, fun i hi => he i hi ▸ hmem ⟨i, by omega⟩, ?_⟩
  intro t ht
  obtain ⟨i, rfl⟩ := hrange t ht
  exact ⟨i.val, by omega, (he i.val (by omega)).symm⟩


private theorem intervalMaxHeight_mono {c x : ℂ} {Γ : Set ℂ} {q m lo hi b e : ℕ}
    (hb : lo ≤ b) (hbe : b ≤ e) (he : e ≤ hi) :
    intervalMaxHeight c Γ x q m b e ≤ intervalMaxHeight c Γ x q m lo hi := by
  obtain ⟨t, ht, htmax⟩ := (intervalMaxHeight_spec c Γ x q m b e hbe).1
  rw [htmax]
  apply (intervalMaxHeight_spec c Γ x q m lo hi (by omega)).2
  rw [Finset.mem_Icc] at ht ⊢
  omega

private theorem intervalEnergy_split {c x : ℂ} {Γ : Set ℂ} {q m lo hi k : ℕ}
    (hk : lo ≤ k) (hpos : 0 < k) :
    intervalEnergy c Γ x q m lo hi =
      intervalEnergy c Γ x q m lo (min hi (k - 1)) +
        intervalEnergy c Γ x q m k hi := by
  have he : Finset.Icc lo (min hi (k-1)) ∪ Finset.Icc k hi = Finset.Icc lo hi := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Icc lo (min hi (k-1))) (Finset.Icc k hi) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc]
    intro t h₁ h₂
    omega
  unfold YeChenExp.intervalEnergy Specs.YeChenExp.CEnergyDef.intervalEnergy
  rw [← Finset.sum_union hd, he]

private theorem discarded_energy {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {T : ℕ}
    {B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hblock : ∀ b e, s.lo ≤ b → b ≤ e → e ≤ s.hi → e+1-b ≤ T →
      intervalEnergy c Γ s.x s.q s.m b e ≤ B) :
    intervalEnergy c Γ s.x s.q s.m s.lo (min s.hi (s.lo + 2*T - 1)) ≤ B + B := by
  have hbound (b f : ℕ) (hb : s.lo ≤ b) (hf : f ≤ s.hi) (hlen : f+1-b ≤ T) :
      intervalEnergy c Γ s.x s.q s.m b f ≤ B := by
    by_cases hbf : b ≤ f
    · exact hblock b f hb hbf hf hlen
    · unfold YeChenExp.intervalEnergy Specs.YeChenExp.CEnergyDef.intervalEnergy
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact hB
  rw [intervalEnergy_split (k := s.lo+T) (by omega) (by omega)]
  apply add_le_add
  · apply hbound <;> omega
  · apply hbound <;> omega

private theorem energy_on_active {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {b : ℕ}
    (hhi : s.hi ≤ s.q) :
    let A := (Finset.Icc b s.hi).filter (fun t => PuzzleActive c Γ s.x s.q s.m t)
    intervalEnergy c Γ s.x s.q s.m b s.hi =
      ∑ t ∈ A, (lagHeight c Γ s.x s.q s.m t).toReal ^ 2 := by
  classical
  dsimp only
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro t ht hnot
  have hq : t ≤ s.q := (Finset.mem_Icc.mp ht).2.trans hhi
  have h0 : 0 ∉ lagPiece c Γ s.x s.q s.m t := fun h =>
    hnot (Finset.mem_filter.mpr ⟨ht, hq, h⟩)
  rw [lagHeight_of_zero_not_mem _ _ _ _ _ _ h0]
  simp

open private lagPoint_step from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
open private homeomorphOfPair noncritical_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel
open private rotation_pair pair_comp pair_symm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem cover_consecutive {c x : ℂ} {Γ : Set ℂ} {q m i j : ℕ}
    (hΓ : PuzzleBoundary c Γ) (ha : PuzzleAdmissible c Γ x q m) (hi : i < j)
    (hq : j ≤ q) (h0 : 0 ∈ lagPiece c Γ x q m i)
    (hn : ∀ k, i < k → k < j → 0 ∉ lagPiece c Γ x q m k) :
    PlaneHolomorphicCover (lagPiece c Γ x q m j) (lagPiece c Γ x q m i \ {0})
      ((f c)^[j-i]) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j = i + 1
    · subst j
      have hz : PuzzlePieceDefined c Γ (m + i + 1) (lagPoint c x q (i + 1)) := by
        simpa only [Nat.add_assoc] using ha (i+1) hq
      have hp := puzzlePiece_step hΓ hz
      dsimp only at hp
      rw [show Specs.YeChenExp.Exp.f c (lagPoint c x q (i+1)) = lagPoint c x q i
        from lagPoint_step c x (by omega)] at hp
      have hh := (hp.2 h0).2.2
      rw [Nat.add_assoc] at hh
      rw [Nat.add_sub_cancel_left, iterate_one]
      exact hh
    · let k := j-1
      have hkj : k + 1 = j := by dsimp [k]; omega
      have hik : i < k := by dsimp [k]; omega
      have hkq : k < q := by dsimp [k]; omega
      have hz : PuzzlePieceDefined c Γ (m+k+1) (lagPoint c x q (k+1)) := by
        simpa only [Nat.add_assoc, hkj] using ha j hq
      have hp := puzzlePiece_step hΓ hz
      dsimp only at hp
      rw [show Specs.YeChenExp.Exp.f c (lagPoint c x q (k+1)) = lagPoint c x q k
        from lagPoint_step c x hkq] at hp
      obtain ⟨g, hg⟩ := hp.1 (hn k hik (by omega))
      have hg' : D12Complex.BiholomorphicPair (lagPiece c Γ x q m j)
          (lagPiece c Γ x q m k) (f c) g := by
        rw [Nat.add_assoc, hkj] at hg
        exact hg
      have hc := ih k (by omega) hik hkq.le (fun t ht htk => hn t ht (by omega))
      obtain ⟨hm, hsurj, hcov⟩ := hc.2.2.1
      let e := homeomorphOfPair hg'
      have heq : j-i = (k-i)+1 := by omega
      rw [heq, iterate_succ]
      exact Cover.plane_cover_of_noncritical hc.1
        ⟨⟨hg'.1.1, fun z _ => (iterate_succ (f c) (k-i) ▸ (hasDerivAt_iterate c ((k-i)+1) z).differentiableAt)⟩,
          fun z _ => iterate_succ (f c) (k-i) ▸
            (iterate_conformal hΓ.1 ((k-i)+1)).2 z (mem_univ _)⟩
        (hm.comp hg'.2.2.1) (hsurj.comp e.surjective) (hcov.comp_homeomorph e)

private theorem iterate_between_marks (c x : ℂ) {q i j : ℕ} (hij : i ≤ j) (hjq : j ≤ q) :
    (f c)^[j-i] (lagPoint c x q j) = lagPoint c x q i := by
  change (f c)^[j-i] ((f c)^[q-j] x) = (f c)^[q-i] x
  rw [← iterate_add_apply, show j-i+(q-j) = q-i by omega]

private theorem shiftLag_step (g : ShiftProgression) (i : ℕ) :
    shiftLag g (i+1) = shiftLag g i + g.d := by
  change g.t₀ + (i+1)*g.d = g.t₀ + i*g.d + g.d
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private theorem consecutive_pieces {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression}
    (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) (i : ℕ) (hi : i < g.N) :
    IsSimplyConnected (shiftPiece c Γ s g (i+1)) ∧
      PlaneHolomorphicCover (shiftPiece c Γ s g (i+1)) (shiftPiece c Γ s g i \ {0})
        ((f c)^[g.d]) ∧ (f c)^[g.d] (shiftMark c s g (i+1)) = shiftMark c s g i := by
  obtain ⟨_, _, hd, _, _, hmem, henum⟩ := hg
  have hi₀ := hmem i hi.le
  have hi₁ := hmem (i+1) hi
  have hq := hi₁.2.1
  have hstep := shiftLag_step g i
  have hlt : shiftLag g i < shiftLag g (i+1) := by omega
  have hdiff : shiftLag g (i+1) - shiftLag g i = g.d := by omega
  have hnone (k : ℕ) (hk₀ : shiftLag g i < k) (hk₁ : k < shiftLag g (i+1)) :
      0 ∉ lagPiece c Γ s.x s.q s.m k := by
    intro hk
    have hm : k ∈ Finset.Icc (s.lo + 2*g.T) s.hi := by
      have h₀ := (Finset.mem_Icc.mp hi₀.1).1
      have h₁ := (Finset.mem_Icc.mp hi₁.1).2
      change s.lo + 2*g.T ≤ shiftLag g i at h₀
      change shiftLag g (i+1) ≤ s.hi at h₁
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hq' : shiftLag g (i+1) ≤ s.q := hq
    obtain ⟨a, _, he⟩ := henum k hm ⟨by omega, hk⟩
    change shiftLag g a = k at he
    have hm' : StrictMono (shiftLag g) := by
      intro u v huv
      change g.t₀ + u*g.d < g.t₀ + v*g.d
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right huv hd) _
    have hal : i < a := hm'.lt_iff_lt.mp (he.symm ▸ hk₀ : shiftLag g i < shiftLag g a)
    have har : a < i+1 := hm'.lt_iff_lt.mp (he.symm ▸ hk₁ : shiftLag g a < shiftLag g (i+1))
    omega
  refine ⟨(puzzlePiece_domain hs.1 (hs.2.1 _ hq)).2.1, ?_, ?_⟩
  · rw [← hdiff]
    exact cover_consecutive hs.1 hs.2.1 hlt hq hi₀.2.2 hnone
  · rw [← hdiff]
    exact iterate_between_marks c s.x hlt.le hq


private theorem shift_charts {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression}
    (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) :
    ∃ χ : ShiftCharts, IsShiftChartFamily c Γ s g χ := by
  have hcharts (i : ℕ) (hi : i ≤ g.N) :
      ∃ ψ φ, IsLagRiemannPair c Γ s.x s.q s.m (shiftLag g i) ψ φ := by
    have hz := hs.2.1 _ (hg.2.2.2.2.2.1 i hi).2.1
    let ψφ := normalizedRiemannPair (shiftPiece c Γ s g i) (shiftMark c s g i)
    have h := normalized_riemann_pair (puzzle_riemann hs.1 hz)
    refine ⟨ψφ.1, ψφ.2, ?_, h.2.2.1⟩
    have hp := h.2.1
    rw [puzzle_component_eq hs.1 hz] at hp
    exact hp
  suffices H : ∀ n ≤ g.N, ∃ χ : ShiftCharts,
      (∀ i ≤ n, IsLagRiemannPair c Γ s.x s.q s.m (shiftLag g i) (χ.forward i) (χ.inverse i)) ∧
      ∀ i < n, ∃ r : ℝ, 0 < r ∧
        deriv (lagTransition c (shiftLag g (i+1)) (shiftLag g i)
          (χ.forward (i+1)) (χ.inverse i)) 0 = (r : ℂ) by
    exact H g.N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨ψ, φ, hpair⟩ := hcharts 0 (Nat.zero_le _)
    exact ⟨⟨fun _ => ψ, fun _ => φ⟩, fun i hi => by
      have : i = 0 := by omega
      subst i
      exact hpair, fun i hi => by omega⟩
  | succ n ih =>
    intro hn
    obtain ⟨χ, hχ, hpos⟩ := ih (by omega)
    obtain ⟨ψ, φ, hψ⟩ := hcharts (n+1) hn
    have hbase := hχ n le_rfl
    have hu : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
    let F := (f c)^[g.d]
    have hmark : F (ψ 0) = χ.forward n 0 := by
      rw [hψ.2, hbase.2]
      exact (consecutive_pieces hs hg n hn).2.2
    have hmem := hbase.1.2.2.1 hu
    have hmarkmem : F (ψ 0) ∈ lagPiece c Γ s.x s.q s.m (shiftLag g n) :=
      hmark.symm ▸ hmem
    have hFin : DifferentiableAt ℂ F (ψ 0) := (hasDerivAt_iterate c _ _).differentiableAt
    have hG : DifferentiableAt ℂ (χ.inverse n ∘ F ∘ ψ) 0 :=
      (hbase.1.2.1.2 _ hmarkmem).comp 0 (hFin.comp 0 (hψ.1.1.2 _ hu))
    let D := deriv (χ.inverse n ∘ F ∘ ψ) 0
    have hD : D ≠ 0 := by
      dsimp only [D]
      rw [deriv_comp 0 (hbase.1.2.1.2 _ hmarkmem) (hFin.comp 0 (hψ.1.1.2 _ hu)),
        deriv_comp 0 hFin (hψ.1.1.2 _ hu), comp_apply, hmark]
      exact mul_ne_zero (noncritical_of_pair (pair_symm hbase.1) hmem)
        (mul_ne_zero ((iterate_conformal hs.1.1 _).2 _ (mem_univ _))
          (noncritical_of_pair hψ.1 hu))
    let phase : ℂ := (‖D‖ : ℂ) / D
    have hphase : ‖phase‖ = 1 := by simp [phase, norm_ne_zero_iff.mpr hD]
    let χ' : ShiftCharts := ⟨fun i => if i = n+1 then ψ ∘ (fun z => phase * z) else χ.forward i,
      fun i => if i = n+1 then (fun z => phase⁻¹ * z) ∘ φ else χ.inverse i⟩
    have hnew : IsLagRiemannPair c Γ s.x s.q s.m (shiftLag g (n+1))
        (χ'.forward (n+1)) (χ'.inverse (n+1)) := by
      have hrotated := pair_comp hψ.1 (rotation_pair hphase)
      refine ⟨?_, ?_⟩
      · simpa [χ'] using hrotated
      · simpa [χ'] using hψ.2
    refine ⟨χ', ?_, ?_⟩
    · intro i hi
      by_cases he : i = n+1
      · subst i
        exact hnew
      · simpa [χ', he] using hχ i (by omega)
    · intro i hi
      by_cases he : i = n
      · subst i
        refine ⟨‖D‖, norm_pos_iff.mpr hD, ?_⟩
        have hdiff : shiftLag g (n+1) - shiftLag g n = g.d := by
          rw [shiftLag_step, Nat.add_sub_cancel_left]
        have hform : lagTransition c (shiftLag g (n+1)) (shiftLag g n)
            (χ'.forward (n+1)) (χ'.inverse n) =
              (χ.inverse n ∘ F ∘ ψ) ∘ (fun z => phase * z) := by
          funext z
          simp [χ', lagTransition, hdiff, F, Function.comp_def]
        rw [hform]
        have hrot : HasDerivAt (fun z : ℂ => phase * z) phase 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul phase
        have hD' : HasDerivAt (χ.inverse n ∘ F ∘ ψ) D (phase * 0) := by
          simpa only [mul_zero] using hG.hasDerivAt
        rw [(hD'.comp 0 hrot).deriv]
        change D * ((‖D‖ : ℂ) / D) = _
        rw [mul_comm, div_mul_cancel₀ _ hD]
      · have hi₀ : i ≠ n+1 := by omega
        simpa [χ', hi₀, he] using hpos i (by omega)

private theorem build_progression {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {T : ℕ} {B : ℝ}
    (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hp : CentralPrefix c Γ (s.m+s.hi))
    (hT : 0 < T) (hThi : T ≤ s.hi-s.lo) (hret : a c T ∈ centralPiece c Γ (s.m+s.hi))
    (hB : 0 ≤ B) (hE : B+B < shiftEnergy c Γ s)
    (hblock : ∀ b e, s.lo ≤ b → b ≤ e → e ≤ s.hi → e+1-b ≤ T →
      intervalEnergy c Γ s.x s.q s.m b e ≤ B) :
    ∃ g : ShiftProgression, g.T = T ∧ IsShiftProgression c Γ s g ∧
      0 ≤ shiftEnergy c Γ s - shiftPrefixEnergy c Γ s g (g.N+1) ∧
      shiftEnergy c Γ s - shiftPrefixEnergy c Γ s g (g.N+1) ≤ B+B := by
  classical
  let L := s.lo + 2*T
  let A := (Finset.Icc L s.hi).filter (fun t => PuzzleActive c Γ s.x s.q s.m t)
  have hsplit : shiftEnergy c Γ s =
      intervalEnergy c Γ s.x s.q s.m s.lo (min s.hi (L-1)) +
        ∑ t ∈ A, (lagHeight c Γ s.x s.q s.m t).toReal ^ 2 := by
    calc
      shiftEnergy c Γ s = _ + intervalEnergy c Γ s.x s.q s.m L s.hi :=
        intervalEnergy_split (hi := s.hi) (k := L) (by dsimp [L]; omega)
          (by dsimp [L]; omega)
      _ = _ := congrArg (_ + ·) (energy_on_active (b := L) hs.2.2.2.2.1)
  have hsmall := discarded_energy hT hB hblock
  change intervalEnergy c Γ s.x s.q s.m s.lo (min s.hi (L-1)) ≤ B+B at hsmall
  have hA : A.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty, add_zero] at hsplit
    linarith
  have hLhi : L ≤ s.hi := by
    obtain ⟨t, ht⟩ := hA
    exact ((Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1).trans
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  let d := leastPeriod c Γ (s.m+L)
  have hperiod := constant_period hs.1 hp (show s.m+L ≤ s.m+s.hi by omega)
    (show 2*T < s.m+L by dsimp [L]; have := hs.2.2.1; omega) hT hret
  obtain ⟨hd, hdvd, hsame⟩ := hperiod
  have hgap (u : ℕ) (hu : u ∈ A) (v : ℕ) (hv : v ∈ A) (huv : u < v)
      (hno : ∀ z ∈ A, ¬ (u < z ∧ z < v)) : v-u = d := by
    obtain ⟨huI, hua⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvI, hva⟩ := Finset.mem_filter.mp hv
    have hsub : v-(v-u) = u := by omega
    have hg := consecutiveActive_eq_leastPeriod hs.1 hs.2.1 hva
      (show 0 < v-u by omega) (Nat.sub_le v u)
      (show PuzzleActive c Γ s.x s.q s.m (v-(v-u)) by rwa [hsub])
      (fun z hz hz' ha => by
        rw [hsub] at hz
        have h₁ := Finset.mem_Icc.mp huI
        have h₂ := Finset.mem_Icc.mp hvI
        exact hno z (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ha⟩)
          ⟨hz, hz'⟩)
    exact hg.trans (hsame _ (by have := (Finset.mem_Icc.mp hvI).1; omega)
      (by have := (Finset.mem_Icc.mp hvI).2; omega))
  obtain ⟨t₀, N, hmem, henum⟩ := enumerate_progression A hA d hgap
  let g : ShiftProgression := ⟨T, d, t₀, N⟩
  have hprog : IsShiftProgression c Γ s g := by
    refine ⟨hT, hThi, hd, hdvd, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp ht
      exact hsame _ (by change L ≤ t at hl; omega) (by omega)
    · intro i hi
      exact Finset.mem_filter.mp (hmem i hi)
    · intro t ht ha
      exact henum t (Finset.mem_filter.mpr ⟨ht, ha⟩)
  have hsum : shiftPrefixEnergy c Γ s g (g.N+1) =
      ∑ t ∈ A, (lagHeight c Γ s.x s.q s.m t).toReal ^ 2 := by
    unfold YeChenExp.shiftPrefixEnergy Specs.YeChenExp.CShiftData.shiftPrefixEnergy
    apply Finset.sum_bij (fun i _ => t₀ + i*d)
    · intro i hi
      exact hmem i (by have := Finset.mem_range.mp hi; change i < N+1 at this; omega)
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
    · intro t ht
      obtain ⟨i, hi, he⟩ := henum t ht
      exact ⟨i, Finset.mem_range.mpr (by change i < N+1; omega), he⟩
    · intros
      rfl
  refine ⟨g, rfl, hprog, ?_, ?_⟩
  · rw [hsplit, hsum, add_sub_cancel_right]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · rw [hsplit, hsum, add_sub_cancel_right]
    exact hsmall


theorem shift_progression_family : shift_progression_family_type := by
  classical
  obtain ⟨ε, j₀, hε, hj₀, hspacing, hreturn⟩ := central_visit_spacing
  obtain ⟨K, hK, hbound⟩ := hspacing 1
  refine ⟨ε, j₀, hε, hj₀, 2*K, by positivity, ?_⟩
  intro l p cs Γs S hcomp hsmallJ
  obtain ⟨hE₀, _, _, _, _, _, hS, hσ, hratio⟩ := hcomp
  have hunit : ∀ᶠ n in l, shiftSigma (cs n) (Γs n) (S n) ≤ 1 :=
    hσ.eventually_le_const zero_lt_one
  have hsqrt : Asymptotics.IsLittleO l
      (fun n => Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1/2 : ℝ))
      (fun n => shiftEnergy (cs n) (Γs n) (S n)) := by
    apply Asymptotics.IsLittleO.of_bound
    intro k hk
    filter_upwards [hunit, hratio.bound hk] with n hn hr
    obtain ⟨_, _, _, _, hE, hEmax, hσpos⟩ := hS n
    let θ := shiftTheta p (cs n) (Γs n) (S n)
    have ht : 0 ≤ θ := div_nonneg hE.le (by linarith)
    have ht' : θ ≤ 1 := (div_le_one (by linarith)).2 hEmax
    have htE : θ ≤ shiftEnergy (cs n) (Γs n) (S n) :=
      div_le_self hE.le hE₀
    have hpow : θ^4 ≤ θ := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr ht'), sq_nonneg θ,
        mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr ht')]
    have h₁ := Real.rpow_nonneg hσpos.le (1/2 : ℝ)
    have h₂ := Real.rpow_nonneg hσpos.le (1/8 : ℝ)
    change ‖(Specs.YeChenExp.CShiftData.shiftSigma (cs n) (Γs n) (S n)) ^ (1/8 : ℝ)‖ ≤
      k * ‖θ^4‖ at hr
    rw [Real.norm_eq_abs, abs_of_nonneg h₂, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht _)] at hr
    change ‖(Specs.YeChenExp.CShiftData.shiftSigma (cs n) (Γs n) (S n)) ^ (1/2 : ℝ)‖ ≤
      k * ‖Specs.YeChenExp.CShiftData.shiftEnergy (cs n) (Γs n) (S n)‖
    rw [Real.norm_eq_abs, abs_of_nonneg h₁, Real.norm_eq_abs, abs_of_pos hE]
    exact (Real.rpow_le_rpow_of_exponent_ge hσpos hn (by norm_num)).trans
      (hr.trans (mul_le_mul_of_nonneg_left (hpow.trans htE) hk.le))
  let P (n : ℕ) (g : ShiftProgression) :=
    let c := cs n
    let Γ := Γs n
    let s := S n
    greenReturnTime c Γ (s.m+s.lo) ε = (g.T : ℕ∞) ∧ IsShiftProgression c Γ s g ∧
    ε / 2 ≤ (green (centralPiece c Γ (s.m + s.hi)) 0 (a c g.T)).toReal ∧
    a c g.T ∈ centralPiece c Γ (s.m + s.hi) ∧
    (∀ t ∈ Finset.Icc (s.lo + 2 * g.T) s.hi, PuzzlePeriod c Γ (s.m + t) g.T) ∧
    (∀ b e : ℕ, s.lo ≤ b → b ≤ e → e ≤ s.hi → e+1-b ≤ g.T →
      intervalEnergy c Γ s.x s.q s.m b e ≤
        2*K * Real.rpow (shiftSigma c Γ s) (1/2 : ℝ)) ∧
    0 ≤ shiftEnergy c Γ s - shiftPrefixEnergy c Γ s g (g.N+1) ∧
    shiftEnergy c Γ s - shiftPrefixEnergy c Γ s g (g.N+1) ≤
      2*K * Real.rpow (shiftSigma c Γ s) (1/2 : ℝ)
  have hgood : ∀ᶠ n in l, ∃ g, P n g := by
    have hk : 0 < 1/(4*K) := by positivity
    filter_upwards [hunit, hsqrt.bound hk] with n hσle hrate
    let c := cs n
    let Γ := Γs n
    let s := S n
    obtain ⟨hs, hdef, _, hJ, hE, _, hσpos⟩ := hS n
    have hδ := maxHeight_le_sigma hs hdef
    let R := greenReturnTime c Γ (s.m+s.lo) ε
    let W := Real.rpow (shiftSigma c Γ s) (1/2 : ℝ)
    have hW : 0 ≤ W := Real.rpow_nonneg hσpos.le _
    have hrate' : W ≤ 1/(4*K) * shiftEnergy c Γ s := by
      have he : 0 < shiftEnergy c Γ s := hE
      change ‖W‖ ≤ (1/(4*K)) * ‖shiftEnergy c Γ s‖ at hrate
      rw [Real.norm_eq_abs, abs_of_nonneg hW, Real.norm_eq_abs, abs_of_pos he] at hrate
      exact hrate
    have hbig : K*W + K*W < shiftEnergy c Γ s := by
      have hh : W * (4*K) ≤ shiftEnergy c Γ s := by
        apply (le_div_iff₀ (show 0 < 4*K by positivity)).mp
        simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hrate'
      linarith
    have hj : centralLogRadiusDrop c Γ s.m s.lo s.hi ≤ j₀ := hJ.trans hsmallJ
    have hb (b e : ℕ) (hl : s.lo ≤ b) (he : b ≤ e) (hh : e ≤ s.hi)
        (hlen : ((e+1-b : ℕ) : ℕ∞) ≤ R) :
        intervalEnergy c Γ s.x s.q s.m b e ≤ K*W := by
      have h := hbound c Γ s.x s.q s.m s.lo s.hi s.rStar hs hdef hj
        (hδ.trans hσle) b e hl he hh hlen
      obtain ⟨t, _, heq⟩ := (intervalMaxHeight_spec c Γ s.x s.q s.m b e he).1
      have hnonneg : 0 ≤ intervalMaxHeight c Γ s.x s.q s.m b e :=
        heq.symm ▸ ENNReal.toReal_nonneg
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hnonneg
          ((intervalMaxHeight_mono hl he hh).trans hδ) (by norm_num)) hK.le)
    have hlo := hs.2.2.2.1
    have hR : R < ((s.hi+1-s.lo : ℕ) : ℕ∞) := by
      by_contra! hn
      have h := hb s.lo s.hi le_rfl hlo le_rfl hn
      change shiftEnergy c Γ s ≤ K*W at h
      linarith [mul_nonneg hK.le hW]
    have hRtop : R ≠ ⊤ := (hR.trans (ENat.natCast_lt_top _)).ne
    let T := R.toNat
    have hT : R = (T : ℕ∞) := (ENat.natCast_toNat_eq_self.mpr hRtop).symm
    have hThi : T ≤ s.hi-s.lo := by
      rw [hT] at hR
      norm_cast at hR
      omega
    have htpos := positive_return hT
    have hret := (hreturn c Γ s.x s.q s.m s.lo s.hi s.rStar hs hdef hj T hT).1
    have hmem := positive_green_mem (lt_of_lt_of_le (by linarith) hret)
    have hprefix := centralPrefix_of_avoids hs.1 hdef
    have hblocks (b e : ℕ) (hl : s.lo ≤ b) (he : b ≤ e) (hh : e ≤ s.hi) (hlen : e+1-b ≤ T) :
        intervalEnergy c Γ s.x s.q s.m b e ≤ K*W :=
      hb b e hl he hh (hT.symm ▸ (by exact_mod_cast hlen))
    obtain ⟨g, hgT, hg, hnonneg, hloss⟩ := build_progression hs hprefix htpos hThi hmem
      (mul_nonneg hK.le hW) hbig hblocks
    refine ⟨g, hgT ▸ hT, hg, hgT ▸ hret, hgT ▸ hmem, ?_, ?_, hnonneg, by linarith⟩
    · intro t ht
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp ht
      have htpos' : 0 < g.T := hgT.symm ▸ htpos
      have hlo' := hs.2.2.1
      refine ⟨htpos', by omega, central_subset hs.1 hprefix (by omega) le_rfl ?_⟩
      exact hgT ▸ hmem
    · intro b e hl he hh hlen
      rw [hgT] at hlen
      exact (hblocks b e hl he hh hlen).trans (by nlinarith [mul_nonneg hK.le hW])
  let g : ℕ → ShiftProgression := fun n =>
    if h : ∃ w, P n w then h.choose else ⟨0,0,0,0⟩
  have hg : ∀ᶠ n in l, P n (g n) := hgood.mono fun n hn => by
    change ∃ w, P n w at hn
    simpa only [g, dite_eq_left hn] using hn.choose_spec
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [hg] with n hn
    obtain ⟨hr, hp, hheight, hmem, hperiod, hb, hn, hl⟩ := hn
    exact ⟨hr, hp, hheight, hmem, hperiod, hb, hn, hl, consecutive_pieces (hS n).1 hp, shift_charts (hS n).1 hp⟩
  · apply Asymptotics.IsBigO.trans_isLittleO _ hsqrt
    apply Asymptotics.IsBigO.of_bound (2*K)
    filter_upwards [hg] with n hn
    obtain ⟨_, _, _, _, _, _, hn, hl⟩ := hn
    have hw : 0 ≤ (shiftSigma (cs n) (Γs n) (S n)).rpow (1/2 : ℝ) :=
      Real.rpow_nonneg (hS n).2.2.2.2.2.2.le _
    rw [Real.norm_eq_abs, abs_of_nonneg hn, Real.norm_eq_abs, abs_of_nonneg hw]
    exact hl

theorem shift_progression : shift_progression_type := by
  obtain ⟨ε, j₀, hε, hj₀, C, hC, hfamily⟩ := shift_progression_family
  refine ⟨ε, j₀, hε, hj₀, C, hC, ?_⟩
  intro l p c Γ S hcomp hsmallJ
  exact hfamily l p (fun _ => c) (fun _ => Γ) S hcomp hsmallJ

end YeChenExp
