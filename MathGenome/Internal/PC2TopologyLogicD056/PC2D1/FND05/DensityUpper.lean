import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DensityUpper
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DensityStages
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.Density
open TrueStages StageApprox Oracle OracleBlocks FND04 PairData Pair
open private ordinaryGen from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D01_07
noncomputable section
open Classical

theorem stability : StabilityExpected := by
  intro S T B D C A h g b r x t xt ht hc
  have settled (u) (hu : t ≤ u) (y) (hy : y ≤ x) : y ∈ T u ↔ y ∈ C :=
    ⟨fun m => (g.mem y).mpr ⟨u,m⟩, fun m => g.2.2.1 hu ((hc y hy).mpr m)⟩
  have later (s) (hs : t < s) : t ≤ parent S s ∧
      (∀ y ≤ x, y ∈ T s ↔ y ∈ T (parent S s)) ∧
      (∀ i y, marked S (k S B) s i y → pos s i y ≠ x) ∧
      ¬ permitted S T (k S B) (restraint S T B) s x := by
    have hp := ((parent_spec S s (by omega)).2.2 t hs
      ((iff_later h t).mp ht s hs.le)).1
    have eq (y) (hy : y ≤ x) :=
      (settled s hs.le y hy).trans (settled _ hp y hy).symm
    refine ⟨hp, eq, ?_, ?_⟩
    · intro i y m
      exact (xt.trans (hs.trans (r.fresh s i y m).2.2.1)).ne'
    · rintro ⟨u,_,_,i,_,y,_,m,e,a,d,_⟩
      have l := (r.fresh u i y m).2.2.2.1
      exact d ((eq y (by omega)).mp a)
  refine ⟨⟨?_, fun m => (b.mem x).mpr ⟨t,m⟩⟩, later⟩
  rw [b.mem]
  rintro ⟨s,m⟩
  induction s with
  | zero => exact b.2.2.1 (Nat.zero_le t) m
  | succ s ih =>
    by_cases a : s+1 ≤ t
    · exact b.2.2.1 a m
    exact ih (((r.entries s x).mp m).resolve_right (later _ (by omega : t < s+1)).2.2.2)

private theorem cChar {T : Approx} {C : Set ℕ} (h : Presentation T C)
    {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) :
    Computable (fun z => characteristic (T (f z)) (g z)) :=
  (Computable.cond (h.1.comp a b) (.const 1) (.const 0)).of_eq fun z => by
    unfold characteristic
    cases bit _ _ <;> rfl

private theorem reader {X Y : Set ℕ} (h : turingLE Y X) :
    ∃ f : Family, Generated f ∧ ∀ n, f X n = Part.some (characteristic Y n) := by
  obtain ⟨e,he⟩ := h
  refine ⟨_, (Generated.pr _ (pairT_pr.comp (.const e) .id)).bind generatedInterpreter, ?_⟩
  intro n
  simpa [Machine.left,Machine.right] using Part.eq_some_iff.mpr (he n)

private def good (S T : Approx) (D C : Set ℕ) (x t : ℕ) : Prop :=
  x < t ∧ t ∈ chain S D ∧ ∀ y < x+1, y ∈ T t ↔ y ∈ C

-- On (x,t) initialize a failure flag from the time and true-stage tests.
-- Each comparison through x can set the flag but cannot clear it.
private theorem trial {S T : Approx} {D C : Set ℕ}
    (h : Presentation S D) (g : Presentation T C) :
    ∃ f : Family, Generated f ∧ ∀ x t,
      f (Oracle.join C D) (pairT x t) = Part.some (if good S T D C x t then 0 else 1) := by
  let X := Oracle.join C D
  obtain ⟨d,gd,hd⟩ := reader ((decideChain h).trans (leJoinRight C D))
  obtain ⟨c,gc,hc⟩ := reader (leJoinLeft C D)
  let start := fun z => if fstT (fstT z) < sndT (fstT z) then
    (if sndT z = 1 then 0 else 1) else (1 : ℕ)
  have cs : Primrec start :=
    Primrec.ite (Primrec.nat_lt.comp (fstT_pr.comp fstT_pr) (sndT_pr.comp fstT_pr))
      (Primrec.ite (Primrec.eq.comp sndT_pr (.const 1)) (.const 0) (.const 1)) (.const 1)
  let a : Family := fun Y z => (d Y (sndT z)).bind fun v => Part.some (start (pairT z v))
  have ga : Generated a := by
    simpa [a] using (((Generated.pr _ Primrec.id).pair
      ((Generated.pr _ sndT_pr).bind gd)).bind (.pr _ cs))
  let update := fun z =>
    if characteristic (T (sndT (fstT (fstT z)))) (fstT (sndT (fstT z))) = sndT z then
      sndT (sndT (fstT z)) else 1
  have cu : Computable update := by
    have ct := cChar g (sndT_pr.comp (fstT_pr.comp fstT_pr)).to_comp
      (fstT_pr.comp (sndT_pr.comp fstT_pr)).to_comp
    apply (Computable.cond (Primrec.eq.decide.to_comp.comp ct sndT_pr.to_comp)
      (sndT_pr.comp (sndT_pr.comp fstT_pr)).to_comp (.const 1)).of_eq
    intro z
    simp [update]
  let j : Family := fun Y z => (c Y (fstT (sndT z))).bind fun v =>
    Part.some (update (pairT z v))
  have gj : Generated j := by
    simpa [j] using (((Generated.pr _ Primrec.id).pair
      ((Generated.pr _ (fstT_pr.comp sndT_pr)).bind gc)).bind (ordinaryGen cu))
  refine ⟨_, (Generated.pr _ (pairT_pr.comp .id (Primrec.succ.comp fstT_pr))).bind
    (generatedIteration a j ga gj), ?_⟩
  intro x t
  have loop (n) : iteration a j X (pairT x t) n =
      Part.some (if x < t ∧ t ∈ chain S D ∧ (∀ i < n, i ∈ T t ↔ i ∈ C) then 0 else 1) := by
    induction n with
    | zero =>
      simp only [iteration,a,X,Machine.right,hd,Part.bind_some,start,Machine.left]
      by_cases b : x < t <;> by_cases m : t ∈ chain S D <;> simp [characteristic,bit,b,m]
    | succ n ih =>
      rw [iteration,ih,Part.bind_some]
      simp only [j,X,Machine.left,Machine.right,hc,Part.bind_some,update,Nat.forall_lt_succ_right]
      by_cases b : n ∈ T t <;> by_cases m : n ∈ C <;> simp [characteristic,bit,b,m]
  simp only [Part.bind_some,id_eq,Machine.left,Machine.right]
  rw [show Oracle.join C D = X from rfl, loop]
  unfold good
  split_ifs <;> rfl

theorem upper : UpperExpected := by
  intro S T B D C A h g b r
  obtain ⟨f,gf,hf⟩ := trial h g
  have out := cChar b sndT_pr.to_comp fstT_pr.to_comp
  obtain ⟨e,he⟩ := (((Generated.pr _ Primrec.id).pair
    (generatedSearch f gf)).bind (ordinaryGen out)).uniform
  refine ⟨e, fun x => ?_⟩
  obtain ⟨n,hn⟩ := settles T C g (x+1)
  obtain ⟨t,ht,m⟩ := unbounded h (max n (x+1))
  have ok : good S T D C x t := ⟨by omega,m,hn t (by omega)⟩
  let p := fun u => (f (Oracle.join C D) (pairT x u)).map (fun v => decide (v = 0))
  have dom : (Nat.rfind p).Dom := by
    apply Nat.rfind_dom.mpr
    refine ⟨t, by simp [p,hf,ok], ?_⟩
    intro u _
    simp [p,hf]
  obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp dom
  have ok' : good S T D C x u := by
    simpa [p,hf] using Nat.rfind_spec hu
  have eq := (stability S T B D C A h g b r x u ok'.1 ok'.2.1
    (fun y hy => ok'.2.2 y (by omega))).1
  have found : search f (Oracle.join C D) x = Part.some u := Part.eq_some_iff.mpr hu
  rw [he]
  simp only [Part.bind_some,id_eq,found,Part.map_some,Machine.left,Machine.right]
  simp [characteristic,bit,eq]

end
end PC2D1.FND05.Density
