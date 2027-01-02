import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02

namespace PC2D1.FND05.C03_04
open Oracle OracleBlocks FND04 PairData Pair
noncomputable section

private theorem eventuallyCorrect (X : Set ℕ) (u : ℕ) :
    ∃ N, ∀ s ≥ N, ∀ i < u, full (jump X) i = full (approx X s) i := by
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨N,hN⟩ := ih
    suffices ∃ M, ∀ s ≥ M, full (jump X) u = full (approx X s) u by
      obtain ⟨M,hM⟩ := this
      refine ⟨max N M, fun s hs i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · exact hM s (le_of_max_le_right hs)
      · exact hN s (le_of_max_le_left hs) i hl
    by_cases h : u ∈ jump X
    · obtain ⟨t,ht⟩ : ∃ t, haltsAt u (full X) u t := h
      refine ⟨max u t, fun s hs => ?_⟩
      have ha : u ∈ approx X s := by
        refine ⟨le_of_max_le_left hs, ?_⟩
        unfold haltsAt at ht
        simp [phiStage,bounded,frozen _ _ _ _ ht s (le_of_max_le_right hs),ht]
      have h : u ∈ jump X := ⟨t,ht⟩
      simp [full, bit,h,ha]
    · refine ⟨0, fun s _ => ?_⟩
      have ha : u ∉ approx X s := by
        intro hu
        have hn : ¬ haltsAt u (full X) u s := fun hh => h ⟨s,hh⟩
        unfold haltsAt at hn
        simpa [phiStage,bounded,hn] using hu.2
      simp [full,bit,h,ha]

theorem trialConverges {e X f} (h : computes e (jump X) f) :
    converges (trial e X) f := by
  intro x
  obtain ⟨t,ht⟩ := (mem_eval_iff ..).mp (h x)
  obtain ⟨hh,hv⟩ := (bounded_iff ..).mp ht
  obtain ⟨N,hN⟩ := eventuallyCorrect X (use (stage e (full (jump X)) x t).log)
  refine ⟨max N t, fun s hs => ?_⟩
  have he := (persistence _ _ _ _ _ hh (hN s (le_of_max_le_left hs))).1 s
  unfold haltsAt at hh
  simp [trial,phiStage,bounded,← he,frozen _ _ _ _ hh s (le_of_max_le_right hs),hh,hv]

private theorem approxIndex : ∃ k : ℕ → ℕ, Primrec k ∧
    ∀ s X, computes (k s) X (characteristic (approx X s)) := by
  obtain ⟨b,hb⟩ := C03_01.boundedSimulator
  have pack := pairT_pr.comp (.const b) (pairT_pr.comp sndT_pr (pairT_pr.comp sndT_pr fstT_pr))
  have test : Primrec (fun z => if sndT (fstT z) ≤ fstT (fstT z) then
      (if sndT z = 0 then 0 else 1) else 0 : ℕ → ℕ) :=
    Primrec.ite (Primrec.nat_le.comp (sndT_pr.comp fstT_pr) (fstT_pr.comp fstT_pr))
      (Primrec.ite (Primrec.eq.comp sndT_pr (.const 0)) (.const 0) (.const 1)) (.const 0)
  obtain ⟨k,hk,he⟩ := (((Generated.pr _ Primrec.id).pair
    ((Generated.pr _ pack).bind generatedInterpreter)).bind (.pr _ test)).uniform.parameters
  refine ⟨k,hk,fun s X i => ?_⟩
  rw [he]
  simp only [Part.bind_some, id_eq, Machine.left, Machine.right,hb,Part.map_some]
  cases h : phiStage i X i s <;> by_cases l : i ≤ s <;>
    simp [characteristic,bit,approx,h,l]

theorem trialIndex : ∃ a : ℕ → ℕ, Computable a ∧ ∀ e X,
    computesTwo (a e) X (trial e X) := by
  obtain ⟨k,hk,he⟩ := approxIndex
  obtain ⟨b,hb⟩ := C03_01.boundedSimulator
  obtain ⟨sub,hsub,hs⟩ := OraclePrograms.substitution
  have pack := pairT_pr.comp (hsub.comp (hk.comp (sndT_pr.comp sndT_pr)) (.const b)) Primrec.id
  obtain ⟨a,ha,h⟩ := (((Generated.pr _ pack).bind generatedInterpreter).bind
    (.pr _ (Primrec.nat_sub.comp Primrec.id (.const 1)))).uniform.parameters
  refine ⟨a,ha.to_comp,fun e X x s => ?_⟩
  rw [h]
  simp only [Part.bind_some,Machine.left,Machine.right,id_eq,hs _ _ _ _ (he s X),hb]
  unfold trial
  cases phiStage e (approx X s) x s <;> simp

/-- Total tests allow strict search to reach any witness. -/
private theorem searchDom {p : Family} {X : Set ℕ} {x : ℕ} {v : ℕ → ℕ}
    (h : ∀ i, p X (pairT x i) = Part.some (v i)) :
    (search p X x).Dom ↔ ∃ i, v i = 0 := by
  unfold search
  refine (Nat.rfind_dom (p := fun j => (p X (pairT x j)).map (fun n => decide (n = 0)))).trans ?_
  simp [h]

/-- The query codes the existence of a counterexample at stage s+j
to the proposed constant tail with value y. -/
theorem counterexampleIndex : ∃ q : ℕ → ℕ, Primrec q ∧ ∀ d X g,
    computesTwo d X g → ∀ x w,
    q (pairT (pairT d x) w) ∈ jump X ↔
      ∃ j, g x (fstT w + j) ≠ sndT w := by
  have dx := fstT_pr.comp fstT_pr
  have w := sndT_pr.comp fstT_pr
  have pack := pairT_pr.comp (fstT_pr.comp dx) (pairT_pr.comp (sndT_pr.comp dx)
    (Primrec.nat_add.comp (fstT_pr.comp w) sndT_pr))
  have cmp : Primrec (fun z => if fstT z = sndT z then 1 else 0 : ℕ → ℕ) :=
    Primrec.ite (Primrec.eq.comp fstT_pr sndT_pr) (.const 1) (.const 0)
  let p : Family := fun X z =>
    (phi (fstT (fstT (fstT z))) X (pairT (sndT (fstT (fstT z)))
      (fstT (sndT (fstT z)) + sndT z))).map
        (fun v => if v = sndT (sndT (fstT z)) then 1 else 0)
  have hp : Generated p := by
    have gen := ((((Generated.pr _ pack).bind generatedInterpreter).pair
      (.pr _ (sndT_pr.comp w))).bind (.pr _ cmp))
    convert gen using 1
    funext X z
    simp only [p,Part.bind_some]
    apply Part.ext
    intro y
    simp [Part.mem_map_iff,Part.mem_bind_iff,eq_comm]
  obtain ⟨u,hu⟩ := minimization p hp.uniform
  obtain ⟨k,hk,_,he⟩ := C03_02.freezeInput
  refine ⟨k u,hk.comp (.const u) Primrec.id,fun d X g hg x a => ?_⟩
  let z := pairT (pairT d x) a
  change (phi (k u z) X (k u z)).Dom ↔ _
  have ht (i : ℕ) : p X (pairT z i) =
      Part.some (if g x (fstT a + i) = sndT a then 1 else 0) := by
    simp [p,z,Part.eq_some_iff.mpr (hg x (fstT a + i))]
  rw [he,hu,searchDom ht]
  simp

theorem limitIndex : ∃ b : ℕ → ℕ, Computable b ∧ ∀ d X g f,
    computesTwo d X g → converges g f → computes (b d) (jump X) f := by
  obtain ⟨q,hq,he⟩ := counterexampleIndex
  let p : Family := fun Y z => Part.some (characteristic Y (q z))
  have hp : Generated p := by
    simpa only [Part.bind_some,p] using (Generated.pr _ hq).bind Generated.ask
  obtain ⟨b,hb,h⟩ := (((minimization p hp.uniform).generated).bind
    (.pr _ sndT_pr)).uniform.parameters
  refine ⟨b,hb.to_comp,fun d X g f hg hf x => ?_⟩
  obtain ⟨N,hN⟩ := hf x
  let z := pairT d x
  let v := fun i => characteristic (jump X) (q (pairT z i))
  have zero (i : ℕ) : v i = 0 ↔ ∀ j, g x (fstT i + j) = sndT i := by
    simp [v,z,characteristic,bit,he d X g hg x i]
  have hd : (search p (jump X) z).Dom := by
    apply (searchDom (v := v) (fun i => rfl)).mpr
    refine ⟨pairT N (f x),(zero _).mpr ?_⟩
    intro j
    simpa using hN (N+j) (Nat.le_add_right N j)
  obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp hd
  have hv : v i = 0 := by
    have hs : true ∈ (Part.some (v i)).map (fun n => decide (n = 0)) :=
      Nat.rfind_spec hi
    simpa using hs
  have eq := ((zero i).mp hv N).symm.trans (hN _ (Nat.le_add_left N (fstT i)))
  rw [h]
  exact Part.mem_bind_iff.mpr ⟨i,hi,by simp [eq]⟩

theorem limitLemma : Expected.limitLemma := by
  obtain ⟨a,ha,he⟩ := trialIndex
  obtain ⟨b,hb,hd⟩ := limitIndex
  refine ⟨?_,⟨a,ha,fun e X => ⟨he e X,fun _ h => trialConverges h⟩⟩,⟨b,hb,hd⟩⟩
  intro X f
  constructor
  · rintro ⟨e,h⟩
    exact ⟨trial e X,⟨a e,he e X⟩,trialConverges h⟩
  · rintro ⟨g,⟨d,hg⟩,hf⟩
    exact ⟨b d,hd d X g f hg hf⟩

end
end PC2D1.FND05.C03_04
