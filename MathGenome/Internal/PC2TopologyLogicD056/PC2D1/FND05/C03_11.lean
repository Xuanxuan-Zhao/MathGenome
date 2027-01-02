import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02

namespace PC2D1.FND05.C03_11
open Oracle OracleBlocks FND04 PairData Pair Encodable
noncomputable section

@[simp] private theorem unpackWord (s : List Bool) : word (encode s) = s := by
  simp [word]
theorem coding : Expected.coding := by
  intro e s
  simp [questions]

private theorem wordPR : Primrec word :=
  Primrec.option_getD.comp Primrec.decode (.const [])

private def trial (z n : ℕ) : Option ℕ :=
  let s := word (sndT z)
  let t := word (fstT n)
  if s = t.take s.length then
    bif (phiPrefixStage (fstT z) t (fstT z) (sndT n)).isSome
    then some (fstT n) else none
  else none

private theorem trialPR : Primrec₂ trial := by
  have s : Primrec (fun p : ℕ × ℕ => word (sndT p.1)) := wordPR.comp (sndT_pr.comp .fst)
  have t : Primrec (fun p : ℕ × ℕ => word (fstT p.2)) := wordPR.comp (fstT_pr.comp .snd)
  have e : Primrec (fun p : ℕ × ℕ => fstT p.1) := fstT_pr.comp .fst
  have hsim := Oracle.primitive.1.comp (e.pair (t.pair (e.pair (sndT_pr.comp .snd))))
  have hb := Primrec.cond (Primrec.option_isSome.comp hsim)
    (Primrec.option_some.comp (fstT_pr.comp .snd)) (.const none)
  have hc := Primrec.eq.comp s (Primrec.list_take.comp (Primrec.list_length.comp s) t)
  exact Primrec.ite hc hb (.const none)

private theorem trialSound {z n w} (h : w ∈ trial z n) :
    word (sndT z) <+: word w ∧ (phiPrefix (fstT z) (word w) (fstT z)).Dom := by
  unfold trial at h
  dsimp only at h
  split at h
  · next he =>
      cases hh : phiPrefixStage (fstT z) (word (fstT n)) (fstT z) (sndT n) with
      | none => simp [hh] at h
      | some y =>
        simp [hh] at h
        subst w
        exact ⟨List.prefix_iff_eq_take.mpr he,
          ((mem_eval_iff _ _ _ y).mpr ⟨_,hh⟩).1⟩
  · simp at h

private theorem trialDom (z) : (Nat.rfindOpt (trial z)).Dom ↔ z ∈ questions := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n,w,h⟩
    exact ⟨_,trialSound h⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp h
    obtain ⟨s,hs⟩ := (mem_eval_iff ..).mp hy
    change phiPrefixStage (fstT z) t (fstT z) s = some y at hs
    refine ⟨pairT (encode t) s,encode t,?_⟩
    simp [trial, hs, ← List.prefix_iff_eq_take, ht]

theorem extensionCE : Expected.extensionCE := by
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ (Partrec.rfindOpt trialPR.to_comp)
  refine ⟨e,Set.ext fun z => ?_⟩
  change (Register.phi e z).Dom ↔ _
  rw [he]
  exact trialDom z

theorem emptyUndecidable : Expected.emptyUndecidable := by
  intro h
  obtain ⟨e,he⟩ := (EnumConversions.ceBridgeProof {x | ¬ Q x []}).mpr h.not.to_re
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  let a := k e
  have ha : ∀ t, (phiPrefix a t a).Dom ↔ ¬ Q a [] := by
    intro t
    unfold phiPrefix a
    rw [(hk e).2]
    exact Set.ext_iff.mp he _
  have hn : ¬ Q a [] := by
    rintro ⟨t,ht,hc⟩
    exact (ha t).mp hc ⟨t,ht,hc⟩
  exact hn ⟨[],List.prefix_rfl,(ha []).mpr hn⟩

theorem jointUndecidable : Expected.jointUndecidable := by
  rintro ⟨b,hb,h⟩
  apply emptyUndecidable
  apply (EnumConversions.decisionBridgeProof {x | Q x []}).mp
  refine ⟨_,hb.comp (pairT_pr.comp .id (.const (encode ([] : List Bool)))).to_comp,fun x => ?_⟩
  simpa [questions,show word 0 = [] from unpackWord []] using h (pairT x (encode ([] : List Bool)))

private abbrev R (X : Set ℕ) (f : ℕ → ℕ) := functionReducible f X
variable {X : Set ℕ} {f g : ℕ → ℕ}

private theorem liftPartial {p : ℕ → Part ℕ} (hp : Partrec p)
    (h : ∀ x, f x ∈ p x) : R X f := by
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ hp
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  refine ⟨k e,fun x => ?_⟩
  rw [phi,(hk e).2,he]
  exact h x

private theorem liftComp (hf : Computable f) : R X f :=
  liftPartial hf.partrec (fun _ => Part.mem_some _)

private theorem compose (hf : R X f) (hg : R X g) : R X (fun x => f (g x)) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  refine ⟨c j i,fun x => ?_⟩
  rw [hc,Part.eq_some_iff.mpr (hj x),Part.bind_some]
  exact hi _

private theorem combine (hf : R X f) (hg : R X g) : R X (fun x => pairT (f x) (g x)) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  obtain ⟨c,hc⟩ := (composition (phi i) (phi j) ⟨i,fun _ _ => rfl⟩ ⟨j,fun _ _ => rfl⟩).2
  refine ⟨c,fun x => ?_⟩
  simp [hc,Part.eq_some_iff.mpr (hi x),Part.eq_some_iff.mpr (hj x)]

private theorem manyToTuring {A B} (h : Enumeration.ManyOne A B) : turingLE A B := by
  obtain ⟨u,hu,h⟩ := h
  have eq : characteristic A = fun x => characteristic B (u x) := by
    funext x
    by_cases hx : x ∈ A
    · simp [characteristic,bit,hx,(h x).mp hx]
    · simp [characteristic,bit,hx,mt (h x).mpr hx]
  unfold turingLE
  rw [eq]
  exact compose (turingLE.refl B) (liftComp hu)

theorem extensionK : Expected.extensionK := by
  obtain ⟨e,he⟩ := extensionCE
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  have h : enumerable questions ∅ := by
    apply (RelativeEnumeration.presentations _ _).1.mpr
    refine ⟨k e,Set.ext fun x => ?_⟩
    change (phi (k e) ∅ x).Dom ↔ _
    rw [phi,(hk e).2]
    exact Set.ext_iff.mp he x
  obtain ⟨u,hu,_⟩ := (C03_02.jumpResults.1 ∅).2.1 questions h
  exact manyToTuring ⟨u,hu⟩

private def guardedTrial (u n : ℕ) : Option ℕ :=
  if sndT u = 0 then some (sndT (fstT u)) else trial (fstT u) n

private theorem guardedPR : Primrec₂ guardedTrial :=
  Primrec.ite (Primrec.eq.comp (sndT_pr.comp .fst) (.const 0))
    (Primrec.option_some.comp (sndT_pr.comp (fstT_pr.comp .fst)))
    (trialPR.comp (fstT_pr.comp .fst) .snd)

private def ask (z : ℕ) := pairT z (characteristic questions z)

private theorem totalSearch (z) : (Nat.rfindOpt (guardedTrial (ask z))).Dom := by
  by_cases h : z ∈ questions
  · have eq : guardedTrial (ask z) = trial z := by
      funext n
      simp [guardedTrial,ask,characteristic,bit,h]
    rw [eq]
    exact (trialDom z).mpr h
  · rw [Nat.rfindOpt_dom]
    exact ⟨0,sndT z,by simp [guardedTrial,ask,characteristic,bit,h]⟩

private def pick (z : ℕ) := (Nat.rfindOpt (guardedTrial (ask z))).get (totalSearch z)

private theorem pickSpec (z) :
    word (sndT z) <+: word (pick z) ∧
    (z ∈ questions → (phiPrefix (fstT z) (word (pick z)) (fstT z)).Dom) := by
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (Part.get_mem (totalSearch z))
  change pick z ∈ guardedTrial (ask z) n at hn
  by_cases h : z ∈ questions
  · simp [guardedTrial,ask,characteristic,bit,h] at hn
    have ht := trialSound (z := z) (n := n) (w := pick z) hn
    exact ⟨ht.1,fun _ => ht.2⟩
  · simp [guardedTrial,ask,characteristic,bit,h] at hn
    rw [hn]
    exact ⟨List.prefix_rfl,fun h' => (h h').elim⟩

private theorem pickR (hx : turingLE K X) : R X pick := by
  have ha : R X ask := combine (liftComp Computable.id) (turingLE.trans extensionK hx)
  obtain ⟨i,hi⟩ := ha
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ (Partrec.rfindOpt guardedPR.to_comp)
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  refine ⟨c i (k e),fun x => ?_⟩
  rw [hc,Part.eq_some_iff.mpr (hi x),Part.bind_some,phi,(hk e).2,he]
  exact Part.get_mem (totalSearch x)

private theorem recR {a : ℕ → ℕ} (hg : R X g)
    (hs : ∀ n, a (n+1) = g (pairT n (a n))) : R X a := by
  obtain ⟨i,hi⟩ := compose hg (liftComp sndT_pr.to_comp)
  obtain ⟨d,hd⟩ := OracleBlocks.recursion (fun _ _ => Part.some (a 0)) (phi i)
    (basic.1 _ (Primrec.const _)) ⟨i,fun _ _ => rfl⟩
  have h (n : ℕ) : iteration (fun _ _ => Part.some (a 0)) (phi i) X 0 n = Part.some (a n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iteration,ih,Part.bind_some,Part.eq_some_iff.mpr (hi _),hs]
      simp
  obtain ⟨j,hj⟩ := basic.1 _ (pairT_pr.comp (.const 0) Primrec.id)
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  refine ⟨c j d,fun n => ?_⟩
  rw [hc,hj,Part.bind_some,hd]
  simpa using (Part.eq_some_iff.mp (h n))

private def stem (B : Set ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => word (pick (pairT n (encode (stem B n)))) ++ [bit B n]

private def code (B : Set ℕ) (n : ℕ) := pairT n (encode (stem B n))
private def middle (B : Set ℕ) (n : ℕ) := word (pick (code B n))
private def path (B : Set ℕ) := unionOracle (Set.range (stem B))

variable (B : Set ℕ)

private theorem stepEq (n) : stem B (n+1) = middle B n ++ [bit B n] := by
  rw [stem]; rfl

private theorem extendsStem (n) : stem B n <+: middle B n := by
  simpa [middle,code] using (pickSpec (code B n)).1

private theorem nested {i j : ℕ} (h : i ≤ j) : stem B i <+: stem B j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    rw [stepEq]
    exact ih.trans ((extendsStem B j).trans (List.prefix_append _ _))

private theorem linear : ∀ s ∈ Set.range (stem B), ∀ t ∈ Set.range (stem B),
    s <+: t ∨ t <+: s := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (le_total i j).imp (nested B) (nested B)

private theorem growth (n) : n ≤ (stem B n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [stepEq,List.length_append]
    exact Nat.succ_le_succ (ih.trans (extendsStem B n).length_le)

private theorem readBit (n) : bit (path B) (middle B n).length = bit B n := by
  have h := union_extends _ (linear B) _ ⟨n+1,rfl⟩ (middle B n).length
    (by simp [stepEq])
  simpa [path,full,finite,stepEq] using h

private theorem persist {s t : List Bool} (hp : s <+: t) {e : ℕ}
    (h : (phiPrefix e s e).Dom) : (phiPrefix e t e).Dom := by
  obtain ⟨n,hn⟩ : ∃ n, haltsAt e (finite s) e n := h
  refine ⟨n,?_⟩
  have he := replay_halt e (finite s) (finite t) e n hn (by
    intro q hq
    have hv := stage_agrees e (finite s) e n q hq
    have hl : q.1 < s.length := by
      by_contra! hh
      rw [finite,List.getElem?_eq_none hh] at hv
      contradiction
    obtain ⟨l,rfl⟩ := hp
    rw [finite,List.getElem?_append_left hl]
    exact hv) n
  unfold haltsAt
  rw [← he]
  exact hn

private theorem answer (e) : e ∈ jump (path B) ↔ code B e ∈ questions := by
  have hc := chain _ (linear B) (fun n => ⟨_,⟨n,rfl⟩,growth B n⟩) e e
  change (phi e (unionOracle _) e).Dom ↔ _
  constructor
  · intro h
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp h
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := (hc y).mp hy
    simp [questions,code]
    exact ⟨stem B (max e j),nested B (le_max_left _ _),
      persist (nested B (le_max_right _ _)) hj.1⟩
  · intro h
    have hp : (phiPrefix e (middle B e) e).Dom := by
      simpa [middle,code] using (pickSpec (code B e)).2 h
    have ht : (phiPrefix e (stem B (e+1)) e).Dom :=
      persist (by rw [stepEq]; exact List.prefix_append _ _) hp
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ht
    exact ((hc y).mpr ⟨_,⟨e+1,rfl⟩,hy⟩).1

private def appendBit (u : ℕ) :=
  encode (word (fstT u) ++ [decide (sndT u = 1)])

private theorem appendPR : Primrec appendBit :=
  Primrec.encode.comp (Primrec.list_append.comp (wordPR.comp fstT_pr)
    (Primrec.list_cons.comp (Primrec.eq.decide.comp sndT_pr (.const 1)) (.const [])))

/-- Either source of bits suffices to replay every stage. -/
private theorem replayR (hx : turingLE K X) {r : ℕ → ℕ} (hr : R X r)
    (he : ∀ n, r (code B n) = characteristic B n) : R X (code B) := by
  have hs : R X (fun n => encode (stem B n)) := by
    apply recR (compose (liftComp appendPR.to_comp) (combine (pickR hx) hr))
    intro n
    change encode (stem B (n+1)) = appendBit (pairT (pick (code B n)) (r (code B n)))
    rw [stepEq,he]
    simp [appendBit,middle,characteristic]
  exact combine (liftComp Computable.id) hs

private theorem forward (hb : turingLE K B) : turingLE (jump (path B)) B := by
  have hr : R B (code B) :=
    replayR B hb (compose (turingLE.refl B) (liftComp fstT_pr.to_comp))
      (fun n => by simp [code])
  have he : characteristic (jump (path B)) = fun n => characteristic questions (code B n) := by
    funext n
    by_cases h : n ∈ jump (path B)
    · simp [characteristic,bit,h,(answer B n).mp h]
    · simp [characteristic,bit,h,mt (answer B n).mpr h]
  unfold turingLE
  rw [he]
  exact compose (turingLE.trans extensionK hb) hr

private theorem recover : turingLE B (Oracle.join (path B) K) := by
  let X := Oracle.join (path B) K
  have hx : turingLE K X := leJoinRight _ _
  let r := fun z => characteristic (path B) (word (pick z)).length
  have hr : R X r := compose (leJoinLeft (path B) K)
    (compose (liftComp (Primrec.list_length.comp wordPR).to_comp) (pickR hx))
  have he (n) : r (code B n) = characteristic B n := congrArg Bool.toNat (readBit B n)
  have h := compose hr (replayR B hx hr he)
  rw [show (fun n => r (code B n)) = characteristic B from funext he] at h
  exact h

private theorem joinBelowJump (A : Set ℕ) : turingLE (Oracle.join A K) (jump A) := by
  have hz : turingLE ∅ A := by
    have he : characteristic ∅ = fun _ => 0 := by funext n; simp [characteristic,bit]
    unfold turingLE
    rw [he]
    exact liftComp (.const _)
  exact joinLE (C03_02.belowJump A) (manyToTuring (C03_02.jumpResults.2 ∅ A hz))

theorem inversion : Expected.inversion := by
  intro Y hy
  have h₁ := forward Y hy
  have h₂ := recover Y
  have h₃ := joinBelowJump (path Y)
  exact ⟨path Y,⟨turingLE.trans h₁ h₂,h₃⟩,⟨turingLE.trans h₃ h₁,h₂⟩⟩

end
end PC2D1.FND05.C03_11
