import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PairAgreement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PairStages

namespace PC2D1.FND05.PairAgreement
open PairStages Oracle StageApprox
noncomputable section

variable {a : Node} {s t b x : ℕ} {f : ℕ → ℕ}

theorem changeRecord (a : Node) (s : ℕ) :
    (Expands a s → height a (s+1) = height a s + 1 ∧
      barrier a (s+1) = max (barrier a s) (uses s (state s).2 a.length (height a s))) ∧
    (¬ Expands a s → height a (s+1) = height a s ∧ barrier a (s+1) = barrier a s) := by
  constructor <;> intro h <;>
    simp only [height, barrier, stage_update] <;>
    simp only [Expands, Visits, height, and_assoc] at h <;> first | rw [ite_eq_left h]; exact ⟨rfl,rfl⟩ | rw [ite_eq_right h]; exact ⟨rfl,rfl⟩

theorem growth (a : Node) (s : ℕ) :
    height a s < height a (s+1) ↔ Expands a s := by
  by_cases h : Expands a s
  · simp [((changeRecord a s).1 h).1,h]
  · simp [((changeRecord a s).2 h).1,h]

theorem monotonicity (a : Node) : Monotone (height a) ∧ Monotone (barrier a) := by
  have step (s : ℕ) : height a s ≤ height a (s+1) ∧ barrier a s ≤ barrier a (s+1) := by
    by_cases h : Expands a s
    · obtain ⟨e,g⟩ := (changeRecord a s).1 h
      simp [e,g]
    · obtain ⟨e,g⟩ := (changeRecord a s).2 h
      simp [e,g]
  exact ⟨monotone_nat_of_le_succ fun s => (step s).1,
    monotone_nat_of_le_succ fun s => (step s).2⟩

private theorem finiteBound {P : ℕ → ℕ → Prop}
    (h : ∀ x, ∃ b, ∀ s ≥ b, P x s) (m : ℕ) :
    ∃ b, ∀ s ≥ b, ∀ x ≤ m, P x s := by
  induction m with
  | zero =>
    obtain ⟨b,hb⟩ := h 0
    exact ⟨b, fun s hs x hx => (Nat.eq_zero_of_le_zero hx).symm ▸ hb s hs⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := h (m+1)
    refine ⟨max b c, fun s hs x hx => ?_⟩
    rcases Nat.eq_or_lt_of_le hx with rfl|hl
    · exact hc s (by omega)
    · exact hb s (by omega) x (by omega)

theorem visible (hf : Common a f) (x : ℕ) :
    ∃ b, ∀ s ≥ b, ∀ i, value a s x i = some (f x) := by
  have one (i : Bool) := eventual _ _ (presentation i) _ _ _ (hf x i)
  obtain ⟨_,_,b,hb⟩ := one false
  obtain ⟨_,_,c,hc⟩ := one true
  refine ⟨max b c, fun s hs i => ?_⟩
  cases i
  · exact (hb s (by omega)).1
  · exact (hc s (by omega)).1

theorem expansions : Expected.expansions := by
  intro a f he hv hf
  have more (b : ℕ) : ∃ s ≥ b, Expands a s := by
    by_contra! hn
    have fixed (s) (hs : b ≤ s) : height a s = height a b := by
      induction s, hs using Nat.le_induction with
      | base => rfl
      | succ s hs ih => exact (((changeRecord a s).2 (hn s hs)).1).trans ih
    obtain ⟨c,hc⟩ := finiteBound (visible hf) (height a b)
    obtain ⟨s,hs,vs⟩ := hv (max b c)
    refine hn s (by omega) ⟨vs,he,(agreement ..).1.mpr ?_⟩
    rw [fixed s (by omega)]
    exact fun x hx => ⟨f x,hc s (by omega) x hx⟩
  intro b x
  induction x with
  | zero =>
    obtain ⟨s,hs,h⟩ := more b
    exact ⟨s,hs,h,lt_of_le_of_lt (Nat.zero_le _) ((growth ..).mpr h)⟩
  | succ x ih =>
    obtain ⟨s,hs,_,hx⟩ := ih
    obtain ⟨t,ht,h⟩ := more (s+1)
    have := (monotonicity a).1 ht
    have := (growth ..).mpr h
    exact ⟨t,by omega,h,by omega⟩

theorem agreed (h : Expands a s) (hx : x < height a (s+1)) :
    ∃ y, ∀ i, value a s x i = some y := by
  rw [((changeRecord ..).1 h).1] at hx
  exact (agreement ..).1.mp h.2.2 x (by omega)

theorem quietStart
    (hl : ∃ b : ℕ, ∀ s ≥ b, ¬ LeftOf (path s).1 a) : ∃ b, Quiet a b := by
  have once (n : ℕ) : ∃ b : ℕ, ∀ s ≥ b, ∀ x, action s ≠ some (n,x) := by
    by_cases h : ∃ s x, action s = some (n,x)
    · obtain ⟨s,x,h⟩ := h
      obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := (selection s).2 n x h
      refine ⟨s+1, fun t ht y hy => ?_⟩
      have h0 := ((selection t).2 n y hy).2.2.1
      exact Bool.false_ne_true (h0.symm.trans (hp t ht).1)
    · exact ⟨0,fun s _ x hx => h ⟨s,x,hx⟩⟩
  obtain ⟨b,hb⟩ := finiteBound once a.length
  obtain ⟨c,hc⟩ := hl
  refine ⟨max a.length (max b c), fun s hs => ⟨by omega,hc s (by omega),?_⟩⟩
  intro n x hx
  exact lt_of_not_ge fun hn => hb s (by omega) n hn x hx


private theorem compareNodes (a d : Node) (h : a.length < d.length) :
    LeftOf d a ∨ LeftOf a d ∨ ∃ i t, d = a ++ i :: t := by
  induction a generalizing d with
  | nil =>
    cases d with
    | nil => simp at h
    | cons i t => exact Or.inr (Or.inr ⟨i,t,rfl⟩)
  | cons i a ih =>
    cases d with
    | nil => simp at h
    | cons j d =>
      by_cases e : i = j
      · subst j
        rcases ih d (by simpa using h) with ⟨p,t,u,rfl,rfl⟩|⟨p,t,u,rfl,rfl⟩|⟨k,t,rfl⟩
        · exact Or.inl ⟨i::p,t,u,rfl,rfl⟩
        · exact Or.inr (Or.inl ⟨i::p,t,u,rfl,rfl⟩)
        · exact Or.inr (Or.inr ⟨k,t,rfl⟩)
      · cases i <;> cases j
        · contradiction
        · exact Or.inr (Or.inl ⟨[],a,d,rfl,rfl⟩)
        · exact Or.inl ⟨[],d,a,rfl,rfl⟩
        · contradiction

theorem protectedEntry (hq : Quiet a b) (he : a.length % 2 = 0)
    (hs : b ≤ s) (hn : ¬ Expands a s) {n z : ℕ} (act : action s = some (n,z)) :
    barrier a (s+1) < z := by
  obtain ⟨hl,hleft,hgt⟩ := hq s hs
  obtain ⟨hle,_,_,_,_,_,_,_,respect,_⟩ := (selection s).2 n z act
  have ha := hgt n z act
  apply respect a
  apply (rules ..).mpr
  have len : (path s).1.length = s+1 := walk_length ..
  rcases compareNodes a ((path s).1.take n) (by rw [List.length_take,len]; omega) with
    ⟨p,t,u,hd,ea⟩|⟨p,t,u,ea,hd⟩|⟨i,t,hd⟩
  · exfalso
    apply hleft
    refine ⟨p,t ++ (path s).1.drop n,u,?_,ea⟩
    simpa [hd] using (List.take_append_drop n (path s).1).symm
  · exact Or.inr ⟨p,u,t,hd,ea⟩
  cases i
  · have eq : (walk s (state s) a.length).1 = a := by
      rw [← path_take s (by omega), ← min_eq_left (show a.length ≤ n by omega), ← List.take_take, hd]
      simp
    have vs : Visits a s := ⟨hl,by rw [path_take s (by omega),eq]⟩
    have no : agreesTo s (state s).2 a.length (height a s) ≠ true :=
      fun h => hn ⟨vs,he,h⟩
    have bad : (walk s (state s) (a.length+1)).1 = a ++ [false] := by
      rw [← path_take s (by omega), ← min_eq_left (show a.length+1 ≤ n from ha), ← List.take_take,hd]
      rw [List.take_length_add_append]; rfl
    unfold height at no
    simp [walk,visit,eq,he,no] at bad
  · exact Or.inl ⟨a,t,hd,rfl⟩

private theorem idle {r : ℕ} (h : action r = none) (i) : sets i (r+1) = sets i r := by
  unfold sets
  rw [entry_step,h]
  rfl

theorem untouched (s : ℕ) : ∃ i, sets i (s+1) = sets i s := by
  cases h : action s with
  | none => exact ⟨false,idle h _⟩
  | some p =>
    obtain ⟨n,z⟩ := p
    obtain ⟨_,_,_,_,_,_,_,_,_,_,upd⟩ := (selection s).2 n z h
    exact ⟨!(side n),by rw [upd]; simp⟩

theorem survival : Expected.survival := by
  intro a b hq s hs es t ht et gap
  obtain ⟨i,hi⟩ := untouched s
  have same (r : ℕ) (hr : s ≤ r) (hrt : r ≤ t) (k : ℕ) (hk : k < barrier a (s+1)) :
      k ∈ sets i s ↔ k ∈ sets i r := by
    induction r,hr using Nat.le_induction with
    | base => rfl
    | succ r hr ih =>
      rcases hr.eq_or_lt with rfl|h
      · rw [hi]
      refine (ih (by omega)).trans ?_
      cases e : action r with
      | none => rw [idle e]
      | some p =>
        obtain ⟨n,z⟩ := p
        have hz := protectedEntry hq es.2.1 (by omega) (gap r h hrt) e
        have hm : barrier a (s+1) ≤ barrier a (r+1) := (monotonicity a).2 (Nat.succ_le_succ hr)
        have ne : k ≠ z := by omega
        obtain ⟨_,_,_,_,_,_,_,_,_,_,upd⟩ := (selection r).2 n z e
        rw [upd]
        split <;> simp [ne]
  refine ⟨i,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := agreed es hx
  let u := use (stage (index a.length i) (full (sets i s)) x s).log
  have hu : u ≤ barrier a (s+1) := by
    obtain ⟨eh,eb⟩ := (changeRecord ..).1 es
    rw [eh] at hx
    rw [eb]
    exact ((agreement s (state s).2 a.length (height a s)).2 _).mp (le_max_right ..) x (by omega) i
  have seen : Seen (sets i s) (index a.length i) x s y u := ⟨hy i,rfl⟩
  have keep (r) (hr : s ≤ r) (hrt : r ≤ t) :
      Seen (sets i r) (index a.length i) x r y u :=
    seen.transfer (fun k hk => same r hr hrt k (lt_of_lt_of_le hk hu)) hr
  refine ⟨y,u,hu,keep,?_⟩
  obtain ⟨w,hw⟩ := agreed et (lt_of_lt_of_le hx ((monotonicity a).1 (Nat.succ_le_succ ht.le)))
  have e : w = y := Option.some.inj ((hw i).symm.trans (keep t ht.le le_rfl).1)
  subst w
  exact fun j => ⟨hy j,hw j⟩


theorem stable {s t : ℕ} (hq : Quiet a b) (hs : b ≤ s) (es : Expands a s)
    (ht : s < t) (et : Expands a t) (hx : x < height a (s+1)) (i : Bool) :
    value a s x i = value a t x i := by
  by_cases mid : ∃ r, s < r ∧ r < t ∧ Expands a r
  · obtain ⟨r,hr,hrt,er⟩ := mid
    have hx' := lt_of_lt_of_le hx ((monotonicity a).1 (Nat.succ_le_succ hr.le))
    exact (stable hq hs es hr er hx i).trans (stable hq (hs.trans hr.le) er hrt et hx' i)
  · obtain ⟨_,h⟩ := survival a b hq s hs es t ht et
      (fun r hr hrt er => mid ⟨r,hr,hrt,er⟩)
    obtain ⟨_,_,_,_,v⟩ := h x hx
    exact (v i).1.trans (v i).2.symm
termination_by t - s
decreasing_by all_goals omega

theorem searchPartial (a : Node) (b : ℕ) : Partrec (search a b) := by
  have hp : Primrec (height a) :=
    Primrec.fst.comp (readBook_pr.comp (Primrec.fst.comp state_pr) (.const a))
  have hv : Primrec (fun p : ℕ × ℕ => value a p.2 p.1 false) := by
    apply (output_pr.comp (trial_pr (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
      (Primrec.snd.comp (state_pr.comp .snd)) (.const a.length) .fst (.const false))).of_eq
    intro p
    exact trial_output ..
  unfold search
  apply Partrec.rfindOpt
  have h : Primrec (fun p : ℕ × ℕ => height a (p.2+1)) := hp.comp (Primrec.succ.comp .snd)
  exact (Primrec.ite ((Primrec.nat_le.comp (.const b) .snd).and
    ((Primrec.nat_lt.comp (hp.comp .snd) h).and (Primrec.nat_lt.comp .fst h)))
    hv (.const none)).to_comp

theorem computes : Expected.computes := by
  intro a f he hv hl hf
  obtain ⟨b,hq⟩ := quietStart hl
  have correct (s) (hs : b ≤ s) (es : Expands a s) (x) (hx : x < height a (s+1)) (i) :
      value a s x i = some (f x) := by
    obtain ⟨c,hc⟩ := visible hf x
    obtain ⟨t,ht,et,_⟩ := expansions a f he hv hf (max (s+1) c) x
    exact (stable hq hs es (by omega : s < t) et hx i).trans (hc t (by omega) i)
  have eq : search a b = fun x => Part.some (f x) := by
    funext x
    apply Part.eq_some_iff.mpr
    have dom : (search a b x).Dom := by
      obtain ⟨s,hs,es,hx⟩ := expansions a f he hv hf b x
      apply Nat.rfindOpt_dom.mpr
      refine ⟨s,f x,?_⟩
      simp [hs,(growth ..).mpr es,hx,correct s hs es x hx false]
    let y := (search a b x).get dom
    have hy : y ∈ search a b x := ⟨dom,rfl⟩
    obtain ⟨s,hs⟩ := Nat.rfindOpt_spec hy
    have e : y = f x := by
      split at hs
      · rename_i h
        rw [correct s h.1 ((growth ..).mp h.2.1) x h.2.2 false] at hs
        exact (Option.some.inj hs).symm
      · simp at hs
    exact e ▸ hy
  refine ⟨⟨b,hq,correct,eq⟩,?_⟩
  have hp := searchPartial a b
  rw [eq] at hp
  exact hp

end
end PC2D1.FND05.PairAgreement
