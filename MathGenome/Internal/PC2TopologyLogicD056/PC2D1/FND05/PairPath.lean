import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PairPath
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PairStages

namespace PC2D1.FND05.PairPath
open PairStages Enumeration

private theorem stops {P : ℕ → Prop} (h : ¬ Often P) :
    ∃ t, ∀ s ≥ t, ¬ P s := by
  unfold Often at h
  push Not at h
  exact h

private theorem turn {a : Node} {s} (v : Visits a s) :
    (path s).1.take (a.length+1) = a ++
      [if a.length % 2 = 0 ∧ agreesTo s (state s).2 a.length (readBook (state s).1 a).1 = false
       then true else false] := by
  have h := v.2
  rw [path_take s (Nat.le_succ_of_le v.1)] at h
  rw [path_take s (Nat.succ_le_succ v.1), walk]
  unfold visit
  simp only [← h]
  by_cases hn : a.length % 2 = 0
  · cases hg : agreesTo s (state s).2 a.length (readBook (state s).1 a).1 <;> simp [hn]
  · simp [hn]

theorem existence : Expected.existence := by
  classical
  let next (a : Node) := if Often (TurnsLeft a) then a ++ [false] else a ++ [true]
  let f : ℕ → Node := Nat.rec [] (fun _ a => next a)
  have step (n) : f (n+1) = next (f n) := rfl
  have aux (a : Node) (ha : Often (Visits a)) :
      Often (Visits (next a)) ∧ (¬ Often (TurnsLeft a) → a.length % 2 = 0) := by
    unfold next
    split
    next h =>
      refine ⟨fun t => ?_, fun hn => False.elim (hn h)⟩
      obtain ⟨s,hs,_,he⟩ := h (max t (a.length+1))
      exact ⟨s,by omega,by simp [Visits,he]; omega⟩
    next h =>
      obtain ⟨T,hT⟩ := stops h
      have late (t : ℕ) : ∃ s ≥ t, Visits (a ++ [true]) s ∧ a.length % 2 = 0 := by
        obtain ⟨s,hs,hv⟩ := ha (max (max t T) (a.length+1))
        have he := turn hv
        split at he
        next hc => exact ⟨s,by omega,by simp [Visits,he]; omega,hc.1⟩
        next => exact (hT s (by omega) ⟨hv.1,he⟩).elim
      exact ⟨fun t => (late t).imp fun _ h' => ⟨h'.1,h'.2.1⟩,
        fun _ => (late 0).choose_spec.2.2⟩
  have hv (n) : (f n).length = n ∧ Often (Visits (f n)) := by
    induction n with
    | zero => exact ⟨rfl, fun t => ⟨t,le_rfl,Nat.zero_le _,by change [] = List.take 0 _; simp⟩⟩
    | succ n ih =>
      rw [step]
      exact ⟨by unfold next; split <;> simp [ih.1],(aux _ ih.2).1⟩
  refine ⟨f,rfl,fun n => ⟨(hv n).1,(hv n).2,?_⟩⟩
  rw [step]
  unfold next
  split
  next h => exact .inl ⟨h,rfl⟩
  next h => exact .inr ⟨h,by simpa [(hv n).1] using (aux _ (hv n).2).2 h,rfl⟩

theorem true_take {f} (hf : TruePath f) {j n : ℕ} (h : j ≤ n) :
    (f n).take j = f j := by
  induction n,h using Nat.le_induction with
  | base => exact List.take_of_length_le (hf.2 j).1.le
  | succ n hn ih =>
    have hl : j ≤ (f n).length := by rw [(hf.2 n).1]; exact hn
    rcases (hf.2 n).2.2 with ⟨_,he⟩|⟨_,_,he⟩ <;>
      rw [he,List.take_append_of_le_length hl,ih]

private theorem finiteCut (P : ℕ → ℕ → Prop)
    (h : ∀ j, ∃ T, ∀ s ≥ T, P j s) (n : ℕ) :
    ∃ T, ∀ s ≥ T, ∀ j < n, P j s := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ hj => by omega⟩
  | succ n ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := h n
    refine ⟨max T U,fun s hs j hj => ?_⟩
    by_cases e : j = n
    · subst j; exact hU s (by omega)
    exact hT s (by omega) j (by omega)

private theorem cutoff {f} (hf : TruePath f) (n : ℕ) :
    ∃ T, ∀ s ≥ T, ∀ p t, f n = p ++ true :: t →
      (path s).1.take (p.length+1) ≠ p ++ [false] := by
  have aux (j) : ∃ T, ∀ s ≥ T, ¬ Often (TurnsLeft (f j)) → ¬ TurnsLeft (f j) s := by
    by_cases h : Often (TurnsLeft (f j))
    · exact ⟨0,fun _ _ hn => (hn h).elim⟩
    obtain ⟨t,ht⟩ := stops h
    exact ⟨t,fun s hs _ => ht s hs⟩
  obtain ⟨T,hT⟩ := finiteCut _ aux n
  refine ⟨max T n,fun s hs p t he hl => ?_⟩
  have len := (hf.2 n).1
  rw [he,List.length_append,List.length_cons] at len
  have hp : f p.length = p := by
    rw [← true_take hf (show p.length ≤ n by omega),he,List.take_append_length]
  have hr : f (p.length+1) = p ++ [true] := by
    rw [← true_take hf (show p.length+1 ≤ n by omega),he,List.take_length_add_append]
    simp
  rcases (hf.2 p.length).2.2 with ⟨_,h⟩|⟨h,_,_⟩
  · simp [hr,hp] at h
  · apply hT s (by omega) p.length (by omega) h
    rw [hp]
    exact ⟨by omega,hl⟩

private theorem uniformBook (T : ℕ) : ∃ R : ℕ, ∀ s ≤ T, ∀ a,
    (readBook (state s).1 a).1 ≤ R ∧ (readBook (state s).1 a).2 ≤ R := by
  have one (s : ℕ) : ∃ R : ℕ, ∀ a,
      (readBook (state s).1 a).1 ≤ R ∧ (readBook (state s).1 a).2 ≤ R := by
    let b := (state s).1
    let g := fun z : Node × ℕ × ℕ => max z.2.1 z.2.2
    refine ⟨peak b g,fun a => ?_⟩
    change (readBook b a).1 ≤ _ ∧ (readBook b a).2 ≤ _
    cases he : b.lookup a with
    | none => simp [readBook,he]
    | some v =>
      obtain ⟨p,t,ht,_⟩ := List.lookup_eq_some_iff.mp he
      have h := (peak_le b g _).mp le_rfl (a,v) (by rw [ht]; simp)
      simpa [readBook,he,g] using h
  induction T with
  | zero =>
    obtain ⟨r,h⟩ := one 0
    exact ⟨r,fun s hs => by rw [Nat.eq_zero_of_le_zero hs]; exact h⟩
  | succ T ih =>
    obtain ⟨r,h⟩ := ih
    obtain ⟨u,hu⟩ := one (T+1)
    refine ⟨max r u,fun s hs a => ?_⟩
    rcases Nat.eq_or_lt_of_le hs with rfl|hl
    · have := hu a; omega
    · have := h s (by omega) a; omega

theorem control : Expected.control := by
  intro f hf n
  obtain ⟨T,hT⟩ := cutoff hf n
  obtain ⟨R,hR⟩ := uniformBook T
  have fixed (s) (hs : T ≤ s) (a) (ha : protect a (f n) = true) :
      readBook (state (s+1)).1 a = readBook (state s).1 a := by
    rw [stage_update]
    split
    next h =>
      exfalso
      obtain ⟨hle,he,_,hg⟩ := h
      rcases (rules a (f n)).mp ha with ⟨p,t,hp,rfl⟩|⟨p,t,u,hp,rfl⟩
      · apply hT s hs a t hp
        simpa [hg] using turn (a := a) (s := s) ⟨hle,he⟩
      · apply hT s hs p t hp
        have eq := congrArg (List.take (p.length+1)) he
        rw [List.take_take,min_eq_left (by simp),List.take_length_add_append] at eq
        exact eq.symm
    next => rfl
  have all (s a) (ha : protect a (f n) = true) :
      (readBook (state s).1 a).1 ≤ R ∧ (readBook (state s).1 a).2 ≤ R := by
    induction s with
    | zero => exact hR 0 (Nat.zero_le _) a
    | succ s ih =>
      by_cases h : T ≤ s
      · rw [fixed s h a ha]; exact ih
      exact hR _ (by omega) a
  refine ⟨T,R,?_,all,?_⟩
  · rintro s hs ⟨p,t,u,hp,hu⟩
    apply hT s hs p t hp
    rw [hu,List.take_length_add_append]
    simp
  · intro s
    rw [← book_step,exactBound]
    exact fun a ha => (all _ a ha).2

theorem quiet : Expected.quiet := by
  apply finiteCut (fun m s => ∀ x, action s ≠ some (m,x))
  intro m
  by_cases h : ∃ s x, action s = some (m,x)
  · obtain ⟨s,x,hx⟩ := h
    obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := (selection s).2 m x hx
    refine ⟨s+1,fun t ht y hy => ?_⟩
    have hf := ((selection t).2 m y hy).2.2.1
    rw [(hp t ht).1] at hf
    contradiction
  exact ⟨0,fun s _ x hx => h ⟨s,x,hx⟩⟩

theorem entry_origin {s : ℕ} {z : ℕ × ℕ} (h : z ∈ (state s).2) :
    ∃ t < s, action t = some z := by
  induction s with
  | zero => simp [state] at h
  | succ s ih =>
    rw [entry_step] at h
    cases he : action s with
    | none =>
      rw [he] at h
      obtain ⟨t,ht,ha⟩ := ih h
      exact ⟨t, by omega,ha⟩
    | some w =>
      rw [he] at h
      change z ∈ w :: _ at h
      rcases List.mem_cons.mp h with rfl|hz
      · exact ⟨s,by omega,he⟩
      obtain ⟨t,ht,ha⟩ := ih hz
      exact ⟨t,by omega,ha⟩

theorem diagonal : Expected.diagonal := by
  intro k i hd
  obtain ⟨n,⟨hn,hk,hi⟩,_⟩ := odd_level k i
  subst k i
  have never (s x) (h : action s = some (n,x)) : False := by
    obtain ⟨_,_,_,_,_,_,hg,_,_,hp,_⟩ := (selection s).2 n x h
    simp only [qualifies,Bool.and_eq_true,decide_eq_true_eq] at hg
    have hm : x ∈ finalSet (side n) :=
      Set.mem_iUnion.mpr ⟨s+1,(hp _ (by omega)).2⟩
    have hz := (EnumConversions.memPhi (n/4) x 0).mpr ⟨s,hg.1.2,hg.2⟩
    exact Nat.one_ne_zero (Part.mem_unique ((hd x).1 hm) hz)
  obtain ⟨f,hf⟩ := existence
  obtain ⟨_,R,_,_,hb⟩ := control f hf n
  obtain ⟨x,hx,hpool⟩ := pools.1 (f n) R
  have len := (hf.2 n).1
  have out : x ∉ finalSet (side n) := by
    intro h
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
    obtain ⟨⟨m,y⟩,hm,_,hy⟩ := (mem_set ..).mp hs
    change y = x at hy
    subst y
    obtain ⟨t,_,ht⟩ := entry_origin hm
    obtain ⟨hle,_,_,_,_,hpool',_⟩ := (selection t).2 m x ht
    have eq := congrArg List.length (pools.2 _ _ _ hpool' hpool)
    rw [path_take t (Nat.le_succ_of_le hle),walk_length,len] at eq
    subst m
    exact never t x ht
  obtain ⟨u,hu,hv⟩ := (EnumConversions.memPhi _ _ _).mp ((hd x).2 out)
  obtain ⟨T,hT⟩ := quiet n
  obtain ⟨s,hs,vs⟩ := (hf.2 n).2.1 (max T (max u x))
  unfold Visits at vs
  rw [len] at vs
  have hf0 : flag s n = false := by
    by_contra h
    have h' : flag s n = true := by simpa using h
    obtain ⟨⟨m,y⟩,hm,he⟩ := List.lookup_isSome_iff.mp h'
    have eq : n = m := by simpa using he
    subst m
    obtain ⟨t,_,ht⟩ := entry_origin hm
    exact never t y ht
  have hw : (witness s (path s) n).isSome = true := by
    apply first_exists.mpr
    refine ⟨x,by omega,?_⟩
    obtain ⟨hh,hv'⟩ := BoundedRun.stable _ _ _ s (by omega) hu
    have hr := lt_of_le_of_lt (hb s) hx
    simp [← vs.2,hpool,qualifies,hr,hh,hv',hv]
  have hel : eligible s (state s).2 (path s) n = true := by
    unfold flag at hf0
    simp only [eligible,hn,decide_true,hf0,hw]
    rfl
  cases he : action s with
  | none =>
    rw [(selection s).1.mp he n vs.1] at hel
    contradiction
  | some z =>
    obtain ⟨m,y⟩ := z
    rcases lt_trichotomy m n with h|h|h
    · exact hT s (by omega) m h y he
    · subst m; exact never s y he
    · rw [((selection s).2 m y he).2.2.2.1 n h] at hel
      contradiction

theorem noncomputableSets : Expected.noncomputableSets := by
  rintro i ⟨b,hb,h⟩
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ hb.partrec
  apply diagonal e i
  intro x
  rw [he]
  change (x ∈ finalSet i → 1 ∈ Part.some (b x)) ∧
    (x ∉ finalSet i → 0 ∈ Part.some (b x))
  exact ⟨fun hx => by rw [(h x).1 hx]; exact Part.mem_some _,
    fun hx => by rw [(h x).2 hx]; exact Part.mem_some _⟩

end PC2D1.FND05.PairPath
