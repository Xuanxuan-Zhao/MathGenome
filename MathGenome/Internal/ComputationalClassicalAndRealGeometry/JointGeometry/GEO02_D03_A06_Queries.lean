import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Zero
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Queries
import Mathlib.Algebra.BigOperators.Fin

namespace JointGeometry.CounterQueries

open Specs.JointGeometry.CounterQueries
open Specs.JointGeometry.CounterWords
open Specs.JointGeometry.Amplifier (letter exponent)
open CounterMachine Relation

open private joined_iff_rtc step_append reverse_walk from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Compress
open private Stock stock_add stock_single stock_control inventory_stock inventory_balanced
  decode_inventory force_control pure_control pure_private PureControl amp_blocked
  pure_amplifier port_at_control amp_at_port amp_power instruction_of_mem
  stock_of_add Live from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Zero
open private Live.step Live.at_ordinary from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Zero

set_option maxHeartbeats 1000000

universe u
noncomputable section

abbrev queryRules := @Specs.JointGeometry.CounterQueries.queryRules
abbrev queryWord := @Specs.JointGeometry.CounterQueries.queryWord

variable {Q : Type u} {r : ℕ}
private abbrev W (r : ℕ) (Q : Type u) := Word (QueryAlphabet r Q)
private abbrev E (r : ℕ) := some (exponent r)

private def embedConfig (c : Configuration Q) : Configuration (State Q) :=
  ⟨.inl c.state, c.counts⟩

private theorem embedConfig_injective : Function.Injective (embedConfig (Q := Q)) := by
  intro ⟨q, v⟩ ⟨q', v'⟩ he
  obtain ⟨hq, hv⟩ := Configuration.mk.inj he
  exact congrArg₂ Configuration.mk (Sum.inl.inj hq) hv

variable [Finite Q] (p : Program Q)

private theorem lift_program_step {c d : Configuration Q}
    (h : Spec.step p (E r) c d) :
    Spec.step (extendedProgram p) (E r) (embedConfig c) (embedConfig d) := by
  refine ⟨h.1, ?_⟩
  have hh := h.2
  cases hi : p.instruction c.state with
  | none => simp [hi] at hh
  | some ins =>
    cases ins with
    | increment i q =>
      simp only [hi] at hh
      obtain ⟨hc, rfl⟩ := hh
      simpa [embedConfig, extendedProgram, hi, liftInstruction] using hc
    | decrement i q =>
      simp only [hi] at hh
      obtain ⟨hc, rfl⟩ := hh
      simpa [embedConfig, extendedProgram, hi, liftInstruction] using hc
    | branch i q z =>
      simp only [hi] at hh
      rcases hh with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
      · exact (by simp only [embedConfig, extendedProgram, hi, Option.map_some, liftInstruction]
                  exact Or.inl ⟨hc, trivial⟩)
      · exact (by simp only [embedConfig, extendedProgram, hi, Option.map_some, liftInstruction]
                  exact Or.inr ⟨hc, trivial⟩)

private theorem extended_step {c d : Configuration (State Q)}
    (h : Spec.step (extendedProgram p) (E r) c d) :
    ∃ a b, c = embedConfig a ∧ d = embedConfig b ∧ Spec.step p (E r) a b := by
  rcases c with ⟨q, v⟩
  rcases q with q | q
  · have hv := h.1
    have hh := h.2
    simp only [extendedProgram] at hh
    cases hi : p.instruction q with
    | none => simp [hi] at hh
    | some ins =>
      cases ins with
      | increment i q' =>
        simp only [hi, Option.map_some, liftInstruction] at hh
        obtain ⟨hc, rfl⟩ := hh
        refine ⟨⟨q, v⟩, ⟨q', _⟩, rfl, rfl, hv, ?_⟩
        exact (by simp only [hi]; exact ⟨hc, rfl⟩)
      | decrement i q' =>
        simp only [hi, Option.map_some, liftInstruction] at hh
        obtain ⟨hc, rfl⟩ := hh
        refine ⟨⟨q, v⟩, ⟨q', _⟩, rfl, rfl, hv, ?_⟩
        exact (by simp only [hi]; exact ⟨hc, rfl⟩)
      | branch i qZero qPos =>
        simp only [hi, Option.map_some, liftInstruction] at hh
        rcases hh with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
        · refine ⟨⟨q, v⟩, ⟨qZero, v⟩, rfl, rfl, hv, ?_⟩
          exact (by simp only [hi]; exact Or.inl ⟨hc, trivial⟩)
        · refine ⟨⟨q, v⟩, ⟨qPos, v⟩, rfl, rfl, hv, ?_⟩
          exact (by simp only [hi]; exact Or.inr ⟨hc, trivial⟩)
  · exact h.2.elim

private theorem extended_reach {c : Configuration Q} {d : Configuration (State Q)}
    (h : ReflTransGen (Undirected (extendedProgram p) r) (embedConfig c) d) :
    ∃ b, d = embedConfig b ∧ ReflTransGen (Undirected p r) c b := by
  induction h with
  | refl => exact ⟨c, rfl, .refl⟩
  | tail _ he ih =>
    obtain ⟨b, rfl, hr⟩ := ih
    rcases he with e | e
    · obtain ⟨a, d, ha, rfl, hd⟩ := extended_step p e
      obtain rfl := embedConfig_injective ha
      exact ⟨d, rfl, hr.tail (Or.inl hd)⟩
    · obtain ⟨d, a, rfl, ha, hd⟩ := extended_step p e
      obtain rfl := embedConfig_injective ha
      exact ⟨d, rfl, hr.tail (Or.inr hd)⟩

private theorem directed_of_undirected {c : Configuration Q}
    (h : ReflTransGen (Undirected p r) c (Spec.acceptingConfig p)) :
    ReflTransGen (Spec.step p (E r)) c (Spec.acceptingConfig p) := by
  let target := Spec.acceptingConfig p
  have halt (d) : ¬ Spec.step p (E r) target d := by
    intro he
    have hh := he.2
    simp [target, Spec.acceptingConfig, p.accepting_halts] at hh
  have invariant {a b : Configuration Q} (e : Spec.step p (E r) a b) :
      ReflTransGen (Spec.step p (E r)) a target ↔
        ReflTransGen (Spec.step p (E r)) b target := by
    refine ⟨fun ha => ?_, fun hb => hb.head e⟩
    rcases ha.cases_head with hEq | ⟨d, hd, ht⟩
    · exact (halt b (hEq ▸ e)).elim
    · obtain rfl := Program.step_deterministic p _ _ _ _ e hd
      exact ht
  have aux {a b : Configuration Q} (hh : ReflTransGen (Undirected p r) a b) :
      ReflTransGen (Spec.step p (E r)) a target ↔
        ReflTransGen (Spec.step p (E r)) b target := by
    induction hh with
    | refl => rfl
    | tail _ e ih =>
      exact ih.trans (e.elim (fun e => invariant e) (fun e => (invariant e).symm))
  exact (aux h).mpr .refl

private abbrev token (s : Control (State Q)) : W r Q := letter (controlLetter s)

private abbrev power (i : Fin 3) : W r Q :=
  Finsupp.single (complementLetter i) (exponent r)

private def suffix (i : Fin 3) : W r Q :=
  if i = 0 then power 1 + power 2 else if i = 1 then power 2 else 0

private abbrev ProgramLive (w : W r Q) :=
  Live (extendedProgram p) r (embedConfig (Spec.initialConfig p)) w

private abbrev endpointToken (accept : Bool) : W r Q :=
  token (.inl (.inl (endpointState p accept)))

private abbrev phase (accept : Bool) (i : Fin 3) (t : Fin 2) : W r Q :=
  privatePort (chainState accept i) false t i

private abbrev middleToken (accept : Bool) (i : Fin 3) : W r Q :=
  token (.inl (chainState accept i))

private abbrev AmpWalk (x y : W r Q) :=
  ReflTransGen (Word.Step (amplifierRules r (State Q))) x y

/-- At a chain state, adding the remaining complement powers recovers an
ordinary program word that is reachable from the initial configuration. During
an amplifier excursion the same invariant is stored at the current link’s F port. -/
private inductive QueryLive : W r Q → Prop
  | program {w} : ProgramLive p w → QueryLive w
  | middle (s : Bool) (i : Fin 3) (w : W r Q) :
      Stock w → ProgramLive p (endpointToken p s + (w + (power i + suffix i))) →
      QueryLive (middleToken s i + w)
  | privatePhase (s : Bool) (i : Fin 3) (w z : W r Q) :
      Stock w → ProgramLive p (endpointToken p s + (w + suffix i)) →
      AmpWalk (phase s i 1 + w) z → QueryLive z

private theorem program_pure {z : W r Q} (h : ProgramLive p z) :
    (∃ q : Q, PureControl (.inl (.inl q)) z) ∨
      (∃ (q : Q) (s : Bool), PureControl (.inr (.inl q, s)) z) := by
  cases h with
  | ordinary q w hw hb hr =>
    obtain ⟨b, he, _⟩ := extended_reach p hr
    have hq : q = Sum.inl b.state := congrArg Configuration.state he
    subst q
    exact Or.inl ⟨_, pure_control _ hw⟩
  | testing q qZero qPos i side w z hi hw hb hr hp =>
    cases q with
    | inl q => exact Or.inr ⟨q, side, pure_amplifier (pure_private _ _ _ _ hw) hp⟩
    | inr q => cases hi

private theorem QueryLive.at_middle {s : Bool} {i : Fin 3} {w : W r Q}
    (h : QueryLive p (middleToken s i + w)) :
    Stock w ∧ ProgramLive p (endpointToken p s + (w + (power i + suffix i))) := by
  generalize he : middleToken s i + w = z at h
  have force {c : Control (State Q)} (hc : PureControl c z) :
      c = .inl (chainState s i) :=
    force_control hc (d := 0) rfl (by simpa only [add_zero] using he.symm)
  cases h with
  | program hp =>
    rcases program_pure p hp with ⟨q, hq⟩ | ⟨q, b, hq⟩
    · cases Sum.inl.inj (force hq)
    · cases force hq
  | middle s' i' a ha hl =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (force (pure_control _ ha))))
    obtain rfl := add_left_cancel he
    exact ⟨ha, hl⟩
  | privatePhase s' i' a z ha hl hh =>
    cases force (pure_amplifier (pure_private _ _ _ _ ha) hh)

private theorem QueryLive.at_endpoint {q : Q} {w : W r Q}
    (h : QueryLive p (token (.inl (.inl q)) + w)) :
    ProgramLive p (token (.inl (.inl q)) + w) := by
  generalize he : token (.inl (.inl q)) + w = z at h
  have force {c : Control (State Q)} (hc : PureControl c z) : c = .inl (.inl q) :=
    force_control hc (d := 0) rfl (by simpa only [add_zero] using he.symm)
  cases h with
  | program hp => exact he ▸ hp
  | middle s i a ha hl => cases Sum.inl.inj (force (pure_control _ ha))
  | privatePhase s i a z ha hl hh =>
    cases force (pure_amplifier (pure_private _ _ _ _ ha) hh)

private theorem QueryLive.at_phase {s : Bool} {i : Fin 3} {t : Fin 2} {w : W r Q}
    (h : QueryLive p (phase s i t + w)) :
    ∃ a, Stock a ∧ ProgramLive p (endpointToken p s + (a + suffix i)) ∧
      ((t = 1 ∧ w = a) ∨ (t = 0 ∧ a = w + power i)) := by
  generalize he : phase s i t + w = z at h
  have force {c : Control (State Q)} (hc : PureControl c z) :
      c = .inr (chainState s i, false) :=
    force_control hc (port_at_control t i _) he.symm
  cases h with
  | program hp =>
    rcases program_pure p hp with ⟨q, hq⟩ | ⟨q, b, hq⟩
    · cases force hq
    · cases (Prod.mk.inj (Sum.inr.inj (force hq))).1
  | middle s' i' a ha hl => cases force (pure_control _ ha)
  | privatePhase s' i' a z ha hl hh =>
    obtain ⟨hc, _, _, hport⟩ := amp_at_port ha (he.symm ▸ hh)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hc)
    exact ⟨a, ha, hl, hport⟩

omit [Finite Q] in
private theorem stock_power (i : Fin 3) : Stock (power i : W r Q) :=
  stock_single ⟨i, Or.inr rfl⟩

private theorem stage_start (s : Bool) (i : Fin 3) (w : W r Q) :
    QueryLive p (middleToken s i + w) ↔ QueryLive p (phase s i 0 + w) := by
  constructor
  · intro h
    obtain ⟨hw, hl⟩ := h.at_middle
    exact .privatePhase s i (w + power i) _ (stock_add hw (stock_power i))
      (by simpa only [add_assoc] using hl) (reverse_walk (amp_power _ _ _ _))
  · intro h
    obtain ⟨a, ha, hl, hh⟩ := h.at_phase
    rcases hh with ⟨ht, _⟩ | ⟨_, rfl⟩
    · simp at ht
    · exact .middle s i w (stock_of_add (by simpa only [add_comm] using ha))
        (by simpa only [add_assoc] using hl)

private theorem stage_finish_at_next (s : Bool) (i : Fin 3) (w : W r Q) :
    QueryLive p (phase s i 1 + w) ↔
      (Stock w ∧ ProgramLive p (endpointToken p s + (w + suffix i))) := by
  constructor
  · intro h
    obtain ⟨a, ha, hl, hh⟩ := h.at_phase
    rcases hh with ⟨_, rfl⟩ | ⟨ht, _⟩
    · exact ⟨ha, hl⟩
    · simp at ht
  · rintro ⟨hw, hl⟩
    exact .privatePhase s i w _ hw hl .refl

private theorem stage_end (s : Bool) (i : Fin 3) (w : W r Q) :
    QueryLive p (phase s i 1 + w) ↔
      QueryLive p (token (.inl (nextChainState p s i)) + w) := by
  rw [stage_finish_at_next]
  fin_cases i
  · change (Stock w ∧ ProgramLive p (endpointToken p s + (w + (power 1 + power 2)))) ↔
      QueryLive p (middleToken s 1 + w)
    exact ⟨fun h => .middle s 1 w h.1 h.2, fun h => h.at_middle⟩
  · change (Stock w ∧ ProgramLive p (endpointToken p s + (w + power 2))) ↔
      QueryLive p (middleToken s 2 + w)
    exact ⟨fun h => .middle s 2 w h.1 (by simpa [suffix] using h.2),
      fun h => ⟨h.at_middle.1, by simpa [suffix] using h.at_middle.2⟩⟩
  · change (Stock w ∧ ProgramLive p (endpointToken p s + (w + 0))) ↔
      QueryLive p (endpointToken p s + w)
    rw [add_zero]
    exact ⟨fun h => .program h.2, fun h => ⟨(Live.at_ordinary (h.at_endpoint)).1, h.at_endpoint⟩⟩

private def RealControl : Control (State Q) → Prop
  | .inl (.inl _) | .inr (.inl _, _) => True
  | _ => False

private def RealSide (w : W r Q) : Prop :=
  ∃ (s : Control (State Q)) (v : W r Q), RealControl s ∧
    v (controlLetter s) = 0 ∧ w = token s + v

omit [Finite Q] in
private theorem real_token (q : Q) : RealSide (token (.inl (.inl q)) : W r Q) :=
  ⟨.inl (.inl q), 0, trivial, rfl, (add_zero _).symm⟩

omit [Finite Q] in
private theorem real_port (q : Q) (b : Bool) (t : Fin 2) (i : Fin 3) :
    RealSide (privatePort (.inl q) b t i : W r Q) :=
  ⟨.inr (.inl q, b), port t i, trivial, port_at_control t i _, rfl⟩

omit [Finite Q] in
private theorem real_stock (q : Q) {w : W r Q} (hw : Stock w) :
    RealSide (token (.inl (.inl q)) + w) :=
  ⟨.inl (.inl q), w, trivial, stock_control hw _, rfl⟩

private theorem real_rule {pair : W r Q × W r Q}
    (h : pair ∈ programRules r (extendedProgram p)) :
    RealSide pair.1 ∧ RealSide pair.2 := by
  obtain ⟨q, hq⟩ := instruction_of_mem (extendedProgram p) h
  cases q with
  | inr q => simp [extendedProgram, instructionRules] at hq
  | inl q =>
    cases hi : p.instruction q with
    | none => simp [extendedProgram, hi, instructionRules] at hq
    | some ins =>
      cases ins with
      | increment i q' =>
        simp [extendedProgram, hi, liftInstruction, instructionRules] at hq
        subst pair
        exact ⟨real_stock q (stock_single ⟨i, Or.inr rfl⟩),
          real_stock q' (stock_single ⟨i, Or.inl rfl⟩)⟩
      | decrement i q' =>
        simp [extendedProgram, hi, liftInstruction, instructionRules] at hq
        subst pair
        exact ⟨real_stock q (stock_single ⟨i, Or.inl rfl⟩),
          real_stock q' (stock_single ⟨i, Or.inr rfl⟩)⟩
      | branch i qZero qPos =>
        simp only [extendedProgram, hi, Option.map_some, liftInstruction, instructionRules,
          zeroRules, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨real_stock q (stock_single ⟨i, Or.inl rfl⟩),
            real_stock qPos (stock_single ⟨i, Or.inl rfl⟩)⟩
        · exact ⟨real_token q, real_port q false 1 i⟩
        · exact ⟨real_port q false 0 i, real_port q true 0 i⟩
        · exact ⟨real_port q true 1 i, real_token qZero⟩

private theorem exclude_program {s : Control (State Q)} {x y : W r Q}
    (hn : ¬ RealControl s) (hs : PureControl s x)
    (h : Word.Step (programRules r (extendedProgram p)) x y) : False := by
  obtain ⟨pair, hm, a, he⟩ := h
  have kill {w : W r Q} (hw : RealSide w) (he : x = w + a) : False := by
    obtain ⟨c, v, hc, hv, rfl⟩ := hw
    exact hn ((force_control hs hv he).symm ▸ hc)
  exact he.elim (fun h => kill (real_rule p hm).1 h.1) (fun h => kill (real_rule p hm).2 h.1)

private theorem QueryLive.base_step {x y : W r Q} (hx : QueryLive p x)
    (h : Word.Step (rules r (extendedProgram p)) x y) : QueryLive p y := by
  cases hx with
  | program hp => exact .program (Live.step hp h)
  | middle s i w hw hl =>
    rcases step_append.mp h with h | h
    · exact (amp_blocked _ hw h).elim
    · exact (exclude_program p (s := .inl (chainState s i)) id (pure_control _ hw) h).elim
  | privatePhase s i w z hw hl hh =>
    rcases step_append.mp h with h | h
    · exact .privatePhase s i w y hw hl (hh.tail h)
    · exact (exclude_program p (s := .inr (chainState s i, false)) id
        (pure_amplifier (pure_private _ _ _ _ hw) hh) h).elim

private theorem QueryLive.step {x y : W r Q} (hx : QueryLive p x)
    (h : Word.Step (queryRules r p) x y) : QueryLive p y := by
  rcases step_append.mp h with h | ⟨pair, hm, a, he⟩
  · exact QueryLive.base_step p hx h
  obtain ⟨s, _, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hm
  have pair_iff : QueryLive p (pair.1 + a) ↔ QueryLive p (pair.2 + a) := by
    simp only [chainLinks, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact stage_start p s i a
    · exact stage_end p s i a
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pair_iff.mp hx
  · exact pair_iff.mpr hx

omit [Finite Q] in
private theorem inventory_zero :
    inventory (Q := State Q) r (fun _ => 0) = (power 0 + (power 1 + power 2) : W r Q) := by
  simp [inventory, Fin.sum_univ_succ]

private theorem endpoint_word (s : Bool) :
    endpointToken p s + (power 0 + suffix 0) =
      configurationWord r (embedConfig (if s then Spec.acceptingConfig p else Spec.initialConfig p)) := by
  cases s <;> simp [configurationWord, embedConfig, Spec.initialConfig, Spec.acceptingConfig,
    endpointToken, token, endpointState, inventory_zero, suffix]

private theorem initial_live : QueryLive p (queryWord r false) := by
  have hl : ProgramLive p (configurationWord r (embedConfig (Spec.initialConfig p))) := by
    apply Live.ordinary
    · exact inventory_stock _
    · exact inventory_balanced (fun _ => Nat.zero_le _)
    · rw [decode_inventory]
  rw [← add_zero (queryWord r false)]
  apply QueryLive.middle (s := false) (i := 0)
  · exact fun _ hn => (hn rfl).elim
  · rw [zero_add, endpoint_word]
    exact hl

private theorem reaches_accepting (h : QueryLive p (queryWord r true)) :
    ReflTransGen (Undirected p r) (Spec.initialConfig p) (Spec.acceptingConfig p) := by
  have hh : QueryLive p (middleToken true 0 + (0 : W r Q)) := by simpa only [add_zero, queryWord, Specs.JointGeometry.CounterQueries.queryWord] using h
  obtain ⟨_, hl⟩ := hh.at_middle
  rw [zero_add, endpoint_word] at hl
  have hr := (Live.at_ordinary hl).2.2
  rw [decode_inventory] at hr
  obtain ⟨b, hb, hreach⟩ := extended_reach p hr
  obtain rfl := embedConfig_injective hb
  exact hreach

private theorem base_walk {x y : W r Q}
    (h : ReflTransGen (Word.Step (rules r (extendedProgram p))) x y) :
    ReflTransGen (Word.Step (queryRules r p)) x y :=
  h.lift id (fun _ _ hs => step_append.mpr (Or.inl hs))

private theorem chain_walk (s : Bool) (i : Fin 3) (w : W r Q) :
    ReflTransGen (Word.Step (queryRules r p)) (middleToken s i + w)
      (token (.inl (nextChainState p s i)) + (w + power i)) := by
  have hs : s ∈ [false, true] := by cases s <;> simp
  have hi : i ∈ ([0, 1, 2] : List (Fin 3)) := by fin_cases i <;> simp
  have rule {pair : W r Q × W r Q} (hm : pair ∈ chainLinks r p s i) (a : W r Q) :
      Word.Step (queryRules r p) (pair.1 + a) (pair.2 + a) :=
    step_append.mpr (Or.inr ⟨pair, List.mem_flatMap.mpr ⟨s, hs,
      List.mem_flatMap.mpr ⟨i, hi, hm⟩⟩, a, Or.inl ⟨rfl, rfl⟩⟩)
  have ampPath : ReflTransGen (Word.Step (rules r (extendedProgram p)))
      (phase s i 0 + w) (phase s i 1 + (w + power i)) :=
    (amp_power (chainState s i) false i w).lift id (fun _ _ e => step_append.mpr (Or.inl e))
  exact ((ReflTransGen.single (rule (pair := (middleToken s i, phase s i 0))
    (by simp [chainLinks]) w)).trans
      (base_walk p ampPath)).tail
    (rule (pair := (phase s i 1, token (.inl (nextChainState p s i))))
      (by simp [chainLinks]) (w + power i))

private theorem enter (s : Bool) :
    ReflTransGen (Word.Step (queryRules r p)) (queryWord r s)
      (configurationWord r (embedConfig (if s then Spec.acceptingConfig p else Spec.initialConfig p))) := by
  have h₀ := chain_walk (r := r) p s 0 0
  have h₁ := chain_walk (r := r) p s 1 (0 + power 0)
  have h₂ := chain_walk (r := r) p s 2 ((0 + power 0) + power 1)
  have h := (h₀.trans h₁).trans h₂
  rw [← endpoint_word]
  change ReflTransGen _ (middleToken s 0) (endpointToken p s + (power 0 + (power 1 + power 2)))
  change ReflTransGen _ (middleToken s 0 + 0) (endpointToken p s + ((0 + power 0) + power 1 + power 2)) at h
  simpa only [zero_add, add_zero, add_assoc] using h

theorem queryReachability : QueryReachability.{u} := by
  intro Q _ p r
  constructor
  · intro h
    have stable {w} (walk : ReflTransGen (Word.Step (queryRules r p)) (queryWord r false) w) :
        QueryLive p w := by
      induction walk with
      | refl => exact initial_live p
      | tail _ edge ih => exact QueryLive.step p ih edge
    exact directed_of_undirected p (reaches_accepting p (stable (joined_iff_rtc.mp h)))
  · intro h
    have lift : ReflTransGen (Undirected (extendedProgram p) r)
        (embedConfig (Spec.initialConfig p)) (embedConfig (Spec.acceptingConfig p)) :=
      h.lift embedConfig (fun _ _ hs => Or.inl (lift_program_step p hs))
    have hm := CounterWords.configurationReachability (extendedProgram p) r
      (embedConfig (Spec.initialConfig p)) (embedConfig (Spec.acceptingConfig p))
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    have hw := base_walk p (joined_iff_rtc.mp (hm.mpr lift))
    exact joined_iff_rtc.mpr (((enter p false).trans hw).trans (reverse_walk (enter p true)))

end
end JointGeometry.CounterQueries
