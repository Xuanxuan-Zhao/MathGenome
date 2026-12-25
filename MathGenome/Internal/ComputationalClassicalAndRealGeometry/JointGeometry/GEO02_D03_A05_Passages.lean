import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Levels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Passages
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

namespace JointGeometry.Amplifier.Passages

open Specs.JointGeometry.Amplifier.Passages
open Relation (ReflTransGen)

private theorem forward_sums {e t x y} (h : Forward e t x y) :
    HasSums e x ↔ HasSums e y := by
  cases h <;> simp only [HasSums, sums] <;> omega

theorem stepSums {e t x y} (h : Step e t x y) :
    HasSums e x ↔ HasSums e y :=
  h.elim forward_sums (fun h => (forward_sums h).symm)

theorem joinedSums {e t x y} (h : Joined e t x y) (hx : HasSums e x) :
    HasSums e y := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact (stepSums h).mp ih

theorem countTable : CountTable := by
  intro e t x y h hx
  have hy := joinedSums h hx
  refine ⟨hy, ?_⟩
  have hfirst := hy.1
  cases hbox : y.box <;> simp [hbox, sums] at hfirst <;> omega

theorem entryExit : EntryExit := by
  intro e t x y hx h
  rcases h with h | h <;> cases h <;>
    simp [HasSums, sums] at hx <;>
    simp [boundary] <;> obtain ⟨_, _⟩ := hx <;> omega

private def potential (e : ℕ) (x : Config) : ℤ :=
  let k := match x.box with
    | .s4 | .F => e
    | _ => x.n4
  (x.upper : ℤ) - e * k - x.n3 + (if x.box = .f3 then (e : ℤ) else 0)

private theorem forward_potential {e x y} (h : Forward e true x y)
    (hx : HasSums e x) : potential e x = potential e y := by
  cases h <;>
    simp [HasSums, sums] at hx <;>
    simp [potential, tradeAmount, Nat.cast_add, mul_add] <;>
    obtain ⟨hfirst, hsecond⟩ := hx <;>
    omega

private theorem joined_potential {e x y} (h : Joined e true x y)
    (hx : HasSums e x) : potential e x = potential e y := by
  induction h with
  | refl => rfl
  | tail path step ih =>
    have hm := joinedSums path hx
    exact ih.trans (step.elim (fun f => forward_potential f hm)
      (fun f => (forward_potential f ((forward_sums f).mpr hm)).symm))

theorem boundaryInvariant : BoundaryInvariant := by
  intro e x y hbx hby hx h
  have hy := joinedSums h hx
  have hpot := joined_potential h hx
  have hx3 : x.n3 = 0 := by
    obtain ⟨_, hsum⟩ := hx
    rcases hbx with hb | hb <;> simp [hb, sums] at hsum <;> omega
  have hy3 : y.n3 = 0 := by
    obtain ⟨_, hsum⟩ := hy
    rcases hby with hb | hb <;> simp [hb, sums] at hsum <;> omega
  rcases hbx with hbx | hbx <;> rcases hby with hby | hby <;>
    simpa [potential, hbx, hby, hx3, hy3] using hpot

private theorem forward_joined {e t x y} (h : Forward e t x y) : Joined e t x y :=
  ReflTransGen.single (Or.inl h)

private theorem reverse_joined {e t x y} (h : Forward e t y x) : Joined e t x y :=
  ReflTransGen.single (Or.inr h)

theorem joinedSymm {e t x y} (h : Joined e t x y) : Joined e t y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.head (step.elim Or.inr Or.inl)

private theorem trades (e : ℕ) (t : Bool) (a b c d m j : ℕ) :
    Joined e t ⟨.f2, a, b + j, c, d, m⟩
      ⟨.f2, a, b, c + j, d, m + j * tradeAmount t⟩ := by
  induction j generalizing b with
  | zero => simpa using (ReflTransGen.refl (r := Step e t) (a := ⟨.f2,a,b,c,d,m⟩))
  | succ j ih =>
    have h := ih (b + 1)
    have hlast := forward_joined (Forward.trade (e := e) (tagged := t)
      a b (c + j) d (m + j * tradeAmount t))
    simpa [Nat.add_right_comm b 1 j, Nat.succ_mul, Nat.add_assoc] using h.trans hlast

theorem forwardPassage : ForwardPassage := by
  intro e k m t hk
  have hk' : e - k = (e - (k + 1)) + 1 := by omega
  rw [show boundary .s2 e k m = ⟨.s2, e - (k+1) + 1,0,0,k,m⟩ by simp [boundary, hk']]
  let a := e - (k + 1)
  have h₁ := forward_joined (Forward.macro2 (e := e) (tagged := t) (a+1) 0 0 k m)
  have h₂ : Joined e t ⟨.f2,a+1,e,0,k,m⟩
      ⟨.f2,a+1,0,e,k,m+e*tradeAmount t⟩ := by simpa using trades e t (a+1) 0 0 k m e
  have h₃ := forward_joined (Forward.transfer (e := e) (tagged := t)
    a 0 e k (m+e*tradeAmount t))
  have h₄ := reverse_joined (Forward.macro3 (e := e) (tagged := t)
    a 0 0 (k+1) (m+e*tradeAmount t))
  simp only [Nat.zero_add] at h₁ h₄
  simpa [boundary, a] using ((h₁.trans h₂).trans h₃).trans h₄

private theorem fromS (e : ℕ) (t : Bool) (m : ℕ) :
    Joined e t (endS m) (boundary .s2 e 0 m) := by
  have h₁ := forward_joined (Forward.enterS (e := e) (tagged := t) 0 0 0 0 m)
  have h₂ := forward_joined (Forward.macro1 (e := e) (tagged := t) 0 0 0 0 m)
  have h₃ := forward_joined (Forward.enterMiddle (e := e) (tagged := t) e 0 0 0 m)
  simp only [Nat.zero_add] at h₂
  simpa [endS, boundary] using (h₁.trans h₂).trans h₃

private theorem toF (e : ℕ) (t : Bool) (m : ℕ) :
    Joined e t (boundary .s2 e e m) (endF m) := by
  have h₁ := reverse_joined (Forward.reset (e := e) (tagged := t) 0 0 0 e m)
  have h₂ := forward_joined (Forward.exitMiddle (e := e) (tagged := t) 0 0 0 e m)
  have h₃ := reverse_joined (Forward.macro4 (e := e) (tagged := t) 0 0 0 0 m)
  have h₄ := forward_joined (Forward.exitF (e := e) (tagged := t) 0 0 0 0 m)
  simp only [Nat.zero_add] at h₃
  simpa [endF, boundary] using ((h₁.trans h₂).trans h₃).trans h₄

theorem cross (e : ℕ) (t : Bool) (m : ℕ) :
    Joined e t (endS m) (endF (m + e * (e * tradeAmount t))) := by
  have iterate (k : ℕ) (hk : k ≤ e) :
      Joined e t (endS m) (boundary .s2 e k (m + k * (e * tradeAmount t))) := by
    induction k with
    | zero => simpa using fromS e t m
    | succ k ih =>
      have hp := forwardPassage e k (m + k * (e * tradeAmount t)) t (by omega)
      have hr := forward_joined (Forward.reset (e := e) (tagged := t)
        (e - (k+1)) 0 0 (k+1) ((m + k * (e * tradeAmount t)) + e * tradeAmount t))
      simpa [boundary, Nat.succ_mul, Nat.add_assoc] using
        ((ih (by omega)).trans hp).trans hr
  exact (iterate e le_rfl).trans (toF e t _)

theorem taggedEndpoints : TaggedEndpoints := by
  intro e m n
  have hs (l : ℕ) : HasSums e (endS l) := by simp [HasSums, endS, sums]
  have hf (l : ℕ) : HasSums e (endF l) := by simp [HasSums, endF, sums]
  have hSF : Joined e true (endS m) (endF n) ↔ n = m + e ^ 2 := by
    constructor
    · intro h
      have hp := joined_potential h (hs m)
      simp [potential, endS, endF, pow_two] at hp ⊢
      exact_mod_cast (show (n : ℤ) = m + (e : ℤ) * e by omega)
    · rintro rfl
      simpa [tradeAmount, pow_two] using cross e true m
  refine ⟨hSF, ⟨fun h => hSF.mp (joinedSymm h), fun h => joinedSymm (hSF.mpr h)⟩, ?_, ?_⟩
  · constructor
    · intro h
      simpa [potential, endS] using joined_potential h (hs m)
    · rintro rfl
      exact .refl
  · constructor
    · intro h
      simpa [potential, endF] using joined_potential h (hf m)
    · rintro rfl
      exact .refl

private def OnEntrySide (x : Config) : Prop :=
  (x.box = .S ∨ x.box = .s1 ∨ x.box = .f1) ∧ x.n4 = 0 ∧ x.upper = 0

private theorem entry_or_stays {e x y} (hx : HasSums e x)
    (hs : OnEntrySide x) (h : Step e false x y) :
    y = boundary .s2 e 0 0 ∨ OnEntrySide y := by
  rcases h with h | h <;> cases h <;>
    simp [OnEntrySide] at hs ⊢ <;> try exact Or.inr hs
  rename_i a b c d m
  simp [HasSums, sums] at hx
  obtain ⟨hfirst, hsecond⟩ := hx
  obtain ⟨rfl, rfl⟩ := hs
  have ha : a = e := by omega
  have hb : b = 0 := by omega
  have hc : c = 0 := by omega
  simp [boundary, ha, hb, hc]

private theorem entry_on_chain {e : ℕ} {l : List Config} {x : Config}
    (hchain : (x :: l).IsChain (Step e false))
    (hlast : (x :: l).getLast? = some (endF 0))
    (hx : HasSums e x) (hs : OnEntrySide x) :
    boundary .s2 e 0 0 ∈ x :: l := by
  induction l generalizing x with
  | nil =>
    simp at hlast
    subst x
    simp [OnEntrySide, endF] at hs
  | cons y ys ih =>
    obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hchain
    rcases entry_or_stays hx hs hxy with h | h
    · subst y
      simp
    · have hlast' : (y :: ys).getLast? = some (endF 0) := by simpa using hlast
      exact List.mem_cons_of_mem _ (ih htail hlast' ((stepSums hxy).mp hx) h)

theorem finalPassages : FinalPassages := by
  intro e
  refine ⟨by simpa [tradeAmount] using cross e false 0, ?_⟩
  intro vertices h
  rcases h with ⟨hhead, hlast, hchain⟩
  cases vertices with
  | nil => simp at hhead
  | cons x rest =>
    simp at hhead
    subst x
    exact entry_on_chain hchain hlast (by simp [HasSums, endS, sums])
      (by simp [OnEntrySide, endS])


section WordCorrespondence

open Specs.JointGeometry.WordDefs (Word)

variable {β : Type*}

private theorem template_forward {e t x y} :
    Forward e t x y ↔ ∃ p ∈ templates e t, ∃ d, x = addCounts p.1 d ∧ y = addCounts p.2 d := by
  constructor
  · intro h
    cases h <;> rename_i a b c d m
    · refine ⟨(⟨.S,0,0,0,0,0⟩,⟨.s1,0,0,0,0,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts]
    · refine ⟨(⟨.f1,0,0,0,0,0⟩,⟨.s2,0,0,0,0,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts]
    · refine ⟨(⟨.f2,1,0,0,0,0⟩,⟨.f3,0,0,0,1,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts, Nat.add_comm]
    · refine ⟨(⟨.s3,0,0,0,0,0⟩,⟨.s2,0,0,0,0,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts]
    · refine ⟨(⟨.s3,0,0,0,0,0⟩,⟨.f4,0,0,0,0,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts]
    · refine ⟨(⟨.s4,0,0,0,0,0⟩,⟨.F,0,0,0,0,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts]
    · refine ⟨(⟨.s1,0,0,0,0,0⟩,⟨.f1,e,0,0,0,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts, Nat.add_comm]
    · refine ⟨(⟨.s2,0,0,0,0,0⟩,⟨.f2,0,e,0,0,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts, Nat.add_comm]
    · refine ⟨(⟨.s3,0,0,0,0,0⟩,⟨.f3,0,0,e,0,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts, Nat.add_comm]
    · refine ⟨(⟨.s4,0,0,0,0,0⟩,⟨.f4,0,0,0,e,0⟩), by simp [templates, regularTemplates],
        ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;> simp [addCounts, Nat.add_comm]
    · refine ⟨tradeTemplate t, by simp [templates], ⟨.S,a,b,c,d,m⟩, ?_, ?_⟩ <;>
        simp [tradeTemplate, addCounts, Nat.add_comm]
  · rintro ⟨p, hp, d, rfl, rfl⟩
    simp only [templates, regularTemplates, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.enterS (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.enterMiddle (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.transfer (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.reset (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.exitMiddle (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.exitF (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.macro1 (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.macro2 (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.macro3 (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.macro4 (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper
    · simpa [addCounts, tradeTemplate, Nat.add_comm] using
        Forward.trade (e := e) (tagged := t) d.n1 d.n2 d.n3 d.n4 d.upper

private theorem template_none {e : ℕ} {p : Config × Config} (hp : p ∈ templates e false) :
    p.1.upper = 0 ∧ p.2.upper = 0 := by
  simp only [templates, regularTemplates, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨rfl, rfl⟩

private theorem configWord_addCounts (active : Option β) (x d : Config) :
    configWord active (addCounts x d) =
      configWord active x + (counterWord d + meterWord active d.upper) := by
  cases active <;>
    simp [configWord, counterWord, addCounts, meterWord, Finsupp.single_add] <;> abel

private theorem state_apply (active : Option β) (x : Config) (i : Fin 4) :
    configWord active x (stateLetter i) = if x.box.state = i then 1 else 0 := by
  classical
  cases active <;> cases h : x.box.tag <;>
    simp [configWord, boxWord, counterWord, meterWord, stateLetter, tagLetter, countLetter,
      upperLetter, h, Finsupp.single_apply]

private theorem tag_apply (active : Option β) (x : Config) (i : Fin 4) :
    configWord active x (tagLetter i) = if x.box.tag = some i then 1 else 0 := by
  classical
  cases active <;> cases h : x.box.tag <;>
    simp [configWord, boxWord, counterWord, meterWord, stateLetter, tagLetter, countLetter,
      upperLetter, h, Finsupp.single_apply]

private theorem count_apply (active : Option β) (x : Config) (i : Fin 4) :
    configWord active x (countLetter i) = x.count i := by
  cases active <;> cases h : x.box.tag <;> fin_cases i <;>
    simp [configWord, boxWord, counterWord, meterWord, stateLetter, tagLetter, countLetter,
      upperLetter, Config.count, h]

private theorem upper_apply (i : β) (x : Config) :
    configWord (some i) x (upperLetter i) = x.upper := by
  cases h : x.box.tag <;>
    simp [configWord, boxWord, counterWord, meterWord, stateLetter, tagLetter, countLetter,
      upperLetter, h]

private theorem box_eq_of_eval {active : Option β} {x p : Config}
    {frame ctx : Word (VisibleLetter β)} (hf : IsFrame active frame)
    (h : configWord active x + frame = configWord active p + ctx) :
    x.box = p.box := by
  have hs := congrArg (fun w : Word (VisibleLetter β) => w (stateLetter p.box.state)) h
  simp only [Finsupp.add_apply, state_apply, hf.1, add_zero, ite_true, eq_self] at hs
  have he : x.box.state = p.box.state := by
    by_contra hn
    simp [hn] at hs
    omega
  cases hp : p.box.tag with
  | none =>
    cases hx : x.box <;> cases hb : p.box <;> simp_all [Box.state, Box.tag]
  | some i =>
    have ht := congrArg (fun w : Word (VisibleLetter β) => w (tagLetter i)) h
    simp only [Finsupp.add_apply, tag_apply, hf.2.1, add_zero, hp, ite_true, eq_self] at ht
    have ht' : x.box.tag = some i := by
      by_contra hn
      simp [hn] at ht
      omega
    have htags : x.box.tag = p.box.tag := ht'.trans hp.symm
    clear hp ht ht' hs h hf
    cases hx : x.box <;> cases hb : p.box <;> simp_all [Box.state, Box.tag]

private theorem decompose {active : Option β} {x p : Config}
    {frame ctx : Word (VisibleLetter β)} (hf : IsFrame active frame)
    (hu : active = none → p.upper = 0)
    (h : configWord active x + frame = configWord active p + ctx) :
    ∃ d, x = addCounts p d ∧ ctx = (counterWord d + meterWord active d.upper) + frame := by
  have hbox := box_eq_of_eval hf h
  have hc (i : Fin 4) : x.count i = p.count i + ctx (countLetter i) := by
    simpa only [Finsupp.add_apply, count_apply, hf.2.2.1, add_zero] using
      congrArg (fun w : Word (VisibleLetter β) => w (countLetter i)) h
  let m := active.elim x.upper fun i => ctx (upperLetter i)
  have hm : x.upper = p.upper + m := by
    cases active with
    | none => simp [m, hu rfl]
    | some i =>
      simpa only [m, Option.elim_some, Finsupp.add_apply, upper_apply,
        hf.2.2.2 i (by simp), add_zero] using
        congrArg (fun w : Word (VisibleLetter β) => w (upperLetter i)) h
  let d : Config := ⟨.S,ctx (countLetter 0),ctx (countLetter 1),
    ctx (countLetter 2),ctx (countLetter 3),m⟩
  have he : x = addCounts p d := by
    cases x
    cases p
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    simp [Config.count] at h0 h1 h2 h3
    simp_all [addCounts, d]
  refine ⟨d, he, ?_⟩
  rw [he, configWord_addCounts, add_assoc] at h
  exact (add_left_cancel h).symm

theorem stepCorrespondence : StepCorrespondence := by
  intro β e active x w frame hf
  constructor
  · rintro ⟨r, hr, ctx, h⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hnone : active = none → p.1.upper = 0 ∧ p.2.upper = 0 := by
      intro he
      subst active
      exact template_none hp
    rcases h with ⟨hx, hw⟩ | ⟨hx, hw⟩
    · obtain ⟨d, hxd, hctx⟩ := decompose hf (fun h => (hnone h).1) hx
      exact ⟨addCounts p.2 d, Or.inl (template_forward.mpr ⟨p, hp, d, hxd, rfl⟩),
        by rw [hw, hctx, configWord_addCounts, add_assoc]⟩
    · obtain ⟨d, hxd, hctx⟩ := decompose hf (fun h => (hnone h).2) hx
      exact ⟨addCounts p.1 d, Or.inr (template_forward.mpr ⟨p, hp, d, rfl, hxd⟩),
        by rw [hw, hctx, configWord_addCounts, add_assoc]⟩
  · rintro ⟨y, h, rfl⟩
    rcases h with h | h <;>
      obtain ⟨p, hp, d, rfl, rfl⟩ := template_forward.mp h <;>
      refine ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩,
        (counterWord d + meterWord active d.upper) + frame, ?_⟩ <;>
      simp only [configWord_addCounts, add_assoc, true_and, or_true, true_or]

private theorem regular_upper_zero {e : ℕ} {p : Config × Config}
    (hp : p ∈ regularTemplates e) : p.1.upper = 0 ∧ p.2.upper = 0 :=
  template_none (List.mem_append_left _ hp)

private theorem configWord_regular (active : Option β) {x : Config} (h : x.upper = 0) :
    configWord active x = configWord none x := by
  cases active <;> simp [configWord, meterWord, h]

private theorem tagged_catalyst_apply (i j : Fin 4) :
    taggedCatalyst i (upperLetter (.inr j)) = if i = j then 1 else 0 := by
  classical
  simp [taggedCatalyst, upperLetter, Finsupp.single_apply]

private theorem no_upper_tag (i j : Fin 4) (x : Config) :
    configWord (β := UpperCountsAndTags) (some (.inl i)) x (upperLetter (.inr j)) = 0 := by
  cases h : x.box.tag <;>
    simp [configWord, boxWord, stateLetter, tagLetter, countLetter, upperLetter,
      counterWord, meterWord, h]

private theorem tagged_catalyst_frame (i : Fin 4) {frame : Word (VisibleLetter UpperCountsAndTags)}
    (hf : IsTaggedFrame i frame) : IsFrame (some (.inl i)) (taggedCatalyst i + frame) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · simpa [taggedCatalyst, upperLetter, stateLetter] using hf.1.1 j
  · simpa [taggedCatalyst, upperLetter, tagLetter] using hf.1.2.1 j
  · simpa [taggedCatalyst, upperLetter, countLetter] using hf.1.2.2.1 j
  · intro j hj
    have hi : j = Sum.inl i := by simpa [eq_comm] using hj
    subst j
    have hz := hf.1.2.2.2 (.inl i) (by simp)
    simpa [taggedCatalyst, upperLetter] using hz

theorem taggedStepCorrespondence : TaggedStepCorrespondence := by
  intro e i x w frame hf
  let active : Option UpperCountsAndTags := some (.inl i)
  have regular (p : Config × Config) (hp : p ∈ regularTemplates e) :
      (configWord none p.1, configWord none p.2) ∈ visibleRules e active := by
    have hu := regular_upper_zero hp
    exact List.mem_map.mpr ⟨p, List.mem_append_left _ hp,
      by simp [configWord_regular active hu.1, configWord_regular active hu.2]⟩
  constructor
  · rintro ⟨r, hr, ctx, h⟩
    have hs : Specs.JointGeometry.WordDefs.Step (visibleRules e active)
        (configWord active x + (taggedCatalyst i + frame)) w := by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact ⟨_, regular p hp, ctx, by simpa [taggedConfigWord, active, add_assoc] using h⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
        have hj : j = i := by
          by_contra hn
          rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
            have hh := congrArg (fun w : Word (VisibleLetter UpperCountsAndTags) =>
              w (upperLetter (.inr j))) hx <;>
            simp [taggedTrade, taggedConfigWord, no_upper_tag, tagged_catalyst_apply,
              hf.2, Ne.symm hn] at hh <;> omega
        subst j
        refine ⟨(configWord active (tradeTemplate true).1,
          configWord active (tradeTemplate true).2), ?_, taggedCatalyst i + ctx, ?_⟩
        · exact List.mem_map.mpr ⟨tradeTemplate true, by simp [templates, active], rfl⟩
        · simpa [taggedTrade, taggedConfigWord, active, add_assoc] using h
    obtain ⟨y, hxy, hy⟩ := (stepCorrespondence e active x w _
      (tagged_catalyst_frame i hf)).mp hs
    exact ⟨y, hxy, by simpa [taggedConfigWord, active, add_assoc] using hy⟩
  · rintro ⟨y, h, rfl⟩
    rcases h with h | h <;>
      obtain ⟨p, hp, d, rfl, rfl⟩ := template_forward.mp h
    all_goals
      rcases List.mem_append.mp hp with hr | ht
      · have hu := regular_upper_zero hr
        refine ⟨(configWord none p.1, configWord none p.2), List.mem_append_left _
          (List.mem_map.mpr ⟨p, hr, rfl⟩),
          counterWord d + meterWord active d.upper + taggedCatalyst i + frame, ?_⟩
        simp [taggedConfigWord, active, configWord_addCounts, add_assoc,
          configWord_regular (some (.inl i) : Option UpperCountsAndTags) hu.1,
          configWord_regular (some (.inl i) : Option UpperCountsAndTags) hu.2]
      · simp only [List.mem_singleton] at ht
        subst p
        refine ⟨taggedTrade i, List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩),
          counterWord d + meterWord active d.upper + frame, ?_⟩
        simp [taggedTrade, taggedConfigWord, active, configWord_addCounts,
          add_assoc, add_left_comm, add_comm]

@[local simp] private theorem final_state0 (r : ℕ) :
    finalLevelEmbedding r (stateLetter 0) = finalS (r+1) := rfl

@[local simp] private theorem final_state1 (r : ℕ) :
    finalLevelEmbedding r (stateLetter 1) = finalF (r+1) := rfl

@[local simp] private theorem final_state2 (r : ℕ) :
    finalLevelEmbedding r (stateLetter 2) = finalLower r (taggedTop r s) := rfl

@[local simp] private theorem final_state3 (r : ℕ) :
    finalLevelEmbedding r (stateLetter 3) = finalLower r (taggedTop r f) := rfl

@[local simp] private theorem final_tag (r : ℕ) (i : Fin 4) :
    finalLevelEmbedding r (tagLetter i) = finalLower r (taggedTop r (c i)) := rfl

@[local simp] private theorem final_count (r : ℕ) (i : Fin 4) :
    finalLevelEmbedding r (countLetter i) = finalLower r (taggedTop r (b i)) := rfl

@[local simp] private theorem tagged_state0 (r : ℕ) :
    taggedLevelEmbedding r (stateLetter 0) = taggedTop (r+1) s := rfl

@[local simp] private theorem tagged_state1 (r : ℕ) :
    taggedLevelEmbedding r (stateLetter 1) = taggedTop (r+1) f := rfl

@[local simp] private theorem tagged_state2 (r : ℕ) :
    taggedLevelEmbedding r (stateLetter 2) = taggedLower r (taggedTop r s) := rfl

@[local simp] private theorem tagged_state3 (r : ℕ) :
    taggedLevelEmbedding r (stateLetter 3) = taggedLower r (taggedTop r f) := rfl

@[local simp] private theorem tagged_tag (r : ℕ) (i : Fin 4) :
    taggedLevelEmbedding r (tagLetter i) = taggedLower r (taggedTop r (c i)) := rfl

@[local simp] private theorem tagged_count (r : ℕ) (i : Fin 4) :
    taggedLevelEmbedding r (countLetter i) = taggedLower r (taggedTop r (b i)) := rfl

@[local simp] private theorem tagged_upper_b (r : ℕ) (i : Fin 4) :
    taggedLevelEmbedding r (upperLetter (.inl i)) = taggedTop (r+1) (b i) := rfl

@[local simp] private theorem tagged_upper_c (r : ℕ) (i : Fin 4) :
    taggedLevelEmbedding r (upperLetter (.inr i)) = taggedTop (r+1) (c i) := rfl

private theorem final_regular_rules (r e : ℕ) :
    Specs.JointGeometry.Amplifier.liftRules (finalLevelEmbedding r)
        (regularRules e) =
      linkRules (fun a => finalLower r (taggedTop r a)) (finalS (r+1)) (finalF (r+1)) ++
        macroRules e (fun a => finalLower r (taggedTop r a)) := by
  simp [Specs.JointGeometry.Amplifier.liftRules, regularRules, regularTemplates,
    Specs.JointGeometry.Amplifier.linkRules, macroRules, List.ofFn_succ, configWord, boxWord,
    counterWord, meterWord, Box.state, Box.tag,
    Finsupp.embDomain_add, Finsupp.embDomain_single]

private theorem tagged_regular_rules (r e : ℕ) :
    Specs.JointGeometry.Amplifier.liftRules (taggedLevelEmbedding r)
        (regularRules e) =
      linkRules (fun a => taggedLower r (taggedTop r a)) (taggedTop (r+1) s) (taggedTop (r+1) f) ++
        macroRules e (fun a => taggedLower r (taggedTop r a)) := by
  simp [Specs.JointGeometry.Amplifier.liftRules, regularRules, regularTemplates,
    Specs.JointGeometry.Amplifier.linkRules, macroRules, List.ofFn_succ, configWord, boxWord,
    counterWord, meterWord, Box.state, Box.tag,
    Finsupp.embDomain_add, Finsupp.embDomain_single]

theorem taggedRuleBridge : TaggedRuleBridge := by
  intro r p
  change p ∈ (Specs.JointGeometry.Amplifier.liftRules (taggedLevelEmbedding r)
    (regularRules (exponent r)) ++ Specs.JointGeometry.Amplifier.liftRules
      (taggedLevelEmbedding r) (List.ofFn taggedTrade)) ↔ _
  rw [tagged_regular_rules]
  have htrades : Specs.JointGeometry.Amplifier.liftRules
      (taggedLevelEmbedding r) (List.ofFn taggedTrade) =
      List.ofFn (fun i : Fin 4 =>
        let lower := fun a => taggedLower r (taggedTop r a)
        let upper := taggedTop (r+1)
        let head : Word (TaggedAlphabet (r+1)) :=
          Finsupp.single (lower f) 1 + Finsupp.single (lower (c 1)) 1 +
            Finsupp.single (upper (c i)) 1
        (head + Finsupp.single (lower (b 1)) 1,
          head + Finsupp.single (upper (b i)) 1 + Finsupp.single (lower (b 2)) 1)) := by
    rw [Specs.JointGeometry.Amplifier.liftRules, List.map_ofFn]
    congr 1
    funext i
    simp [taggedTrade, taggedConfigWord, configWord, tradeTemplate, tradeAmount, boxWord,
      counterWord, meterWord, taggedCatalyst,
      Box.state, Box.tag, Finsupp.embDomain_add, Finsupp.embDomain_single]
    constructor <;> abel
  rw [htrades]
  simp only [Specs.JointGeometry.Amplifier.taggedTopRules, List.mem_append]
  tauto

theorem finalRuleBridge : FinalRuleBridge := by
  intro r p
  change p ∈ (Specs.JointGeometry.Amplifier.liftRules (finalLevelEmbedding r)
    (regularRules (exponent r)) ++ Specs.JointGeometry.Amplifier.liftRules (finalLevelEmbedding r)
      [(configWord none (tradeTemplate false).1, configWord none (tradeTemplate false).2)]) ↔ _
  rw [final_regular_rules]
  let lower := fun a => finalLower r (taggedTop r a)
  let context : Word (FinalAlphabet (r+1)) :=
    Finsupp.single (lower f) 1 + Finsupp.single (lower (c 1)) 1
  have htrade : Specs.JointGeometry.Amplifier.liftRules (finalLevelEmbedding r)
      [(configWord none (tradeTemplate false).1, configWord none (tradeTemplate false).2)] =
      [(context + Finsupp.single (lower (b 1)) 1,
        context + Finsupp.single (lower (b 2)) 1)] := by
    simp [context, lower, Specs.JointGeometry.Amplifier.liftRules,
      configWord, tradeTemplate, boxWord, counterWord, meterWord, Box.state, Box.tag,
      Finsupp.embDomain_add, Finsupp.embDomain_single]
  rw [htrade]
  change p ∈ (_ ++ _) ↔ p ∈ (_ ++ [_] ++ _)
  simp only [List.mem_append]
  tauto

theorem liftedStep {α γ : Type*} (emb : α ↪ γ) (rules : List (Word α × Word α))
    (x : Word α) (w frame : Word γ)
    (hf : ∀ i, frame (emb i) = 0) :
    Specs.JointGeometry.WordDefs.Step (Specs.JointGeometry.Amplifier.liftRules emb rules)
      (x.embDomain emb + frame) w ↔
      ∃ y, Specs.JointGeometry.WordDefs.Step rules x y ∧ y.embDomain emb + frame = w := by
  let proj : Word γ →+ Word α := Finsupp.comapDomain.addMonoidHom emb.injective
  have hproj (z : Word α) : proj (z.embDomain emb) = z :=
    Finsupp.comapDomain_embDomain emb z
  have hfproj : proj frame = 0 := by
    ext i
    exact hf i
  constructor
  · rintro ⟨uv, huv, ctx, h⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp huv
    have splitCtx (a : Word α) (ha : x.embDomain emb + frame = a.embDomain emb + ctx) :
        x = a + proj ctx ∧ ctx = (proj ctx).embDomain emb + frame := by
      have he : x = a + proj ctx := by
        simpa [map_add, hproj, hfproj] using congrArg proj ha
      refine ⟨he, ?_⟩
      rw [he, Finsupp.embDomain_add, add_assoc] at ha
      exact (add_left_cancel ha).symm
    rcases h with ⟨hx, hw⟩ | ⟨hx, hw⟩
    · obtain ⟨he, hc⟩ := splitCtx p.1 hx
      exact ⟨p.2 + proj ctx, ⟨p, hp, proj ctx, Or.inl ⟨he, rfl⟩⟩,
        by rw [hw, Finsupp.embDomain_add, add_assoc]; exact congrArg (_ + ·) hc.symm⟩
    · obtain ⟨he, hc⟩ := splitCtx p.2 hx
      exact ⟨p.1 + proj ctx, ⟨p, hp, proj ctx, Or.inr ⟨he, rfl⟩⟩,
        by rw [hw, Finsupp.embDomain_add, add_assoc]; exact congrArg (_ + ·) hc.symm⟩
  · rintro ⟨y, ⟨p, hp, ctx, h⟩, rfl⟩
    refine ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, ctx.embDomain emb + frame, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Finsupp.embDomain_add, add_assoc]

private theorem step_rules_iff {α : Type*} {rules rules' : List (Word α × Word α)}
    (h : ∀ p, p ∈ rules ↔ p ∈ rules') {x y : Word α} :
    Specs.JointGeometry.WordDefs.Step rules x y ↔
      Specs.JointGeometry.WordDefs.Step rules' x y := by
  constructor
  · rintro ⟨p, hp, d, hxy⟩
    exact ⟨p, (h p).mp hp, d, hxy⟩
  · rintro ⟨p, hp, d, hxy⟩
    exact ⟨p, (h p).mpr hp, d, hxy⟩

theorem taggedLevelStep : TaggedLevelStep := by
  intro r i frame outside x w hf ho
  rw [taggedCompressedRules, ← step_rules_iff (taggedRuleBridge r), taggedEncode, liftedStep _ _ _ _ _ ho]
  constructor
  · rintro ⟨wx, hw, hs⟩
    obtain ⟨y, hy, hyw⟩ := (taggedStepCorrespondence (exponent r) i x wx frame hf).mp hw
    exact ⟨y, hy, by rw [taggedEncode, hyw, hs]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (taggedStepCorrespondence (exponent r) i x _ frame hf).mpr ⟨y, hy, rfl⟩, rfl⟩

theorem finalLevelStep : FinalLevelStep := by
  intro r x w
  rw [finalCompressedRules, ← step_rules_iff (finalRuleBridge r)]
  have h := liftedStep (finalLevelEmbedding r) (visibleRules (exponent r) (none : Option Empty))
    (configWord none x) w 0 (by simp)
  simp only [add_zero, finalEncode] at h ⊢
  rw [h]
  have hf : IsFrame (β := Empty) none 0 := by simp [IsFrame]
  constructor
  · rintro ⟨wx, hw, hs⟩
    have hw' : Specs.JointGeometry.WordDefs.Step (visibleRules (exponent r) (none : Option Empty))
        (configWord none x + 0) wx := by simpa using hw
    obtain ⟨y, hy, hyw⟩ := (stepCorrespondence (exponent r) (none : Option Empty) x wx 0 hf).mp hw'
    simp only [add_zero] at hyw
    exact ⟨y, hy, by rw [hyw, hs]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, ?_, rfl⟩
    exact add_zero (configWord (none : Option Empty) x) ▸
      (stepCorrespondence (exponent r) (none : Option Empty) x _ 0 hf).mpr
        ⟨y, hy, add_zero _⟩

private theorem wordJoined_of_closure {α : Type*} {rules : List (Word α × Word α)}
    {x y : Word α} (h : ReflTransGen (Specs.JointGeometry.WordDefs.Step rules) x y) :
    Specs.JointGeometry.WordDefs.Joined rules x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[_], rfl, rfl, List.IsChain.singleton _⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hhead, hlast, hchain⟩ := ih
    cases l with
    | nil => simp at hhead
    | cons b l =>
      simp at hhead
      subst b
      exact ⟨a :: c :: l, rfl, by simpa using hlast, hchain.cons_cons hac⟩

private theorem final_encode_entry (r : ℕ) :
    finalEncode r (boundary .s2 (exponent r) 0 0) =
      Finsupp.single (finalLower r (taggedTop r s)) 1 +
        Finsupp.single (finalLower r (taggedTop r (c 1))) 1 +
        Finsupp.single (finalLower r (taggedTop r (b 0))) (exponent r) := by
  simp [finalEncode, configWord, boundary, boxWord, counterWord, meterWord, Box.state, Box.tag,
    Finsupp.embDomain_add, Finsupp.embDomain_single]

private theorem final_entry_on_word_chain {r : ℕ} {l : List (Word (FinalAlphabet (r+1)))}
    {x : Config}
    (hchain : (finalEncode r x :: l).IsChain
      (Specs.JointGeometry.WordDefs.Step (finalCompressedRules r)))
    (hlast : (finalEncode r x :: l).getLast? = some (finalEncode r (endF 0)))
    (hx : HasSums (exponent r) x) (hs : OnEntrySide x) :
    finalEncode r (boundary .s2 (exponent r) 0 0) ∈ finalEncode r x :: l := by
  induction l generalizing x with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    have h := congrArg (fun w : Word (FinalAlphabet (r+1)) =>
      w (finalLevelEmbedding r (stateLetter 1))) hlast
    change (configWord (none : Option Empty) x).embDomain (finalLevelEmbedding r)
      (finalLevelEmbedding r (stateLetter 1)) =
      (configWord (none : Option Empty) (endF 0)).embDomain (finalLevelEmbedding r)
        (finalLevelEmbedding r (stateLetter 1)) at h
    simp only [Finsupp.embDomain_apply_self, state_apply, endF, Box.state,
      ite_true, eq_self] at h
    rcases hs.1 with hb | hb | hb <;> simp [hb] at h
  | cons w rest ih =>
    obtain ⟨hstep, htail⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨y, hxy, rfl⟩ := (finalLevelStep r x w).mp hstep
    rcases entry_or_stays hx hs hxy with h | h
    · subst y
      simp
    · exact List.mem_cons_of_mem _ (ih htail (by simpa using hlast) ((stepSums hxy).mp hx) h)

theorem finalWordPassages : FinalWordPassages := by
  intro r
  have hS : finalEncode r (endS 0) = Finsupp.single (finalS (r+1)) 1 := by
    simp [finalEncode, configWord, endS, boxWord, counterWord, meterWord, Box.state, Box.tag,
      Finsupp.embDomain_single]
  have hF : finalEncode r (endF 0) = Finsupp.single (finalF (r+1)) 1 := by
    simp [finalEncode, configWord, endF, boxWord, counterWord, meterWord, Box.state, Box.tag,
      Finsupp.embDomain_single]
  dsimp only
  rw [← hS, ← hF, ← final_encode_entry]
  refine ⟨wordJoined_of_closure ((finalPassages (exponent r)).1.lift (finalEncode r)
    fun _ _ h => (finalLevelStep _ _ _).mpr ⟨_, h, rfl⟩), ?_⟩
  rintro vertices ⟨hhead, hlast, hchain⟩
  cases vertices with
  | nil => simp at hhead
  | cons w rest =>
    simp at hhead
    subst w
    exact final_entry_on_word_chain hchain hlast (by simp [HasSums, endS, sums])
      (by simp [OnEntrySide, endS])

private theorem closure_of_wordJoined {α : Type*} {rules : List (Word α × Word α)}
    {x y : Word α} (h : Specs.JointGeometry.WordDefs.Joined rules x y) :
    ReflTransGen (Specs.JointGeometry.WordDefs.Step rules) x y := by
  obtain ⟨l, hhead, hlast, hchain⟩ := h
  cases l with
  | nil => simp at hhead
  | cons w rest =>
    simp at hhead
    subst w
    exact List.relationReflTransGen_of_exists_isChain_cons rest hchain
      ((List.getLast_eq_iff_getLast?_eq_some (List.cons_ne_nil _ _)).mpr hlast)

theorem taggedLevelJoined : TaggedLevelJoined := by
  intro r i frame outside x w hf ho
  let encode := taggedEncode r i frame outside
  have edge a b : Specs.JointGeometry.WordDefs.Step (taggedCompressedRules r) (encode a) b ↔
      ∃ c, Step (exponent r) true a c ∧ encode c = b := taggedLevelStep r i frame outside a b hf ho
  constructor
  · intro h
    have hc : ReflTransGen (Specs.JointGeometry.WordDefs.Step (taggedCompressedRules r))
        (encode x) w := closure_of_wordJoined h
    clear h
    induction hc with
    | refl => exact ⟨x, .refl, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨y, hy, rfl⟩ := ih
      obtain ⟨z, hyz, hz⟩ := (edge y _).mp hstep
      exact ⟨z, hy.tail hyz, hz⟩
  · rintro ⟨y, h, rfl⟩
    exact wordJoined_of_closure (h.lift encode fun a b hab => (edge a _).mpr ⟨b, hab, rfl⟩)

private theorem taggedEncode_injective (r : ℕ) (i : Fin 4)
    (frame : Word (VisibleLetter UpperCountsAndTags)) (outside : Word (TaggedAlphabet (r+1))) :
    Function.Injective (taggedEncode r i frame outside) := by
  intro x y h
  have h₁ := add_right_cancel h
  have h₂ := congrArg (fun w : Word (TaggedAlphabet (r+1)) =>
    Finsupp.comapDomain (taggedLevelEmbedding r) w
      (taggedLevelEmbedding r).injective.injOn) h₁
  simp only [Finsupp.comapDomain_embDomain] at h₂
  have hxy : configWord (some (.inl i) : Option UpperCountsAndTags) x =
      configWord (some (.inl i) : Option UpperCountsAndTags) y :=
    add_right_cancel (add_right_cancel h₂)
  have hbox := box_eq_of_eval (frame := 0) (ctx := 0) (by simp [IsFrame])
    (congrArg (fun w => w + 0) hxy)
  have hcount (j : Fin 4) : x.count j = y.count j := by
    simpa only [count_apply] using congrArg (fun w : Word (VisibleLetter UpperCountsAndTags) =>
      w (countLetter j)) hxy
  have hm : x.upper = y.upper := by
    simpa only [upper_apply] using congrArg (fun w : Word (VisibleLetter UpperCountsAndTags) =>
      w (upperLetter (.inl i))) hxy
  have h0 := hcount 0
  have h1 := hcount 1
  have h2 := hcount 2
  have h3 := hcount 3
  simp [Config.count] at h0 h1 h2 h3
  cases x
  cases y
  simp_all

theorem taggedWordEndpoints : TaggedWordEndpoints := by
  intro r i frame outside m n hf ho
  have reduce (x y : Config) :
      Specs.JointGeometry.WordDefs.Joined (taggedCompressedRules r)
        (taggedEncode r i frame outside x) (taggedEncode r i frame outside y) ↔
        Joined (exponent r) true x y := by
    rw [taggedLevelJoined r i frame outside x _ hf ho]
    constructor
    · rintro ⟨z, hz, he⟩
      exact taggedEncode_injective r i frame outside he ▸ hz
    · intro h
      exact ⟨y, h, rfl⟩
  dsimp only
  have he : Specs.JointGeometry.Amplifier.exponent (r+1) =
      Specs.JointGeometry.Amplifier.exponent r ^ 2 := exponent_succ r
  rw [reduce, reduce, reduce, reduce, he]
  exact taggedEndpoints _ m n

end WordCorrespondence

end JointGeometry.Amplifier.Passages
