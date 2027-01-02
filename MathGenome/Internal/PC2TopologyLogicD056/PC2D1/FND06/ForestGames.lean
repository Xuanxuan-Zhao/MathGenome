import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForestGames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForestLabels

namespace PC2D1.FND06.ForestGames
open ForestLabels GameRules
open PC2D1.FND05.SequenceTrees (initial body Tree)
noncomputable section
variable {d : ℕ}

-- A move is padded outside the finite set assigned on this turn.
private def readPlay (k : ℕ) (i : Fin d) (x : ℕ → Shift d) : Shift d
  | ⟨[], _⟩ => k
  | ⟨j :: w, h⟩ => x (2*w.length + if j = i then 0 else 1) ⟨j :: w,h⟩

private def game (c : Shift d → Fin d) (k : ℕ) (i : Fin d) : Game (Shift d) where
  tree := ⟨Set.univ, by intro s t _ _; trivial⟩
  root := trivial
  pruned := by intro s _; exact ⟨fun _ => 0, trivial⟩
  payoff := {x | c (readPlay k i x) ≠ i}
  legal := by intro x _ n; trivial

private theorem det {c : Shift d → Fin d} (hc : Measurable c) (k : ℕ) (i : Fin d) :
    Determined (game c k i) := by
  let : TopologicalSpace (Shift d) := ⊥
  let : DiscreteTopology (Shift d) := ⟨rfl⟩
  apply C06_05.determined
  let := borel (body (game c k i).tree)
  let : BorelSpace (body (game c k i).tree) := ⟨rfl⟩
  have hm : Measurable (fun x : body (game c k i).tree => readPlay k i x.val) := by
    apply Measurable.of_eval
    rintro ⟨_|⟨j,w⟩,h⟩
    · exact measurable_const
    · let n := 2*w.length + if j = i then 0 else 1
      have he : Continuous (fun m : Shift d => m ⟨j::w,h⟩) := continuous_of_discreteTopology
      exact (he.comp ((continuous_apply n).comp continuous_subtype_val)).measurable
  exact (hc.comp hm) (measurableSet_singleton i).compl

variable {J M : Type}
private def runs (F : ℕ → (J → List M) → J → M) (n : ℕ) : J → M :=
  F n (fun j => List.ofFn (fun t : Fin n => runs F t.val j))
termination_by n
decreasing_by exact t.isLt

private theorem play (F : ℕ → (J → List M) → J → M) :
    ∃ x : J → ℕ → M, ∀ n j, x j n = F n (fun a => initial (x a) n) j := by
  refine ⟨fun a n => runs F n a, fun n j => ?_⟩
  exact congrFun (runs.eq_1 F n) j

private theorem succInit (x : ℕ → M) (n : ℕ) :
    initial x (n+1) = initial x n ++ [x n] := by
  unfold initial; rw [List.ofFn_succ']; simp


private abbrev Policy (d : ℕ) := List (Shift d) → Shift d

private def Can (c : Shift d → Fin d) (k : ℕ) (i : Fin d) (p : Player) :=
  ∃ f : Policy d, ∀ x : ℕ → Shift d,
    (∀ n, (if n % 2 = 0 then Player.I else Player.II) = p →
      x n = f (initial x n)) → Wins (game c k i) p x

private theorem alternative {c : Shift d → Fin d} (hc : Measurable c) (k : ℕ) (i : Fin d) :
    Can c k i .I ∨ Can c k i .II := by
  classical
  obtain ⟨p,S,hS⟩ := det hc k i
  have h : Can c k i p := by
    have hq := hS.1.1
    let f : Policy d := fun s => if hs : s ∈ S.val then
      (hq.2.2.1 s hs).choose else fun _ => 0
    refine ⟨f, fun x hx => hS.2 x ?_⟩
    intro n
    induction n with
    | zero => exact hq.1
    | succ n ih =>
      rw [succInit]
      by_cases e : turn (initial x n) = p
      · rw [hx n (by simpa [turn, initial] using e)]
        simp only [f, dite_eq_left ih]
        exact (hq.2.2.1 _ ih).choose_spec
      · exact hq.2.2.2 _ ih List.nil_prefix e _ trivial
  cases p
  · exact .inl h
  · exact .inr h

private def prev (s : List (Shift d)) : Shift d :=
  s.getLast?.getD (fun _ => 0)

private theorem prev_init (x : ℕ → Shift d) (n : ℕ) :
    prev (initial x (n+1)) = x n := by
  simp [prev, succInit]

private def combine (s : Fin d → List (Shift d)) : Shift d
  | ⟨[],_⟩ => 0
  | ⟨j::w,h⟩ => prev (s j) ⟨j::w,h⟩

private theorem second {c : Shift d → Fin d} (hc : Measurable c) (k : ℕ) :
    ∃ i, Can c k i .II := by
  by_contra! hn
  have h : ∀ i, Can c k i .I := fun i => (alternative hc k i).resolve_right (hn i)
  unfold Can at h
  choose f hf using h
  obtain ⟨x,hx⟩ := play (M := Shift d) (J := Fin d)
    (fun n s i => if n % 2 = 0 then f i (s i) else combine s)
  let y : Shift d := fun u => match u with
    | ⟨[],_⟩ => k
    | ⟨j::w,h⟩ => x j (2*w.length) ⟨j::w,h⟩
  have eq (i : Fin d) : readPlay k i (x i) = y := by
    funext u
    rcases u with ⟨_|⟨j,w⟩,h⟩
    · rfl
    by_cases e : j = i
    · subst j; simp [readPlay,y]
    · simp only [readPlay, ite_eq_right e]
      rw [hx (2*w.length+1) i, ite_eq_right (by omega)]
      simp [combine, prev_init, y]
  have win : c (readPlay k (c y) (x (c y))) ≠ c y := by
    apply hf (c y) (x (c y))
    intro n he
    split at he
    · rw [hx n, ite_eq_left ‹_›]
    · contradiction
  exact win (congrArg c (eq _))

private theorem sync {c : Shift d → Fin d} (i : Fin d) (r : Bool → ℕ)
    (h : ∀ b, Can c (r b) i .II) :
    ∃ y : Bool → Shift d, (∀ b, c (y b) = i) ∧
      (∀ b, y b ⟨[],by simp [Reduced]⟩ = r b) ∧ y true = step i (y false) := by
  unfold Can at h
  choose f hf using h
  obtain ⟨x,hx⟩ := play (M := Shift d) (J := Bool)
    (fun n s b => if n % 2 = 0 then
      (if n = 0 then fun _ => r (!b) else step i (prev (s (!b))))
      else f b (s b))
  let y := fun b => readPlay (r b) i (x b)
  refine ⟨y, ?_, fun b => rfl, ?_⟩
  · intro b
    by_contra he
    refine hf b (x b) ?_ he
    intro n hn
    split at hn
    · contradiction
    · rw [hx n, ite_eq_right ‹_›]
  have copy (b : Bool) (w : Letters d) (hw : Reduced (i :: w)) :
      y b ⟨i::w,hw⟩ = y (!b) ⟨w,List.IsChain.tail hw⟩ := by
    cases w with
    | nil =>
      simp [y,readPlay]
      rw [hx 0 b]
      simp
    | cons j w =>
      have e : i ≠ j := (List.isChain_cons_cons.mp hw).1
      simp only [y, readPlay, ite_true, ite_eq_right e.symm, Nat.add_zero, List.length_cons]
      rw [hx _ b, ite_eq_left (by omega), ite_eq_right (by omega)]
      rw [show 2 * (w.length+1) = (2*w.length+1)+1 by omega]
      simp [step,toggle,prev_init]
  funext u
  change y true u = y false (toggle i u)
  rcases u with ⟨_|⟨j,w⟩,hu⟩
  · exact (copy false [] (by simp [Reduced])).symm
  by_cases he : i = j
  · subst j
    simpa [toggle] using copy true w hu
  · simpa [toggle,he] using
      (copy false (j::w) (List.isChain_cons_cons.mpr ⟨he,hu⟩)).symm

theorem noLabel : Expected.noLabel := by
  intro d _ c hc
  choose g hg using second hc.1
  have h := not_injective_infinite_finite g
  unfold Function.Injective at h
  push Not at h
  obtain ⟨k,l,e,ne⟩ := h
  obtain ⟨y,hy,hr,hs⟩ := sync (c := c) (g k) (fun b => if b then l else k) (by
    intro b
    cases b
    · exact hg k
    · rw [e]; exact hg l)
  apply hc.2 (y false) (g k) _ (hy false)
  · rw [← hs]; exact hy true
  · rw [← hs]
    intro he
    apply ne
    exact (hr false).symm.trans ((congrFun he _).trans (hr true))

end
end PC2D1.FND06.ForestGames
