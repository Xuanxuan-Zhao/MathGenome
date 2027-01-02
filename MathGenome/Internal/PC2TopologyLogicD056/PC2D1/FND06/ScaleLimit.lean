import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ScaleLimit

namespace PC2D1.FND06.ScaleOrders
open PC2D1.FND05.SequenceTrees (Baire initial)
open ProjectiveScale Filter
universe u v

private def node (t : List ℕ) (a : Baire) (i : ℕ) := t ++ initial a i

private theorem nextNode (t : List ℕ) (a : Baire) (i : ℕ) :
    node t a (i+1) = node t a i ++ [a i] := by
  simp only [node, initial, List.ofFn_succ', Fin.val_castSucc, Fin.val_last, List.concat_eq_append, List.append_assoc]

private def push (d : ℕ) (a : Baire) : Baire
  | 0 => d
  | k+1 => a k

private theorem attach_push (t : List ℕ) (d : ℕ) (a : Baire) :
    attach t (push d a) = attach (t ++ [d]) a := by
  funext k
  by_cases h : k < t.length
  · simp [attach, h, show k < t.length + 1 by omega, List.getElem_append_left]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  cases j with
  | zero => simp [attach, push]
  | succ j =>
    simp [attach, push, show ¬ t.length + (j+1) < t.length + 1 by omega,
      show t.length + (j+1) - (t.length+1) = j by omega]

variable (F : List ℕ → ℕ → Baire → Baire)

/-- For digit k, causality lets us pad the deeper response after its first k digits. -/
private def relay (t : List ℕ) (a : Baire) (i k : ℕ) : ℕ :=
  F (node t a i) (a i)
    (push (a i) (fun j => if h : j < k then relay t a (i+1) j else 0)) k
termination_by k

private theorem relay_eq (hc : ∀ t d, Causal 1 (F t d)) (t : List ℕ) (a : Baire)
    (i : ℕ) :
    relay F t a i = F (node t a i) (a i) (push (a i) (relay F t a (i+1))) := by
  funext k
  rw [relay]
  apply hc
  rintro (_|j) hj
  · rfl
  · simp [push, show j < k by omega]

private theorem relay_causal (hc : ∀ t d, Causal 1 (F t d)) (t : List ℕ) :
    Causal 1 (fun a => relay F t a 0) := by
  intro a b k h
  suffices ∀ i k, (∀ j < i+k+1, a j = b j) → relay F t a i k = relay F t b i k from
    this 0 k (by simpa using h)
  intro i k
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    intro e
    have en : node t a i = node t b i := by
      unfold node initial
      exact congrArg (t ++ ·) (congrArg List.ofFn (funext fun j => e j.val (by omega)))
    rw [relay_eq F hc t a i, relay_eq F hc t b i, en, e i (by omega)]
    apply hc
    rintro (_|j) hj
    · rfl
    · exact ih j (by omega) (i+1) (fun l hl => e l (by omega))

private theorem stable (g : ℕ → Ordinal.{v}) (m : ℕ)
    (h : ∀ i, m ≤ i → g (i+1) ≤ g i) :
    ∃ c, (∀ᶠ i in atTop, g i = c) ∧ c ≤ g m := by
  let S := g '' Set.Ici m
  have hm : g m ∈ S := ⟨m,Set.mem_Ici.mpr le_rfl,rfl⟩
  have hn : S.Nonempty := ⟨_,hm⟩
  let c := wellFounded_lt.min S hn
  have low : ∀ i, m ≤ i → c ≤ g i :=
    fun i hi => le_of_not_gt (wellFounded_lt.not_lt_min S ⟨i,hi,rfl⟩)
  obtain ⟨j,hj,ej⟩ := show c ∈ S from wellFounded_lt.min_mem S hn
  change m ≤ j at hj
  refine ⟨c, eventually_atTop.2 ⟨j, ?_⟩, low m le_rfl⟩
  intro i hi
  apply le_antisymm _ (low i (hj.trans hi))
  induction i, hi using Nat.le_induction with
  | base => exact ej.le
  | succ i hi ih => exact (h i (hj.trans hi)).trans ih

private theorem path_limit (t : List ℕ) (a : Baire) (b : ℕ → Baire) :
    Tendsto (fun i => attach (node t a i) (b i)) atTop (nhds (attach t a)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k] with i hi
  have hk : k < (node t a i).length := by simp [node, initial]; omega
  simp only [attach, hk, ↓reduceDIte]
  unfold node
  split
  next h => rw [List.getElem_append_left h]
  next h => rw [List.getElem_append_right (by omega)]; simp [initial]

variable {X : Type u} [TopologicalSpace X] {B : Set (X × Baire)}
  {φ : ℕ → B → Ordinal.{v}} {s : ℕ ≃ List ℕ}
  {ψ ρ : ℕ → domain B → Ordinal.{u}}

private theorem descend (hs : IsScale B φ)
    (hr : ∀ i j, i ≤ j → ∀ p q, φ j p ≤ φ j q → φ i p ≤ φ i q)
    (z : ℕ → B) (y : X × Baire) (hz : Tendsto (fun i => (z i).val) atTop (nhds y))
    (n : ℕ → ℕ) (hn : StrictMono n)
    (step : ∀ i, φ (n i) (z (i+1)) ≤ φ (n i) (z i)) :
    ∃ hy : y ∈ B, φ (n 0) ⟨y,hy⟩ ≤ φ (n 0) (z 0) := by
  have ev (k : ℕ) : ∃ c, (∀ᶠ i in atTop, φ k (z i) = c) ∧
      (k ≤ n 0 → c ≤ φ k (z 0)) := by
    by_cases hk : k ≤ n 0
    · obtain ⟨c,e,l⟩ := stable (fun i => φ k (z i)) 0
        (fun i _ => hr k (n i) (hk.trans (hn.monotone (Nat.zero_le _))) _ _ (step i))
      exact ⟨c,e,fun _ => l⟩
    · obtain ⟨c,e,_⟩ := stable (fun i => φ k (z i)) k
        (fun i hi => hr k (n i) (hi.trans (hn.id_le i)) _ _ (step i))
      exact ⟨c,e,fun h => (hk h).elim⟩
  choose c e l using ev
  obtain ⟨hy,h⟩ := hs z y c hz e
  exact ⟨hy,(h _).trans (l _ le_rfl)⟩

private theorem parent (he : Enumeration s) (t : List ℕ) (d : ℕ) :
    s.symm t < s.symm (t ++ [d]) := by
  refine lt_of_le_of_ne (he.2 _ _ ?_) ?_
  · simp only [Equiv.apply_symm_apply]
    exact List.prefix_append _ _
  · intro h
    have := congrArg List.length (s.symm.injective h)
    simp at this

private theorem branch (he : Enumeration s) (hs : IsScale B φ)
    (hr : ∀ i j, i ≤ j → ∀ p q, φ j p ≤ φ j q → φ i p ≤ φ i q)
    (u : ℕ → domain B) (x : X) (hu : Tendsto (fun i => (u i).val) atTop (nhds x))
    (hc : ∀ t d, Causal 1 (F t d))
    (hw : ∀ t d a, φ (s.symm t) (point B (u (s.symm (t ++ [d]))) t a) ≤
      φ (s.symm t) (point B (u (s.symm t)) t (F t d a)))
    (t : List ℕ) (a : Baire) :
    ∃ h : (x,attach t a) ∈ B, φ (s.symm t) ⟨_,h⟩ ≤
      φ (s.symm t) (point B (u (s.symm t)) t (relay F t a 0)) := by
  let n := fun i => s.symm (node t a i)
  let z := fun i => point B (u (n i)) (node t a i) (relay F t a i)
  have hn : StrictMono n := by
    apply strictMono_nat_of_lt_succ
    intro i
    unfold n
    rw [nextNode]
    exact parent he _ _
  have hz : Tendsto (fun i => (z i).val) atTop (nhds (x,attach t a)) :=
    (hu.comp (tendsto_atTop_mono (fun i => hn.id_le i) tendsto_id)).prodMk_nhds
      (path_limit t a (relay F t a))
  have step (i : ℕ) : φ (n i) (z (i+1)) ≤ φ (n i) (z i) := by
    have w := hw (node t a i) (a i) (push (a i) (relay F t a (i+1)))
    rw [← relay_eq F hc t a i] at w
    unfold z n
    rw [nextNode]
    refine le_trans (le_of_eq (congrArg (φ _) ?_)) w
    apply Subtype.ext
    exact Prod.ext rfl (attach_push _ _ _).symm
  have h := descend hs hr z _ hz n hn step
  have e : node t a 0 = t := by simp [node, initial]
  simpa only [z,n,e] using h

omit [TopologicalSpace X] in
private theorem diagonal (z : ℕ → domain B) (c : ℕ → Ordinal.{u})
    (h : ∀ i, ∀ᶠ j in atTop, ρ i (z j) = c i) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j i, i ≤ j → ρ i (z (f j)) = c i := by
  have ev (j : ℕ) : ∃ N, ∀ l ≥ N, ∀ i ∈ Finset.range (j+1), ρ i (z l) = c i :=
    eventually_atTop.mp ((eventually_all_finset _).mpr (fun i _ => h i))
  choose N hN using ev
  let f : ℕ → ℕ := Nat.rec (N 0) (fun j r => max (N (j+1)) (r+1))
  refine ⟨f, strictMono_nat_of_lt_succ (fun j => ?_), ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self (f j)) (le_max_right _ _)
  · intro j i hij
    have hle : N j ≤ f j := by
      cases j with
      | zero => exact le_rfl
      | succ j => exact le_max_left _ _
    exact hN j _ hle i (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))

omit [TopologicalSpace X] in
private theorem local_le (hp : Paired B ψ ρ) (i : ℕ) (x y : domain B)
    (h : ρ i x = ρ i y) : ψ i x ≤ ψ i y := by
  rcases (hp i x y).mp h.le with l|l
  · rcases (hp i y x).mp h.ge with r|r
    · exact (l.asymm r).elim
    · exact (l.not_ge r.1).elim
  · exact l.2

theorem scaleLimit (B : Set (X × Baire)) (φ : ℕ → B → Ordinal.{v})
    (s : ℕ ≃ List ℕ) (ψ ρ : ℕ → domain B → Ordinal.{u})
    (he : Enumeration s) (hs : IsScale B φ)
    (hr : ∀ i j, i ≤ j → ∀ p q, φ j p ≤ φ j q → φ i p ≤ φ i q)
    (ho : Orders B φ s ψ) (hp : Paired B ψ ρ) : IsScale (domain B) ρ := by
  intro z x c hz h
  obtain ⟨f,hf,st⟩ := diagonal z c h
  let u := fun i => z (f i)
  have hu : Tendsto (fun i => (u i).val) atTop (nhds x) :=
    hz.comp (tendsto_atTop_mono (fun i => hf.id_le i) tendsto_id)
  have down (i j : ℕ) (hij : i ≤ j) : ψ i (u j) ≤ ψ i (u i) :=
    local_le hp i _ _ ((st j i hij).trans (st i i le_rfl).symm)
  have edge (t : List ℕ) (d : ℕ) : ∃ g, Causal 1 g ∧ ∀ a,
      φ (s.symm t) (point B (u (s.symm (t ++ [d]))) t a) ≤
      φ (s.symm t) (point B (u (s.symm t)) t (g a)) := by
    have w := ((ho (s.symm t)).2.2.2.2 _ _).mp (down _ _ (parent he t d).le)
    simpa only [responds, Equiv.apply_symm_apply] using w
  choose G hc hw using edge
  have win := branch G he hs hr u x hu hc hw
  have hx : x ∈ domain B := by
    intro a
    have e : attach [] a = a := by funext k; simp [attach]
    rw [← e]
    exact (win [] a).choose
  have bound (i : ℕ) : ψ i ⟨x,hx⟩ ≤ ψ i (u i) := by
    apply ((ho i).2.2.2.2 _ _).mpr
    refine ⟨_,relay_causal G hc (s i),fun a => ?_⟩
    obtain ⟨ha,w⟩ := win (s i) a
    rw [Equiv.symm_apply_apply] at w
    exact w
  refine ⟨hx,fun i => ?_⟩
  rw [← st i i le_rfl]
  exact (hp i _ (u i)).mpr (Or.inr ⟨(bound 0).trans
    (local_le hp 0 _ _ ((st 0 0 le_rfl).trans (st i 0 (Nat.zero_le i)).symm)),bound i⟩)

end PC2D1.FND06.ScaleOrders
