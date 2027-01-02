import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PerfectGame
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules

namespace PC2D1.FND06.PerfectGame
open PC2D1.FND05.SequenceTrees (initial body Baire Cantor length_initial)
open GameRules Set TopologicalSpace Filter Topology Metric
open scoped List
universe u
variable {X : Type u} [MetricSpace X] (B : ℕ → Set X)

private theorem extend (s : List ℕ) (a : ℕ) (hs : Legal B s) (ha : Allowed B s a) :
    Legal B (s ++ [a]) := by
  intro t b h
  by_cases hl : (t ++ [b]).length ≤ s.length
  · rcases List.prefix_or_prefix_of_prefix h (List.prefix_append s [a]) with h' | h'
    · exact hs t b h'
    · exact hs t b (h'.eq_of_length (le_antisymm h'.length_le hl) ▸ List.prefix_refl _)
  · have he := h.eq_of_length (by have := h.length_le; simp at *; omega)
    obtain ⟨rfl, heq⟩ := List.append_inj he (by simpa using congrArg List.length he)
    simp at heq; subst b
    exact ha

theorem exists_game (F : Set (X × Baire)) : ∃ G, Models B F G := by
  let T : FND05.SequenceTrees.Tree ℕ :=
    ⟨{s | Legal B s}, fun _ _ hp ht s a h => ht s a (h.trans hp)⟩
  have hr : [] ∈ T.val := by
    intro s a h
    have := h.length_le
    simp at this
  have hp : Pruned T := by
    intro s hs
    suffices ∃ a, Allowed B s a by
      obtain ⟨a, ha⟩ := this
      exact ⟨a, extend B s a hs ha⟩
    unfold Allowed
    split
    · by_cases h : ∃ a, Split B s a
      · exact ⟨_, Or.inl h.choose_spec⟩
      · exact ⟨0, Or.inr ⟨rfl,h⟩⟩
    · exact ⟨0, Or.inl rfl⟩
  exact ⟨⟨T, hr, hp, {r | (r ∈ body T ∧ ∀ n, r (2*n) ≠ 0) ∧ ∃ p ∈ F, Reads B r p},
    fun _ h => h.1.1⟩, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem polish_game : Expected.polish_game.{u} := by
  intro Y t h
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨D,hD⟩ := exists_seq_basis Y
  exact ⟨inferInstance, rfl, inferInstance, D, hD, exists_game D⟩

private theorem snoc (r : Baire) (n : ℕ) :
    initial r (n+1) = initial r n ++ [r n] := by
  unfold initial; rw [List.ofFn_succ', List.concat_eq_append]; rfl

omit [MetricSpace X] in
@[simp] private theorem cur (s : List ℕ) (a b : ℕ) :
    current B (s ++ [a,b]) = pick B a b := by simp [current]

variable {B} {F : Set (X × Baire)} {G : Game ℕ}
private theorem splits (hg : Models B F G) {r : Baire} (h : r ∈ Live G) (n : ℕ) :
    Split B (initial r (2*n)) (r (2*n)) := by
  have hl := (hg.1 _).mp (h.1 (2*n+1))
  rw [snoc] at hl
  have ha := hl _ _ (List.prefix_refl _)
  simp only [Allowed, length_initial, Nat.mul_mod_right, ite_true] at ha
  exact ha.resolve_right (fun hh => h.2 n hh.1)

private theorem refs (hg : Models B F G) {r : Baire} (h : r ∈ Live G) (n : ℕ) :
    Refines (current B (initial r (2*n))) (selected B r n) n := by
  simpa [selected] using (splits hg h n).2.1 (r (2*n+1))

private theorem nested (hg : Models B F G) {r : Baire} (h : r ∈ Live G) (n : ℕ) :
    closure (selected B r (n+1)) ⊆ selected B r n := by
  have hh := (refs hg h (n+1)).2.1
  rw [show 2*(n+1) = 2*n+1+1 by omega, snoc, snoc, List.append_assoc] at hh
  simpa [selected] using hh

private theorem small : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem close_read (hg : Models B F G) {r : Baire} (h : r ∈ Live G)
    {x y : X} (hx : ∀ n, x ∈ selected B r n) (hy : ∀ n, y ∈ selected B r n) :
    x = y := by
  by_contra ne
  obtain ⟨n, hn⟩ := (small.eventually (gt_mem_nhds (dist_pos.mpr ne))).exists
  exact hn.not_ge ((refs hg h n).2.2 x (subset_closure (hx n)) y (subset_closure (hy n)))

variable [CompleteSpace X]

private theorem limit_exists (hg : Models B F G) (r : Live G) :
    ∃ x, ∀ n, x ∈ selected B r.val n := by
  let C := fun n => closure (selected B r.val n)
  have anti : Antitone C := antitone_nat_of_succ_le fun n =>
    (nested hg r.property n).trans subset_closure
  have bd : ∀ n, Bornology.IsBounded (C n) := fun n =>
    Metric.isBounded_iff.mpr ⟨mesh n, fun x hx y hy => (refs hg r.property n).2.2 x hx y hy⟩
  have ne : ∀ N, (⋂ n ≤ N, C n).Nonempty := by
    intro N
    obtain ⟨x,hx⟩ := (refs hg r.property N).1
    exact ⟨x, mem_iInter₂.mpr fun _ hn => anti hn (subset_closure hx)⟩
  have lim : Tendsto (fun n => diam (C n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => diam_nonneg) (fun n =>
      diam_le_of_forall_dist_le_of_nonempty (refs hg r.property n).1.closure
        (refs hg r.property n).2.2) small
  obtain ⟨x,hx⟩ := Metric.nonempty_iInter_of_nonempty_biInter
    (fun n => isClosed_closure) bd ne lim
  exact ⟨x, fun n => nested hg r.property n (mem_iInter.mp hx (n+1))⟩

theorem reading (B : ℕ → Set X) (_hB : IsTopologicalBasis (range B))
    {F : Set (X × Baire)} {G} (hg : Models B F G) :
    ∃ f : Live G → X × Baire, Continuous f ∧
      ∀ r : Live G, ∀ p, Reads B r.val p ↔ p = f r := by
  choose f hf using limit_exists hg
  refine ⟨fun r => (f r, witness r.val), Continuous.prodMk ?_ ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun r => Metric.tendsto_nhds.mpr ?_
    intro ε he
    obtain ⟨n, hn⟩ := (small.eventually (gt_mem_nhds he)).exists
    have ev (k : ℕ) : ∀ᶠ t : Live G in 𝓝 r, t.val k = r.val k :=
      ((continuous_apply k).comp continuous_subtype_val).continuousAt
        ((isOpen_discrete {r.val k}).mem_nhds rfl)
    filter_upwards [ev (2*n), ev (2*n+1)] with t ht ht'
    have hmem := hf t n
    unfold selected at hmem
    rw [ht, ht'] at hmem
    exact lt_of_le_of_lt ((refs hg r.property n).2.2 _ (subset_closure hmem) _
      (subset_closure (hf r n))) hn
  · exact continuous_pi fun n => (continuous_of_discreteTopology (f := digit)).comp
      ((continuous_apply (2*n)).comp continuous_subtype_val)
  · intro r p
    exact ⟨fun h => Prod.ext (close_read hg r.property h.1 (hf r)) h.2,
      fun h => h.symm ▸ (show Reads B r.val (f r, witness r.val) from ⟨hf r, rfl⟩)⟩

abbrev Policy := ℕ → List ℕ → ℕ × ℕ

def hist (p : Policy) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    let s := hist p n
    s ++ [(p n s).1, (p n s).2]

def play (p : Policy) : Baire := fun k =>
  let ab := p (k/2) (hist p (k/2))
  if k % 2 = 0 then ab.1 else ab.2

@[simp] theorem even_play (p : Policy) (n : ℕ) :
    play p (2*n) = (p n (hist p n)).1 := by simp [play]

@[simp] theorem odd_play (p : Policy) (n : ℕ) :
    play p (2*n+1) = (p n (hist p n)).2 := by
  simp [play, show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]

theorem past (p : Policy) (n : ℕ) : initial (play p) (2*n) = hist p n := by
  induction n with
  | zero => simp [initial, hist]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, snoc, snoc, ih, List.append_assoc]
    simp [hist]

@[simp] theorem length_hist (p : Policy) (n : ℕ) : (hist p n).length = 2*n := by
  rw [← past, length_initial]

variable {S : FND05.SequenceTrees.Tree ℕ}

theorem follows {p : Policy} (h : ∀ n, hist p n ∈ S.val) : play p ∈ body S := by
  intro k
  have hm : initial (play p) (2*k) ∈ S.val := past p k ▸ h k
  apply S.property _ hm
  refine List.prefix_iff_getElem.mpr ⟨by simp; omega, ?_⟩
  intro i hi
  simp [initial]

private def respond (a : ℕ) (b : Bool) : ℕ := if a = 0 then 0 else b.toNat

private def branch (σ : List ℕ → ℕ) (c : Cantor) : Policy :=
  fun n s => (σ s, respond (σ s) (c n))

private theorem branch_cont (σ : List ℕ → ℕ) :
    Continuous (fun c : Cantor => play (branch σ c)) := by
  refine continuous_pi fun k => continuous_iff_continuousAt.mpr fun c => ?_
  have ev (n : ℕ) : ∀ᶠ t : Cantor in 𝓝 c, t n = c n :=
    (continuous_apply n).continuousAt ((isOpen_discrete {c n}).mem_nhds rfl)
  have he (n : ℕ) : ∀ᶠ t : Cantor in 𝓝 c, hist (branch σ t) n = hist (branch σ c) n := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih, ev n] with t ht hn
      simp only [hist, ht, branch, hn]
  apply ContinuousAt.congr (show ContinuousAt (fun _ : Cantor => play (branch σ c) k) c from continuousAt_const)
  filter_upwards [he (k/2), ev (k/2)] with t ht hn
  simp only [play, ht, branch, hn]

omit [CompleteSpace X] in
private theorem branches (hg : Models B F G) (hw : Winning G .I S) :
    ∃ σ, ∀ c, play (branch σ c) ∈ G.payoff := by
  obtain ⟨hr,hs,hp,ho,_⟩ := (strategy_iff _ _ _).mp hw.1
  have ex (s : List ℕ) : ∃ a, s ∈ S.val → s ++ [a] ∈ S.val := by
    by_cases h : s ∈ S.val
    · exact ⟨_, fun _ => (hp s h).choose_spec⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  choose σ hσ using ex
  refine ⟨σ, fun c => hw.2 _ (follows ?_)⟩
  intro n
  induction n with
  | zero => exact hr
  | succ n ih =>
    let s := hist (branch σ c) n
    have ha := hσ s ih
    have hl : (s ++ [σ s]).length % 2 = 1 := by simp [s]
    change s ++ [σ s, respond (σ s) (c n)] ∈ S.val
    rw [show ∀ a b : ℕ, s ++ [a,b] = (s ++ [a]) ++ [b] from fun a b => by simp]
    apply ho _ ha (by simp [turn,s])
    apply (hg.1 _).mpr
    apply extend _ _ _ ((hg.1 _).mp (hs ha))
    rw [Allowed, hl, ite_eq_right (by decide : ¬(1:ℕ) = 0)]
    by_cases h : σ s = 0 <;> cases c n <;> simp [respond,h]

omit [CompleteSpace X] in
private theorem separate (hg : Models B F G) (σ : List ℕ → ℕ)
    (hl : ∀ c, play (branch σ c) ∈ Live G)
    (f : Cantor → X) (hf : ∀ c n, f c ∈ selected B (play (branch σ c)) n) :
    Function.Injective f := by
  intro c d e
  have step (n : ℕ) (he : hist (branch σ c) n = hist (branch σ d) n) : c n = d n := by
    have ha := splits hg (hl c) n
    rw [even_play] at ha
    have hc := hf c n
    have hd := hf d n
    change Split B _ (σ (hist (branch σ c) n)) at ha
    have hn := ha.1
    simp only [selected, even_play, odd_play, branch, ← he, respond, ite_eq_right hn, e] at hc hd
    have dis := Set.disjoint_left.mp ha.2.2
    cases h1 : c n <;> cases h2 : d n <;> try rfl
    · rw [h1] at hc
      rw [h2] at hd
      exact (dis (subset_closure hc) (subset_closure hd)).elim
    · rw [h1] at hc
      rw [h2] at hd
      exact (dis (subset_closure hd) (subset_closure hc)).elim
  funext n
  apply step
  induction n with
  | zero => rfl
  | succ n ih => simp only [hist, branch, ih, step n ih]

theorem winI (B : ℕ → Set X) (hB : IsTopologicalBasis (range B))
    {F : Set (X × Baire)} {G} (hg : Models B F G) {S} (hw : Winning G .I S) :
    ∃ f : Cantor → X, IsEmbedding f ∧ range f ⊆ Prod.fst '' F := by
  obtain ⟨σ,hσ⟩ := branches hg hw
  obtain ⟨g,hg',hr⟩ := reading B hB hg
  have hl := fun c => ((hg.2 _).mp (hσ c)).1
  let R : Cantor → Live G := fun c => ⟨_, hl c⟩
  let f := fun c => (g (R c)).1
  have hc : Continuous f := (hg'.comp ((branch_cont σ).subtype_mk hl)).fst
  refine ⟨f, (hc.isClosedEmbedding (separate hg σ hl f
    (fun c => ((hr (R c) _).mpr rfl).1))).isEmbedding, ?_⟩
  rintro _ ⟨c, rfl⟩
  obtain ⟨p,hp,hrp⟩ := ((hg.2 _).mp (hσ c)).2
  exact ⟨p,hp,congrArg Prod.fst ((hr (R c) p).mp hrp)⟩

section Second
omit [CompleteSpace X]

private theorem tiny (hB : IsTopologicalBasis (range B)) {x : X} {U : Set X}
    (hU : U ∈ 𝓝 x) (n : ℕ) : ∃ i, x ∈ B i ∧ Refines U (B i) n := by
  have hp : 0 < mesh n / 2 := by unfold mesh; positivity
  obtain ⟨C,hC,hcl,hs⟩ := exists_mem_nhds_isClosed_subset (inter_mem hU (ball_mem_nhds x hp))
  obtain ⟨_,⟨i,rfl⟩,hi,hsub⟩ := hB.mem_nhds_iff.mp hC
  have h := (closure_minimal hsub hcl).trans hs
  refine ⟨i,hi,⟨x,hi⟩, fun _ hy => (h hy).1, ?_⟩
  intro y hy z hz
  have h₁ := Metric.mem_ball.mp (h hy).2
  have h₂ := Metric.mem_ball.mp (h hz).2
  exact (dist_triangle_right y z x).trans ((add_le_add h₁.le h₂.le).trans_eq (add_halves _))

private theorem open_current (hB : IsTopologicalBasis (range B)) (s : List ℕ) :
    IsOpen (current B s) := by
  unfold current
  split
  · unfold pick
    split
    · exact isOpen_empty
    · exact hB.isOpen (mem_range_self _)
  · exact isOpen_univ

private theorem offer (hB : IsTopologicalBasis (range B)) {x y : X} {s : List ℕ}
    (hx : x ∈ current B s) (hy : y ∈ current B s) (hne : x ≠ y) (d : ℕ) :
    ∃ a, Split B s a ∧ digit a = d ∧ ∀ b, x ∈ pick B a b ∨ y ∈ pick B a b := by
  obtain ⟨U,V,hu,hv,hu',hv',hd⟩ := t2_separation hne
  have op := open_current hB s
  obtain ⟨i,hi,ri⟩ := tiny hB (inter_mem (op.mem_nhds hx) (hu.mem_nhds hu')) (s.length/2)
  obtain ⟨j,hj,rj⟩ := tiny hB (inter_mem (op.mem_nhds hy) (hv.mem_nhds hv')) (s.length/2)
  let a := Nat.pair d (Nat.pair i j) + 1
  have e (b : ℕ) : pick B a b = B (if b = 0 then i else j) := by simp [a,pick]
  refine ⟨a, ⟨Nat.succ_ne_zero _, ?_, ?_⟩, by simp [digit,a], ?_⟩
  · intro b
    rw [e]
    split
    · exact ⟨ri.1, fun _ h => (ri.2.1 h).1, ri.2.2⟩
    · exact ⟨rj.1, fun _ h => (rj.2.1 h).1, rj.2.2⟩
  · simp only [e, ite_true, Nat.one_ne_zero, ite_false]
    exact Set.disjoint_of_subset (fun _ h => (ri.2.1 h).2) (fun _ h => (rj.2.1 h).2) hd
  · intro b
    rw [e]
    split
    · exact Or.inl hi
    · exact Or.inr hj

private theorem single (hB : IsTopologicalBasis (range B)) (hg : Models B F G)
    (hw : Winning G .II S) (s : List ℕ) (d : ℕ) : (stuck B S s d).Subsingleton := by
  intro x hx y hy
  by_contra ne
  obtain ⟨a,ha,hd,he⟩ := offer hB hx.2.2.1 hy.2.2.1 ne d
  obtain ⟨_,hs,hp,ho,_⟩ := (strategy_iff _ _ _).mp hw.1
  have hm := ho s hx.1 (by simp [turn,hx.2.1]) a ((hg.1 _).mpr
    (extend B s a ((hg.1 _).mp (hs hx.1)) (by simp [Allowed,hx.2.1,ha])))
  obtain ⟨b,hb⟩ := hp _ hm
  simp only [List.append_assoc, List.singleton_append] at hb
  exact (he b).elim (hx.2.2.2 a b ha.1 hd hb) (hy.2.2.2 a b ha.1 hd hb)

private theorem stuck_cover (hg : Models B F G) (hw : Winning G .II S) :
    Prod.fst '' F ⊆ ⋃ s, ⋃ d, stuck B S s d := by
  rintro _ ⟨⟨x,z⟩,hxz,rfl⟩
  change x ∈ _
  by_contra h
  have ex (n : ℕ) (s : List ℕ) : ∃ ab : ℕ × ℕ,
      s ∈ S.val → s.length % 2 = 0 → x ∈ current B s →
      ab.1 ≠ 0 ∧ digit ab.1 = z n ∧ s ++ [ab.1,ab.2] ∈ S.val ∧ x ∈ pick B ab.1 ab.2 := by
    by_cases hv : s ∈ S.val ∧ s.length % 2 = 0 ∧ x ∈ current B s
    · have hn : x ∉ stuck B S s (z n) :=
        fun hh => h (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨z n,hh⟩⟩)
      by_contra! bad
      refine hn ⟨hv.1,hv.2.1,hv.2.2,?_⟩
      intro a b ha he hm
      exact (bad (a,b)).2.2.2 ha he hm
    · exact ⟨(0,0), fun hs he hc => (hv ⟨hs,he,hc⟩).elim⟩
  choose p hp using ex
  have inv (n : ℕ) : hist p n ∈ S.val ∧ x ∈ current B (hist p n) := by
    induction n with
    | zero => exact ⟨((strategy_iff _ _ _).mp hw.1).1, mem_univ _⟩
    | succ n ih =>
      have hh := hp n _ ih.1 (by simp) ih.2
      rw [hist]
      exact ⟨hh.2.2.1, by simpa using hh.2.2.2⟩
  have step := fun n => hp n _ (inv n).1 (by simp) (inv n).2
  have hb : play p ∈ body S := follows fun n => (inv n).1
  apply hw.2 _ hb
  apply (hg.2 _).mpr
  refine ⟨⟨fun n => ((strategy_iff _ _ _).mp hw.1).2.1 (hb n), ?_⟩, (x,z), hxz, ?_, ?_⟩
  · intro n
    rw [even_play]
    exact (step n).1
  · intro n
    simpa [selected] using (step n).2.2.2
  · funext n
    simpa [witness] using (step n).2.1.symm
end Second

theorem winII (B : ℕ → Set X) (hB : IsTopologicalBasis (range B))
    {F : Set (X × Baire)} {G} (hg : Models B F G) {S} (hw : Winning G .II S) :
    (∀ s d, (stuck B S s d).Subsingleton) ∧
      Prod.fst '' F ⊆ ⋃ s, ⋃ d, stuck B S s d ∧ (Prod.fst '' F).Countable := by
  have h := single hB hg hw
  have hc := stuck_cover hg hw
  exact ⟨h, hc, (countable_iUnion fun s => countable_iUnion fun d =>
    (h s d).countable).mono hc⟩

end PC2D1.FND06.PerfectGame
