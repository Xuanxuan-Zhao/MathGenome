import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CategoryGame
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_03

namespace PC2D1.FND06.CategoryGame
open FND05.SequenceTrees GameRules Spaces Set TopologicalSpace Filter Metric
open scoped List Topology symmDiff
universe u
variable {X : Type u}

theorem existsBasis (X : Type u) [TopologicalSpace X] [PolishSpace X] [Nonempty X] :
    ∃ B : ℕ → Set X, IsTopologicalBasis (range B) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V,hV,_⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    (mem_univ x) isOpen_univ
  obtain ⟨B,hB⟩ := (countable_countableBasis X).exists_eq_range ⟨V,hV⟩
  exact ⟨B, hB ▸ isBasis_countableBasis X⟩

variable [MetricSpace X] {B : ℕ → Set X} {F : Set (X × Baire)} {G : Game Move}
  {s : History} {a : Move}

omit [MetricSpace X] in
@[simp] private lemma last (B : ℕ → Set X) (s : History) (a : Move) :
    region B (s ++ [a]) = B a.1 := by simp [region]

private lemma regionOpen (b : IsTopologicalBasis (range B)) (s : History) :
    IsOpen (region B s) := by
  unfold region
  split
  · exact isOpen_univ
  · exact b.isOpen (mem_range_self _)

private lemma extend (hs : legal B s) (ha : step B s a) : legal B (s ++ [a]) := by
  intro t d h
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append s [a]) with hp|hp
  · exact hs _ _ hp
  have h1 := hp.length_le
  have h2 := h.length_le
  by_cases he : s.length = (t ++ [d]).length
  · exact hs t d ((hp.eq_of_length he).symm ▸ List.prefix_rfl)
  have e := h.eq_of_length (by simp only [List.length_append,List.length_singleton] at *; omega)
  have et : t = s := List.append_inj_left e (by simp at h1 h2 he; omega)
  subst t
  have ed : d = a := by simpa using e
  exact ed.symm ▸ ha

private lemma refineMove (b : IsTopologicalBasis (range B)) (s : History)
    (d : ℕ) (hd : turn s = .II → d = 0) {U : Set X} (o : IsOpen U)
    {x : X} (hx : x ∈ U ∩ region B s) :
    ∃ i, step B s (i,d) ∧ B i ⊆ U := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp ((o.inter (regionOpen b s)).mem_nhds hx)
  let e := (1/2 : ℝ) ^ (s.length / 2)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨_,⟨i,rfl⟩,hi,h⟩ := b.exists_subset_of_mem_open
    (mem_ball_self (lt_min hr (half_pos he)) : x ∈ ball x _) isOpen_ball
  have hc : closure (B i) ⊆ U ∩ region B s :=
    (closure_minimal (h.trans ((ball_subset_ball (min_le_left _ _)).trans
      ball_subset_closedBall)) isClosed_closedBall).trans sub
  refine ⟨i, ⟨⟨x,hi⟩,hc.trans inter_subset_right, ?_, hd⟩,
    subset_closure.trans (hc.trans inter_subset_left)⟩
  intro y hy z hz
  exact (dist_triangle_right y z x).trans ((add_le_add
    ((mem_ball.mp (h hy)).le.trans (min_le_right _ _))
    ((mem_ball.mp (h hz)).le.trans (min_le_right _ _))).trans (add_halves e).le)

theorem existsGame {X : Type u} [MetricSpace X] [Nonempty X] {B : ℕ → Set X} (b : IsTopologicalBasis (range B)) (F : Set (X × Baire)) :
    ∃ G, Rules B F G := by
  let T : FND05.SequenceTrees.Tree Move :=
    ⟨{s | legal B s}, fun _ _ h ht u a hu => ht u a (hu.trans h)⟩
  have root : [] ∈ T.val := by
    intro s a h
    simpa using h.length_le
  have pr : Pruned T := by
    intro s hs
    have hn : (region B s).Nonempty := by
      induction s using List.reverseRecOn with
      | nil => exact univ_nonempty
      | append_singleton s a _ =>
        rw [last]
        exact (hs s a (by simp)).1
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,hi,_⟩ := refineMove b s 0 (fun _ => rfl) isOpen_univ ⟨mem_univ x,hx⟩
    exact ⟨(i,0), extend hs hi⟩
  exact ⟨⟨T,root,pr,{r | r ∈ body T ∧ ∃ x, (∀ n, x ∈ B (r n).1) ∧ (x,digits r) ∈ F},
    fun _ h => h.1⟩,rfl,rfl⟩

private lemma initSucc (r : Stream Move) (n : ℕ) :
    initial r (n+1) = initial r n ++ [r n] := by
  unfold initial
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

private lemma atStep (g : Rules B F G) {r : Stream Move} (hr : r ∈ body G.tree) (n : ℕ) :
    step B (initial r n) (r n) := by
  have h := hr (n+1)
  rw [g.1,initSucc] at h
  exact h _ _ (by simp)

private lemma small (g : Rules B F G) {r : Stream Move} (hr : r ∈ body G.tree)
    (n : ℕ) {x y : X} (hx : x ∈ B (r (2*n)).1) (hy : y ∈ B (r (2*n)).1) :
    dist x y ≤ (1/2 : ℝ)^n := by
  simpa using (atStep g hr (2*n)).2.2.1 x hx y hy

private lemma unique (g : Rules B F G) {r : Stream Move} (hr : r ∈ body G.tree)
    {x y : X} (hx : ∀ n, x ∈ B (r n).1) (hy : ∀ n, y ∈ B (r n).1) : x = y := by
  by_contra h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (dist_pos.mpr h) (show (1/2:ℝ) < 1 by norm_num)
  exact hn.not_ge (small g hr n (hx _) (hy _))

private lemma point [CompleteSpace X] (g : Rules B F G) (r : body G.tree) :
    ∃ x, ∀ n, x ∈ B (r.val n).1 := by
  let V := fun n => B (r.val n).1
  have sub : ∀ n, closure (V (n+1)) ⊆ V n := by
    intro n
    simpa only [initSucc,last] using (atStep g r.property (n+1)).2.1
  have anti : Antitone V := antitone_nat_of_succ_le fun n => subset_closure.trans (sub n)
  choose y hy using fun n => (atStep g r.property n).1
  have cy : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show (1/2:ℝ) < 1 by norm_num)
    exact ⟨2*n,fun i hi j hj => lt_of_le_of_lt
      (small g r.property n (anti hi (hy i)) (anti hj (hy j))) hn⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cy
  refine ⟨x, fun n => sub n (isClosed_closure.mem_of_tendsto hx ?_)⟩
  exact (eventually_ge_atTop (n+1)).mono fun i hi => subset_closure (anti hi (hy i))

theorem limit {X : Type u} [MetricSpace X] [CompleteSpace X] {B : ℕ → Set X}
    {F : Set (X × Baire)} {G : Game Move} (g : Rules B F G) :
    ∃ f : body G.tree → X × Baire, Continuous f ∧ ∀ r,
      (∃! x, ∀ n, x ∈ B (r.val n).1) ∧ (∀ n, (f r).1 ∈ B (r.val n).1) ∧
      (f r).2 = digits r.val ∧ (r.val ∈ G.payoff ↔ f r ∈ F) := by
  choose f hf using point g
  refine ⟨fun r => (f r,digits r.val), Continuous.prodMk ?_ ?_, fun r =>
    ⟨⟨f r,hf r,fun _ h => unique g r.property h (hf r)⟩, hf r,rfl,?_⟩⟩
  · apply continuous_iff_continuousAt.mpr
    intro r
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show (1/2:ℝ) < 1 by norm_num)
    have c : Continuous (fun t : body G.tree => t.val (2*n)) :=
      (continuous_apply _).comp continuous_subtype_val
    have h : ∀ᶠ t : body G.tree in 𝓝 r, t.val (2*n) = r.val (2*n) :=
      c.continuousAt (isOpen_discrete {r.val (2*n)} |>.mem_nhds (mem_singleton _))
    exact h.mono fun t ht => lt_of_le_of_lt
      (small g r.property n (by rw [← ht]; exact hf t _) (hf r _)) hn
  · exact continuous_pi fun n => continuous_snd.comp
      ((continuous_apply (2*n)).comp continuous_subtype_val)
  · rw [g.2]
    constructor
    · rintro ⟨_,x,hx,h⟩
      rwa [unique g r.property hx (hf r)] at h
    · exact fun h => ⟨r.property,f r,hf r,h⟩

variable {S : FND05.SequenceTrees.Tree Move} {P : Player}

private lemma inTree (g : Rules B F G) (st : Strategy G P S)
    (h : s ++ [a] ∈ S.val) : step B s a := by
  have ht := ((strategy_iff _ _ _).mp st).2.1 h
  rw [g.1] at ht
  exact ht s a (by simp)

private def reply (B : ℕ → Set X) (S : FND05.SequenceTrees.Tree Move)
    (s : History) (d : ℕ) (x : X) : Prop :=
  ∃ i a, (s ++ [(i,d)]) ++ [a] ∈ S.val ∧ x ∈ B a.1

private lemma replies (b : IsTopologicalBasis (range B)) (g : Rules B F G)
    (st : Strategy G P S) (s : History) (hs : s ∈ S.val) (ht : turn s ≠ P)
    (d : ℕ) (hd : turn s = .II → d = 0) :
    ∀ᶠ x in residual X, x ∈ region B s → reply B S s d x := by
  let E := {x | x ∈ region B s → reply B S s d x}
  suffices Dense (interior E) from
    mem_of_superset (residual_of_dense_open isOpen_interior this) interior_subset
  refine dense_iff_inter_open.mpr fun U o hu => ?_
  by_cases h : (U ∩ region B s).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨i,hi,hU⟩ := refineMove b s d hd o hx
    obtain ⟨_,sub,pr,opp,_⟩ := (strategy_iff _ _ _).mp st
    have hl := sub hs
    rw [g.1] at hl
    have h1 := opp s hs ht (i,d) (by rw [g.1]; exact extend hl hi)
    obtain ⟨a,ha⟩ := pr _ h1
    have h2 := inTree g st ha
    obtain ⟨y,hy⟩ := h2.1
    have hyi := h2.2.1 (subset_closure hy)
    rw [last] at hyi
    exact ⟨y,hU hyi,mem_interior.mpr ⟨B a.1, fun z hz _ => ⟨i,a,ha,hz⟩,
      b.isOpen (mem_range_self _),hy⟩⟩
  · obtain ⟨x,hx⟩ := hu
    exact ⟨x,hx,mem_interior.mpr ⟨U,fun y hy hys => (h ⟨y,hy,hys⟩).elim,o,hx⟩⟩

private def RegularPoint (B : ℕ → Set X) (S : FND05.SequenceTrees.Tree Move)
    (P : Player) (x : X) : Prop :=
  ∀ s : History, ∀ d : ℕ, s ∈ S.val → turn s ≠ P → (turn s = .II → d = 0) →
    x ∈ region B s → reply B S s d x

private lemma regular (b : IsTopologicalBasis (range B)) (g : Rules B F G)
    (st : Strategy G P S) : ∀ᶠ x in residual X, RegularPoint B S P x := by
  unfold RegularPoint
  refine eventually_countable_forall.mpr fun s => eventually_countable_forall.mpr fun d => ?_
  by_cases h : s ∈ S.val ∧ turn s ≠ P ∧ (turn s = .II → d = 0)
  · exact (replies b g st s h.1 h.2.1 d h.2.2).mono fun _ hx _ _ _ => hx
  · exact Eventually.of_forall fun _ hs ht hd => (h ⟨hs,ht,hd⟩).elim

private lemma flipTurn (s : History) (a : Move) (P : Player) :
    turn (s ++ [a]) = P ↔ turn s ≠ P := by
  cases P <;> simp [turn] <;> omega

private lemma path (Q : History → Prop) (R : History → Move → Prop)
    (root : Q []) (next : ∀ s, Q s → ∃ a, Q (s ++ [a]) ∧ R s a) :
    ∃ r : Stream Move, ∀ n, Q (initial r n) ∧ R (initial r n) (r n) := by
  choose m hm using fun s : {s // Q s} => next s.val s.property
  let f : ℕ → {s // Q s} := Nat.rec ⟨[],root⟩ (fun _ s => ⟨_,(hm s).1⟩)
  let r := fun n => m (f n)
  have e : ∀ n, initial r n = (f n).val := by
    intro n
    induction n with
    | zero => simp [initial,f]
    | succ n ih => rw [initSucc,ih]
  exact ⟨r,fun n => by rw [e]; exact ⟨(f n).property,(hm (f n)).2⟩⟩

private lemma follow (g : Rules B F G) (st : Strategy G P S) {x : X}
    (reg : RegularPoint B S P x) (z : Baire)
    (h0 : Player.I = P → ∃ a, [a] ∈ S.val ∧ x ∈ B a.1) :
    ∃ r ∈ body S, (∀ n, x ∈ B (r n).1) ∧ (P = .II → digits r = z) := by
  let Q := fun s : History => s ∈ S.val ∧ x ∈ region B s ∧
    (turn s = P → ∃ a, s ++ [a] ∈ S.val ∧ x ∈ B a.1)
  let R := fun (s : History) (a : Move) =>
    x ∈ B a.1 ∧ (P = .II → turn s = .I → a.2 = z (s.length / 2))
  have root : Q [] := ⟨((strategy_iff _ _ _).mp st).1,mem_univ _,h0⟩
  have next : ∀ s, Q s → ∃ a, Q (s ++ [a]) ∧ R s a := by
    rintro s ⟨hs,hx,ready⟩
    by_cases ht : turn s = P
    · obtain ⟨a,ha,hy⟩ := ready ht
      refine ⟨a, ⟨ha, by rwa [last], fun h => ((flipTurn _ _ _).mp h ht).elim⟩,hy,?_⟩
      intro hp hi
      exact (Player.noConfusion (hi.symm.trans (ht.trans hp)))
    · let d := if turn s = .II then 0 else z (s.length / 2)
      obtain ⟨i,a,ha,hy⟩ := reg s d hs ht (fun h => by simp [d,h]) hx
      have hi := (inTree g st ha).2.1 (subset_closure hy)
      refine ⟨(i,d), ⟨S.property (List.prefix_append _ [a]) ha,hi,
        fun _ => ⟨a,ha,hy⟩⟩,?_,?_⟩
      · rwa [last] at hi
      · intro _ h
        simp [d,h]
  obtain ⟨r,hr⟩ := path Q R root next
  refine ⟨r,fun n => (hr n).1.1,fun n => (hr n).2.1,fun hp => ?_⟩
  funext n
  simpa [digits] using (hr (2*n)).2.2 hp (by simp [turn])

theorem first {X : Type u} [MetricSpace X] {B : ℕ → Set X} (b : IsTopologicalBasis (range B))
    {F : Set (X × Baire)} {G : Game Move} (g : Rules B F G) {S : FND05.SequenceTrees.Tree Move}
    (w : Winning G .I S) (a : Move) (ha : [a] ∈ S.val) :
    IsOpen (B a.1) ∧ (B a.1).Nonempty ∧ IsMeagre (B a.1 \ dom F) := by
  refine ⟨b.isOpen (mem_range_self _),(inTree (s := []) g w.1 ha).1,?_⟩
  apply (regular b g w.1).mono
  rintro x hx ⟨hxa,hno⟩
  obtain ⟨r,hr,hxr,_⟩ := follow g w.1 hx (fun _ => 0) (fun _ => ⟨a,ha,hxa⟩)
  have hw : r ∈ G.payoff := w.2 r hr
  rw [g.2] at hw
  obtain ⟨hg,y,hy,hF⟩ := hw
  rw [unique g hg hy hxr] at hF
  exact hno ⟨digits r,hF⟩

theorem second {X : Type u} [MetricSpace X] {B : ℕ → Set X} (b : IsTopologicalBasis (range B))
    {F : Set (X × Baire)} {G : Game Move} (g : Rules B F G) {S : FND05.SequenceTrees.Tree Move}
    (w : Winning G .II S) : IsMeagre (dom F) := by
  apply (regular b g w.1).mono
  rintro x hx ⟨z,hz⟩
  obtain ⟨r,hr,hxr,hd⟩ := follow g w.1 hx z (by simp)
  have hw : r ∉ G.payoff := w.2 r hr
  apply hw
  rw [g.2]
  refine ⟨fun n => ((strategy_iff _ _ _).mp w.1).2.1 (hr n),x,hxr,?_⟩
  rw [hd rfl]
  exact hz

private lemma localized_dom (F : Set (X × Baire)) :
    dom (localized F) = dom F \ domainOpen (dom F) := by
  ext x
  constructor
  · rintro ⟨z,hz,hx,_⟩
    exact ⟨⟨z,hz⟩,hx⟩
  · rintro ⟨⟨z,hz⟩,hx⟩
    exact ⟨z,hz,hx,trivial⟩

private lemma domain_small [SecondCountableTopology X] (A : Set X) :
    IsMeagre (domainOpen A \ A) := by
  obtain ⟨T,hc,hs,he⟩ := isOpen_sUnion_countable {U : Set X | IsOpen U ∧ IsMeagre (U \ A)}
    (fun _ h => h.1)
  have := hc.to_subtype
  unfold domainOpen
  rw [← he]
  apply (isMeagre_iUnion (f := fun t : T => t.val \ A) (fun t => (hs t.property).2)).mono
  rintro x ⟨hx,hn⟩
  obtain ⟨U,hU,hx⟩ := mem_sUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨U,hU⟩,hx,hn⟩

theorem bp {X : Type u} [MetricSpace X] [PolishSpace X] {B : ℕ → Set X}
    (b : IsTopologicalBasis (range B)) {F : Set (X × Baire)} {G : Game Move}
    (g : Rules B (localized F) G) (det : Determined G) : BaireMeasurableSet (dom F) := by
  have sm : IsMeagre (dom F \ domainOpen (dom F)) := by
    obtain ⟨P,S,w⟩ := det
    cases P with
    | I =>
      have st := (strategy_iff G .I S).mp w.1
      obtain ⟨a,ha⟩ := st.2.2.1 [] st.1
      obtain ⟨o,hn,hm⟩ := first b g w a ha
      rw [localized_dom] at hm
      have hA : IsMeagre (B a.1 \ dom F) := by
        apply IsMeagre.mono _ hm
        intro x h
        exact ⟨h.1,fun h' => h.2 h'.1⟩
      have sub : B a.1 ⊆ domainOpen (dom F) :=
        fun _ h => mem_sUnion.mpr ⟨B a.1,⟨o,hA⟩,h⟩
      exfalso
      apply not_isMeagre_of_isOpen o hn
      apply IsMeagre.mono _ hm
      intro x h
      exact ⟨h,fun h' => h'.2 (sub h)⟩
    | II =>
      rw [← localized_dom]
      exact second b g w
  exact (CategoryInProduct.baireProperty _).mpr ⟨domainOpen (dom F),
    isOpen_sUnion (fun _ h => h.1),sm.union (domain_small _)⟩

end PC2D1.FND06.CategoryGame
