import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HurewiczScheme

namespace PC2D1.FND06.C06_11
open PC2D1.FND05.SequenceTrees HurewiczScheme Set Filter Metric
open scoped Topology
universe u
variable {X : Type u} [MetricSpace X] {A : Set X} {F : Set (X × Baire)}
variable (S : Scheme A F)

lemma init_step (b : Baire) (n : ℕ) :
    initial b (n+1) = initial b n ++ [b n] := by
  unfold initial
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

lemma len (b : Baire) (n : ℕ) : (initial b n).length = n := List.length_ofFn

lemma branch_nested (b : Baire) :
    Antitone (fun n => closure (S.p (initial b n)).U) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [init_step]
  exact (S.nested _ _).trans subset_closure

lemma branch_small (b : Baire) {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ x ∈ closure (S.p (initial b n)).U, ∀ y ∈ closure (S.p (initial b n)).U,
      dist x y < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he
    (show (1:ℝ)/2 < 1 by norm_num)
  refine ⟨n+1, ?_⟩
  rw [init_step]
  intro x hx y hy
  apply lt_of_le_of_lt (S.bound _ _ x hx y hy)
  rw [len]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn

lemma branch_exists [CompleteSpace X] (hf : IsClosed F) (hp : A = Prod.fst '' F)
    (b : Baire) : ∃ x ∈ A, ∀ n, x ∈ (S.p (initial b n)).U := by
  have h : ∀ n, ∃ x ∈ (S.p (initial b n)).U, ∃ y ∈ cylinder (S.p (initial b n)).t,
      (x,y) ∈ F := by
    intro n
    obtain ⟨x, hx⟩ := closure_nonempty_iff.mp ⟨_, S.adherent (initial b n)⟩
    exact ⟨x, (S.p _).region hx.1, (S.p _).witness x hx.1⟩
  choose x hx y hy hxy using h
  have hc : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨n, hn⟩ := branch_small S b he
    exact ⟨n, fun i hi j hj => hn _ (branch_nested S b hi (subset_closure (hx i)))
      _ (branch_nested S b hj (subset_closure (hx j)))⟩
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  have ht (n) : initial (y n) n = (S.p (initial b n)).t := by
    have e := hy n
    unfold cylinder at e
    simp only [mem_ofPred_eq, S.depth, len] at e
    exact e
  have hs (n m : ℕ) (hm : n ≤ m) : initial (y m) n = (S.p (initial b n)).t := by
    induction hm using Nat.decreasingInduction with
    | self => exact ht _
    | of_succ n _ ih =>
      rw [init_step, init_step] at ih
      obtain ⟨k,hk⟩ := S.extendsBy (initial b n) (b n)
      rw [hk] at ih
      exact List.append_inj_left ih (by rw [len, S.depth, len])
  have hy' : Tendsto y atTop (𝓝 (fun i => y (i+1) i)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with m hm
    have e := (ht (i+1)).trans (hs _ _ hm).symm
    rw [init_step, init_step] at e
    exact List.singleton_inj.mp (List.append_inj_right e (by rw [len,len]))
  refine ⟨z, hp.symm ▸ ?_, ?_⟩
  · exact ⟨_, hf.mem_of_tendsto (hz.prodMk_nhds hy') (Eventually.of_forall hxy), rfl⟩
  · intro n
    have hmem : z ∈ closure (S.p (initial b (n+1))).U :=
      isClosed_closure.mem_of_tendsto hz ((eventually_ge_atTop (n+1)).mono fun m hm =>
        branch_nested S b hm (subset_closure (hx m)))
    rw [init_step] at hmem
    exact S.nested _ _ hmem

lemma branch_embedding (f : Baire → X)
    (h : ∀ b n, f b ∈ (S.p (initial b n)).U) : Topology.IsEmbedding f := by
  have agree (a b : Baire) (n : ℕ) (ha : f a ∈ (S.p (initial b n)).U) :
      initial a n = initial b n := by
    induction n with
    | zero => simp [initial]
    | succ n ih =>
      have e := h a (n+1)
      rw [init_step] at ha e ⊢
      rw [init_step b]
      have eq := ih (S.nested _ _ (subset_closure ha))
      rw [eq] at e ⊢
      have hab : a n = b n := by
        by_contra ne
        exact Set.disjoint_left.mp (S.separate _ ne) (subset_closure e) (subset_closure ha)
      rw [hab]
  have digit (a b : Baire) (i : ℕ) (ha : f a ∈ (S.p (initial b (i+1))).U) :
      a i = b i := by
    have e := agree a b _ ha
    rw [init_step, init_step] at e
    exact List.singleton_inj.mp (List.append_inj_right e (by rw [len,len]))
  refine ⟨Topology.isInducing_iff_nhds.mpr fun b => le_antisymm ?_ ?_, ?_⟩
  · apply map_le_iff_le_comap.mp
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨n,hn⟩ := branch_small S b he
    filter_upwards [(PiNat.isOpen_cylinder (fun _ => ℕ) b n).mem_nhds
      (PiNat.self_mem_cylinder b n)] with a ha
    have e : initial a n = initial b n :=
      congrArg List.ofFn (funext fun i : Fin n => PiNat.mem_cylinder_iff.mp ha i.val i.isLt)
    have m := h a n
    rw [e] at m
    exact hn _ (subset_closure m) _ (subset_closure (h b n))
  · rw [← Filter.tendsto_id']
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [preimage_mem_comap ((S.p _).opened.mem_nhds (h b (i+1)))] with a ha
    exact (digit a b i ha).symm
  · intro a b hab
    funext i
    exact digit a b i (hab.symm ▸ h b (i+1))

abbrev State := Word ℕ × ℕ

def step (s : State) (d : Bool) : State :=
  if d then (s.1 ++ [s.2], 0) else (s.1, s.2+1)

def run (c : Cantor) : ℕ → State
  | 0 => ([],0)
  | n+1 => step (run c n) (c n)

def tailSet (s : State) : Set X :=
  {x | x = S.q s.1 ∨ ∃ j ≥ s.2, x ∈ closure (S.p (s.1 ++ [j])).U}

lemma tail_sub (s : State) : tailSet S s ⊆ closure (S.p s.1).U := by
  rintro x (rfl | ⟨j,_,hj⟩)
  · exact closure_mono (fun _ hx => (S.p s.1).region hx.1 :
      core A (S.p s.1).B ⊆ (S.p s.1).U) (S.adherent _)
  · exact subset_closure (S.nested _ _ hj)

lemma tail_step (s : State) (d : Bool) : tailSet S (step s d) ⊆ tailSet S s := by
  cases d
  · rintro x (e | ⟨j,hj,h⟩)
    · exact Or.inl e
    · exact Or.inr ⟨j, Nat.le_of_succ_le hj, h⟩
  · exact fun x hx => Or.inr ⟨s.2, le_rfl, tail_sub S _ hx⟩

lemma tail_disjoint (s : State) :
    Disjoint (tailSet S (step s false)) (tailSet S (step s true)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h : x ∈ closure (S.p (s.1 ++ [s.2])).U := tail_sub S _ hy
  rcases hx with e | ⟨j,hj,hx⟩
  · exact S.misses _ _ (e ▸ h)
  · exact Set.disjoint_left.mp (S.separate s.1 (Nat.ne_of_lt hj)) h hx

lemma run_mono (c : Cantor) : Antitone (fun n => tailSet S (run c n)) :=
  antitone_nat_of_succ_le fun n => tail_step S _ _

lemma run_false (c : Cantor) (n k : ℕ) (h : ∀ j < k, c (n+j) = false) :
    run c (n+k) = ((run c n).1, (run c n).2+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, run, h k (Nat.lt_succ_self _), ih (fun j hj => h j (by omega))]
    rfl

lemma classify (c : Cantor) :
    (∃ n, ∀ k, run c (n+k) = ((run c n).1, (run c n).2+k)) ∨
    ∃ b : Baire, ∃ t : ℕ → ℕ, ∀ n, n ≤ t n ∧ run c (t n) = (initial b n,0) := by
  classical
  by_cases h : ∀ n, ∃ k : ℕ, c (n+k) = true
  · right
    let g := fun n => Nat.find (h n)
    let t : ℕ → ℕ := Nat.rec 0 (fun _ i => i + g i + 1)
    let b : Baire := fun n => g (t n)
    refine ⟨b,t,?_⟩
    intro n
    induction n with
    | zero => simp [run,t,initial]
    | succ n ih =>
      change n+1 ≤ t n + g (t n) + 1 ∧ run c (t n + g (t n) + 1) = _
      refine ⟨by omega, ?_⟩
      have hz : ∀ j < g (t n), c (t n+j) = false := fun j hj =>
        Bool.eq_false_iff.mpr (Nat.find_min (h (t n)) hj)
      rw [run, show c (t n + g (t n)) = true from Nat.find_spec (h _),
        run_false c _ _ hz, ih.2, init_step]
      simp [step,b]
  · push Not at h
    obtain ⟨n, hn⟩ := h
    exact Or.inl ⟨n,fun k => run_false c n k fun j _ => Bool.eq_false_iff.mpr (hn j)⟩

lemma code_point (f : Baire → X) (h : ∀ b n, f b ∈ (S.p (initial b n)).U)
    (c : Cantor) : ∃ x ∈ range S.q ∪ range f, (∀ n, x ∈ tailSet S (run c n)) ∧
      ∀ ε > (0:ℝ), ∃ n, tailSet S (run c n) ⊆ ball x ε := by
  rcases classify c with ⟨n,hn⟩ | ⟨b,t,ht⟩
  · refine ⟨_, Or.inl (mem_range_self (f := S.q) (run c n).1), ?_, ?_⟩
    · intro m
      apply run_mono S c (Nat.le_add_left m n)
      dsimp only
      rw [hn]
      exact Or.inl rfl
    · intro ε he
      obtain ⟨k,hk⟩ := eventually_atTop.1
        (S.converges (run c n).1 _ isOpen_ball (mem_ball_self he))
      refine ⟨n+k, ?_⟩
      rw [hn]
      rintro y (rfl | ⟨j,hj,hj'⟩)
      · exact mem_ball_self he
      · exact hk j (le_trans (Nat.le_add_left _ _) hj) hj'
  · refine ⟨f b,Or.inr (mem_range_self b),?_,?_⟩
    · intro n
      apply run_mono S c (ht n).1
      dsimp only
      rw [(ht n).2]
      have e := h b (n+1)
      rw [init_step] at e
      exact Or.inr ⟨b n, Nat.zero_le _, subset_closure e⟩
    · intro ε he
      obtain ⟨n,hn⟩ := branch_small S b he
      refine ⟨t n,?_⟩
      rw [(ht n).2]
      exact fun y hy => hn _ (tail_sub S _ hy) _ (subset_closure (h b n))

lemma encode_branch (f : Baire → X) (h : ∀ b n, f b ∈ (S.p (initial b n)).U)
    (b : Baire) : ∃ c, ∀ n, f b ∈ tailSet S (run c n) := by
  let d : State → Bool := fun s => decide (s.2 = b s.1.length)
  let r : ℕ → State := Nat.rec ([],0) (fun _ s => step s (d s))
  let c : Cantor := fun n => d (r n)
  have eq (n) : run c n = r n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run, ih]
  have inv (n) : ∃ k, (r n).1 = initial b k ∧ (r n).2 ≤ b k := by
    induction n with
    | zero => exact ⟨0, by simp [r,initial], Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨k,hk,hi⟩ := ih
      change ∃ k, (step (r n) (d (r n))).1 = _ ∧ (step (r n) (d (r n))).2 ≤ b k
      by_cases e : (r n).2 = b k
      · exact ⟨k+1, by simp [step,d,hk,len,e,init_step], by simp [step,d,hk,len,e]⟩
      · exact ⟨k, by simp [step,d,hk,len,e], by simp [step,d,hk,len,e]; omega⟩
  refine ⟨c,fun n => ?_⟩
  obtain ⟨k,hk,hi⟩ := inv n
  rw [eq]
  have e := h b (k+1)
  rw [init_step, ← hk] at e
  exact Or.inr ⟨b k,hi,subset_closure e⟩

lemma same_run (c d : Cantor) (n : ℕ) (e : ∀ i < n, d i = c i) : run d n = run c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih (fun i hi => e i (by omega)),e n (by omega)]

lemma code_inj (g : Cantor → X) (hg : ∀ c n, g c ∈ tailSet S (run c n)) :
    Function.Injective g := by
  intro c d e
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have a := hg c (n+1)
    have b := hg d (n+1)
    rw [run,e] at a
    rw [run,same_run c d n (fun i hi => (ih i hi).symm)] at b
    cases hc : c n <;> cases hd : d n <;> rw [hc] at a <;> rw [hd] at b
    · exact False.elim (Set.disjoint_left.mp (tail_disjoint S _) a b)
    · exact False.elim (Set.disjoint_left.mp (tail_disjoint S _) b a)

theorem hurewicz : Expected.hurewicz.{u} := by
  intro Y t p B ha hn
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  obtain ⟨G,hG,hp,⟨T⟩⟩ := exists_scheme B ha hn
  choose f hf h using branch_exists T hG hp
  choose g hg hm hs using code_point T f h
  have uniq (c : Cantor) (x : Y) (hx : ∀ n, x ∈ tailSet T (run c n)) : g c = x := by
    by_contra ne
    obtain ⟨n,hn⟩ := hs c _ (dist_pos.mpr (Ne.symm ne))
    exact lt_irrefl _ (mem_ball.mp (hn (hx n)))
  have cont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro c
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨n,hn⟩ := hs c ε he
    filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) c n).mem_nhds
      (PiNat.self_mem_cylinder c n)] with d hd
    apply mem_ball.mp
    apply hn
    rw [← same_run c d n (PiNat.mem_cylinder_iff.mp hd)]
    exact hm _ _
  have emb := cont.isClosedEmbedding (code_inj T g hm)
  refine ⟨range g, ⟨emb.isEmbedding.toHomeomorph⟩, ?_, ?_, ?_,
    emb.isClosed_range.preimage continuous_subtype_val⟩
  · apply (countable_range T.q).mono
    rintro _ ⟨⟨c,rfl⟩,hc⟩
    rcases hg c with q | ⟨b,e⟩
    · exact q
    · exact False.elim (hc (e ▸ hf b))
  · rintro _ ⟨c,rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨n,hn⟩ := hs c ε he
    let d : Cantor := fun i => if i < n then c i else false
    have eq := same_run c d n (fun i hi => ite_eq_left hi)
    have e : g d = T.q (run c n).1 := by
      apply uniq
      intro m
      apply run_mono T d (Nat.le_add_left m n)
      dsimp only
      rw [run_false d n m (fun j _ => ite_eq_right (by omega)),eq]
      exact Or.inl rfl
    refine ⟨g d, ⟨mem_range_self d, by rw [e]; exact T.outside _⟩, ?_⟩
    rw [dist_comm]
    exact mem_ball.mp (hn (eq ▸ hm d n))
  · have eq : range g ∩ B = range f := by
      ext x
      constructor
      · rintro ⟨⟨c,rfl⟩,hc⟩
        rcases hg c with ⟨s,e⟩ | q
        · exact False.elim (T.outside s (e.symm ▸ hc))
        · exact q
      · rintro ⟨b,rfl⟩
        obtain ⟨c,hc⟩ := encode_branch T f h b
        exact ⟨⟨c, uniq c _ hc⟩, hf b⟩
    rw [eq]
    exact ⟨(branch_embedding T f h).toHomeomorph⟩

end PC2D1.FND06.C06_11
