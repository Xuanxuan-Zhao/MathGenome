import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_09
namespace PC2D1.FND06
open PC2D1.FND05.SequenceTrees TopologicalSpace Topology Set Filter Metric
universe u
namespace Independent
variable {X : Type u} [MetricSpace X]

private structure Cell (X : Type u) [MetricSpace X] where
  val : Set X
  op : IsOpen val
  ne : val.Nonempty

private theorem refinePairs {ι : Type} (U : ι → Cell X)
    (G : Set (X × X)) (ho : IsOpen G) (hd : Dense G)
    (s : Finset (ι × ι)) :
    ∃ V : ι → Cell X, (∀ i, (V i).val ⊆ (U i).val) ∧
      ∀ p ∈ s, p.1 ≠ p.2 → (V p.1).val ×ˢ (V p.2).val ⊆ G := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, fun _ => Subset.rfl, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨V, hv, hs⟩ := ih
    obtain ⟨i,j⟩ := p
    by_cases hij : i = j
    · subst j
      exact ⟨V, hv, by simpa using hs⟩
    obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, hxy⟩ := hd.inter_open_nonempty _
      ((V i).op.prod (V j).op) ((V i).ne.prod (V j).ne)
    obtain ⟨a,ha,b,hb,hab⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hxy)
    let A : Cell X := ⟨(V i).val ∩ interior a, (V i).op.inter isOpen_interior,
      x, hx, mem_interior_iff_mem_nhds.mpr ha⟩
    let B : Cell X := ⟨(V j).val ∩ interior b, (V j).op.inter isOpen_interior,
      y, hy, mem_interior_iff_mem_nhds.mpr hb⟩
    let W := fun k => if k = i then A else if k = j then B else V k
    have hw (k) : (W k).val ⊆ (V k).val := by
      unfold W
      split_ifs with h h'
      · subst k; exact inter_subset_left
      · subst k; exact inter_subset_left
      · exact Subset.rfl
    refine ⟨W, fun k => (hw k).trans (hv k), ?_⟩
    intro p hp h
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp only [W, ite_true, Ne.symm hij, ite_false]
      exact (Set.prod_mono (inter_subset_right.trans interior_subset)
        (inter_subset_right.trans interior_subset)).trans hab
    · exact (Set.prod_mono (hw _) (hw _)).trans (hs p hp h)

private theorem shrink (U : Cell X) {r : ℝ} (hr : 0 < r) :
    ∃ V : Cell X, closure V.val ⊆ U.val ∧ ∀ x ∈ V.val, ∀ y ∈ V.val, dist x y < r := by
  obtain ⟨z,hz⟩ := U.ne
  obtain ⟨d,hd,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (U.op.mem_nhds hz)
  let t := min d (r / 2)
  have ht : 0 < t := lt_min hd (half_pos hr)
  refine ⟨⟨ball z t, isOpen_ball, z, mem_ball_self ht⟩,
    closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall (min_le_left _ _)).trans hsub), ?_⟩
  intro x hx y hy
  have h1 := (mem_ball.mp hx).trans_le (min_le_right d (r / 2))
  have h2 := (mem_ball.mp hy).trans_le (min_le_right d (r / 2))
  exact (dist_triangle_right x y z).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves r))

private theorem getOpens [PerfectSpace X] (R : Set (X × X)) (hr : R ∈ residual _) :
    ∃ G : ℕ → Set (X × X), (∀ n, IsOpen (G n)) ∧ (∀ n, Dense (G n)) ∧
      Antitone G ∧ (⋂ n, G n) ⊆ R ∩ (diagonal X)ᶜ := by
  have hd : Dense (diagonal X)ᶜ := by
    apply dense_iff_inter_open.mpr
    rintro U ho ⟨⟨x,y⟩,h⟩
    by_cases e : x = y
    · subst y
      obtain ⟨a,ha,b,hb,hab⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds h)
      obtain ⟨z,⟨hz,_⟩,hne⟩ := preperfect_iff_nhds.mp PerfectSpace.univ_preperfect x
        (mem_univ _) a ha
      exact ⟨(z,x), hab ⟨hz,mem_of_mem_nhds hb⟩, hne⟩
    · exact ⟨(x,y),h,e⟩
  obtain ⟨S,ho,hdS,hc,hs⟩ := mem_residual_iff.mp hr
  obtain ⟨g,hg⟩ := (hc.insert (diagonal X)ᶜ).exists_eq_range (insert_nonempty _ _)
  have hG (n) : IsOpen (g n) ∧ Dense (g n) := by
    have h : g n ∈ insert (diagonal X)ᶜ S := hg.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp h with h|h
    · rw [h]; exact ⟨isClosed_diagonal.isOpen_compl,hd⟩
    · exact ⟨ho _ h, hdS _ h⟩
  let G : ℕ → Set (X × X) := Nat.rec (g 0) (fun n A => A ∩ g (n+1))
  have h (n) : IsOpen (G n) ∧ Dense (G n) ∧ G n ⊆ g n := by
    induction n with
    | zero => exact ⟨(hG 0).1,(hG 0).2,Subset.rfl⟩
    | succ n ih => exact ⟨ih.1.inter (hG _).1,
        ih.2.1.inter_of_isOpen_left (hG _).2 ih.1, inter_subset_right⟩
  refine ⟨G,fun n => (h n).1,fun n => (h n).2.1,
    antitone_nat_of_succ_le (fun _ => inter_subset_left), ?_⟩
  intro p hp
  have hmem : p ∈ ⋂₀ insert (diagonal X)ᶜ S := by
    rw [hg, sInter_range]
    exact mem_iInter.mpr fun n => (h n).2.2 (mem_iInter.mp hp n)
  rw [sInter_insert] at hmem
  exact ⟨hs hmem.2,hmem.1⟩

private theorem branch [CompleteSpace X] (U : ℕ → Cell X) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (hn : ∀ n, closure (U (n+1)).val ⊆ (U n).val)
    (hm : ∀ n, ∀ x ∈ (U (n+1)).val, ∀ y ∈ (U (n+1)).val, dist x y < r n) :
    ∃ x, ∀ n, x ∈ (U n).val := by
  choose z hz using fun n => (U n).ne
  have ha : Antitone (fun n => (U n).val) :=
    antitone_nat_of_succ_le fun n => subset_closure.trans (hn n)
  have hc : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n,he⟩ := ((tendsto_order.mp hr).2 ε hε).exists
    exact ⟨n+1, fun i hi j hj =>
      (hm n _ (ha hi (hz i)) _ (ha hj (hz j))).trans he⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,fun n => hn n (isClosed_closure.mem_of_tendsto hx ?_)⟩
  filter_upwards [eventually_ge_atTop (n+1)] with i hi
  exact subset_closure (ha hi (hz i))

private abbrev Bits (n : ℕ) := Fin n → Bool
private def cut (n : ℕ) (x : Cantor) : Bits n := fun i => x i.val
private def parent {n : ℕ} (i : Bits (n+1)) : Bits n := fun k => i k.castSucc

private theorem step (n : ℕ) (U : Bits n → Cell X) (r : ℝ) (hr : 0 < r)
    (G : Set (X × X)) (ho : IsOpen G) (hd : Dense G) :
    ∃ V : Bits (n+1) → Cell X,
      (∀ i, closure (V i).val ⊆ (U (parent i)).val) ∧
      (∀ i, ∀ x ∈ (V i).val, ∀ y ∈ (V i).val, dist x y < r) ∧
      ∀ i j, i ≠ j → (V i).val ×ˢ (V j).val ⊆ G := by
  choose A ha hm using fun i : Bits (n+1) => shrink (U (parent i)) hr
  obtain ⟨V,hv,hp⟩ := refinePairs A G ho hd Finset.univ
  exact ⟨V,fun i => (closure_mono (hv i)).trans (ha i),
    fun i x hx y hy => hm i x (hv i hx) y (hv i hy),
    fun i j => hp (i,j) (Finset.mem_univ _)⟩

private theorem construct [CompleteSpace X] [Nonempty X] [PerfectSpace X]
    (R : Set (X × X)) (hR : R ∈ residual _) :
    ∃ f : Cantor → X, IsEmbedding f ∧ ∀ x y, x ≠ y → (f x, f y) ∈ R := by
  classical
  obtain ⟨G,ho,hd,ha,hs⟩ := getOpens R hR
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  choose nextLevel hn hm hp using fun n U =>
    step n U (r n) (hr n).1 (G n) (ho n) (hd n)
  let L : (n : ℕ) → Bits n → Cell X :=
    Nat.rec (motive := fun n => Bits n → Cell X)
      (fun _ => ⟨univ,isOpen_univ,univ_nonempty⟩) nextLevel
  choose f hf using fun x : Cantor => branch (fun n => L n (cut n x)) r ht
    (fun n => hn n (L n) (cut (n+1) x)) (fun n => hm n (L n) (cut (n+1) x))
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n,he⟩ := ((tendsto_order.mp ht).2 ε hε).exists
    have hcut : Continuous (cut (n+1)) := continuous_pi fun i => continuous_apply i.val
    have hloc : ∀ᶠ y in 𝓝 x, cut (n+1) y = cut (n+1) x :=
      hcut.continuousAt.preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds (mem_singleton _))
    filter_upwards [hloc] with y hy
    have h := hf y (n+1)
    rw [hy] at h
    exact (hm n (L n) (cut (n+1) x) _ h _ (hf x (n+1))).trans he
  have hpair (x y : Cantor) (h : x ≠ y) : (f x, f y) ∈ R ∩ (diagonal X)ᶜ := by
    obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := Function.ne_iff.mp h
    apply hs
    apply mem_iInter.mpr
    intro m
    let n := max m k
    have hkn : k ≤ n := le_max_right _ _
    have he : cut (n+1) x ≠ cut (n+1) y :=
      fun e => hk (congrFun e ⟨k,Nat.lt_succ_of_le hkn⟩)
    exact ha (show m ≤ n from le_max_left _ _)
      (hp n (L n) _ _ he ⟨hf x (n+1),hf y (n+1)⟩)
  have hi : Function.Injective f := by
    intro x y h
    by_contra hne
    exact (hpair x y hne).2 h
  exact ⟨f,(hc.isClosedEmbedding hi).isEmbedding,fun x y h => (hpair x y h).1⟩

end Independent

theorem independent_points {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [Nonempty X] [PerfectSpace X] (R : Set (X × X)) (hR : R ∈ residual (X × X)) :
    ∃ f : Cantor → X, IsEmbedding f ∧ ∀ x y, x ≠ y → (f x, f y) ∈ R := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact Independent.construct R hR

end PC2D1.FND06
