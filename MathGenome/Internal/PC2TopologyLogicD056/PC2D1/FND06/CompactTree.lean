import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CompactTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_01

namespace PC2D1.FND06.CompactTree
open PC2D1.FND05.SequenceTrees TopologicalSpace Set
universe u
local notation "Tr" => FND05.SequenceTrees.Tree ℕ
attribute [local instance] treeTopology

private theorem scan_eq {x y : Cantor} {n : ℕ} (h : y ∈ PiNat.cylinder x n) :
    scan y n = scan x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, scan, ih (PiNat.cylinder_anti _ (Nat.le_succ n) h),
      PiNat.mem_cylinder_iff.mp h n (Nat.lt_succ_self _)]

private theorem grows (x : Cantor) {i j : ℕ} (h : i ≤ j) :
    (scan x i).1 <+: (scan x j).1 := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih =>
    apply ih.trans
    rw [scan]
    unfold step
    split
    · exact List.prefix_refl _
    split
    · exact ⟨_, rfl⟩
    exact List.prefix_refl _

theorem cylinder_test : Expected.cylinder_test := by
  intro T x n
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← scan_eq h]
    exact hy n
  intro h
  let y : Cantor := fun i => if i < n then x i else false
  have hy : y ∈ PiNat.cylinder x n := PiNat.mem_cylinder_iff.mpr fun i hi => ite_eq_left hi
  rw [← scan_eq hy] at h
  refine ⟨y, ?_, hy⟩
  intro m
  rcases le_total m n with hm|hm
  · have hp := grows y hm
    rcases h with he|he
    · rw [he] at hp
      exact Or.inl (by simpa using hp)
    exact Or.inr (T.property hp he)
  have he : (scan y m).1 = (scan y n).1 := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [scan, show y m = false from ite_eq_right (not_lt.mpr hm)]
      unfold step
      split <;> exact ih
  rwa [he]

private theorem test_clopen (s : List ℕ) :
    IsClopen {T : Tr | s = [] ∨ s ∈ T.val} := by
  classical
  have hc : Continuous (fun T : Tr => fun w : List ℕ => decide (w ∈ T.val)) :=
    continuous_induced_dom
  convert (isClopen_discrete {b : Bool | s = [] ∨ b = true}).preimage
    ((continuous_apply s).comp hc) using 1
  ext
  simp

private theorem graph : IsClosed {p : Tr × Cantor | p.2 ∈ codes p.1} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨T,x⟩ hx
  change ¬ ∀ n, (scan x n).1 = [] ∨ (scan x n).1 ∈ T.val at hx
  obtain ⟨n, hn⟩ := not_forall.mp hx
  refine ⟨_, ?_, ((test_clopen (scan x n).1).isClosed.isOpen_compl.prod
    (PiNat.isOpen_cylinder (fun _ => Bool) x n)), hn, PiNat.self_mem_cylinder _ _⟩
  rintro ⟨S,y⟩ ⟨hs,hy⟩ h
  apply hs
  change (scan x n).1 = [] ∨ (scan x n).1 ∈ S.val
  rw [← scan_eq hy]
  exact h n

private def compactCodes (T : Tr) : Compacts Cantor :=
  ⟨codes T, (graph.preimage ((continuous_const (y := T)).prodMk continuous_id)).isCompact⟩

attribute [local instance] TopologicalSpace.vietoris
private theorem cont : Continuous compactCodes := by
  apply (Compacts.isEmbedding_coe (α := Cantor)).continuous_iff.mpr
  apply vietoris.continuous_iff.mpr
  constructor
  · intro U hU
    have h := isClosedMap_fst_of_compactSpace _ (graph.inter
      (hU.isClosed_compl.preimage continuous_snd))
    convert h.isOpen_compl using 1
    ext T
    change codes T ⊆ U ↔ _
    simp [Set.subset_def]
  · intro F hF
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_forall_mem_open]
    intro T hT
    change ¬ codes T ⊆ F at hT
    obtain ⟨x,hx,hxf⟩ := not_subset.mp hT
    obtain ⟨_, ⟨y,n,rfl⟩, hy, hs⟩ :=
      (PiNat.isTopologicalBasis_cylinders (E := fun _ => Bool)).exists_subset_of_mem_open
        (show x ∈ Fᶜ from hxf) hF.isOpen_compl
    refine ⟨_, ?_, (test_clopen (scan y n).1).isOpen,
      (cylinder_test T y n).mp ⟨x,hx,hy⟩⟩
    intro S hS hsub
    obtain ⟨z,hz,hzy⟩ := (cylinder_test S y n).mpr hS
    exact hs hzy (hsub hz)

private theorem path_of_growth {T : Tr} {x : Cantor} (hx : x ∈ codes T)
    (hg : ∀ k, ∃ n, k < (scan x n).1.length) : (body T).Nonempty := by
  choose t ht using hg
  let a : Baire := fun i => (scan x (t i)).1[i]'(ht i)
  refine ⟨a, fun k => ?_⟩
  have hmem : (scan x (t k)).1 ∈ T.val := by
    rcases hx (t k) with h|h
    · have := ht k
      simp [h] at this
    exact h
  apply T.property _ hmem
  have he : initial a k = (scan x (t k)).1.take k := by
    apply List.ext_getElem
    · simp [initial, Nat.min_eq_left (ht k).le]
    intro i hi hj
    simp only [initial, List.length_ofFn] at hi
    simp only [initial, List.getElem_ofFn, List.getElem_take]
    have hik := hi.trans (ht k)
    change (scan x (t i)).1[i]'(ht i) = (scan x (t k)).1[i]'hik
    rcases le_total (t i) (t k) with h|h
    · exact (grows x h).getElem (ht i)
    exact ((grows x h).getElem hik).symm
  rw [he]
  exact List.take_prefix _ _

private theorem padded {T : Tr} (hT : body T = ∅) {x : Cantor} (hx : x ∈ codes T) :
    ∃ n, ∀ m ≥ n, x m = false := by
  by_contra! hn
  apply Set.nonempty_iff_ne_empty.mp (path_of_growth hx ?_) hT
  have more (i : ℕ) : ∃ j, (scan x i).1.length < (scan x j).1.length := by
    obtain ⟨m,hm,hb⟩ := hn (i+1)
    have hb' : x m = true := by simpa using hb
    cases m with
    | zero => omega
    | succ m =>
      have hle := (grows x (show i ≤ m by omega)).length_le
      refine ⟨m+1+1, ?_⟩
      rw [scan, scan, hb']
      cases hq : (scan x m).2.2 <;> cases hr : x m <;>
        simp [step,hq,hr] <;> omega
  intro k
  induction k with
  | zero => exact more 0
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := more i
    exact ⟨j,by omega⟩

private theorem small {T : Tr} (hT : body T = ∅) : (codes T).Countable := by
  let pad : List Bool → Cantor := fun l i => l[i]?.getD false
  apply (countable_range pad).mono
  intro x hx
  obtain ⟨n,hn⟩ := padded hT hx
  refine ⟨initial x n, ?_⟩
  funext i
  by_cases hi : i < n
  · simp [pad,initial,List.getElem?_eq_getElem,hi]
  · simp [pad,initial,List.getElem?_eq_none,not_lt.mp hi,hn i (not_lt.mp hi)]

/-- The delimiter schedule depends only on the branch. -/
private def marker (a : Baire) (q : State) : Bool :=
  decide (q.2.1 = a q.1.length)

private def schedule (a : Baire) : ℕ → State
  | 0 => ([], 0, false)
  | n+1 => step (schedule a n) (marker a (schedule a n))

private def encode (a : Baire) (y : Cantor) : Cantor := fun n =>
  let q := schedule a n
  if q.2.2 then y (q.1.length - 1) else marker a q

private theorem follows (a : Baire) (y : Cantor) (n : ℕ) :
    scan (encode a y) n = schedule a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, ih, schedule]
    cases h : (schedule a n).2.2 <;> simp [encode,step,h]

private theorem longer (a : Baire) (k : ℕ) :
    initial a (k+1) = initial a k ++ [a k] := by
  unfold initial
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

private theorem valid {T : Tr} {a : Baire} (ha : a ∈ body T) (y : Cantor) :
    encode a y ∈ codes T := by
  intro n
  rw [follows]
  have hh : ∃ k, (schedule a n).1 = initial a k := by
    induction n with
    | zero => exact ⟨0, by simp [schedule,initial]⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      rw [schedule]
      by_cases h : (schedule a n).2.2 = true
      · exact ⟨k, by simp [step,h,hk]⟩
      by_cases he : (schedule a n).2.1 = a k
      · refine ⟨k+1, ?_⟩
        rw [longer]
        simp [step,h,hk,marker,he,initial]
      exact ⟨k, by simp [step,h,hk,marker,he,initial]⟩
  obtain ⟨k,hk⟩ := hh
  rw [hk]
  exact Or.inr (ha k)

private theorem free (a : Baire) (k : ℕ) :
    ∃ n, schedule a n = (initial a (k+1), 0, true) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have start : ∃ n, schedule a n = (initial a k, 0, false) := by
      cases k with
      | zero => exact ⟨0,by simp [schedule,initial]⟩
      | succ k =>
        obtain ⟨n,hn⟩ := ih k (Nat.lt_succ_self _)
        exact ⟨n+1,by rw [schedule,hn]; simp [step]⟩
    obtain ⟨n,hn⟩ := start
    have run (j : ℕ) (hj : j ≤ a k) :
        schedule a (n+j) = (initial a k, j, false) := by
      induction j with
      | zero => exact hn
      | succ j ih =>
        rw [← Nat.add_assoc, schedule, ih (by omega)]
        simp [step,marker,initial,show j ≠ a k by omega]
    refine ⟨n + a k + 1, ?_⟩
    rw [schedule, run _ le_rfl, longer]
    simp [step,marker,initial]

private theorem copy (a : Baire) : Topology.IsEmbedding (encode a) := by
  have hc : Continuous (encode a) := by
    apply continuous_pi
    intro i
    by_cases h : (schedule a i).2.2 = true
    · simpa [encode,h] using (continuous_apply (A := fun _ : ℕ => Bool)
        ((schedule a i).1.length - 1))
    simp [encode,h,continuous_const]
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro y z he
  funext k
  obtain ⟨n,hn⟩ := free a k
  simpa [encode,hn,initial] using congrFun he n

private theorem large {X : Type u} [TopologicalSpace X] {s : Set X}
    {f : Cantor → X} (hf : Topology.IsEmbedding f) (hs : range f ⊆ s) :
    ¬ s.Countable := by
  intro h
  let g : Cantor → s := fun x => ⟨f x, hs (mem_range_self x)⟩
  have hg : Function.Injective g := fun _ _ e => hf.injective (congrArg Subtype.val e)
  have : Countable s := h
  have : Countable Cantor := hg.countable
  obtain ⟨r,hr⟩ := exists_surjective_nat Cantor
  obtain ⟨i,hi⟩ := hr (fun j => !(r j j))
  have bad : r i i = !(r i i) := congrFun hi i
  cases hv : r i i <;> simp [hv] at bad

theorem reduction : Expected.reduction.{u} := by
  intro X _ _ _
  obtain ⟨C,hC,hcc,-⟩ := C03_01.perfect_kernel X
  have hn : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, compl_empty] at hcc
    exact not_countable_univ hcc
  obtain ⟨e,he,-⟩ := CantorInOpen.exists_embedding_inter hC isOpen_univ
    (by simpa using hn)
  refine ⟨e, Compacts.map e he.continuous ∘ compactCodes, he,
    he.continuous.compacts_map.comp cont, fun T => ⟨rfl, ?_⟩⟩
  have big : (body T).Nonempty → ∃ f : Cantor → X, Topology.IsEmbedding f ∧
      range f ⊆ e '' codes T := by
    rintro ⟨a,ha⟩
    refine ⟨e ∘ encode a, he.comp (copy a), ?_⟩
    rintro _ ⟨y,rfl⟩
    exact ⟨_, valid ha y, rfl⟩
  refine ⟨⟨?_,fun ht => (small ht).image e⟩,big⟩
  intro h
  by_contra ht
  obtain ⟨f,hf,hs⟩ := big (nonempty_iff_ne_empty.mpr ht)
  exact large hf hs h

end PC2D1.FND06.CompactTree
