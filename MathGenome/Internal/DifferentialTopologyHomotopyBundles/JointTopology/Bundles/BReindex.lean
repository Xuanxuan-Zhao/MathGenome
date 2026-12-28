import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReindex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

noncomputable section
namespace JointTopology.Bundles
namespace Reindex
open TopologicalSpace
universe u
variable {G : Type u}

def rate (t : unitInterval) (i : ℕ+) : ℝ :=
  max 0 (min 1 ((((i.val : ℝ) + 1) * t.val - 1) * i.val))

lemma bounds (t : unitInterval) (i : ℕ+) : rate t i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma full (t : unitInterval) (i : ℕ+) (h : 1 ≤ (i.val : ℝ) * t.val) :
    rate t i = 1 := by
  have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  unfold rate
  rw [min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h hi] :
    (1 : ℝ) ≤ ((i.val + 1 : ℝ) * t.val - 1) * i.val), max_eq_right zero_le_one]

lemma later (t : unitInterval) {j i : ℕ+} (h : j < i) (p : 0 < rate t j) :
    rate t i = 1 := by
  apply full
  have hj : (j.val : ℝ) + 1 ≤ i.val := by
    exact_mod_cast (show j.val + 1 ≤ i.val from h)
  by_contra! hn
  have a := (mul_le_mul_of_nonneg_right hj t.property.1).trans hn.le
  have b := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (Nat.cast_nonneg (α := ℝ) j.val)
  exact p.not_ge (max_le le_rfl ((min_le_right _ _).trans b))

def part (t : unitInterval) (w : ℕ+ →₀ ℝ) : ℕ+ →₀ ℝ :=
  Finsupp.onFinset w.support (fun i => rate t i * w i) (by
    intro i hi
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi))

variable (f : ℕ+ ↪ ℕ+)

def weights (t : unitInterval) (w : ℕ+ →₀ ℝ) :=
  w - part t w + (part t w).embDomain f

lemma total (t : unitInterval) (x : EG G) :
    (weights f t x.weight).sum (fun _ a => a) = 1 := by
  unfold weights
  rw [Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl),
      Finsupp.sum_sub_index (by intros; rfl), Finsupp.sum_embDomain, sub_add_cancel]
  exact x.total

lemma stay (t : unitInterval) (x : EG G) (i : ℕ+) :
    0 ≤ x.weight i - part t x.weight i :=
  sub_nonneg.mpr (mul_le_of_le_one_left (x.nonneg i) (bounds t i).2)

lemma incoming (t : unitInterval) (x : EG G) (i : ℕ+) :
    0 ≤ (part t x.weight).embDomain f i := by
  by_cases h : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    rw [Finsupp.embDomain_apply_self]
    exact mul_nonneg (bounds t j).1 (x.nonneg j)
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ h]

def feeds (t : unitInterval) (i j : ℕ+) : Prop :=
  (i = j ∧ rate t j < 1) ∨ (i = f j ∧ 0 < rate t j)

lemma unique (hf : ∀ j, j ≤ f j) (t : unitInterval) {i j k : ℕ+}
    (a : feeds f t i j) (b : feeds f t i k) : j = k := by
  have aux : ∀ l, rate t (f l) < 1 → 0 < rate t l → f l = l := by
    intro l h p
    exact ((hf l).eq_or_lt.resolve_right fun q => h.ne (later t q p)).symm
  rcases a with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases b with ⟨e,p⟩|⟨e,p⟩
  · exact e
  · rw [e] at h ⊢; exact aux k h p
  · subst k; exact (aux j p h).symm
  · exact f.injective e

lemma source (t : unitInterval) (x : EG G) (i : ℕ+)
    (h : 0 < weights f t x.weight i) :
    ∃ j, feeds f t i j ∧ 0 < x.weight j := by
  simp only [weights, Finsupp.add_apply, Finsupp.sub_apply] at h
  by_cases a : 0 < x.weight i - part t x.weight i
  · change 0 < x.weight i - rate t i * x.weight i at a
    refine ⟨i, Or.inl ⟨rfl, ?_⟩, ?_⟩
    · exact lt_of_le_of_ne (bounds t i).2 (by intro e; rw [e, one_mul, sub_self] at a; exact lt_irrefl _ a)
    · exact (mul_nonneg (bounds t i).1 (x.nonneg i)).trans_lt (sub_pos.mp a)
  have b : 0 < (part t x.weight).embDomain f i := lt_of_le_of_lt (neg_nonneg.mpr (le_of_not_gt a)) (neg_lt_iff_pos_add.mpr (by rw [add_comm]; exact h))
  by_cases e : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := e
    rw [Finsupp.embDomain_apply_self] at b
    change 0 < rate t j * x.weight j at b
    exact ⟨j, Or.inr ⟨rfl, pos_of_mul_pos_left b (x.nonneg j)⟩,
      pos_of_mul_pos_right b (bounds t j).1⟩
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ e] at b
    exact (lt_irrefl _ b).elim

def move (t : unitInterval) (x : EG G) : EG G where
  weight := weights f t x.weight
  nonneg i := add_nonneg (stay t x i) (incoming f t x i)
  total := total f t x
  label i h := x.label _ (source f t x i h).choose_spec.2

lemma label (hf : ∀ j, j ≤ f j) (t : unitInterval) (x : EG G) (i j : ℕ+)
    (h : 0 < (move f t x).weight i) (a : feeds f t i j) (p : 0 < x.weight j) :
    (move f t x).label i h = x.label j p := by
  have e := unique f hf t (source f t x i h).choose_spec.1 a
  subst j
  rfl

lemma equal {x y : EG G} (h : x.weight = y.weight)
    (l : ∀ i a b, x.label i a = y.label i b) : x = y := by
  cases x; cases y
  cases h
  congr
  exact funext fun i => funext fun a => l i a a

lemma start (hf : ∀ j, j ≤ f j) (x : EG G) : move f 0 x = x := by
  have z (i : ℕ+) : rate 0 i = 0 := by simp [rate, Nat.cast_nonneg]
  apply equal
  · change weights f 0 x.weight = _
    have e : part 0 x.weight = 0 := by ext; simp [part,z]
    simp [weights,e]
  · intro i a b
    exact label f hf _ _ _ _ a (.inl ⟨rfl, by rw [z]; exact zero_lt_one⟩) b

lemma doneRate (i : ℕ+) : rate 1 i = 1 := by
  apply full
  change 1 ≤ (i.val : ℝ) * 1
  rw [mul_one]
  exact_mod_cast i.property

lemma finish (x : EG G) : (move f 1 x).weight = x.weight.embDomain f := by
  have e : part 1 x.weight = x.weight := by ext; simp [part,doneRate]
  change weights f 1 x.weight = _
  simp [weights,e]

lemma equivariant [Group G] (hf : ∀ j, j ≤ f j) (t : unitInterval) (x : EG G) (g : G) :
    move f t ((EG.action G).act x g) = (EG.action G).act (move f t x) g := by
  apply equal rfl
  intro i a b
  obtain ⟨j,q,p⟩ := source f t x i b
  rw [label f hf t _ i j a q p]

variable [TopologicalSpace G]

lemma contRate (i : ℕ+) : Continuous (fun t : unitInterval => rate t i) := by
  unfold rate
  fun_prop

lemma contWeight (i : ℕ+) : Continuous (fun x : EG G => x.weight i) := by
  apply continuous_def.mpr
  intro U hU
  exact isOpen_generateFrom_of_mem (g := EG.subbasis G) ⟨i,.inl ⟨U,hU,rfl⟩⟩

lemma contMoveWeight (i : ℕ+) :
    Continuous (fun z : unitInterval × EG G => (move f z.1 z.2).weight i) := by
  have cp (j : ℕ+) : Continuous (fun z : unitInterval × EG G => part z.1 z.2.weight j) :=
    ((contRate j).comp continuous_fst).mul ((contWeight j).comp continuous_snd)
  simp only [move, weights, Finsupp.add_apply, Finsupp.sub_apply]
  apply (((contWeight i).comp continuous_snd).sub (cp i)).add
  by_cases e : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := e
    simp only [Finsupp.embDomain_apply_self]
    exact cp j
  · simp only [Finsupp.embDomain_of_notMem_range _ _ _ e]
    exact continuous_const

lemma openFeeds (i j : ℕ+) : IsOpen {t : unitInterval | feeds f t i j} := by
  exact (isOpen_const (p := i = j) |>.inter (isOpen_lt (contRate j) (continuous_const (y := (1 : ℝ))))).union
    (isOpen_const (p := i = f j) |>.inter (isOpen_lt (continuous_const (y := (0 : ℝ))) (contRate j)))

lemma contMove (hf : ∀ j, j ≤ f j) :
    Continuous (fun z : unitInterval × EG G => move f z.1 z.2) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨i, (⟨U,hU,rfl⟩ | ⟨V,hV,rfl⟩)⟩
  · exact hU.preimage (contMoveWeight f i)
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨t,x⟩ ⟨h,hVx⟩
  obtain ⟨j,q,p⟩ := source f t x i h
  have ho : IsOpen {y : EG G | ∃ a, y.label j a ∈ V} :=
    isOpen_generateFrom_of_mem (g := EG.subbasis G) ⟨j,.inr ⟨V,hV,rfl⟩⟩
  refine ⟨_, ?_, (isOpen_lt continuous_const (contMoveWeight (G := G) f i)
    (f := fun _ => 0)).inter ((openFeeds f i j).prod ho), h, q, p, ?_⟩
  · rintro ⟨s,y⟩ ⟨a,b,c,d⟩
    exact ⟨a, (label f hf s y i j a b c).symm ▸ d⟩
  · exact (label f hf t x i j h q p) ▸ hVx
end Reindex

open Reindex in
theorem API.reindexHomotopy : Expected.reindexHomotopy := by
  intro G _ _ f hm hf
  let e : ℕ+ ↪ ℕ+ := ⟨f, hm.injective⟩
  refine ⟨⟨_, contMove e hf⟩, start e hf, ?_, ?_, ?_, equivariant e hf⟩
  · intro x j
    change (move e 1 x).weight (e j) = _
    rw [finish, Finsupp.embDomain_apply_self]
  · intro x i hi
    change (move e 1 x).weight i = _
    rw [finish, Finsupp.embDomain_of_notMem_range _ _ _ hi]
  · intro x j h k
    exact label e hf 1 x (e j) j k (.inr ⟨rfl, by rw [doneRate]; exact zero_lt_one⟩) h
end JointTopology.Bundles
