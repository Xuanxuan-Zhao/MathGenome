import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.HurewiczScheme
import Mathlib.Data.List.Induction

namespace PC2D1.FND06.HurewiczScheme
open PC2D1.FND05.SequenceTrees Set Metric Filter TopologicalSpace
open scoped Topology
universe u
variable {X : Type u} [MetricSpace X] {A B : Set X} {F : Set (X × Baire)}

private theorem small_cover {ι : Type*} [Countable ι] (C : ι → Set X)
    (h : ∀ i, Small A (C i)) (cov : ∀ x ∈ B, ∃ i, x ∈ C i) : Small A B := by
  choose D hd hc ha using h
  choose S hs ho he using hd
  refine ⟨⋃₀ (⋃ i, S i), ⟨_, countable_iUnion hs, ?_, rfl⟩, ?_, ?_⟩
  · intro s h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact ho i s hi
  · intro x hx
    obtain ⟨i, hi⟩ := cov x hx
    have hh := hc i hi
    rw [he i] at hh
    exact sUnion_mono (subset_iUnion S i) hh
  · intro x hx
    obtain ⟨s, hs', hx'⟩ := mem_sUnion.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs'
    apply ha i
    rw [he i]
    exact mem_sUnion.mpr ⟨s, hi, hx'⟩

variable [SecondCountableTopology X]

theorem exists_boundary (h : ¬ Small A B) : ∃ q ∈ closure (core A B), q ∉ A := by
  by_contra! bad
  apply h
  let S := {V : Set X | IsOpen V ∧ Small A (B ∩ V)}
  obtain ⟨T, ht, sub, eq⟩ := isOpen_sUnion_countable S fun _ hv => hv.1
  have := ht.to_subtype
  let D : Option T → Set X
    | none => closure (core A B)
    | some v => B ∩ v.val
  apply small_cover D
  · rintro (_ | v)
    · exact ⟨closure (core A B), ⟨{closure (core A B)}, countable_singleton _,
        by simp [isClosed_closure], by simp⟩, Subset.rfl, fun x hx => bad x hx⟩
    · exact (sub v.property).2
  · intro x hx
    by_cases hh : x ∈ ⋃₀ T
    · obtain ⟨v, hv, hmem⟩ := mem_sUnion.mp hh
      exact ⟨some ⟨v, hv⟩, hx, hmem⟩
    · refine ⟨none, subset_closure (s := core A B) ⟨hx, ?_⟩⟩
      intro v hv xv sm
      apply hh
      rw [eq]
      exact mem_sUnion.mpr ⟨v, ⟨hv, sm⟩, xv⟩

private structure Child (p : Part A F) (q : X) (V : Set X) where
  c : Part A F
  sub : c.B ⊆ p.B
  digit : ∃ k, c.t = p.t ++ [k]
  shape : ∃ x r, c.U = ball x r
  nest : closure c.U ⊆ p.U
  miss : q ∉ closure c.U
  near : closure c.U ⊆ V
  size : ∀ x ∈ closure c.U, ∀ y ∈ closure c.U,
    dist x y ≤ (1 / 2 : ℝ) ^ (p.t.length + 1)

omit [SecondCountableTopology X] in
private theorem child_exists (p : Part A F) (q : X) (hq : q ∉ A)
    (hc : q ∈ closure (core A p.B)) (V : Set X) (hv : IsOpen V) (h : q ∈ V) :
    Nonempty (Child p q V) := by
  obtain ⟨x, hx, xb⟩ := (_root_.mem_closure_iff.mp hc) V hv h
  have xq : x ≠ q := fun e => hq (e ▸ p.inside xb.1)
  have op := (p.opened.inter hv).inter (isClosed_singleton (x := q)).isOpen_compl
  obtain ⟨d, hd, ds⟩ := nhds_basis_closedBall.mem_iff.mp
    (op.mem_nhds (show x ∈ _ from ⟨⟨p.region xb.1, hx⟩, xq⟩))
  let b := (1 / 2 : ℝ) ^ (p.t.length + 1)
  let r := min d (b / 2)
  have hr : 0 < r := lt_min hd (by unfold b; positivity)
  have inc := closure_ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (min_le_left d (b / 2))).trans ds)
  let D := fun k : ℕ => {z ∈ p.B ∩ ball x r |
    ∃ y ∈ cylinder (p.t ++ [k]), (z, y) ∈ F}
  have big : ∃ k, ¬ Small A (D k) := by
    by_contra! sm
    apply xb.2 _ isOpen_ball (mem_ball_self hr)
    apply small_cover D sm
    intro z hz
    obtain ⟨y, hy, yf⟩ := p.witness z hz.1
    refine ⟨y p.t.length, hz, y, ?_, yf⟩
    change initial y (p.t ++ [_]).length = _
    rw [List.length_append, List.length_singleton]
    unfold initial
    rw [List.ofFn_succ', List.concat_eq_append]
    exact congrArg (fun t => t ++ [y p.t.length]) (show initial y p.t.length = p.t from hy)
  obtain ⟨k, hk⟩ := big
  let c : Part A F := ⟨D k, ball x r, p.t ++ [k], hk, fun _ hz => p.inside hz.1.1,
    fun _ hz => hz.1.2, isOpen_ball, fun _ hz => hz.2⟩
  refine ⟨⟨c, fun _ hz => hz.1.1, ⟨k, rfl⟩, ⟨x,r,rfl⟩,
    fun _ hz => (inc hz).1.1, fun hz => (inc hz).2 rfl, fun _ hz => (inc hz).1.2, ?_⟩⟩
  intro z hz w hw
  have zle : dist z x ≤ r := closure_ball_subset_closedBall hz
  have wle : dist w x ≤ r := closure_ball_subset_closedBall hw
  exact (dist_triangle_right z w x).trans ((add_le_add zle wle).trans
    ((add_le_add (min_le_right d (b / 2)) (min_le_right d (b / 2))).trans (add_halves b).le))

private structure Family (p : Part A F) where
  q : X
  outside : q ∉ A
  adherent : q ∈ closure (core A p.B)
  V : ℕ → Set X
  child : ∀ i, Child p q (V i)
  separate : Pairwise fun i j => Disjoint (closure (child i).c.U) (closure (child j).c.U)
  converges : ∀ W : Set X, IsOpen W → q ∈ W → ∀ᶠ i in atTop, closure (child i).c.U ⊆ W

private theorem family_exists (p : Part A F) : Nonempty (Family p) := by
  obtain ⟨q, hq, out⟩ := exists_boundary p.large
  let N := {V : Set X // IsOpen V ∧ q ∈ V}
  let r := fun i : ℕ => (1 : ℝ) / (i + 1)
  let pick := fun (i : ℕ) (v : N) =>
    (child_exists p q out hq (v.val ∩ ball q (r i)) (v.property.1.inter isOpen_ball)
      ⟨v.property.2, mem_ball_self (by unfold r; positivity)⟩).some
  let step := fun i (v : N) => (⟨v.val ∩ (closure (pick i v).c.U)ᶜ,
    v.property.1.inter isClosed_closure.isOpen_compl, v.property.2, (pick i v).miss⟩ : N)
  let v : ℕ → N := Nat.rec ⟨univ, isOpen_univ, mem_univ _⟩ step
  let c := fun i => pick i (v i)
  have mono : Antitone (fun i => (v i).val) :=
    antitone_nat_of_succ_le fun i => inter_subset_left
  have sep : ∀ i j, i < j → Disjoint (closure (c i).c.U) (closure (c j).c.U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hx : x ∈ (v (i+1)).val := mono hij ((c j).near hj).1
    exact hx.2 hi
  refine ⟨⟨q, out, hq, fun i => (v i).val ∩ ball q (r i), c, ?_, ?_⟩⟩
  · intro i j h
    exact (lt_or_gt_of_ne h).elim (sep i j) fun h' => (sep j i h').symm
  · intro W hw h
    obtain ⟨d, hd, ds⟩ := Metric.isOpen_iff.mp hw q h
    have ev : ∀ᶠ i in atTop, r i < d :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hd)
    exact ev.mono fun i hi x hx => ds (ball_subset_ball hi.le ((c i).near hx).2)

theorem scheme_of_projection (proj : A = Prod.fst '' F) (h : ¬ IsFSigma A) :
    Nonempty (Scheme A F) := by
  have large : ¬ Small A A := by
    rintro ⟨D, hd, ad, da⟩
    exact h ((Subset.antisymm ad da).symm ▸ hd)
  have wit : ∀ x ∈ A, ∃ y ∈ cylinder ([] : Word ℕ), (x, y) ∈ F := by
    intro x hx
    rw [proj] at hx
    obtain ⟨⟨z,y⟩, hy, rfl⟩ := hx
    exact ⟨y, by simp [cylinder, initial], hy⟩
  let root : Part A F := ⟨A, univ, [], large, Subset.rfl, subset_univ _, isOpen_univ, wit⟩
  let family := fun a : Part A F => (family_exists a).some
  let nextPart := fun a i => ((family a).child i).c
  let p := fun s : Word ℕ => s.foldl nextPart root
  have step (s : Word ℕ) (i : ℕ) : p (s ++ [i]) = ((family (p s)).child i).c := by
    simp [p, List.foldl_append, nextPart]
  have depth (s : Word ℕ) : (p s).t.length = s.length := by
    induction s using List.reverseRec with
    | nil => rfl
    | append_singleton s i ih =>
      obtain ⟨k, hk⟩ := ((family (p s)).child i).digit
      rw [step, hk, List.length_append, ih, List.length_append, List.length_singleton, List.length_singleton]
  refine ⟨⟨p, fun s => (family (p s)).q, rfl, depth, fun s => (family (p s)).outside,
    fun s => (family (p s)).adherent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s i
    rw [step]
    exact ((family (p s)).child i).sub
  · intro s i
    rw [step]
    exact ((family (p s)).child i).digit
  · intro s i
    rw [step]
    exact ((family (p s)).child i).shape
  · intro s i
    rw [step]
    exact ((family (p s)).child i).nest
  · intro s i
    rw [step]
    exact ((family (p s)).child i).miss
  · intro s i j h
    rw [step, step]
    exact (family (p s)).separate h
  · intro s i
    rw [step, ← depth s]
    exact ((family (p s)).child i).size
  · intro s W hw hq
    exact ((family (p s)).converges W hw hq).mono fun i hi => by rw [step]; exact hi

omit [SecondCountableTopology X] in
theorem exists_scheme [PolishSpace X] (A : Set X)
    (ha : Analytic.analytic A) (h : ¬ IsFSigma A) :
    ∃ F : Set (X × Baire), IsClosed F ∧ A = Prod.fst '' F ∧ Nonempty (Scheme A F) := by
  obtain ⟨F, hf, hp⟩ := ha
  exact ⟨F, hf, hp, scheme_of_projection hp h⟩

end PC2D1.FND06.HurewiczScheme
