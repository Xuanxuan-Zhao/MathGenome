import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.GridFacts
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Dyadic

open MeasureTheory AN06.Geometry
namespace JointExpansions.AN13.Grid
variable {d : ℕ}

theorem standardBox (q : Cube d) :
    box q = Specs.AN06.Geometry.dyadicBoxValue
      ((Specs.AN06.Geometry.standardDyadicGridValue d).cube
        (-(q.level : ℤ), fun i => ((q.index i).val : ℤ))) := by
  ext x
  rw [mem_standardDyadicCube]
  simp [box, div_eq_mul_inv, zpow_neg, mul_comm]

theorem boxGeometry (q : Cube d) :
    MeasurableSet (box q) ∧
    volume (box q) = ENNReal.ofReal (1 / (2 : ℝ) ^ (q.level * d)) ∧
    Metric.diam (box q) ≤ Real.sqrt d / (2 : ℝ) ^ q.level := by
  refine ⟨by rw [standardBox]; exact measurableSet_dyadicBox _, ?_, ?_⟩
  · rw [standardBox, volume_dyadicBox]
    change (ENNReal.ofReal (1 * (2 : ℝ) ^ (-(q.level : ℤ)))) ^ d = _
    rw [one_mul, zpow_neg, zpow_natCast, ← ENNReal.ofReal_pow (by positivity),
      inv_pow, pow_mul, one_div]
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  rw [EuclideanSpace.dist_eq]
  calc
    _ ≤ Real.sqrt (∑ _i : Fin d, (1 / (2 : ℝ) ^ q.level) ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ dist_nonneg
      rw [Real.dist_eq, abs_le]
      have a := hx i
      have b := hy i
      simp only [Set.mem_Ico, add_div] at a b
      constructor <;> linarith
    _ = _ := by
      simp [Real.sqrt_mul (Nat.cast_nonneg d),
        div_eq_mul_inv]

private theorem scaled (q : Cube d) (x : Point d) :
    x ∈ box q ↔ ∀ i, (q.index i).val ≤ x i * (2 : ℝ) ^ q.level ∧
      x i * (2 : ℝ) ^ q.level < (q.index i).val + 1 := by
  simp only [box, Set.mem_ofPred_eq, Set.mem_Ico, div_le_iff₀ (by positivity : 0 < (2 : ℝ)^q.level),
    lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^q.level)]

private theorem index_unique {J : ℕ} {k l : Index d J} {x : Point d}
    (hx : x ∈ box ⟨J,k⟩) (hy : x ∈ box ⟨J,l⟩) : k = l := by
  funext i
  apply Fin.ext
  have a := (scaled _ _).mp hx i
  have b := (scaled _ _).mp hy i
  dsimp at a b
  have h : 0 ≤ x i * (2 : ℝ)^J := (Nat.cast_nonneg _).trans a.1
  exact ((Nat.floor_eq_iff h).mpr a).symm.trans ((Nat.floor_eq_iff h).mpr b)

theorem childrenPartition (q : Cube d) :
    (Fintype.card (Bits d) = 2 ^ d) ∧
    (∀ x, x ∈ box q ↔ ∃ b, x ∈ box (child q b)) ∧
    Pairwise (fun b c => Disjoint (box (child q b)) (box (child q c))) := by
  refine ⟨by simp [Bits], ?_, ?_⟩
  · intro x
    simp only [scaled, child, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ, ← mul_assoc]
    constructor
    · intro h
      let b : Bits d := fun i => if x i * 2 ^ q.level * 2 < 2 * (q.index i).val + 1 then 0 else 1
      refine ⟨b, fun i => ?_⟩
      have := h i
      dsimp [b]
      split <;> norm_num <;> constructor <;> linarith
    · rintro ⟨b,h⟩ i
      have hb : ((b i).val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (b i).isLt
      have := h i
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (b i).val]
  · intro b c h
    apply Set.disjoint_left.mpr
    intro x hx hy
    have e := index_unique (k := (child q b).index) (l := (child q c).index) hx hy
    apply h
    funext i
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (congrFun e i)))

theorem box_subset_omega (q : Cube d) : box q ⊆ omega d := by
  intro x hx i
  have h := (scaled _ _).mp hx i
  have hp : 0 < (2 : ℝ)^q.level := by positivity
  have hu : ((q.index i).val : ℝ) + 1 ≤ 2 ^ q.level := by
    exact_mod_cast (q.index i).isLt
  constructor
  · exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.1) hp
  · apply (mul_lt_mul_iff_left₀ hp).mp
    rw [one_mul]
    exact h.2.trans_le hu

theorem gridPartition (d J : ℕ) :
    (fullGrid d J).card = 2 ^ (J * d) ∧
    (∀ x, x ∈ omega d ↔ ∃ q ∈ fullGrid d J, x ∈ box q) ∧
    (fullGrid d J : Set (Cube d)).PairwiseDisjoint box := by
  classical
  unfold fullGrid
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (by intro a b h; cases h; rfl)]
    simp [Index, pow_mul]
  · intro x
    constructor
    · intro hx
      have hp : 0 < (2 : ℝ)^J := by positivity
      have hn (i : Fin d) := mul_nonneg (hx i).1 hp.le
      let k : Index d J := fun i => ⟨⌊x i * 2^J⌋₊, by
        rw [Nat.floor_lt (hn i), Nat.cast_pow, Nat.cast_ofNat]
        simpa using mul_lt_mul_of_pos_right (hx i).2 hp⟩
      exact ⟨⟨J,k⟩, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
        (scaled _ _).mpr fun i => (Nat.floor_eq_iff (hn i)).mp rfl⟩
    · rintro ⟨q,_,h⟩
      exact box_subset_omega q h
  · intro q hq r hr ne
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hr
    exact Set.disjoint_left.mpr fun _ a b => ne (congrArg (Cube.mk J) (index_unique a b))

private theorem nonempty_box (q : Cube d) : (box q).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i => ((q.index i).val : ℝ) / 2 ^ q.level), fun i => ⟨le_rfl, ?_⟩⟩
  exact div_lt_div_of_pos_right (lt_add_one _) (by positivity)

private theorem below (t : Tree d) (q r : Cube d)
    (h : r ∈ leavesFrom t q ∨ r ∈ splitsFrom t q) :
    box r ⊆ box q ∧ q.level ≤ r.level := by
  classical
  induction t generalizing q with
  | leaf =>
    simp [leavesFrom, splitsFrom] at h
    subst r
    exact ⟨Set.Subset.rfl, le_rfl⟩
  | split t ih =>
    simp only [leavesFrom, splitsFrom, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at h
    by_cases e : r = q
    · subst r
      exact ⟨Set.Subset.rfl, le_rfl⟩
    obtain ⟨b,hb⟩ : ∃ b, r ∈ leavesFrom (t b) (child q b) ∨
        r ∈ splitsFrom (t b) (child q b) := by
      rcases h with ⟨b,hb⟩ | h | ⟨b,hb⟩
      · exact ⟨b, .inl hb⟩
      · contradiction
      · exact ⟨b, .inr hb⟩
    obtain ⟨hs,hl⟩ := ih b _ hb
    exact ⟨fun x hx => ((childrenPartition q).2.1 x).mpr ⟨b,hs hx⟩,
      (Nat.le_succ q.level).trans hl⟩

private theorem branchDisjoint (q : Cube d) (f : Bits d → Finset (Cube d))
    (hf : ∀ b, ∀ r ∈ f b, box r ⊆ box (child q b)) :
    ((Finset.univ : Finset (Bits d)) : Set (Bits d)).PairwiseDisjoint f := by
  intro b _ c _ ne
  apply Finset.disjoint_left.mpr
  intro r hb hc
  obtain ⟨x,hx⟩ := nonempty_box r
  exact Set.disjoint_left.mp ((childrenPartition q).2.2 ne) (hf b r hb hx) (hf c r hc hx)

private theorem treeFacts (t : Tree d) (q : Cube d) :
    (∀ x, x ∈ box q ↔ ∃ r ∈ leavesFrom t q, x ∈ box r) ∧
    (leavesFrom t q : Set (Cube d)).PairwiseDisjoint box ∧
    (leavesFrom t q).card = 1 + (2 ^ d - 1) * (splitsFrom t q).card := by
  classical
  induction t generalizing q with
  | leaf => simp [leavesFrom, splitsFrom]
  | split t ih =>
    let L := fun b => leavesFrom (t b) (child q b)
    let S := fun b => splitsFrom (t b) (child q b)
    have hl : ∀ b, ∀ r ∈ L b, box r ⊆ box (child q b) :=
      fun b r h => (below (t b) _ r (.inl h)).1
    have hs : ∀ b, ∀ r ∈ S b, box r ⊆ box (child q b) :=
      fun b r h => (below (t b) _ r (.inr h)).1
    rw [leavesFrom, splitsFrom]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [(childrenPartition q).2.1]
      constructor
      · rintro ⟨b,hb⟩
        obtain ⟨r,hr,hx⟩ := ((ih b (child q b)).1 x).mp hb
        exact ⟨r,Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hr⟩,hx⟩
      · rintro ⟨r,hr,hx⟩
        obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hr
        exact ⟨b,hl b r hb hx⟩
    · intro r hr s hs' ne
      obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hs'
      by_cases e : b = c
      · subst c
        exact (ih b (child q b)).2.1 hb hc ne
      exact Disjoint.mono (hl b r hb) (hl c s hc) ((childrenPartition q).2.2 e)
    · have hn : q ∉ Finset.univ.biUnion S := by
        intro h
        obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp h
        exact Nat.not_succ_le_self _ (below (t b) (child q b) q (.inr hb)).2
      rw [Finset.card_insert_of_notMem hn, Finset.card_biUnion (branchDisjoint q L hl),
        Finset.card_biUnion (branchDisjoint q S hs)]
      have he (b : Bits d) : (L b).card = 1 + (2^d - 1) * (S b).card :=
        (ih b (child q b)).2.2
      simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one, (childrenPartition q).1]
      rw [mul_add, mul_one]
      have : 0 < 2^d := by positivity
      omega

theorem leafPartition (t : Tree d) :
    (∀ x, x ∈ omega d ↔ ∃ q ∈ leaves t, x ∈ box q) ∧
    (leaves t : Set (Cube d)).PairwiseDisjoint box ∧
    complexity t = 1 + (2 ^ d - 1) * (splits t).card := by
  have h := treeFacts t (root d)
  have hr : box (root d) = omega d := by ext; simp [box, root, omega]
  rw [hr] at h
  exact h

end JointExpansions.AN13.Grid
