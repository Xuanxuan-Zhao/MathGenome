import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalClassifying_CWNumerability
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Function Topology Metric

namespace JointGeometry.UniversalClassifying

noncomputable section

/-- Positive exactly on an assigned open subset of a metric space. -/
private lemma exists_cozero {Y : Type*} [MetricSpace Y] (V : Set Y) (hV : IsOpen V) :
    ∃ g : C(Y, ℝ), (∀ y, 0 ≤ g y) ∧ ∀ y, 0 < g y ↔ y ∈ V := by
  by_cases h : Vᶜ.Nonempty
  · exact ⟨⟨fun y ↦ infDist y Vᶜ, continuous_infDist_pt _⟩, fun _ ↦ infDist_nonneg,
      fun y ↦ by
        change 0 < infDist y Vᶜ ↔ y ∈ V
        rw [← hV.isClosed_compl.notMem_iff_infDist_pos h]
        simp⟩
  · have he : V = univ := by simpa using (not_nonempty_iff_eq_empty.mp h)
    exact ⟨ContinuousMap.const Y 1, fun _ ↦ zero_le_one, by simp [he]⟩

/-- Extend one boundary function by prescribing zero on the complement of its open chart. -/
private lemma extend_coordinate {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    {A V : Set Y} (hA : IsClosed A) (hV : IsOpen V) (b : Y → ℝ)
    (hb : ContinuousOn b A) (hn : ∀ y ∈ A, 0 ≤ b y)
    (hz : ∀ y ∈ A, y ∉ V → b y = 0) :
    ∃ g : C(Y, ℝ), (∀ y, 0 ≤ g y) ∧ EqOn g b A ∧ ∀ y ∉ V, g y = 0 := by
  classical
  let c := A.piecewise b (fun _ ↦ 0)
  have hca : EqOn c b A := fun y hy ↦ piecewise_eq_of_mem _ _ _ hy
  have hcv : EqOn c (fun _ ↦ 0) Vᶜ := by
    intro y hy
    by_cases ha : y ∈ A
    · exact (hca ha).trans (hz y ha hy)
    · exact piecewise_eq_of_notMem _ _ _ ha
  have hc : ContinuousOn c (A ∪ Vᶜ) :=
    (hb.congr hca).union_of_isClosed
      (continuousOn_const.congr hcv) hA hV.isClosed_compl
  obtain ⟨g, hg⟩ := (⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩ :
    C((A ∪ Vᶜ : Set Y), ℝ)).exists_restrict_eq (hA.union hV.isClosed_compl)
  have he (y : Y) (hy : y ∈ A ∪ Vᶜ) : g y = c y :=
    congrArg (fun f : C((A ∪ Vᶜ : Set Y), ℝ) ↦ f ⟨y, hy⟩) hg
  refine ⟨⟨fun y ↦ max (g y) 0, g.continuous.max continuous_const⟩,
    fun _ ↦ le_max_right _ _, ?_, ?_⟩
  · intro y hy
    change max (g y) 0 = b y
    rw [he y (Or.inl hy), hca hy, max_eq_left (hn y hy)]
  · intro y hy
    change max (g y) 0 = 0
    rw [he y (Or.inr hy), hcv hy, max_self]

/-- Extend finitely many boundary coordinates over a compact metric disk.
Extra coordinates from a finite subcover ensure positivity away from the boundary. -/
private lemma extend_disk {Y ι : Type*} [MetricSpace Y] [CompactSpace Y]
    {A : Set Y} (hA : IsClosed A) (V : ι → Set Y)
    (hV : ∀ i, IsOpen (V i)) (hcover : ∀ y, ∃ i, y ∈ V i)
    (b : ι → Y → ℝ) (hb : ∀ i, ContinuousOn (b i) A)
    (hn : ∀ i y, y ∈ A → 0 ≤ b i y)
    (hz : ∀ i y, y ∈ A → y ∉ V i → b i y = 0)
    (hp : ∀ y ∈ A, ∃ i, 0 < b i y)
    (S : Finset ι) (hS : ∀ i ∉ S, ∀ y ∈ A, b i y = 0) :
    ∃ (g : ι → C(Y, ℝ)) (T : Finset ι), (∀ i, EqOn (g i) (b i) A) ∧
      (∀ i y, 0 ≤ g i y) ∧ (∀ i y, y ∉ V i → g i y = 0) ∧
      (∀ y, ∃ i, 0 < g i y) ∧ (∀ i ∉ T, ∀ y, g i y = 0) := by
  classical
  choose e hen heb hez using fun i ↦
    extend_coordinate hA (hV i) (b i) (hb i) (hn i) (hz i)
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover V hV
    (show univ ⊆ ⋃ i, V i from fun y _ ↦ mem_iUnion.mpr (hcover y))
  choose q hqn hqp using fun i ↦ exists_cozero (V i ∩ Aᶜ) ((hV i).inter hA.isOpen_compl)
  have hqz (i : ι) (y : Y) (hy : y ∉ V i ∩ Aᶜ) : q i y = 0 :=
    le_antisymm (le_of_not_gt (mt (hqp i y).mp hy)) (hqn i y)
  let E (i : ι) : C(Y, ℝ) := if i ∈ S then e i else 0
  let Q (i : ι) : C(Y, ℝ) := if i ∈ K then q i else 0
  have hE (i y) : 0 ≤ E i y := by by_cases hi : i ∈ S <;> simp [E, hi, hen]
  have hQ (i y) : 0 ≤ Q i y := by by_cases hi : i ∈ K <;> simp [Q, hi, hqn]
  have heA (i y) (hy : y ∈ A) : E i y = b i y := by
    by_cases hi : i ∈ S
    · simpa [E, hi] using heb i hy
    · simp [E, hi, hS i hi y hy]
  have hQA (i y) (hy : y ∈ A) : Q i y = 0 := by
    have h := hqz i y (fun h ↦ h.2 hy)
    by_cases hi : i ∈ K <;> simp [Q, hi, h]
  refine ⟨fun i ↦ E i + Q i, S ∪ K, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y hy
    change E i y + Q i y = _
    rw [heA i y hy, hQA i y hy, add_zero]
  · exact fun i y ↦ add_nonneg (hE i y) (hQ i y)
  · intro i y hy
    have h := hqz i y (fun h ↦ hy h.1)
    change E i y + Q i y = 0
    by_cases hi : i ∈ S <;> by_cases hk : i ∈ K <;> simp [E, Q, hi, hk, hez i y hy, h]
  · intro y
    by_cases hy : y ∈ A
    · obtain ⟨i, hi⟩ := hp y hy
      exact ⟨i, by change 0 < E i y + Q i y; rwa [heA i y hy, hQA i y hy, add_zero]⟩
    · obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hK (mem_univ y))
      have hqi : 0 < Q i y := by simpa [Q, hi] using (hqp i y).2 ⟨hiy, hy⟩
      exact ⟨i, add_pos_of_nonneg_of_pos (hE i y) hqi⟩
  · intro i hi y
    have hs : i ∉ S := fun h ↦ hi (Finset.mem_union_left _ h)
    have hk : i ∉ K := fun h ↦ hi (Finset.mem_union_right _ h)
    change E i y + Q i y = 0
    simp [E, Q, hs, hk]


section CW

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
variable {ι : Type*}

local notation "Cells" => RelCWComplex.cell (univ : Set X)
local notation "Sk" => CWComplex.skeletonLT (univ : Set X)
local notation:max "Disk" n:max => (closedBall (0 : Fin n → ℝ) 1)
local notation:max "Boundary" n:max => (sphere (0 : Fin n → ℝ) 1)

private def characteristic (n : ℕ) (j : Cells n) : C(Disk n, X) :=
  ⟨_, continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn n j)⟩

omit [T2Space X] in
private lemma range_characteristic (n : ℕ) (j : Cells n) :
    range (characteristic n j) = CWComplex.closedCell n j := by
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, y.property, hy⟩, fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, h⟩⟩

omit [T2Space X] in
private lemma exists_characteristic_preimage (x : X) :
    ∃ (n : ℕ) (j : Cells n) (y : Disk n), characteristic n j y = x := by
  have hx : x ∈ ⋃ (n : ℕ) (j : Cells n), CWComplex.closedCell n j :=
    (CWComplex.union (C := (univ : Set X))).symm ▸ mem_univ x
  obtain ⟨n, j, hj⟩ := mem_iUnion₂.mp hx
  rw [← range_characteristic] at hj
  obtain ⟨y, hy⟩ := hj
  exact ⟨n, j, y, hy⟩

private lemma continuousOn_cell_of_comp {Y : Type*} [TopologicalSpace Y]
    (f : X → Y) (n : ℕ) (j : Cells n) (hf : Continuous (f ∘ characteristic n j)) :
    ContinuousOn f (CWComplex.closedCell n j) := by
  rw [← range_characteristic, continuousOn_iff_continuous_domRestrict]
  let : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let c := characteristic n j
  have h : Continuous (rangeFactorization c) := c.continuous.subtype_mk _
  exact (h.isClosedMap.isQuotientMap h (rangeFactorization_surjective (f := c))).continuous_iff.mpr hf

private structure CoverStage (U : ι → Set X) (n : ℕ) where
  coord : ι → X → ℝ
  nonneg : ∀ i x, x ∈ Sk n → 0 ≤ coord i x
  vanish : ∀ i x, x ∈ Sk n → x ∉ U i → coord i x = 0
  positive : ∀ x ∈ Sk n, ∃ i, 0 < coord i x
  cont : ∀ i m, m < n → ∀ j : Cells m, ContinuousOn (coord i) (CWComplex.closedCell m j)
  finite : ∀ m, m < n → ∀ j : Cells m, ∃ S : Finset ι,
    ∀ i ∉ S, ∀ x ∈ CWComplex.closedCell m j, coord i x = 0

private lemma disk_extension {U : ι → Set X} {n : ℕ} (a : CoverStage U n)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) (j : Cells n) :
    ∃ (g : ι → C(Disk n, ℝ)) (S : Finset ι),
      (∀ i (y : Disk n), y.val ∈ Boundary n → g i y = a.coord i (characteristic n j y)) ∧
      (∀ i y, 0 ≤ g i y) ∧
      (∀ i y, characteristic n j y ∉ U i → g i y = 0) ∧
      (∀ y, ∃ i, 0 < g i y) ∧ (∀ i ∉ S, ∀ y, g i y = 0) := by
  classical
  let : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let c := characteristic n j
  let A : Set (Disk n) := Subtype.val ⁻¹' Boundary n
  let V (i : ι) := c ⁻¹' U i
  have hSk (y : Disk n) (hy : y ∈ A) : c y ∈ Sk n :=
    CWComplex.cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell n j
  let J := (Finset.range n).sigma I
  let K (k : J) := CWComplex.closedCell k.val.1 k.val.2
  have hKn (k : J) : k.val.1 < n :=
    Finset.mem_range.mp (Finset.mem_sigma.mp k.property).1
  have hAK : MapsTo c A (⋃ k, K k) := by
    intro y hy
    have h := hI (show c y ∈ CWComplex.cellFrontier n j from ⟨y, hy, rfl⟩)
    simp only [mem_iUnion, exists_prop] at h
    obtain ⟨m, hm, k, hk, hx⟩ := h
    exact mem_iUnion.mpr ⟨⟨⟨m, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hm, hk⟩⟩, hx⟩
  have hcont (i : ι) : ContinuousOn (a.coord i) (⋃ k, K k) :=
    (locallyFinite_of_finite K).continuousOn_iUnion (fun _ ↦ CWComplex.isClosed_closedCell)
      (fun k ↦ a.cont i _ (hKn k) _)
  choose L hL using fun k : J ↦ a.finite _ (hKn k) k.val.2
  let S := (Finset.univ : Finset J).biUnion L
  have hS (i : ι) (hi : i ∉ S) (y : Disk n) (hy : y ∈ A) : a.coord i (c y) = 0 := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hAK hy)
    exact hL k i (fun hi' ↦ hi (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi'⟩)) _ hk
  exact extend_disk (isClosed_sphere.preimage continuous_subtype_val) V
    (fun i ↦ (hU i).preimage c.continuous) (fun y ↦ hcover (c y))
    (fun i ↦ a.coord i ∘ c) (fun i ↦ (hcont i).comp c.continuous.continuousOn hAK)
    (fun i y hy ↦ a.nonneg i _ (hSk y hy)) (fun i y hy hz ↦ a.vanish i _ (hSk y hy) hz)
    (fun y hy ↦ a.positive _ (hSk y hy)) S hS

private lemma CoverStage.exists_succ {U : ι → Set X} {n : ℕ} (a : CoverStage U n)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ b : CoverStage U (n + 1), ∀ i, EqOn (b.coord i) (a.coord i) (Sk n) := by
  classical
  choose g S hboundary hnonneg hzero hpos hfinite using fun j ↦ disk_extension a hU hcover j
  let P (x : X) := ∃ j : Cells n, x ∈ CWComplex.openCell n j
  let jx (x : X) (h : P x) : Cells n := h.choose
  have hinv (x : X) (h : P x) : (RelCWComplex.map n (jx x h)).symm x ∈ Disk n := by
    obtain ⟨y, hy, hyx⟩ := h.choose_spec
    have hys : y ∈ (RelCWComplex.map n (jx x h)).source := by
      rwa [RelCWComplex.source_eq]
    have he := congrArg (RelCWComplex.map n (jx x h)).symm hyx
    change (RelCWComplex.map n (jx x h)).symm (RelCWComplex.map n (jx x h) y) = _ at he
    rw [(RelCWComplex.map n (jx x h)).left_inv hys] at he
    exact he ▸ ball_subset_closedBall hy
  let f (i : ι) (x : X) : ℝ :=
    if h : P x then g (jx x h) i ⟨_, hinv x h⟩ else a.coord i x
  have hagree (i : ι) : EqOn (f i) (a.coord i) (Sk n) := by
    intro x hx
    have hn : ¬ P x := fun ⟨j, hj⟩ ↦
      Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell (j := j) le_rfl) hx hj
    exact dite_eq_right hn
  have hcomp (j : Cells n) (i : ι) (y : Disk n) :
      f i (characteristic n j y) = g j i y := by
    let x := characteristic n j y
    by_cases hy : y.val ∈ ball 0 1
    · have hx : x ∈ CWComplex.openCell n j := ⟨y, hy, rfl⟩
      have hp : P x := ⟨j, hx⟩
      have hj : jx x hp = j := by
        by_contra hne
        have hd := CWComplex.disjoint_openCell_of_ne
          (i := jx x hp) (j := j) (fun h ↦ hne (by simpa using h))
        exact Set.disjoint_left.mp hd hp.choose_spec hx
      have hi : (RelCWComplex.map n j).symm x = y.val :=
        (RelCWComplex.map n j).left_inv (by rwa [RelCWComplex.source_eq])
      change f i x = _
      unfold f
      rw [dite_eq_left hp]
      -- The inverse of the characteristic map recovers the interior coordinate.
      exact congrArg₂ (fun k (z : Disk n) ↦ g k i z) hj
        (Subtype.ext (by change (RelCWComplex.map n (jx x hp)).symm x = y.val; rwa [hj]))
    · have hb : y.val ∈ Boundary n := by
        have h : y.val ∈ ball 0 1 ∪ Boundary n := by simpa only [ball_union_sphere] using y.property
        exact h.resolve_left hy
      exact (hagree i (CWComplex.cellFrontier_subset_skeletonLT n j ⟨y, hb, rfl⟩)).trans
        (hboundary j i y hb).symm
  have hsmall {m : ℕ} (hm : m < n) (j : Cells m) : CWComplex.closedCell m j ⊆ Sk n := by
    exact (CWComplex.closedCell_subset_skeletonLT m j).trans
      (CWComplex.skeletonLT_mono (by exact_mod_cast hm))
  have hsplit (x : X) (hx : x ∈ Sk (↑(n + 1) : ℕ∞)) :
      x ∈ Sk n ∨ ∃ (j : Cells n) (y : Disk n), characteristic n j y = x := by
    have hx' : x ∈ (Sk n : Set X) ∪ ⋃ j : Cells n, CWComplex.closedCell n j := by
      rwa [CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ, ← Nat.cast_succ]
    rcases hx' with h | h
    · exact Or.inl h
    · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp h
      exact Or.inr ⟨j, ⟨y, hy⟩, rfl⟩
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_⟩, hagree⟩
  · intro i x hx
    rcases hsplit x hx with hx | ⟨j, y, rfl⟩
    · rw [hagree i hx]
      exact a.nonneg i _ hx
    · rw [hcomp]
      exact hnonneg j i y
  · intro i x hx hu
    rcases hsplit x hx with hx | ⟨j, y, rfl⟩
    · rw [hagree i hx]
      exact a.vanish i _ hx hu
    · rw [hcomp]
      exact hzero j i y hu
  · intro x hx
    rcases hsplit x hx with hx | ⟨j, y, rfl⟩
    · obtain ⟨i, hi⟩ := a.positive _ hx
      exact ⟨i, (hagree i hx).symm ▸ hi⟩
    · obtain ⟨i, hi⟩ := hpos j y
      exact ⟨i, (hcomp j i y).symm ▸ hi⟩
  · intro i m hm j
    rcases (Nat.lt_succ_iff.mp hm).lt_or_eq with h | rfl
    · exact (a.cont i m h j).congr (fun _ hx ↦ hagree i (hsmall h j hx))
    · exact continuousOn_cell_of_comp (f i) _ j ((g j i).continuous.congr (fun y ↦ (hcomp j i y).symm))
  · intro m hm j
    rcases (Nat.lt_succ_iff.mp hm).lt_or_eq with h | rfl
    · obtain ⟨T, hT⟩ := a.finite m h j
      exact ⟨T, fun i hi x hx ↦ (hagree i (hsmall h j hx)).trans (hT i hi x hx)⟩
    · refine ⟨S j, fun i hi x hx ↦ ?_⟩
      rw [← range_characteristic] at hx
      obtain ⟨y, rfl⟩ := hx
      exact (hcomp j i y).trans (hfinite j i hi y)


private lemma cw_isClosed (A : Set X)
    (hA : ∀ n (j : Cells n), IsClosed (characteristic n j ⁻¹' A)) : IsClosed A := by
  apply (CWComplex.closed univ A (subset_univ _)).mpr
  intro n j
  let : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have h := (characteristic n j).continuous.isClosedMap _ (hA n j)
  rwa [image_preimage_eq_inter_range, range_characteristic] at h

private lemma cover_coordinates (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ f : ι → C(X, ℝ), (∀ i x, 0 ≤ f i x) ∧
      (∀ i x, x ∉ U i → f i x = 0) ∧ (∀ x, ∃ i, 0 < f i x) ∧
      ∀ n (j : Cells n), ∃ S : Finset ι,
        ∀ i ∉ S, ∀ y : Disk n, f i (characteristic n j y) = 0 := by
  classical
  have hinit : CoverStage U 0 :=
    ⟨fun _ _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl,
      by
        intro x hx
        change x ∈ (Sk 0 : Set X) at hx
        rw [CWComplex.skeletonLT_zero_eq_empty] at hx
        exact hx.elim, by simp, by simp⟩
  let a : (n : ℕ) → CoverStage U n :=
    Nat.rec hinit (fun _ a ↦ (a.exists_succ hU hcover).choose)
  have hs (n : ℕ) (i : ι) : EqOn ((a (n + 1)).coord i) ((a n).coord i) (Sk n) :=
    ((a n).exists_succ hU hcover).choose_spec i
  have hmono {m n : ℕ} (h : m ≤ n) : (Sk m : Set X) ⊆ Sk n :=
    CWComplex.skeletonLT_mono (by exact_mod_cast h)
  have ha {m n : ℕ} (h : m ≤ n) (i : ι) : EqOn ((a n).coord i) ((a m).coord i) (Sk m) := by
    induction h with
    | refl => exact fun _ _ ↦ rfl
    | @step n hn ih => exact fun _ hx ↦ (hs n i (hmono hn hx)).trans (ih hx)
  have hx (x : X) : ∃ n : ℕ, x ∈ Sk n := by
    obtain ⟨n, j, y, rfl⟩ := exists_characteristic_preimage x
    exact ⟨n + 1, CWComplex.closedCell_subset_skeletonLT n j ⟨y, y.property, rfl⟩⟩
  let f (i : ι) (x : X) := (a (hx x).choose).coord i x
  have hagree (i : ι) (n : ℕ) : EqOn (f i) ((a n).coord i) (Sk n) := by
    intro x h
    rcases le_total (hx x).choose n with hm | hm
    · exact (ha hm i (hx x).choose_spec).symm
    · exact ha hm i h
  have hcell (n : ℕ) (j : Cells n) : CWComplex.closedCell n j ⊆ Sk (↑(n + 1) : ℕ∞) :=
    CWComplex.closedCell_subset_skeletonLT n j
  have hchar (n : ℕ) (j : Cells n) (y : Disk n) :
      characteristic n j y ∈ CWComplex.closedCell n j :=
    ⟨y, y.property, rfl⟩
  have hcont (i : ι) : Continuous (f i) := by
    apply continuous_iff_isClosed.mpr
    intro V hV
    apply cw_isClosed
    intro n j
    have h : ContinuousOn (f i ∘ characteristic n j) univ :=
      (((a (n + 1)).cont i n (Nat.lt_succ_self n) j).congr
        (fun _ hy ↦ hagree i (n + 1) (hcell n j hy))).comp
        (characteristic n j).continuous.continuousOn (fun y _ ↦ hchar n j y)
    exact hV.preimage (continuousOn_univ.mp h)
  refine ⟨fun i ↦ ⟨f i, hcont i⟩, ?_, ?_, ?_, ?_⟩
  · exact fun i x ↦ (a _).nonneg i x (hx x).choose_spec
  · exact fun i x ↦ (a _).vanish i x (hx x).choose_spec
  · exact fun x ↦ (a _).positive x (hx x).choose_spec
  · intro n j
    obtain ⟨S, hS⟩ := (a (n + 1)).finite n (Nat.lt_succ_self n) j
    exact ⟨S, fun i hi y ↦ (hagree i (n + 1) (hcell n j (hchar n j y))).trans
      (hS i hi _ (hchar n j y))⟩

private theorem cw_paracompact : ParacompactSpace X := by
  classical
  constructor
  intro ι U hU hcov
  have hcover (x : X) : ∃ i, x ∈ U i := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  obtain ⟨f, _, hz, hp, hf⟩ := cover_coordinates U hU hcover
  -- Only coordinates comparable to the largest value survive this refinement.
  let V (i : ι) := {x | 0 < f i x ∧ ∀ j, f j x < 2 * f i x}
  let F (i : ι) := {x | ∀ j, f j x ≤ 2 * f i x}
  have hVF (i : ι) : V i ⊆ F i := fun _ hx j ↦ (hx.2 j).le
  have hFp {x : X} {i : ι} (hi : x ∈ F i) : 0 < f i x := by
    obtain ⟨j, hj⟩ := hp x
    have := hi j
    linarith
  have hF (i : ι) : IsClosed (F i) := by
    have he : F i = ⋂ j, {x | f j x ≤ 2 * f i x} := by ext x; simp [F]
    rw [he]
    exact isClosed_iInter fun j ↦ isClosed_le (f j).continuous
      (continuous_const.mul (f i).continuous)
  have hV (i : ι) : IsOpen (V i) := by
    apply isClosed_compl_iff.mp
    apply cw_isClosed
    intro n j
    let c := characteristic n j
    obtain ⟨S, hS⟩ := hf n j
    have hEq : c ⁻¹' V i =
        {y | 0 < f i (c y)} ∩ ⋂ k ∈ S, {y | f k (c y) < 2 * f i (c y)} := by
      ext y
      simp only [mem_preimage, V, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine ⟨fun h ↦ ⟨h.1, fun k _ ↦ h.2 k⟩, fun h ↦ ⟨h.1, ?_⟩⟩
      intro k
      by_cases hk : k ∈ S
      · exact h.2 k hk
      · rw [hS k hk y]
        linarith [h.1]
    rw [preimage_compl, isClosed_compl_iff, hEq]
    refine (isOpen_lt continuous_const ((f i).continuous.comp c.continuous)).inter ?_
    exact S.finite_toSet.isOpen_biInter fun k _ ↦ isOpen_lt
      ((f k).continuous.comp c.continuous) (continuous_const.mul ((f i).continuous.comp c.continuous))
  have hVcov (x : X) : ∃ i, x ∈ V i := by
    obtain ⟨n, j, y, rfl⟩ := exists_characteristic_preimage x
    let x := characteristic n j y
    obtain ⟨S, hS⟩ := hf n j
    obtain ⟨k, hk⟩ := hp x
    have hkS : k ∈ S := by by_contra hn; exact hk.ne' (hS k hn y)
    obtain ⟨i, _, hi⟩ := S.exists_max_image (fun i ↦ f i x) ⟨k, hkS⟩
    have hip : 0 < f i x := hk.trans_le (hi k hkS)
    refine ⟨i, hip, fun l ↦ ?_⟩
    by_cases hl : l ∈ S
    · have := hi l hl
      linarith
    · rw [hS l hl y]
      linarith
  have hFu (I : Set ι) : IsClosed (⋃ i ∈ I, F i) := by
    apply cw_isClosed
    intro n j
    let c := characteristic n j
    obtain ⟨S, hS⟩ := hf n j
    have hEq : c ⁻¹' (⋃ i ∈ I, F i) = ⋃ i ∈ (I ∩ (S : Set ι)), c ⁻¹' F i := by
      ext y
      simp only [mem_preimage, mem_iUnion, exists_prop, mem_inter_iff, Finset.mem_coe]
      exact ⟨fun ⟨i, hi, hy⟩ ↦ ⟨i, ⟨hi, by by_contra h; exact (hFp hy).ne' (hS i h y)⟩, hy⟩,
        fun ⟨i, hi, hy⟩ ↦ ⟨i, hi.1, hy⟩⟩
    rw [hEq]
    exact (S.finite_toSet.subset inter_subset_right).isClosed_biUnion
      (fun i _ ↦ (hF i).preimage c.continuous)
  have hFloc : LocallyFinite F := by
    intro x
    let I := {i | x ∉ F i}
    let A := (⋃ i ∈ I, F i)ᶜ
    have hxA : x ∈ A := by simp [A, I]
    refine ⟨A, (hFu I).isOpen_compl.mem_nhds hxA, ?_⟩
    obtain ⟨n, j, y, rfl⟩ := exists_characteristic_preimage x
    obtain ⟨S, hS⟩ := hf n j
    refine S.finite_toSet.subset ?_
    intro i hi
    have hm : characteristic n j y ∈ F i := by
      by_contra h
      obtain ⟨z, hz, hzA⟩ := hi
      exact hzA (mem_iUnion₂.mpr ⟨i, h, hz⟩)
    exact Finset.mem_coe.mpr (by by_contra h; exact (hFp hm).ne' (hS i h y))
  refine ⟨ι, V, hV, iUnion_eq_univ_iff.mpr hVcov, hFloc.subset hVF, ?_⟩
  exact fun i ↦ ⟨i, fun x hx ↦ by by_contra hi; exact hx.1.ne' (hz i x hi)⟩


end CW

open Specs.JointGeometry.GEO13_UniversalClassifying_CWNumerability

theorem cwParacompact : cwParacompactType := by
  intro X _ _ _
  exact cw_paracompact

section Regroup

variable {X ι : Type*} [TopologicalSpace X]

/-- The coordinates in a finite set are positive and strictly exceed the remaining ones. -/
private def gap (ρ : PartitionOfUnity ι X univ) (S : Finset ι) : Set X :=
  {x | (∀ i ∈ S, 0 < ρ i x) ∧ ∀ i ∈ S, ∀ j ∉ S, ρ j x < ρ i x}

private lemma isOpen_gap (ρ : PartitionOfUnity ι X univ) (S : Finset ι) :
    IsOpen (gap ρ S) := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨T, hT⟩ := ρ.exists_finset_nhds x
  let G := (⋂ i ∈ S, {y | 0 < ρ i y}) ∩
    ⋂ i ∈ S, ⋂ j ∈ T \ S, {y | ρ j y < ρ i y}
  have hG : IsOpen G :=
    (S.finite_toSet.isOpen_biInter fun i _ ↦ isOpen_lt continuous_const (ρ i).continuous).inter
      (S.finite_toSet.isOpen_biInter fun i _ ↦
        (T \ S).finite_toSet.isOpen_biInter fun j hj ↦ isOpen_lt (ρ j).continuous (ρ i).continuous)
  have hGx : x ∈ G := by
    refine ⟨mem_iInter₂.mpr hx.1, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mpr fun j hj ↦ ?_⟩
    exact hx.2 i hi j (Finset.mem_sdiff.mp hj).2
  filter_upwards [hG.mem_nhds hGx, hT] with y hy hs
  have hpos := mem_iInter₂.mp hy.1
  refine ⟨hpos, fun i hi j hj ↦ ?_⟩
  by_cases h : j ∈ T
  · exact mem_iInter₂.mp (mem_iInter₂.mp hy.2 i hi) j (Finset.mem_sdiff.mpr ⟨h, hj⟩)
  · have hz : ρ j y = 0 := by
      by_contra hn
      exact h (hs.2 hn)
    rw [hz]
    exact hpos i hi

private lemma eq_of_mem_gaps {ρ : PartitionOfUnity ι X univ} {S T : Finset ι}
    {x : X} (hx : x ∈ gap ρ S) (hy : x ∈ gap ρ T) (hc : S.card = T.card) :
    S = T := by
  classical
  apply Finset.eq_of_subset_of_card_le _ hc.ge
  intro i hi
  by_contra ht
  have hn : ¬ T ⊆ S := fun h ↦ ht ((Finset.eq_of_subset_of_card_le h hc.le).symm ▸ hi)
  obtain ⟨j, hj, hjs⟩ := Finset.not_subset.mp hn
  exact (hx.2 i hi j hjs).not_gt (hy.2 j hj i ht)

private theorem numerable_of_paracompact [ParacompactSpace X] [NormalSpace X]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = univ) :
    ∃ (ρ : PartitionOfUnity ℕ X univ) (W : ℕ → ι → Set X),
      (∀ n i, IsOpen (W n i)) ∧
      (∀ n, Pairwise (Disjoint on W n)) ∧
      (∀ n i, W n i ⊆ U i) ∧
      ρ.IsSubordinate (fun n ↦ ⋃ i, W n i) := by
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcover.ge
  let J := {S : Finset ι // S.Nonempty}
  let pick (S : J) : ι := S.property.choose
  have hpick (S : J) : pick S ∈ S.val := S.property.choose_spec
  let W (n : ℕ) (i : ι) := ⋃ (S : J) (_ : S.val.card = n ∧ pick S = i), gap ρ S.val
  have hWo (n : ℕ) (i : ι) : IsOpen (W n i) :=
    isOpen_iUnion fun S ↦ isOpen_iUnion fun _ ↦ isOpen_gap ρ S.val
  have hWd (n : ℕ) : Pairwise (Disjoint on W n) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨S, ⟨hSn, hSi⟩, hS⟩ := mem_iUnion₂.mp hx
    obtain ⟨T, ⟨hTn, hTj⟩, hT⟩ := mem_iUnion₂.mp hy
    have e : S = T := Subtype.ext (eq_of_mem_gaps hS hT (hSn.trans hTn.symm))
    exact hij (hSi.symm.trans ((congrArg pick e).trans hTj))
  have hWu (n : ℕ) (i : ι) : W n i ⊆ U i := by
    rintro x hx
    obtain ⟨S, ⟨_, hSi⟩, hS⟩ := mem_iUnion₂.mp hx
    have hp := hS.1 (pick S) (hpick S)
    exact hSi ▸ hρ (pick S) (subset_closure hp.ne')
  have hWcov : univ ⊆ ⋃ n, ⋃ i, W n i := by
    intro x _
    let S := ρ.finsupport x
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
    have hSnon : S.Nonempty := ⟨i, (ρ.mem_finsupport x).mpr hi.ne'⟩
    have hpos (i : ι) (hi : i ∈ S) : 0 < ρ i x :=
      lt_of_le_of_ne (ρ.nonneg i x) ((ρ.mem_finsupport x).mp hi).symm
    have hg : x ∈ gap ρ S := by
      refine ⟨hpos, fun i hi j hj ↦ ?_⟩
      have hz : ρ j x = 0 := not_not.mp (mt (ρ.mem_finsupport x).mpr hj)
      rw [hz]
      exact hpos i hi
    let s : J := ⟨S, hSnon⟩
    exact mem_iUnion₂.mpr ⟨S.card, pick s, mem_iUnion₂.mpr ⟨s, ⟨rfl, rfl⟩, hg⟩⟩
  obtain ⟨σ, hσ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun n ↦ ⋃ i, W n i) (fun n ↦ isOpen_iUnion (hWo n)) hWcov
  exact ⟨σ, W, hWo, hWd, hWu, hσ⟩

end Regroup

theorem cwBundleNumerable : cwBundleNumerableType := by
  intro X _ _ _ ι U hU hcover
  have : ParacompactSpace X := cwParacompact X
  exact numerable_of_paracompact U hU hcover

end
end JointGeometry.UniversalClassifying
