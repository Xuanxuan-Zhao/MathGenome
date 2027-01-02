import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BinaryTransport
open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped symmDiff ENNReal
noncomputable section
namespace PC2D1.FND06.Binary
open PC2D1.FND05.SequenceTrees PiNat

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

lemma bit_mass (b : Bool) : bitLaw {b} = 1/2 := by
  unfold bitLaw
  cases b
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]
    apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp
    norm_num [unitInterval.toNNReal]; rfl
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl]
    apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp
    norm_num [unitInterval.toNNReal]; rfl

lemma box_mass (F : Finset ℕ) (x : Cantor) :
    coin (Set.pi (F : Set ℕ) (fun i => {x i})) = (1/2)^F.card := by
  rw [coin, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp [bit_mass]

lemma cyl_mass (x : Cantor) (n : ℕ) :
    coin (PiNat.cylinder x n) = (1/2)^n := by
  rw [cylinder_eq_pi, box_mass, Finset.card_range]

lemma inside {s : Set Cantor} (hs : IsOpen s) {x : Cantor} (hx : x ∈ s) :
    ∃ n, PiNat.cylinder x n ⊆ s := by
  obtain ⟨_, ⟨y,n,rfl⟩, hy, h⟩ :=
    (isTopologicalBasis_cylinders (fun _ => Bool)).isOpen_iff.mp hs x hx
  exact ⟨n, (mem_cylinder_iff_eq.mp hy).subset.trans h⟩

lemma open_pos {s : Set Cantor} (hs : IsOpen s) (hne : s.Nonempty) : 0 < coin s := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,hn⟩ := inside hs hx
  refine lt_of_lt_of_le ?_ (measure_mono hn)
  rw [cyl_mass]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

lemma null_of_boxes {s : Set Cantor} (h : ∀ n : ℕ, coin s ≤ (1/2)^n) : coin s = 0 :=
  nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/2) (by norm_num))
    (Eventually.of_forall h))

lemma nd_of_null {s : Set Cantor} (hs : IsClosed s) (h : coin s = 0) : IsNowhereDense s := by
  rw [IsNowhereDense, hs.closure_eq, ← not_nonempty_iff_eq_empty]
  intro hn
  exact (open_pos isOpen_interior hn).ne' (measure_mono_null interior_subset h)

theorem exampleSet : Expected.exampleSet := by
  let A : Set Cantor := {x | ∀ n, x (2*n) = false}
  have hc : IsClosed A := by
    unfold A
    rw [ofPred_forall]
    exact isClosed_iInter fun n =>
      isClosed_eq (continuous_apply _) continuous_const
  have hz : coin A = 0 := by
    apply null_of_boxes
    intro n
    let e : ℕ ↪ ℕ := ⟨(2 * ·), by intro a b h; dsimp at h; omega⟩
    have h := box_mass ((Finset.range n).map e) (fun _ => false)
    rw [Finset.card_map, Finset.card_range] at h
    rw [← h]
    apply measure_mono
    intro x hx i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact hx j
  refine ⟨?_, hc, nd_of_null hc hz, hz⟩
  intro ha
  obtain ⟨f,hf⟩ := Set.Countable.exists_eq_range (s := A) ha ⟨fun _ => false, fun _ => rfl⟩
  let x : Cantor := fun i => if i % 2 = 0 then false else !(f (i/2) i)
  have hx : x ∈ A := fun n => by simp [x]
  rw [hf] at hx
  obtain ⟨k,hk⟩ := hx
  have h := congrFun hk (2*k+1)
  simp [x, show (2*k+1)/2 = k by omega, show (2*k+1)%2 = 1 by omega] at h

def bits (x : Cantor) (i : ℕ) : Fin 2 := if x i then 1 else 0

lemma cont : Continuous binary :=
  Real.continuous_ofDigits.comp (continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : Fin 2) else 0)).comp
      (continuous_apply i))

lemma bounds (x : Cantor) : binary x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.ofDigits_nonneg (bits x), Real.ofDigits_le_one (bits x)⟩

lemma onto : range binary = Icc 0 1 := by
  refine Subset.antisymm (range_subset_iff.mpr bounds) fun y hy => ?_
  obtain ⟨a,_,rfl⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) hy
  refine ⟨fun i => decide (a i = 1), congrArg Real.ofDigits ?_⟩
  funext i
  simp only [decide_eq_true_eq]
  generalize a i = k
  fin_cases k <;> rfl

def start (x : Cantor) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, Real.ofDigitsTerm (bits x) i

lemma split_at (x y : Cantor) (n : ℕ) (hy : y ∈ PiNat.cylinder x n) :
    binary y = start x n + ((2:ℝ)^n)⁻¹ * binary (fun i => y (i+n)) := by
  have eq : start y n = start x n := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Real.ofDigitsTerm, bits, mem_cylinder_iff.mp hy i (Finset.mem_range.mp hi)]
  rw [← eq]
  have h := Real.ofDigits_eq_sum_add_ofDigits (bits y) n
  rw [Nat.cast_ofNat] at h
  exact h

lemma cyl_bound (x : Cantor) (n : ℕ) :
    volume (binary '' PiNat.cylinder x n) ≤ coin (PiNat.cylinder x n) := by
  have sub : binary '' PiNat.cylinder x n ⊆ Icc (start x n) (start x n + ((2:ℝ)^n)⁻¹) := by
    rintro _ ⟨y,hy,rfl⟩
    rw [split_at x y n hy]
    obtain ⟨a,b⟩ := bounds (fun i => y (i+n))
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) a),
      add_le_add_right (mul_le_of_le_one_right (by positivity) b) _⟩
  refine (measure_mono sub).trans ?_
  rw [Real.volume_Icc, add_sub_cancel_left, cyl_mass, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  simp [ENNReal.inv_pow]

lemma image_bound_open {U : Set Cantor} (ho : IsOpen U) : volume (binary '' U) ≤ coin U := by
  classical
  let S : Set (Set Cantor) := {s | ∃ x n, s = PiNat.cylinder x n ∧ s ⊆ U ∧
    ∀ m < n, ¬ PiNat.cylinder x m ⊆ U}
  have hS : ∀ s ∈ S, IsOpen s ∧ s.Nonempty := by
    rintro _ ⟨x,n,rfl,_⟩
    exact ⟨isOpen_cylinder _ _ _, x, self_mem_cylinder _ _⟩
  have hd : S.PairwiseDisjoint id := by
    rintro _ ⟨x,n,rfl,hx,mx⟩ _ ⟨y,k,rfl,hy,my⟩ hne
    apply disjoint_left.mpr
    intro z hz hz'
    have a := mem_cylinder_iff_eq.mp (show z ∈ PiNat.cylinder x n from hz)
    have b := mem_cylinder_iff_eq.mp (show z ∈ PiNat.cylinder y k from hz')
    rcases lt_trichotomy n k with h|rfl|h
    · apply my n h
      rw [← mem_cylinder_iff_eq.mp (cylinder_anti y h.le hz'), a]
      exact hx
    · exact hne (a.symm.trans b)
    · apply mx k h
      rw [← mem_cylinder_iff_eq.mp (cylinder_anti x h.le hz), b]
      exact hy
  have hc := hd.countable_of_isOpen (fun s hs => (hS s hs).1) (fun s hs => (hS s hs).2)
  have hu : U = ⋃ s ∈ S, id s := by
    ext x
    simp only [mem_iUnion, id_eq]
    constructor
    · intro h
      have ex := inside ho h
      exact ⟨_, ⟨x, Nat.find ex, rfl, Nat.find_spec ex, fun _ => Nat.find_min ex⟩,
        self_mem_cylinder _ _⟩
    · rintro ⟨_, ⟨_,_,rfl,h,_⟩,hx⟩
      exact h hx
  rw [hu, measure_biUnion hc hd (fun s hs => (hS s hs).1.measurableSet)]
  simp only [image_iUnion]
  refine (measure_biUnion_le volume hc (fun s => binary '' id s)).trans (ENNReal.tsum_le_tsum ?_)
  rintro ⟨_,x,n,rfl,_⟩
  exact cyl_bound x n

lemma image_bound (s : Set Cantor) : volume (binary '' s) ≤ coin s := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨U,h,ho,hl⟩ := s.exists_isOpen_lt_of_lt r hr
  exact (measure_mono (image_mono h)).trans ((image_bound_open ho).trans hl.le)

theorem distribution : Expected.distribution := by
  refine ⟨inferInstance, Eq.symm (Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr ?_) ?_)⟩
  · intro s hs
    rw [Measure.restrict_apply hs, Measure.map_apply cont.measurable hs, ← onto,
      ← image_preimage_eq_inter_range]
    exact image_bound _
  · simp [Measure.map_apply cont.measurable, Real.volume_Icc]

def tail (x : Cantor) (n : ℕ) : Cantor := fun i => x (i+n)

lemma head_eq (x : Cantor) :
    binary x = ((if x 0 then (1:ℝ) else 0) + binary (tail x 1))/2 := by
  rw [split_at x x 1 (self_mem_cylinder _ _)]
  change start x 1 + ((2:ℝ)^1)⁻¹ * binary (tail x 1) = _
  cases h : x 0 <;> norm_num [start, Real.ofDigitsTerm, bits, h] <;> ring

lemma extreme (x : Cantor) (b : Bool) (h : binary x = if b then 1 else 0) :
    ∀ i, x i = b := by
  intro i
  induction i generalizing x with
  | zero =>
    have a := head_eq x
    obtain ⟨l,u⟩ := bounds (tail x 1)
    cases b <;> cases e : x 0 <;> simp [e] at * <;> linarith
  | succ i ih =>
    apply ih (tail x 1)
    have a := head_eq x
    obtain ⟨l,u⟩ := bounds (tail x 1)
    cases b <;> cases e : x 0 <;> simp [e] at * <;> linarith

def bad : Set Cantor := {x | ∃ y, x ≠ y ∧ binary x = binary y}

lemma collision {x : Cantor} (hx : x ∈ bad) :
    ∃ n b, ∀ i, x (i+n) = b := by
  obtain ⟨y,hne,h⟩ := hx
  let n := firstDiff x y
  have e : binary (tail x n) = binary (tail y n) := by
    rw [split_at y x n (mem_cylinder_firstDiff x y), split_at y y n (self_mem_cylinder _ _)] at h
    exact mul_left_cancel₀ (by positivity : ((2:ℝ)^n)⁻¹ ≠ 0) (add_left_cancel h)
  rw [head_eq (tail x n), head_eq (tail y n)] at e
  have ne : tail x n 0 ≠ tail y n 0 := by simpa [tail,n] using apply_firstDiff_ne hne
  obtain ⟨l,u⟩ := bounds (tail (tail x n) 1)
  obtain ⟨l',u'⟩ := bounds (tail (tail y n) 1)
  refine ⟨1+n, !(tail x n 0), fun i => ?_⟩
  rw [← Nat.add_assoc]
  apply extreme (tail (tail x n) 1)
  cases a : tail x n 0 <;> cases b : tail y n 0 <;> simp [a,b] at ne e ⊢ <;> linarith

lemma bad_count : bad.Countable := by
  let g (n : ℕ) (v : (Fin n → Bool) × Bool) : Cantor :=
    fun i => if h : i < n then v.1 ⟨i,h⟩ else v.2
  refine (countable_iUnion (fun n => countable_range (g n))).mono ?_
  intro x hx
  obtain ⟨n,b,h⟩ := collision hx
  refine mem_iUnion.mpr ⟨n, ⟨fun i => x i, b⟩, ?_⟩
  funext i
  by_cases hi : i < n
  · simp [g,hi]
  · simpa [g,hi,Nat.sub_add_cancel (le_of_not_gt hi)] using (h (i-n)).symm

instance : NullSingletonClass coin := by
  constructor
  intro x
  apply null_of_boxes
  intro n
  rw [← cyl_mass x n]
  exact measure_mono (singleton_subset_iff.mpr (self_mem_cylinder _ _))

lemma good_dense : Dense badᶜ := by
  rw [dense_iff_inter_open]
  intro s hs hn
  by_contra h
  exact (open_pos hs hn).ne' (measure_mono_null (fun x hx => by_contra fun hn => h ⟨x,hx,hn⟩) (bad_count.measure_zero coin))

lemma unique {x y : Cantor} (hx : x ∈ badᶜ) (e : binary x = binary y) : x = y :=
  by_contra fun h => hx ⟨y,h,e⟩

lemma closedMap : IsClosedMap binary := fun _ h => (h.isCompact.image cont).isClosed

lemma sat (s : Set Cantor) : binary ⁻¹' (binary '' s) ⊆ s ∪ bad := by
  rintro x ⟨y,hy,e⟩
  by_cases h : x = y
  · exact Or.inl (h.symm ▸ hy)
  · exact Or.inr ⟨y,h,e.symm⟩

theorem correspondence : Expected.correspondence := by
  let E := binary '' badᶜ
  have h : BijOn binary badᶜ E :=
    ⟨mapsTo_image _ _, fun _ hx _ _ e => unique hx e, fun _ hy => hy⟩
  let e := h.equiv binary
  have he (y : E) : binary (e.symm y).val = y.val :=
    congrArg Subtype.val (e.apply_symm_apply y)
  have inv : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro s hs
    obtain ⟨t,ht,rfl⟩ := isClosed_induced_iff.mp hs
    refine isClosed_induced_iff.mpr ⟨binary '' t, closedMap _ ht, ?_⟩
    ext y
    change y.val ∈ binary '' t ↔ (e.symm y).val ∈ t
    constructor
    · rintro ⟨x,hx,hxy⟩
      rw [unique (e.symm y).property ((he y).trans hxy.symm)]
      exact hx
    · exact fun hy => ⟨_,hy,he y⟩
  refine ⟨cont, onto, badᶜ, E, by simpa using bad_count, ?_, good_dense, ?_, ?_,
    ⟨e, (cont.comp continuous_subtype_val).subtype_mk (fun x => h.mapsTo x.property), inv⟩,
    fun _ => rfl⟩
  · rw [← onto]
    refine (bad_count.image binary).mono ?_
    rintro _ ⟨⟨x,rfl⟩,hn⟩
    exact ⟨x,by_contra fun hx => hn ⟨x,hx,rfl⟩,rfl⟩
  · refine Subset.antisymm (closure_minimal (image_subset_range _ _ |>.trans onto.subset)
      isClosed_Icc) ?_
    have hh := image_closure_subset_closure_image (s := badᶜ) cont
    rwa [good_dense.closure_eq, image_univ, onto] at hh
  · ext x
    constructor
    · rintro ⟨y,hy,eq⟩
      exact unique hy eq ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩

lemma image_nd {s : Set Cantor} (hs : IsNowhereDense s) :
    IsNowhereDense (binary '' s) := by
  apply IsNowhereDense.mono (image_mono (subset_closure (s := s)) (f := binary))
  rw [IsNowhereDense, (closedMap _ isClosed_closure).closure_eq, ← not_nonempty_iff_eq_empty]
  rintro ⟨y,hy⟩
  let U := binary ⁻¹' interior (binary '' closure s)
  have ho : IsOpen U := isOpen_interior.preimage cont
  obtain ⟨x,_,rfl⟩ := interior_subset hy
  have sub : U ∩ badᶜ ⊆ closure s := by
    rintro z ⟨hz,hg⟩
    obtain ⟨w,hw,e⟩ := interior_subset (show binary z ∈ interior (binary '' closure s) from hz)
    rwa [unique hg e.symm]
  have inc : U ⊆ closure s := by
    intro z hz
    exact closure_minimal sub isClosed_closure (ho.inter_closure
      ⟨hz, good_dense z⟩)
  have hh := interior_maximal inc ho (show x ∈ U from hy)
  rw [show interior (closure s) = ∅ from hs] at hh
  exact hh

lemma pre_nd {s : Set ℝ} (hs : IsNowhereDense s) :
    IsNowhereDense (binary ⁻¹' s) := by
  apply IsNowhereDense.mono (preimage_mono (subset_closure (s := s)) (f := binary))
  rw [IsNowhereDense, (isClosed_closure.preimage cont).closure_eq, ← not_nonempty_iff_eq_empty]
  let U := interior (binary ⁻¹' closure s)
  intro hn
  obtain ⟨x,hx,hU⟩ := good_dense.exists_mem_open (show IsOpen U from isOpen_interior) hn
  let V := (binary '' Uᶜ)ᶜ
  have ho : IsOpen V := (closedMap _ isOpen_interior.isClosed_compl).isOpen_compl
  have hv : binary x ∈ V := by
    rintro ⟨y,hy,e⟩
    exact hy ((unique hx e.symm) ▸ hU)
  have hcl : binary x ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact bounds x
  obtain ⟨y,hy⟩ := mem_closure_iff.mp hcl V ho hv
  have sub : V ∩ Ioo 0 1 ⊆ closure s := by
    rintro z ⟨hz,hz'⟩
    have hh : z ∈ range binary := onto.symm ▸ (show z ∈ Icc (0:ℝ) 1 from Ioo_subset_Icc_self hz')
    obtain ⟨w,rfl⟩ := hh
    have hw : w ∈ U := by_contra fun h => hz ⟨w,h,rfl⟩
    exact (show w ∈ binary ⁻¹' closure s from interior_subset hw)
  have hh := interior_maximal sub (ho.inter isOpen_Ioo) hy
  rw [show interior (closure s) = ∅ from hs] at hh
  exact hh

lemma lift_meagre {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : Set X → Set Y) (h : ∀ s, IsNowhereDense s → IsNowhereDense (F s))
    (hu : ∀ S : Set (Set X), F (⋃₀ S) = ⋃ s ∈ S, F s)
    {s : Set X} (hs : IsMeagre s) : IsMeagre (F s) := by
  obtain ⟨S,hd,hc,rfl⟩ := isMeagre_iff_eq_countable_union_isNowhereDense.mp hs
  rw [hu]
  exact isMeagre_biUnion hc fun t ht => (h t (hd t ht)).isMeagre

lemma image_meagre {s : Set Cantor} (hs : IsMeagre s) : IsMeagre (binary '' s) :=
  lift_meagre (binary '' ·) (fun _ => image_nd) (by intro S; simp [sUnion_eq_biUnion, image_iUnion]) hs

lemma pre_meagre {s : Set ℝ} (hs : IsMeagre s) : IsMeagre (binary ⁻¹' s) :=
  lift_meagre (binary ⁻¹' ·) (fun _ => pre_nd) (by intro S; simp [sUnion_eq_biUnion]) hs

lemma bad_meagre : IsMeagre bad := by
  rw [← biUnion_of_singleton bad]
  exact isMeagre_biUnion bad_count fun x _ =>
    (nd_of_null isClosed_singleton (measure_singleton x)).isMeagre

lemma image_borel {s : Set Cantor} (hs : MeasurableSet s) : MeasurableSet (binary '' s) := by
  let _ : PolishSpace Cantor := by constructor
  have eq : s = (s ∩ badᶜ) ∪ (s ∩ bad) := by ext; simp; tauto
  rw [eq, image_union]
  exact ((hs.inter bad_count.measurableSet.compl).image_of_continuousOn_injOn
    cont.continuousOn (fun _ h _ _ e => unique h.2 e)).union
    (((bad_count.mono inter_subset_right).image binary).measurableSet)

lemma pre_null {s : Set ℝ} (hs : volume s = 0) : coin (binary ⁻¹' s) = 0 := by
  have h : QuasiMeasurePreserving binary coin volume :=
    ⟨cont.measurable, by rw [distribution.2]; exact Measure.absolutelyContinuous_restrict⟩
  exact h.preimage_null hs

lemma symm_image (s b : Set Cantor) :
    (binary '' s) ∆ (binary '' b) ⊆ binary '' (s ∆ b) := by
  rw [Set.symmDiff_def, Set.symmDiff_def]
  rintro _ (⟨⟨x,hx,rfl⟩,hn⟩|⟨⟨x,hx,rfl⟩,hn⟩)
  · exact ⟨x, Or.inl ⟨hx,fun h => hn ⟨x,h,rfl⟩⟩,rfl⟩
  · exact ⟨x, Or.inr ⟨hx,fun h => hn ⟨x,h,rfl⟩⟩,rfl⟩

lemma symm_pre (s : Set Cantor) (b : Set ℝ) :
    s ∆ (binary ⁻¹' b) ⊆ (binary ⁻¹' ((binary '' s) ∆ b)) ∪ bad := by
  rw [Set.symmDiff_def, Set.symmDiff_def]
  rintro x (⟨hx,hn⟩|⟨hx,hn⟩)
  · exact Or.inl (Or.inl ⟨⟨x,hx,rfl⟩,hn⟩)
  · by_cases h : binary x ∈ binary '' s
    · exact Or.inr ((sat s h).resolve_left hn)
    · exact Or.inl (Or.inr ⟨hx,h⟩)

lemma image_reg (s : Set Cantor) :
    (nullRegular coin s ↔ nullRegular volume (binary '' s)) ∧
    (regular IsMeagre s ↔ regular IsMeagre (binary '' s)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨_, image_borel hb, measure_mono_null (symm_image s b)
      (nonpos_iff_eq_zero.mp ((image_bound _).trans h.le))⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨_, hb.preimage cont.measurable, measure_mono_null (symm_pre s b)
      (measure_union_null (pre_null h) (bad_count.measure_zero coin))⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨_, image_borel hb, (image_meagre h).mono (symm_image s b)⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨_, hb.preimage cont.measurable,
      ((pre_meagre h).union bad_meagre).mono (symm_pre s b)⟩

lemma restrict_reg (s : Set ℝ) :
    (nullRegular coin (binary ⁻¹' s) ↔ nullRegular volume (s ∩ Icc 0 1)) ∧
    (regular IsMeagre (binary ⁻¹' s) ↔ regular IsMeagre (s ∩ Icc 0 1)) := by
  simpa only [image_preimage_eq_inter_range, onto] using image_reg (binary ⁻¹' s)

theorem transport : Expected.transport := by
  refine ⟨image_reg, fun t ht => ?_⟩
  have h := restrict_reg t
  rw [inter_eq_self_of_subset_left ht] at h
  exact ⟨h.1.symm, h.2.symm⟩

def shift (a : ℝ) (s : Set ℝ) := (fun y => a + y) ⁻¹' s

lemma patch (P : Set ℝ → Prop)
    (mono : ∀ {s t}, s ⊆ t → P t → P s)
    (un : ∀ {s : ℤ → Set ℝ}, (∀ i, P (s i)) → P (⋃ i, s i))
    (tr : ∀ a s, P s → P (shift a s)) (t : Set ℝ) :
    regular P t ↔ ∀ z : ℤ, regular P (shift z t ∩ Icc 0 1) := by
  have move : ∀ a s, regular P s → regular P (shift a s) := by
    rintro a s ⟨b,hb,h⟩
    refine ⟨shift a b, hb.preimage (measurable_const.add measurable_id), ?_⟩
    simpa only [shift, preimage_symmDiff] using tr a _ h
  constructor
  · intro h z
    obtain ⟨b,hb,h⟩ := move z t h
    refine ⟨b ∩ Icc 0 1, hb.inter measurableSet_Icc, mono ?_ h⟩
    simp only [Set.symmDiff_def]
    grind
  · intro h
    let S (z : ℤ) := shift (-(z:ℝ)) (shift z t ∩ Icc 0 1)
    have hu : t = ⋃ z, S z := by
      ext x
      simp only [mem_iUnion,S,shift,mem_preimage,mem_inter_iff,add_neg_cancel_left,mem_Icc]
      constructor
      · intro hx
        refine ⟨⌊x⌋,hx,?_⟩
        constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
      · rintro ⟨_,hx,_⟩
        exact hx
    have hh : ∀ z, ∃ b, MeasurableSet b ∧ P (S z ∆ b) :=
      fun z => move _ _ (h z)
    choose b hb hp using hh
    rw [hu]
    refine ⟨_, MeasurableSet.iUnion hb, mono ?_ (un hp)⟩
    simp only [Set.symmDiff_def, subset_def, mem_union, Set.mem_sdiff, mem_iUnion]
    rintro x (⟨⟨i,hi⟩,hn⟩|⟨⟨i,hi⟩,hn⟩)
    · exact ⟨i, Or.inl ⟨hi,fun h => hn ⟨i,h⟩⟩⟩
    · exact ⟨i, Or.inr ⟨hi,fun h => hn ⟨i,h⟩⟩⟩

theorem lineTransport : Expected.lineTransport := by
  intro t
  have hn : nullRegular volume t ↔ ∀ z : ℤ, nullRegular volume (shift z t ∩ Icc 0 1) :=
    patch (fun s => volume s = 0) (fun sub h => measure_mono_null sub h)
      (fun h => measure_iUnion_null h) (fun a s h => (measure_preimage_add volume a s).trans h) t
  have hm := patch IsMeagre (fun sub h => h.mono sub) (fun h => isMeagre_iUnion h)
    (fun a _ h => h.preimage_of_isOpenMap (Homeomorph.addLeft a).continuous
      (Homeomorph.addLeft a).isOpenMap) t
  exact ⟨hn.trans (forall_congr' fun z => (restrict_reg (shift z t)).1.symm),
    hm.trans (forall_congr' fun z => (restrict_reg (shift z t)).2.symm)⟩

end PC2D1.FND06.Binary
