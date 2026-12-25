import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Complexes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PolyhedralStacks
import Mathlib.Analysis.Convex.Join
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyhedral models of finite stacks

The boundary of a stack cell is its closed model minus its open graph or band.
Cell centers give a triangulation indexed by flags of incident cells. Applying
this construction to the zero section first gives a subdivision of the base
on which to interpolate any coherent system of section ranks.
-/

namespace JointGeometry.GEO13.PolyhedralStacks

open Set Specs.JointGeometry.GEO13_PolyhedralStacks
open scoped BigOperators
universe u

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}
  {K : FiniteSimplicialComplex F n} {R : FaceRanks K}

/-! ## Boundary cells -/

theorem openBase_subset_closedBase (s : Face K) : openBase s ⊆ closedBase s := by
  rintro _ ⟨w, hp, hs, hw⟩
  exact Finset.mem_convexHull'.2 ⟨w, fun v hv => (hp v hv).le, hs, hw⟩

theorem closedBase_mono {t s : Face K} (h : FaceLE t s) : closedBase t ⊆ closedBase s :=
  convexHull_mono (by exact h)

private theorem subface_weights {t s : Face K} (h : FaceLE t s)
    {x : Fin n → F} (hx : x ∈ closedBase t) :
    ∃ w : (Fin n → F) → F,
      (∀ v ∉ t.val, w v = 0) ∧ (∑ v ∈ s.val, w v) = 1 ∧
      (∑ v ∈ s.val, w v • v) = x := by
  classical
  obtain ⟨w, _, hs, hw⟩ := Finset.mem_convexHull'.1 hx
  let u : (Fin n → F) → F := fun v => if v ∈ t.val then w v else 0
  have hzero : ∀ v ∉ t.val, u v = 0 := by intro v hv; simp [u, hv]
  refine ⟨u, hzero, ?_, ?_⟩
  · rw [← Finset.sum_subset h (fun v _ hv => hzero v hv)]
    exact (Finset.sum_congr rfl (fun v hv => by simp [u, hv])).trans hs
  · rw [← Finset.sum_subset h (fun v _ hv => by rw [hzero v hv, zero_smul])]
    exact (Finset.sum_congr rfl (fun v hv => by simp [u, hv])).trans hw

theorem proper_closed_subface_excludes_openBase {t s : Face K} (h : FaceLE t s) (hne : t ≠ s)
    {x : Fin n → F} (hx : x ∈ closedBase t) : x ∉ openBase s := by
  classical
  rintro ⟨w, hp, hs, hw⟩
  obtain ⟨u, hu0, hus, hux⟩ := subface_weights h hx
  have he := (K.toSimplicialComplex.indep s.property).eq_of_sum_eq_sum_subtype
    (hus.trans hs.symm) (hux.trans hw.symm)
  apply hne
  apply Subtype.ext
  apply Finset.Subset.antisymm h
  intro v hv
  by_contra hvt
  exact (hp v hv).ne' ((he v hv).symm.trans (hu0 v hvt))

theorem exists_openBase_subface {s : Face K} {x : Fin n → F} (hx : x ∈ closedBase s) :
    ∃ t : Face K, FaceLE t s ∧ x ∈ openBase t := by
  classical
  obtain ⟨w, hnonneg, hsum, hx⟩ := Finset.mem_convexHull'.1 hx
  let t := s.val.filter (fun v => 0 < w v)
  have hsub : t ⊆ s.val := Finset.filter_subset _ _
  have hzero : ∀ v ∈ s.val, v ∉ t → w v = 0 := by
    intro v hv hvt
    exact le_antisymm (le_of_not_gt (fun h => hvt (Finset.mem_filter.mpr ⟨hv, h⟩)))
      (hnonneg v hv)
  have htsum := (Finset.sum_subset hsub hzero).trans hsum
  have htne : t.Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at htsum
  refine ⟨⟨t, K.toSimplicialComplex.down_closed s.property hsub htne⟩, hsub,
    w, fun v hv => (Finset.mem_filter.mp hv).2, htsum, ?_⟩
  exact (Finset.sum_subset hsub (fun v hv hvt => by rw [hzero v hv hvt, zero_smul])).trans hx

private theorem rank_interval_cover {k : ℕ} {f : Fin k → F} 
    (a b : Fin k) (y : F) (hab : a ≤ b) (hya : f a ≤ y) (hyb : y ≤ f b) :
    ∃ l u : Fin k, a ≤ l ∧ u ≤ b ∧ (u.val = l.val ∨ u.val = l.val + 1) ∧
      (if l = u then y = f l else f l < y ∧ y < f u) := by
  classical
  let S := (Finset.univ : Finset (Fin k)).filter (fun i => a ≤ i ∧ i ≤ b ∧ f i ≤ y)
  have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab, hya⟩
  let l := S.max' ⟨a, hmem⟩
  obtain ⟨_, hal, hlb, hly⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨a, hmem⟩)
  by_cases he : y = f l
  · exact ⟨l, l, hal, hlb, Or.inl rfl, by simp [he]⟩
  have hlt : l < b := lt_of_le_of_ne hlb (fun h => he (le_antisymm (h ▸ hyb) hly))
  let u : Fin k := ⟨l.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hlt) b.isLt⟩
  have hlu : l < u := Nat.lt_succ_self _
  have hub : u ≤ b := Nat.succ_le_of_lt hlt
  have huf : y < f u := by
    by_contra hn
    have humem : u ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal.trans hlu.le, hub, le_of_not_gt hn⟩
    exact (not_le_of_gt hlu) (Finset.le_max' S u humem)
  exact ⟨l, u, hal, hub, Or.inr rfl, ite_eq_right hlu.ne ▸ ⟨lt_of_le_of_ne hly (Ne.symm he), huf⟩⟩

theorem openCell_subset_closedCell (M : SectionModel R) (c : Cell R) :
    openCell M c ⊆ closedCell M c := by
  intro x hx
  obtain ⟨hb, hh⟩ := hx
  refine ⟨openBase_subset_closedBase _ hb, ?_⟩
  split at hh
  next he => simp [he, hh]
  next _ => exact ⟨hh.1.le, hh.2.le⟩

private def graphCell (R : FaceRanks K) (s : Face K) (i : Fin (R.count s)) : Cell R :=
  ⟨s, i, i, Or.inl rfl⟩

private theorem graph_in_band_boundary (M : SectionModel R) (c : Cell R)
    (hne : c.lower ≠ c.upper) {i : Fin (R.count c.face)}
    (hi : i = c.lower ∨ i = c.upper) :
    closedCell M (graphCell R c.face i) ⊆ cellBoundary M c := by
  have hle : c.lower ≤ c.upper := by
    rcases c.adjacent with he | he
    · exact Nat.le_of_eq he.symm
    · change c.lower.val ≤ c.upper.val
      rw [he]
      exact Nat.le_succ _
  intro q hq
  obtain ⟨hx, hlo, hhi⟩ := hq
  have hy : q (Fin.last n) = M.height c.face i (Fin.init q) := le_antisymm hhi hlo
  have hw := M.weak_order c.face (Fin.init q) hx hle
  rcases hi with rfl | rfl
  · refine ⟨⟨hx, hy.ge, hy.le.trans hw⟩, ?_⟩
    exact fun h => (lt_irrefl _) (hy ▸ (show _ < _ from (ite_eq_right hne ▸ h.2).1))
  · refine ⟨⟨hx, hw.trans hy.ge, hy.le⟩, ?_⟩
    exact fun h => (lt_irrefl _) (hy ▸ (show _ < _ from (ite_eq_right hne ▸ h.2).2))

theorem cell_boundary_decomposition (M : SectionModel R) (c : Cell R)
    {p : Fin (n + 1) → F} (hp : p ∈ cellBoundary M c) :
    ∃ d : Cell R, cellLevel d < cellLevel c ∧ closedCell M d ⊆ cellBoundary M c ∧
      p ∈ openCell M d := by
  classical
  obtain ⟨⟨hbase, hlo, hhi⟩, hnot⟩ := hp
  by_cases hopen : Fin.init p ∈ openBase c.face
  · have hne : c.lower ≠ c.upper := by
      intro he
      apply hnot
      exact ⟨hopen, ite_eq_left he ▸ le_antisymm (he ▸ hhi) hlo⟩
    have ht : p (Fin.last n) = M.height c.face c.lower (Fin.init p) ∨
        p (Fin.last n) = M.height c.face c.upper (Fin.init p) := by
      by_contra hn
      push Not at hn
      exact hnot ⟨hopen, ite_eq_right hne ▸
        ⟨lt_of_le_of_ne hlo hn.1.symm, lt_of_le_of_ne hhi hn.2⟩⟩
    rcases ht with he | he
    · refine ⟨graphCell R c.face c.lower, ?_, graph_in_band_boundary M c hne (Or.inl rfl), ?_⟩
      · simp [cellLevel, graphCell, hne]
      · exact ⟨hopen, by simpa [graphCell] using he⟩
    · refine ⟨graphCell R c.face c.upper, ?_, graph_in_band_boundary M c hne (Or.inr rfl), ?_⟩
      · simp [cellLevel, graphCell, hne]
      · exact ⟨hopen, by simpa [graphCell] using he⟩
  · obtain ⟨t, hts, ht⟩ := exists_openBase_subface hbase
    have hproper : t ≠ c.face := fun he => hopen (he ▸ ht)
    have hcard : t.val.card < c.face.val.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hts, fun he => hproper (Subtype.ext he)⟩)
    have hcle : c.lower ≤ c.upper := by
      rcases c.adjacent with he | he
      · exact Nat.le_of_eq he.symm
      · change c.lower.val ≤ c.upper.val
        rw [he]
        exact Nat.le_succ _
    let a := R.restrict hts c.lower
    let b := R.restrict hts c.upper
    have hab : a ≤ b := R.monotone hts hcle
    have hclosed := openBase_subset_closedBase t ht
    rw [M.agrees hts _ _ hclosed] at hlo hhi
    obtain ⟨l, u, hal, hub, hadj, hy⟩ :=
      rank_interval_cover (f := fun i => M.height t i (Fin.init p)) a b _ hab hlo hhi
    let d : Cell R := ⟨t, l, u, hadj⟩
    have hd : p ∈ openCell M d := ⟨ht, hy⟩
    refine ⟨d, ?_, ?_, hd⟩
    · by_cases he : c.lower = c.upper
      · have hlu : l = u := le_antisymm (by
            rcases hadj with hh | hh
            · exact Nat.le_of_eq hh.symm
            · change l.val ≤ u.val
              rw [hh]
              exact Nat.le_succ _) (hub.trans (by simpa [a, b, he] using hal))
        simpa [cellLevel, d, he, hlu] using hcard
      · simp [cellLevel, d, he]
        split <;> omega
    · intro q hq
      obtain ⟨hqbase, hql, hqu⟩ := hq
      have hwl := M.weak_order t (Fin.init q) hqbase hal
      have hwu := M.weak_order t (Fin.init q) hqbase hub
      refine ⟨⟨closedBase_mono hts hqbase, ?_, ?_⟩, ?_⟩
      · rw [M.agrees hts _ _ hqbase]
        exact hwl.trans hql
      · rw [M.agrees hts _ _ hqbase]
        exact hqu.trans hwu
      · exact fun hm => proper_closed_subface_excludes_openBase hts hproper hqbase hm.1
theorem cell_boundary : cellBoundaryStatement.{u} := by
  intro F _ _ _ n K R M c
  ext p
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hp
    obtain ⟨d, hlt, hsub, hpd⟩ := cell_boundary_decomposition M c hp
    exact ⟨d, ⟨hlt, (openCell_subset_closedCell M d).trans hsub⟩, hpd⟩
  · rintro ⟨d, ⟨_, hb⟩, hd⟩
    exact hb hd

/-! ## Radial coordinates over an ordered field -/

private theorem card_cast_pos (s : Face K) : (0 : F) < (s.val.card : F) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (K.toSimplicialComplex.nonempty_of_mem_faces s.property))

private theorem sum_uniform (s : Face K) :
    (∑ _ ∈ s.val, (s.val.card : F)⁻¹) = 1 := by
  simp [(card_cast_pos s).ne']

theorem barycenter_mem_openBase (s : Face K) : barycenter s ∈ openBase s := by
  refine ⟨fun _ => (s.val.card : F)⁻¹, fun _ _ => inv_pos.mpr (card_cast_pos s),
    sum_uniform s, ?_⟩
  simp [barycenter, Finset.smul_sum]

private theorem weights_test (s : Face K) (w : (Fin n → F) → F)
    (hw : (∑ v ∈ s.val, w v) = 1) :
    ((∑ v ∈ s.val, w v • v) ∈ closedBase s ↔ ∀ v ∈ s.val, 0 ≤ w v) ∧
    ((∑ v ∈ s.val, w v • v) ∈ openBase s ↔ ∀ v ∈ s.val, 0 < w v) := by
  have huniq : ∀ u : (Fin n → F) → F,
      (∑ v ∈ s.val, u v) = 1 →
      (∑ v ∈ s.val, u v • v) = (∑ v ∈ s.val, w v • v) →
      ∀ v ∈ s.val, u v = w v := by
    intro u hu huw
    exact (K.toSimplicialComplex.indep s.property).eq_of_sum_eq_sum_subtype (hu.trans hw.symm) huw
  constructor
  · constructor
    · intro h
      obtain ⟨u, hu, hu1, hux⟩ := Finset.mem_convexHull'.1 h
      intro v hv
      rw [← huniq u hu1 hux v hv]
      exact hu v hv
    · exact fun h => Finset.mem_convexHull'.2 ⟨w, h, hw, rfl⟩
  · constructor
    · rintro ⟨u, hu, hu1, hux⟩ v hv
      rw [← huniq u hu1 hux v hv]
      exact hu v hv
    · exact fun h => ⟨w, h, hw, rfl⟩

/-- The positive half-line from a simplex barycenter through a different
point of the simplex exits it at a single finite parameter. -/
theorem base_ray (s : Face K) {x : Fin n → F} (hx : x ∈ closedBase s)
    (hne : x ≠ barycenter s) :
    ∃ a : F, 1 ≤ a ∧ ∀ t : F, 0 ≤ t →
      (segmentPoint (barycenter s) x t ∈ closedBase s ↔ t ≤ a) ∧
      (segmentPoint (barycenter s) x t ∈ openBase s ↔ t < a) := by
  classical
  obtain ⟨w, hwpos, hsum, hpoint⟩ := Finset.mem_convexHull'.1 hx
  let b : F := (s.val.card : F)⁻¹
  have hbpos : 0 < b := inv_pos.mpr (card_cast_pos s)
  have hbsum : (∑ _ ∈ s.val, b) = 1 := sum_uniform s
  have hbp : (∑ v ∈ s.val, b • v) = barycenter s := by
    simp [barycenter, b, Finset.smul_sum]
  have hex : ∃ v ∈ s.val, w v < b := by
    by_contra hn
    push Not at hn
    have h : ∀ v ∈ s.val, w v = b := by
      intro v hv
      by_contra hh
      have hlt : b < w v := lt_of_le_of_ne (hn v hv) (Ne.symm hh)
      have := Finset.sum_lt_sum (fun i hi => hn i hi) ⟨v, hv, hlt⟩
      linarith only [this, hsum, hbsum]
    apply hne
    rw [← hpoint, ← hbp]
    exact Finset.sum_congr rfl (fun v hv => by rw [h v hv])
  let j := (s.val.image w).min' (Finset.image_nonempty.mpr
    (K.toSimplicialComplex.nonempty_of_mem_faces s.property))
  have hjmem : j ∈ s.val.image w := Finset.min'_mem _ _
  obtain ⟨v, hv, hvj⟩ := Finset.mem_image.mp hjmem
  have hjle : ∀ p ∈ s.val, j ≤ w p :=
    fun p hp => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
  obtain ⟨v', hv', hlt⟩ := hex
  have hjlt : j < b := (hjle v' hv').trans_lt hlt
  have hjnonneg : 0 ≤ j := hvj ▸ hwpos v hv
  have hden : 0 < b - j := sub_pos.mpr hjlt
  let a := b / (b - j)
  have ha : 1 ≤ a := (le_div_iff₀ hden).mpr (by linarith)
  refine ⟨a, ha, fun t ht => ?_⟩
  let u : (Fin n → F) → F := fun v => (1 - t) * b + t * w v
  have husum : (∑ v ∈ s.val, u v) = 1 := by
    simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hbsum, hsum]
    ring
  have hup : (∑ v ∈ s.val, u v • v) = segmentPoint (barycenter s) x t := by
    simp only [u, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hbp, hpoint,
      segmentPoint]
  have hmin : ∀ p ∈ s.val, u v ≤ u p := by
    intro p hp
    dsimp [u]
    rw [hvj]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hjle p hp) ht)
  have heq : u v = b - t * (b - j) := by simp only [u, hvj]; ring
  have h := weights_test s u husum
  rw [hup] at h
  rw [h.1, h.2]
  constructor
  · rw [le_div_iff₀ hden]
    constructor
    · intro h
      have := h v hv
      rw [heq] at this
      exact sub_nonneg.mp this
    · intro h p hp
      exact (heq.symm ▸ sub_nonneg.mpr h : 0 ≤ u v).trans (hmin p hp)
  · rw [lt_div_iff₀ hden]
    constructor
    · intro h
      have := h v hv
      rw [heq] at this
      exact sub_pos.mp this
    · intro h p hp
      exact (heq.symm ▸ sub_pos.mpr h : 0 < u v).trans_le (hmin p hp)

@[simp] private theorem init_segmentPoint (p q : Fin (n + 1) → F) (t : F) :
    Fin.init (segmentPoint p q t) = segmentPoint (Fin.init p) (Fin.init q) t := rfl

@[simp] private theorem last_segmentPoint (p q : Fin (n + 1) → F) (t : F) :
    segmentPoint p q t (Fin.last n) = segmentPoint (p (Fin.last n)) (q (Fin.last n)) t := rfl

@[simp] private theorem cellCenter_init (M : SectionModel R) (c : Cell R) :
    Fin.init (cellCenter M c) = barycenter c.face := Fin.init_snoc _ _

@[simp] private theorem cellCenter_last (M : SectionModel R) (c : Cell R) :
    cellCenter M c (Fin.last n) = ((c.lower.val : F) + c.upper.val) / 2 := Fin.snoc_last _ _

private theorem segmentPoint_segmentPoint {V : Type*} [AddCommGroup V] [Module F V]
    (p q : V) (t u : F) :
    segmentPoint p (segmentPoint p q t) u = segmentPoint p q (u * t) := by
  unfold segmentPoint
  rw [smul_add, ← mul_smul, ← mul_smul, ← add_assoc, ← add_smul]
  have h : 1 - u + u * (1 - t) = 1 - u * t := by ring
  rw [h]

private theorem segmentPoint_eq_add {V : Type*} [AddCommGroup V] [Module F V]
    (p q : V) (t : F) : segmentPoint p q t = p + t • (q - p) := by
  simp only [segmentPoint, sub_smul, smul_sub, one_smul]
  abel

private theorem segmentPoint_injective {V : Type*} [AddCommGroup V] [Module F V]
    {p q : V} (hne : p ≠ q) : Function.Injective (segmentPoint p q : F → V) := by
  intro t u he
  rw [segmentPoint_eq_add, segmentPoint_eq_add, add_right_inj] at he
  have hh : (t - u) • (q - p) = 0 := by rw [sub_smul, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne.symm))

private theorem segmentPoint_one {V : Type*} [AddCommGroup V] [Module F V] (p q : V) :
    segmentPoint p q (1 : F) = q := by simp [segmentPoint]

private theorem segmentPoint_zero {V : Type*} [AddCommGroup V] [Module F V] (p q : V) :
    segmentPoint p q (0 : F) = p := by simp [segmentPoint]

private theorem cell_lower_le_upper (c : Cell R) : c.lower ≤ c.upper := by
  change c.lower.val ≤ c.upper.val
  rcases c.adjacent with he | he <;> omega

private theorem cellCenter_mem_openCell (M : SectionModel R) (c : Cell R) :
    cellCenter M c ∈ openCell M c := by
  have hb := barycenter_mem_openBase c.face
  change _ ∧ _
  rw [cellCenter_init]
  refine ⟨hb, ?_⟩
  rw [cellCenter_last, M.at_center, M.at_center]
  split
  next he =>
    rw [he]
    ring
  next he =>
    have hlt : (c.lower.val : F) < c.upper.val := by
      exact Nat.cast_lt.mpr (show c.lower < c.upper from lt_of_le_of_ne (cell_lower_le_upper c) he)
    constructor <;> linarith only [hlt]

/-- Truncate the interval of nonnegative parameters at the first zero of an affine inequality. -/
private theorem affine_cut (a v d : F) (ha : 0 < a) (hv : 0 < v) :
    ∃ b, 0 < b ∧
      (∀ t : F, 0 ≤ t → ((t ≤ a ∧ 0 ≤ v + t * d) ↔ t ≤ b)) ∧
      ∀ t : F, 0 ≤ t → ((t < a ∧ 0 < v + t * d) ↔ t < b) := by
  by_cases hd : 0 ≤ d
  · refine ⟨a, ha, fun t ht => ?_, fun t ht => ?_⟩
    · simp [(add_pos_of_pos_of_nonneg hv (mul_nonneg ht hd)).le]
    · simp [add_pos_of_pos_of_nonneg hv (mul_nonneg ht hd)]
  · have hd' : 0 < -d := neg_pos.mpr (lt_of_not_ge hd)
    refine ⟨min a (v / (-d)), lt_min ha (div_pos hv hd'), fun t _ => ?_, fun t _ => ?_⟩
    · rw [le_min_iff, le_div_iff₀ hd']
      have he : 0 ≤ v + t * d ↔ t * (-d) ≤ v := by rw [mul_neg, ← sub_neg_eq_add, sub_nonneg]
      rw [he]
    · rw [lt_min_iff, lt_div_iff₀ hd']
      have he : 0 < v + t * d ↔ t * (-d) < v := by rw [mul_neg, ← sub_neg_eq_add, sub_pos]
      rw [he]

private theorem cell_ray_cut (M : SectionModel R) (c : Cell R)
    {p : Fin (n + 1) → F} (hp : p ∈ closedCell M c) (hne : p ≠ cellCenter M c) :
    ∃ a : F, 1 ≤ a ∧ ∀ t : F, 0 ≤ t →
      (segmentPoint (cellCenter M c) p t ∈ closedCell M c ↔ t ≤ a) ∧
      (segmentPoint (cellCenter M c) p t ∈ openCell M c ↔ t < a) := by
  let C := cellCenter M c
  let s := c.face
  let x := Fin.init p
  let z := p (Fin.last n)
  let l : F := c.lower.val
  let u : F := c.upper.val
  let m := (l + u) / 2
  let d := z - m
  let q : F → (Fin (n + 1) → F) := segmentPoint C p
  have hbase : ∀ t, Fin.init (q t) = segmentPoint (barycenter s) x t :=
    fun t => by simp [q, C, s, x]
  have hz : ∀ t, q t (Fin.last n) = m + t * d := by
    intro t
    simp only [q, C, last_segmentPoint, cellCenter_last, segmentPoint_eq_add]
    rfl
  have hqone : q 1 = p := segmentPoint_one C p
  obtain ⟨hpx, hpl, hpu⟩ := hp
  change x ∈ closedBase s at hpx
  change M.height s c.lower x ≤ z at hpl
  change z ≤ M.height s c.upper x at hpu
  by_cases hflat : x = barycenter s
  · have hx : ∀ t, Fin.init (q t) = barycenter s := by
      intro t
      rw [hbase, hflat, segmentPoint_eq_add, sub_self, smul_zero, add_zero]
    have hml : M.height s c.lower x = l := by rw [hflat, M.at_center]
    have hmu : M.height s c.upper x = u := by rw [hflat, M.at_center]
    rw [hml] at hpl
    rw [hmu] at hpu
    have hdne : d ≠ 0 := by
      intro he
      have hez : z = m := sub_eq_zero.mp he
      apply hne
      rw [← Fin.snoc_init_self p]
      change Fin.snoc x z = C
      rw [hflat, hez]
      rfl
    have hgraph : c.lower ≠ c.upper := by
      intro he
      have he' : l = u := by simp [l, u, he]
      apply hdne
      dsimp [d, m]
      linarith only [hpl, hpu, he']
    have hlu : l < u := Nat.cast_lt.mpr
      (show c.lower < c.upper from lt_of_le_of_ne (cell_lower_le_upper c) hgraph)
    have hlm : l < m := by dsimp [m]; linarith only [hlu]
    have hmu' : m < u := by dsimp [m]; linarith only [hlu]
    have hob := barycenter_mem_openBase s
    have hcb := openBase_subset_closedBase s hob
    have hclosed : ∀ t, q t ∈ closedCell M c ↔ l ≤ m + t * d ∧ m + t * d ≤ u := by
      intro t
      change (_ ∧ _ ∧ _) ↔ _
      rw [hx, hz, M.at_center, M.at_center]
      exact and_iff_right hcb
    have hopen : ∀ t, q t ∈ openCell M c ↔ l < m + t * d ∧ m + t * d < u := by
      intro t
      change (_ ∧ _) ↔ _
      rw [hx, hz, ite_eq_right hgraph, M.at_center, M.at_center]
      exact and_iff_right hob
    rcases lt_or_gt_of_ne hdne with hd | hd
    · have hnd : 0 < -d := neg_pos.mpr hd
      let a := (m - l) / (-d)
      refine ⟨a, (le_div_iff₀ hnd).mpr ?_, fun t ht => ?_⟩
      · simp only [one_mul, d]
        linarith only [hpl]
      have hnonpos : t * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hd.le
      have hb : m + t * d < u := by linarith only [hnonpos, hmu']
      rw [hclosed, hopen, and_iff_left hb.le, and_iff_left hb]
      change (_ ↔ t ≤ (m - l) / (-d)) ∧ (_ ↔ t < (m - l) / (-d))
      rw [le_div_iff₀ hnd, lt_div_iff₀ hnd, mul_neg]
      constructor <;> (constructor <;> intro h <;> linarith only [h])
    · let a := (u - m) / d
      refine ⟨a, (le_div_iff₀ hd).mpr ?_, fun t ht => ?_⟩
      · simp only [one_mul, d]
        linarith only [hpu]
      have hnonneg : 0 ≤ t * d := mul_nonneg ht hd.le
      have hb : l < m + t * d := by linarith only [hnonneg, hlm]
      rw [hclosed, hopen, and_iff_right hb.le, and_iff_right hb]
      change (_ ↔ t ≤ (u - m) / d) ∧ (_ ↔ t < (u - m) / d)
      rw [le_div_iff₀ hd, lt_div_iff₀ hd]
      constructor <;> (constructor <;> intro h <;> linarith only [h])
  · obtain ⟨a, ha, hcut⟩ := base_ray s hpx hflat
    have ha0 : 0 < a := zero_lt_one.trans_le ha
    have hcut' : ∀ t, 0 ≤ t →
        (Fin.init (q t) ∈ closedBase s ↔ t ≤ a) ∧
        (Fin.init (q t) ∈ openBase s ↔ t < a) := by
      intro t ht
      rw [hbase]
      exact hcut t ht
    let y := Fin.init (q a)
    have hy : y ∈ closedBase s \ openBase s :=
      ⟨(hcut' a ha0.le).1.mpr le_rfl, fun h => (lt_irrefl _) ((hcut' a ha0.le).2.mp h)⟩
    let slope (i : Fin (R.count s)) := (M.height s i y - (i.val : F)) / a
    have hheight (i : Fin (R.count s)) (t : F) (ht : 0 ≤ t) (hta : t ≤ a) :
        M.height s i (Fin.init (q t)) = (i.val : F) + t * slope i := by
      have hdiv : t / a ∈ Icc (0 : F) 1 :=
        ⟨div_nonneg ht ha0.le, (div_le_one ha0).mpr hta⟩
      have hy' : segmentPoint (barycenter s) y (t / a) = Fin.init (q t) := by
        dsimp [y]
        rw [hbase, hbase, segmentPoint_segmentPoint, div_mul_cancel₀ _ ha0.ne']
      rw [← hy', M.along_ray s i y hy _ hdiv, segmentPoint_eq_add]
      change _ + t / a * _ = _ + t * slope i
      dsimp [slope]
      ring
    by_cases hgraph : c.lower = c.upper
    · have hl : l = u := by simp [l, u, hgraph]
      have hm : m = l := by dsimp [m]; linarith only [hl]
      have hsz : z = l + slope c.lower := by
        have he : z = M.height s c.lower x := le_antisymm (hgraph ▸ hpu) hpl
        have hf := hheight c.lower 1 zero_le_one ha
        rw [hqone, one_mul] at hf
        exact he.trans hf
      have hlz : d = slope c.lower := by dsimp [d]; linarith only [hsz, hm]
      refine ⟨a, ha, fun t ht => ?_⟩
      obtain ⟨hc, ho⟩ := hcut' t ht
      constructor
      · refine ⟨fun h => hc.mp h.1, fun h => ?_⟩
        have he : q t (Fin.last n) = M.height s c.lower (Fin.init (q t)) := by
          rw [hz, hheight _ _ ht h, hm, hlz]
        exact ⟨hc.mpr h, he.ge, he.le.trans_eq
          (congrArg (fun i => M.height s i (Fin.init (q t))) hgraph)⟩
      · refine ⟨fun h => ho.mp h.1, fun h => ⟨ho.mpr h, ?_⟩⟩
        rw [ite_eq_left hgraph]
        change q t (Fin.last n) = M.height s c.lower (Fin.init (q t))
        rw [hz, hheight _ _ ht h.le, hm, hlz]
    · have hlu : l < u := Nat.cast_lt.mpr
        (show c.lower < c.upper from lt_of_le_of_ne (cell_lower_le_upper c) hgraph)
      have hlm : 0 < m - l := by dsimp [m]; linarith only [hlu]
      have hmu : 0 < u - m := by dsimp [m]; linarith only [hlu]
      obtain ⟨b, hb, hbc, hbo⟩ := affine_cut a (m - l) (d - slope c.lower) ha0 hlm
      obtain ⟨e, he, hec, heo⟩ := affine_cut b (u - m) (slope c.upper - d) hb hmu
      have hchar (t : F) (ht : 0 ≤ t) :
          (q t ∈ closedCell M c ↔ t ≤ e) ∧ (q t ∈ openCell M c ↔ t < e) := by
        obtain ⟨hc, ho⟩ := hcut' t ht
        rw [← hec t ht, ← heo t ht, ← hbc t ht, ← hbo t ht]
        have checkl (ha' : t ≤ a) :
            q t (Fin.last n) - M.height s c.lower (Fin.init (q t)) =
              m - l + t * (d - slope c.lower) := by
          rw [hz, hheight _ _ ht ha']
          change m + t * d - (l + t * slope c.lower) = _
          ring
        have checku (ha' : t ≤ a) :
            M.height s c.upper (Fin.init (q t)) - q t (Fin.last n) =
              u - m + t * (slope c.upper - d) := by
          rw [hz, hheight _ _ ht ha']
          change u + t * slope c.upper - (m + t * d) = _
          ring
        constructor
        · constructor
          · rintro ⟨hx, hl, hu⟩
            have hta := hc.mp hx
            exact ⟨⟨hta, checkl hta ▸ sub_nonneg.mpr hl⟩, checku hta ▸ sub_nonneg.mpr hu⟩
          · rintro ⟨⟨hta, hl⟩, hu⟩
            exact ⟨hc.mpr hta, sub_nonneg.mp (checkl hta ▸ hl), sub_nonneg.mp (checku hta ▸ hu)⟩
        · change (_ ∧ _) ↔ _
          rw [ite_eq_right hgraph]
          constructor
          · rintro ⟨hx, hl, hu⟩
            have hta := ho.mp hx
            exact ⟨⟨hta, checkl hta.le ▸ sub_pos.mpr hl⟩, checku hta.le ▸ sub_pos.mpr hu⟩
          · rintro ⟨⟨hta, hl⟩, hu⟩
            exact ⟨ho.mpr hta, sub_pos.mp (checkl hta.le ▸ hl), sub_pos.mp (checku hta.le ▸ hu)⟩
      have hp' : p ∈ closedCell M c := ⟨hpx, hpl, hpu⟩
      exact ⟨e, (hchar 1 zero_le_one).1.mp (hqone.symm ▸ hp'), hchar⟩

theorem cell_rays : cellRaysStatement.{u} := by
  intro F _ _ _ n K R M c
  let C := cellCenter M c
  have hcenter := cellCenter_mem_openCell M c
  have hboundary (p) (hp : p ∈ closedCell M c) (hne : p ≠ C) :
      ∃ a : F, 1 ≤ a ∧ ∀ t : F, 0 ≤ t →
        (segmentPoint C p t ∈ closedCell M c ↔ t ≤ a) ∧
        (segmentPoint C p t ∈ cellBoundary M c ↔ t = a) := by
    obtain ⟨a, ha, hcut⟩ := cell_ray_cut M c hp hne
    refine ⟨a, ha, fun t ht => ⟨(hcut t ht).1, ?_⟩⟩
    change (_ ∧ ¬ _) ↔ _
    rw [(hcut t ht).1, (hcut t ht).2, not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  refine ⟨hcenter, ?_, ?_⟩
  · intro y hy t ht
    have hne : y ≠ C := fun he => hy.2 (he.symm ▸ hcenter)
    obtain ⟨a, _, ha⟩ := hboundary y hy.1 hne
    have he : (1 : F) = a := (ha 1 zero_le_one).2.mp (by simpa [segmentPoint_one] using hy)
    rw [← he] at ha
    exact ⟨(ha t ht).1.trans ⟨fun h => ⟨ht, h⟩, And.right⟩, (ha t ht).2⟩
  · intro p hp hne
    obtain ⟨a, ha, hcut⟩ := hboundary p hp hne
    have ha0 : 0 < a := zero_lt_one.trans_le ha
    let y := segmentPoint C p a
    let t : F := 1 / a
    have hty : t ∈ Ioc (0 : F) 1 := ⟨one_div_pos.mpr ha0, (div_le_one ha0).mpr ha⟩
    have hy : y ∈ cellBoundary M c := (hcut a ha0.le).2.mpr rfl
    refine ⟨(y, t), ⟨hy, hty, ?_⟩, ?_⟩
    · change p = segmentPoint C y t
      rw [show y = segmentPoint C p a by rfl, segmentPoint_segmentPoint]
      simp [t, ha0.ne', segmentPoint_one]
    · rintro ⟨w, r⟩ ⟨hw, hr, hpw⟩
      change p = segmentPoint C w r at hpw
      change r ∈ Ioc (0 : F) 1 at hr
      have hproj : segmentPoint C p (1 / r) = w := by
        rw [hpw, segmentPoint_segmentPoint, div_mul_cancel₀ _ hr.1.ne', segmentPoint_one]
      have he : 1 / r = a := (hcut _ (one_div_pos.mpr hr.1).le).2.mp (hproj.symm ▸ hw)
      have hr_eq : r = t := by
        have hinv := congrArg (fun k : F => 1 / k) he
        simpa [t, one_div] using hinv
      apply Prod.ext
      · exact hproj.symm.trans (by rw [he])
      · exact hr_eq

/-! ## Nondegeneracy and intersection of cones -/

private theorem mem_cone_hull {V : Type*} [AddCommGroup V] [Module F V]
    {p C : V} {S : Set V} :
    p ∈ convexHull F (insert C S) ↔ p = C ∨
      ∃ y ∈ convexHull F S, ∃ t ∈ Ioc (0 : F) 1, p = segmentPoint C y t := by
  by_cases hS : S.Nonempty
  · rw [convexHull_insert hS, convexJoin_singleton_left, mem_iUnion₂]
    constructor
    · rintro ⟨y, hy, hp⟩
      rw [segment_eq_image] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      rcases ht.1.eq_or_lt with he | he
      · exact Or.inl (by simp [← he])
      · exact Or.inr ⟨y, hy, t, ⟨he, ht.2⟩, rfl⟩
    · rintro (hp | ⟨y, hy, t, ht, rfl⟩)
      · obtain ⟨y, hy⟩ := hS
        exact ⟨y, subset_convexHull F S hy, hp.symm ▸ left_mem_segment F C y⟩
      · refine ⟨y, hy, ?_⟩
        rw [segment_eq_image]
        exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp hS]

theorem boundary_cone_intersection (M : SectionModel R) (c : Cell R)
    {S T : Set (Fin (n + 1) → F)}
    (hS : convexHull F S ⊆ cellBoundary M c) (hT : convexHull F T ⊆ cellBoundary M c)
    (hST : convexHull F S ∩ convexHull F T = convexHull F (S ∩ T)) :
    convexHull F (insert (cellCenter M c) S) ∩ convexHull F (insert (cellCenter M c) T) =
      convexHull F (insert (cellCenter M c) (S ∩ T)) := by
  let C := cellCenter M c
  obtain ⟨hC, hcut, huniq⟩ := cell_rays M c
  apply Set.Subset.antisymm
  · intro p hp
    by_cases hpc : p = C
    · exact mem_cone_hull.mpr (Or.inl hpc)
    obtain ⟨y, hy, t, ht, hpy⟩ := (mem_cone_hull.mp hp.1).resolve_left hpc
    obtain ⟨z, hz, r, hr, hpz⟩ := (mem_cone_hull.mp hp.2).resolve_left hpc
    have hpc' : p ∈ closedCell M c := hpy ▸ (hcut y (hS hy) t ht.1.le).1.mpr ⟨ht.1.le, ht.2⟩
    obtain ⟨q, _, hq⟩ := huniq p hpc' hpc
    have he : (y, t) = (z, r) := (hq (y, t) ⟨hS hy, ht, hpy⟩).trans
      (hq (z, r) ⟨hT hz, hr, hpz⟩).symm
    have hyz : y = z := congrArg Prod.fst he
    have hym : y ∈ convexHull F (S ∩ T) := hST ▸
      (show y ∈ convexHull F S ∩ convexHull F T from ⟨hy, hyz.symm ▸ hz⟩)
    exact mem_cone_hull.mpr (Or.inr ⟨y, hym, t, ht, hpy⟩)
  · exact Set.subset_inter (convexHull_mono (Set.insert_subset_insert Set.inter_subset_left))
      (convexHull_mono (Set.insert_subset_insert Set.inter_subset_right))

theorem center_not_mem_affineSpan_of_boundary_hull (M : SectionModel R) (c : Cell R)
    {S : Set (Fin (n + 1) → F)} (hS : convexHull F S ⊆ cellBoundary M c) :
    cellCenter M c ∉ affineSpan F S := by
  let C := cellCenter M c
  let V := Fin (n + 1) → F
  obtain ⟨hc, hcut, _⟩ := cell_rays M c
  have hcb : C ∉ cellBoundary M c := fun h => h.2 hc
  intro hs
  have hrange : Set.range ((↑) : S → V) = S := Subtype.range_coe
  rw [← hrange, mem_affineSpan_iff_eq_affineCombination] at hs
  obtain ⟨T, w, hw, hc_eq⟩ := hs
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hc_eq
  let wp (i : S) := max (w i) 0
  let wn (i : S) := max (-w i) 0
  have hw_split (i : S) : w i = wp i - wn i := by
    rcases le_total 0 (w i) with h | h
    · simp [wp, wn, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [wp, wn, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hwp (i : S) : 0 ≤ wp i := le_max_right _ _
  have hwn (i : S) : 0 ≤ wn i := le_max_right _ _
  let A := ∑ i ∈ T, wp i
  let B := ∑ i ∈ T, wn i
  have hu : A - B = 1 := by
    rw [← hw, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (hw_split i).symm)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => hwn i)
  have hA : 0 < A := by linarith only [hu, hB]
  have huv : C = (∑ i ∈ T, wp i • (i : V)) - ∑ i ∈ T, wn i • (i : V) := by
    dsimp only [C]
    rw [hc_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [← sub_smul, ← hw_split])
  let weightedPoint (v : S → F) (b : F) : V := ∑ i ∈ T, (v i / b) • (i : V)
  have hweighted (v : S → F) (hv : ∀ i, 0 ≤ v i)
      (b : F) (hb : 0 < b) (hvb : (∑ i ∈ T, v i) = b) :
      weightedPoint v b ∈ convexHull F S := by
    have hsum : (∑ i ∈ T, v i / b) = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hvb, mul_inv_cancel₀ hb.ne']
    refine mem_convexHull_of_exists_fintype (fun i : ↥T => v i / b)
      (fun i => ((i.val : S) : V)) (fun i => div_nonneg (hv i) hb.le) ?_ (fun i => i.val.property) ?_
    · rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach T (fun i => v i / b)).trans hsum
    · simpa only [Finset.univ_eq_attach] using Finset.sum_attach T (fun i => (v i / b) • (i : V))
  let P := weightedPoint wp A
  have hp : P ∈ cellBoundary M c := hS (hweighted wp hwp A hA rfl)
  have hnormalize (v : S → F) (b : F) (hb : b ≠ 0) :
      b • weightedPoint v b = ∑ i ∈ T, v i • (i : V) := by
    simp [weightedPoint, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hb]
  by_cases hb : 0 < B
  · let Q := weightedPoint wn B
    have hq : Q ∈ cellBoundary M c := hS (hweighted wn hwn B hb rfl)
    have hlin : C = A • P - B • Q := by
      rw [hnormalize wp A hA.ne', hnormalize wn B hb.ne']
      exact huv
    let t := B / A
    have ht : 0 ≤ t := (div_pos hb hA).le
    have hta : t < 1 := (div_lt_one hA).mpr (by linarith only [hu])
    have hpa : segmentPoint C Q t = P := by
      have ht' : 1 - t = A⁻¹ := by
        dsimp [t]
        rw [← one_div]
        field_simp
        linarith only [hu]
      rw [segmentPoint, ht', hlin, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
      have : A⁻¹ * B = t := by simp [t, div_eq_mul_inv, mul_comm]
      rw [this, sub_add_cancel]
    have he := (hcut Q hq t ht).2.mp (hpa.symm ▸ hp)
    exact hta.ne he
  · have hb0 : B = 0 := le_antisymm (le_of_not_gt hb) hB
    have hzero : ∀ i ∈ T, wn i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwn i)).mp hb0
    have hneg : (∑ i ∈ T, wn i • (i : V)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
    have ha1 : A = 1 := by linarith only [hu, hb0]
    have hCP : C = P := calc
      C = A • P := by simpa only [hneg, sub_zero, P, hnormalize wp A hA.ne'] using huv
      _ = P := by rw [ha1, one_smul]
    exact hcb (hCP.symm ▸ hp)

theorem boundary_cone_affineIndependent (M : SectionModel R) (c : Cell R)
    {S : Set (Fin (n + 1) → F)}
    (hS : convexHull F S ⊆ cellBoundary M c)
    (hi : AffineIndepOn F id S) :
    AffineIndepOn F id (insert (cellCenter M c) S) :=
  hi.id_insert (center_not_mem_affineSpan_of_boundary_hull M c hS)

/-! ## Open cells and the flag triangulation -/

theorem closedBase_openBase_faceLE {t s : Face K} {x : Fin n → F}
    (ht : x ∈ openBase t) (hs : x ∈ closedBase s) : FaceLE t s := by
  classical
  have hx : x ∈ closedBase t ∩ closedBase s :=
    ⟨openBase_subset_closedBase t ht, hs⟩
  change x ∈ convexHull F (t.val : Set (Fin n → F)) ∩ convexHull F ↑s.val at hx
  rw [K.toSimplicialComplex.convexHull_inter_convexHull t.property s.property,
    ← Finset.coe_inter] at hx
  have hne : (t.val ∩ s.val).Nonempty := convexHull_nonempty_iff.mp ⟨x, hx⟩
  let r : Face K := ⟨t.val ∩ s.val,
    K.toSimplicialComplex.down_closed t.property Finset.inter_subset_left hne⟩
  have hrt : FaceLE r t := Finset.inter_subset_left
  have he : r = t := by
    by_contra hn
    exact proper_closed_subface_excludes_openBase hrt hn hx ht
  rw [← he]
  exact Finset.inter_subset_right

private theorem same_base_openCell_indices (M : SectionModel R) (c d : Cell R)
    (he : c.face = d.face) {p : Fin (n + 1) → F}
    (hc : p ∈ openCell M c) (hd : p ∈ openCell M d) : c = d := by
  rcases c with ⟨s, l, u, h⟩
  rcases d with ⟨s', l', u', h'⟩
  change s = s' at he
  subst s'
  let f i := M.height s i (Fin.init p)
  let y := p (Fin.last n)
  have hm : StrictMono f := M.strict_order s _ hc.1
  change _ ∧ (if l = u then y = f l else f l < y ∧ y < f u) at hc
  change _ ∧ (if l' = u' then y = f l' else f l' < y ∧ y < f u') at hd
  have uniqueLower (a b a' : Fin (R.count s))
      (hab : b.val = a.val ∨ b.val = a.val + 1)
      (h1 : if a = b then y = f a else f a < y ∧ y < f b)
      (h2 : f a' ≤ y) : a' ≤ a := by
    by_contra hn
    have hh := lt_of_not_ge hn
    by_cases he : a = b
    · have hy := (ite_eq_left he) ▸ h1
      exact (not_lt_of_ge (h2.trans_eq hy)) (hm hh)
    · have hb : b ≤ a' := by
        change a.val < a'.val at hh
        change b.val ≤ a'.val
        rcases hab <;> omega
      have hy := (ite_eq_right he) ▸ h1
      exact (not_lt_of_ge ((hm.monotone hb).trans h2)) hy.2
  have lower_le {a b : Fin (R.count s)}
      (h : if a = b then y = f a else f a < y ∧ y < f b) : f a ≤ y := by
    split at h
    · exact h.ge
    · exact h.1.le
  have hl : l = l' :=
    le_antisymm (uniqueLower l' u' l h' hd.2 (lower_le hc.2))
      (uniqueLower l u l' h hc.2 (lower_le hd.2))
  subst l'
  have hl_eq : ∀ b : Fin (R.count s),
      (if l = b then y = f l else f l < y ∧ y < f b) → (l = b ↔ y = f l) := by
    intro b hb
    split at hb
    next e => simp [e, hb]
    next e => exact ⟨fun he => (e he).elim, fun he => (hb.1.ne he.symm).elim⟩
  have hu : u = u' := by
    by_cases he : l = u
    · exact he.symm.trans ((hl_eq u' hd.2).mpr ((hl_eq u hc.2).mp he))
    · have he' : l ≠ u' := fun hh => he ((hl_eq u hc.2).mpr ((hl_eq u' hd.2).mp hh))
      apply Fin.ext
      rcases h with h | h <;> rcases h' with h' | h'
      · omega
      · exact False.elim (he (Fin.ext h.symm))
      · exact False.elim (he' (Fin.ext h'.symm))
      · omega
  subst u'
  rfl

theorem openCell_unique (M : SectionModel R) {c d : Cell R} {p : Fin (n + 1) → F}
    (hc : p ∈ openCell M c) (hd : p ∈ openCell M d) : c = d := by
  have hcd := closedBase_openBase_faceLE hc.1 (openBase_subset_closedBase d.face hd.1)
  have hdc := closedBase_openBase_faceLE hd.1 (openBase_subset_closedBase c.face hc.1)
  exact same_base_openCell_indices M c d (Subtype.ext (Finset.Subset.antisymm hcd hdc)) hc hd

theorem openCell_mem_closedCell_iff (M : SectionModel R) {c d : Cell R}
    {p : Fin (n + 1) → F} (hp : p ∈ openCell M d) :
    p ∈ closedCell M c ↔ d = c ∨
      cellLevel d < cellLevel c ∧ closedCell M d ⊆ cellBoundary M c := by
  classical
  constructor
  · intro hc
    by_cases h : p ∈ openCell M c
    · exact Or.inl (openCell_unique M hp h)
    · obtain ⟨e, hlt, he, hpe⟩ := cell_boundary_decomposition M c ⟨hc, h⟩
      have hd := openCell_unique M hp hpe
      exact Or.inr ⟨hd.symm ▸ hlt, hd.symm ▸ he⟩
  · rintro (rfl | ⟨_, h⟩)
    · exact openCell_subset_closedCell M _ hp
    · exact (h (openCell_subset_closedCell M _ hp)).1

private theorem openSimplex_singleton (a : Fin (n + 1) → F) :
    openSimplex ({a} : Finset (Fin (n + 1) → F)) = {a} := by
  classical
  ext x
  constructor
  · rintro ⟨w, _, hw, hx⟩
    simp only [Finset.sum_singleton] at hw hx
    simpa [hw] using hx.symm
  · intro hx
    obtain rfl : x = a := hx
    exact ⟨fun _ => 1, fun _ _ => zero_lt_one, by simp, by simp⟩

private theorem openSimplex_insert {a p : Fin (n + 1) → F}
    {S : Finset (Fin (n + 1) → F)} [DecidableEq (Fin (n + 1) → F)]
    (ha : a ∉ S) (hS : S.Nonempty) :
    p ∈ openSimplex (insert a S) ↔ ∃ y ∈ openSimplex S,
      ∃ t ∈ Ioo (0 : F) 1, p = segmentPoint a y t := by
  constructor
  · rintro ⟨w, hw, hs, hp⟩
    rw [Finset.sum_insert ha] at hs hp
    let t := ∑ i ∈ S, w i
    have hwt : w a = 1 - t := eq_sub_of_add_eq hs
    have ht : 0 < t := Finset.sum_pos (fun i hi => hw i (Finset.mem_insert_of_mem hi)) hS
    have ht' : t < 1 := by linarith only [hwt, hw a (Finset.mem_insert_self a S)]
    let u := fun v => w v / t
    let y := ∑ v ∈ S, u v • v
    have hy : y ∈ openSimplex S := by
      refine ⟨u, fun i hi => div_pos (hw i (Finset.mem_insert_of_mem hi)) ht, ?_, rfl⟩
      simp only [u, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ ht.ne'
    refine ⟨y, hy, t, ⟨ht, ht'⟩, ?_⟩
    rw [← hp, hwt, segmentPoint]
    congr 1
    simp [y, u, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ ht.ne']
  · rintro ⟨y, ⟨w, hw, hs, hp⟩, t, ht, rfl⟩
    let u := fun v => if v = a then 1 - t else t * w v
    have hua : u a = 1 - t := ite_eq_left rfl
    have hus : ∀ v ∈ S, u v = t * w v :=
      fun v hv => ite_eq_right (fun (e : v = a) => ha (by simpa only [e] using hv))
    refine ⟨u, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rw [hua]
        exact sub_pos.mpr ht.2
      · rw [hus v hv]
        exact mul_pos ht.1 (hw v hv)
    · rw [Finset.sum_insert ha, hua, Finset.sum_congr rfl hus, ← Finset.mul_sum, hs, mul_one]
      exact sub_add_cancel _ _
    · rw [Finset.sum_insert ha, hua, segmentPoint]
      congr 1
      simp_rw [Finset.sum_congr rfl (fun i hi => congrArg (fun k => k • i) (hus i hi)),
        mul_smul, ← Finset.smul_sum, hp]

private theorem openSimplex_subset_hull (S : Finset (Fin (n + 1) → F)) :
    openSimplex S ⊆ convexHull F (S : Set (Fin (n + 1) → F)) := by
  rintro x ⟨w, hw, hs, hp⟩
  exact Finset.mem_convexHull'.2 ⟨w, fun v hv => (hw v hv).le, hs, hp⟩

private theorem exists_hull_support {S : Finset (Fin (n + 1) → F)}
    {x : Fin (n + 1) → F} (hx : x ∈ convexHull F (S : Set (Fin (n + 1) → F))) :
    ∃ T : Finset (Fin (n + 1) → F), T.Nonempty ∧ T ⊆ S ∧ x ∈ openSimplex T := by
  classical
  obtain ⟨w, hnonneg, hsum, hx⟩ := Finset.mem_convexHull'.1 hx
  let T := S.filter (fun v => 0 < w v)
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hzero : ∀ v ∈ S, v ∉ T → w v = 0 := by
    intro v hv hvt
    exact le_antisymm (le_of_not_gt (fun h => hvt (Finset.mem_filter.mpr ⟨hv, h⟩)))
      (hnonneg v hv)
  have htsum := (Finset.sum_subset hsub hzero).trans hsum
  have htne : T.Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at htsum
  refine ⟨T, htne, hsub, w, fun v hv => (Finset.mem_filter.mp hv).2, htsum, ?_⟩
  exact (Finset.sum_subset hsub (fun v hv hvt => by rw [hzero v hv hvt, zero_smul])).trans hx

section Flags

variable [DecidableEq (Fin (n + 1) → F)] [DecidableEq (Cell R)]

private def IsCellFlag (M : SectionModel R) (T : Finset (Cell R)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a = b ∨ closedCell M a ⊆ cellBoundary M b ∨
    closedCell M b ⊆ cellBoundary M a

private theorem level_lt_of_closedCell_subset_boundary (M : SectionModel R)
    {c d : Cell R} (h : closedCell M c ⊆ cellBoundary M d) : cellLevel c < cellLevel d := by
  have hp := cellCenter_mem_openCell M c
  have hb := h (openCell_subset_closedCell M c hp)
  rcases (openCell_mem_closedCell_iff M hp).mp hb.1 with rfl | h
  · exact (hb.2 hp).elim
  · exact h.1

private theorem cellCenter_injective (M : SectionModel R) : Function.Injective (cellCenter M) := by
  intro a b hab
  exact openCell_unique M (cellCenter_mem_openCell M a) (hab.symm ▸ cellCenter_mem_openCell M b)

private theorem exists_flag_top (M : SectionModel R) {T : Finset (Cell R)} (hT : T.Nonempty)
    (hf : IsCellFlag M T) :
    ∃ c ∈ T, ∀ d ∈ T, d = c ∨ closedCell M d ⊆ cellBoundary M c := by
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image T cellLevel hT
  refine ⟨c, hc, fun d hd => ?_⟩
  rcases hf d hd c hc with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact ((not_lt_of_ge (hmax d hd)) (level_lt_of_closedCell_subset_boundary M h)).elim

private theorem flag_mono (M : SectionModel R) {T U : Finset (Cell R)} (h : T ⊆ U) :
    IsCellFlag M U → IsCellFlag M T :=
  fun hU a ha b hb => hU a (h ha) b (h hb)

private theorem flag_image_insert (M : SectionModel R) (T : Finset (Cell R))
    {c : Cell R} (hc : c ∈ T) :
    T.image (cellCenter M) = insert (cellCenter M c) ((T.erase c).image (cellCenter M)) := by
  classical
  conv_lhs => rw [← Finset.insert_erase hc]
  rw [Finset.image_insert]

private theorem flag_geometry (M : SectionModel R) (T : Finset (Cell R))
    (hf : IsCellFlag M T) (c : Cell R) (hc : c ∈ T)
    (htop : ∀ d ∈ T, d = c ∨ closedCell M d ⊆ cellBoundary M c) :
    let S := T.image (cellCenter M)
    AffineIndepOn F id (S : Set (Fin (n + 1) → F)) ∧
      convexHull F (S : Set (Fin (n + 1) → F)) ⊆ closedCell M c ∧
      openSimplex S ⊆ openCell M c := by
  classical
  induction T using Finset.strongInduction generalizing c with
  | H T ih =>
    let U := T.erase c
    let V := U.image (cellCenter M)
    let C := cellCenter M c
    change AffineIndepOn F id ((T.image (cellCenter M) : Finset (Fin (n + 1) → F)) : Set (Fin (n + 1) → F)) ∧
      convexHull F ↑(T.image (cellCenter M)) ⊆ closedCell M c ∧
      openSimplex (T.image (cellCenter M)) ⊆ openCell M c
    rw [flag_image_insert M T hc]
    by_cases hU : U.Nonempty
    · have hsub : U ⊆ T := Finset.erase_subset _ _
      have hflag := flag_mono M hsub hf
      obtain ⟨d, hd, hdt⟩ := exists_flag_top M hU hflag
      have hstrict : U ⊂ T := Finset.erase_ssubset hc
      obtain ⟨hi, hcl, _⟩ := ih U hstrict hflag d hd hdt
      have hb : closedCell M d ⊆ cellBoundary M c :=
        (htop d (hsub hd)).resolve_left (Finset.ne_of_mem_erase hd)
      have hV : convexHull F (V : Set _) ⊆ cellBoundary M c := hcl.trans hb
      have hC : C ∉ V := by
        intro hh
        obtain ⟨e, he, heC⟩ := Finset.mem_image.mp hh
        exact (Finset.ne_of_mem_erase he) (cellCenter_injective M heC)
      obtain ⟨hcenter, hcut, _⟩ := cell_rays M c
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact boundary_cone_affineIndependent M c hV hi
      · rw [Finset.coe_insert]
        intro p hp
        rcases mem_cone_hull.mp hp with rfl | ⟨y, hy, t, ht, rfl⟩
        · exact openCell_subset_closedCell M c hcenter
        · exact (hcut y (hV hy) t ht.1.le).1.mpr ⟨ht.1.le, ht.2⟩
      · intro p hp
        obtain ⟨y, hy, t, ht, rfl⟩ := (openSimplex_insert hC (hU.image _)).mp hp
        have hyb := hV (openSimplex_subset_hull _ hy)
        have hclosed := (hcut y hyb t ht.1.le).1.mpr ⟨ht.1.le, ht.2.le⟩
        by_contra hnot
        exact ht.2.ne ((hcut y hyb t ht.1.le).2.mp ⟨hclosed, hnot⟩)
    · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      change AffineIndepOn F id ((insert C (U.image (cellCenter M)) : Finset (Fin (n + 1) → F)) : Set (Fin (n + 1) → F)) ∧
        convexHull F ↑(insert C (U.image (cellCenter M))) ⊆ closedCell M c ∧
        openSimplex (insert C (U.image (cellCenter M))) ⊆ openCell M c
      rw [he, Finset.image_empty, Finset.insert_empty, Finset.coe_singleton,
        convexHull_singleton, openSimplex_singleton]
      exact ⟨(by exact affineIndependent_of_subsingleton _ _), Set.singleton_subset_iff.mpr
        (openCell_subset_closedCell M c (cellCenter_mem_openCell M c)),
        Set.singleton_subset_iff.mpr (cellCenter_mem_openCell M c)⟩

private theorem flag_open_unique (M : SectionModel R) (T U : Finset (Cell R))
    (hT : T.Nonempty) (hU : U.Nonempty) (hTf : IsCellFlag M T) (hUf : IsCellFlag M U)
    {p : Fin (n + 1) → F}
    (hpT : p ∈ openSimplex (T.image (cellCenter M)))
    (hpU : p ∈ openSimplex (U.image (cellCenter M))) :
    T = U := by
  classical
  induction T using Finset.strongInduction generalizing U p with
  | H T ih =>
    obtain ⟨c, hc, htc⟩ := exists_flag_top M hT hTf
    obtain ⟨d, hd, htd⟩ := exists_flag_top M hU hUf
    have hpc := (flag_geometry M T hTf c hc htc).2.2 hpT
    have hpd := (flag_geometry M U hUf d hd htd).2.2 hpU
    have hedc : d = c := openCell_unique M hpd hpc
    subst d
    have hdc : c ∈ U := hd
    let X := T.erase c
    let Y := U.erase c
    let C := cellCenter M c
    have hnX : C ∉ X.image (cellCenter M) := by
      intro h
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      exact (Finset.ne_of_mem_erase hx) (cellCenter_injective M he)
    have hnY : C ∉ Y.image (cellCenter M) := by
      intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact (Finset.ne_of_mem_erase hy) (cellCenter_injective M he)
    change p ∈ openSimplex (T.image (cellCenter M)) at hpT
    change p ∈ openSimplex (U.image (cellCenter M)) at hpU
    rw [flag_image_insert M T hc] at hpT
    rw [flag_image_insert M U hdc] at hpU
    have hrebuild (he : X = Y) : T = U := by
      rw [← Finset.insert_erase hc, ← Finset.insert_erase hdc]
      exact congrArg (insert c) he
    by_cases hx : X.Nonempty
    · obtain ⟨x, hpx, t, ht, hpt⟩ := (openSimplex_insert hnX (hx.image _)).mp hpT
      have hxf := flag_mono M (Finset.erase_subset c T) hTf
      obtain ⟨e, he, hetop⟩ := exists_flag_top M hx hxf
      have hxb : x ∈ cellBoundary M c := by
        apply (htc e (Finset.mem_of_mem_erase he)).resolve_left (Finset.ne_of_mem_erase he)
        exact (flag_geometry M X hxf e he hetop).2.1 (openSimplex_subset_hull _ hpx)
      have hpC : p ≠ C := by
        intro hc'
        have hxC : C ≠ x := fun h => hxb.2 (h ▸ cellCenter_mem_openCell M c)
        have heq : segmentPoint C x t = segmentPoint C x (0 : F) :=
          hpt.symm.trans (hc'.trans (segmentPoint_zero C x).symm)
        exact ht.1.ne' (segmentPoint_injective hxC heq)
      by_cases hy : Y.Nonempty
      · obtain ⟨y, hpy, r, hr, hpr⟩ := (openSimplex_insert hnY (hy.image _)).mp hpU
        have hyf := flag_mono M (Finset.erase_subset c U) hUf
        obtain ⟨e', he', he'top⟩ := exists_flag_top M hy hyf
        have hyb : y ∈ cellBoundary M c := by
          apply (htd e' (Finset.mem_of_mem_erase he')).resolve_left (Finset.ne_of_mem_erase he')
          exact (flag_geometry M Y hyf e' he' he'top).2.1 (openSimplex_subset_hull _ hpy)
        obtain ⟨q, _, hq⟩ := (cell_rays M c).2.2 p (openCell_subset_closedCell M c hpc) hpC
        have heq : (x, t) = (y, r) :=
          (hq (x, t) ⟨hxb, ⟨ht.1, ht.2.le⟩, hpt⟩).trans
            (hq (y, r) ⟨hyb, ⟨hr.1, hr.2.le⟩, hpr⟩).symm
        have hxy : x = y := congrArg Prod.fst heq
        exact hrebuild (ih X (Finset.erase_ssubset hc) Y hx hy hxf hyf hpx (hxy.symm ▸ hpy))
      · have he : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hy
        change p ∈ openSimplex (insert C (Y.image (cellCenter M))) at hpU
        rw [he, Finset.image_empty, Finset.insert_empty, openSimplex_singleton] at hpU
        exact (hpC hpU).elim
    · have he : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hx
      change p ∈ openSimplex (insert C (X.image (cellCenter M))) at hpT
      rw [he, Finset.image_empty, Finset.insert_empty, openSimplex_singleton] at hpT
      by_cases hy : Y.Nonempty
      · obtain ⟨y, hpy, t, ht, hpt⟩ := (openSimplex_insert hnY (hy.image _)).mp hpU
        have hyf := flag_mono M (Finset.erase_subset c U) hUf
        obtain ⟨e, hd, hetop⟩ := exists_flag_top M hy hyf
        have hyb : y ∈ cellBoundary M c := by
          apply (htd e (Finset.mem_of_mem_erase hd)).resolve_left (Finset.ne_of_mem_erase hd)
          exact (flag_geometry M Y hyf e hd hetop).2.1 (openSimplex_subset_hull _ hpy)
        have hyC : C ≠ y := fun h => hyb.2 (h ▸ cellCenter_mem_openCell M c)
        have heq : segmentPoint C y t = segmentPoint C y (0 : F) :=
          hpt.symm.trans ((show p = C from hpT).trans (segmentPoint_zero C y).symm)
        exact (ht.1.ne' (segmentPoint_injective hyC heq)).elim
      · exact hrebuild (he.trans (Finset.not_nonempty_iff_eq_empty.mp hy).symm)

private theorem exists_open_flag (M : SectionModel R) (c : Cell R)
    {p : Fin (n + 1) → F} (hp : p ∈ openCell M c) :
    ∃ T : Finset (Cell R), IsCellFlag M T ∧ c ∈ T ∧
      (∀ d ∈ T, d = c ∨ closedCell M d ⊆ cellBoundary M c) ∧
      p ∈ openSimplex (T.image (cellCenter M)) := by
  induction h : cellLevel c using Nat.strong_induction_on generalizing c p with
  | h k ih =>
    let C := cellCenter M c
    by_cases hpc : p = C
    · refine ⟨{c}, ?_, by simp, ?_, ?_⟩
      · intro a ha b hb
        exact Or.inl ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
      · exact fun d hd => Or.inl (Finset.mem_singleton.mp hd)
      · rw [Finset.image_singleton, openSimplex_singleton]
        exact hpc
    · obtain ⟨_, hr, hu⟩ := cell_rays M c
      obtain ⟨⟨y, t⟩, ⟨hy, ht, hpt⟩, _⟩ :=
        hu p (openCell_subset_closedCell M c hp) hpc
      have ht' : t < 1 := lt_of_le_of_ne ht.2 (fun he => by
        apply hy.2
        rw [he, segmentPoint_one] at hpt
        exact hpt ▸ hp)
      obtain ⟨d, hlt, hdc, hyd⟩ := cell_boundary_decomposition M c hy
      obtain ⟨T, hf, hT, htop, hpy⟩ := ih (cellLevel d) (h ▸ hlt) d hyd rfl
      have hbound : ∀ e ∈ T, closedCell M e ⊆ cellBoundary M c := by
        intro e he
        rcases htop e he with rfl | he'
        · exact hdc
        · exact he'.trans (Set.sdiff_subset.trans hdc)
      have hnot : c ∉ T := fun hc => (hbound c hc
        (openCell_subset_closedCell M c (cellCenter_mem_openCell M c))).2
          (cellCenter_mem_openCell M c)
      refine ⟨insert c T, ?_, Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with hea | ha <;> rcases Finset.mem_insert.mp hb with heb | hb
        · exact Or.inl (hea.trans heb.symm)
        · exact Or.inr (Or.inr (hea.symm ▸ hbound _ hb))
        · exact Or.inr (Or.inl (heb.symm ▸ hbound _ ha))
        · exact hf _ ha _ hb
      · intro e he
        exact (Finset.mem_insert.mp he).imp_right (hbound e)
      · rw [Finset.image_insert]
        have hn : C ∉ T.image (cellCenter M) := by
          rintro hh
          obtain ⟨e, he, hec⟩ := Finset.mem_image.mp hh
          exact hnot ((cellCenter_injective M hec) ▸ he)
        exact (openSimplex_insert hn ((show T.Nonempty from ⟨d, hT⟩).image _)).mpr
          ⟨y, hpy, t, ⟨ht.1, ht'⟩, hpt⟩

private theorem rational_barycenter (hK : K.HasRationalVertices) (s : Face K) :
    rationalPoint (barycenter s) := by
  classical
  intro j
  have hv : ∀ v : s.val, ∃ q : ℚ, (q : F) = v.val j := by
    intro v
    exact hK _ ((K.toSimplicialComplex.vertices_eq).symm ▸
      Set.mem_iUnion₂.mpr ⟨s.val, s.property, v.property⟩) j
  choose a ha using hv
  refine ⟨((s.val.card : ℚ)⁻¹) * (∑ v : s.val, a v), ?_⟩
  rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum]
  simp only [ha, barycenter, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [Finset.univ_eq_attach, Finset.sum_attach s.val (fun v => v j)]

private theorem rational_cellCenter (hK : K.HasRationalVertices) (M : SectionModel R)
    (c : Cell R) : rationalPoint (cellCenter M c) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · refine ⟨((c.lower.val : ℚ) + c.upper.val) / 2, ?_⟩
    rw [cellCenter_last, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_natCast,
      Rat.cast_ofNat]
  · simpa only [cellCenter, Fin.snoc_castSucc] using rational_barycenter hK c.face _

private theorem finite_cells (R : FaceRanks K) : Finite (Cell R) := by
  classical
  haveI : Finite (Face K) := K.finite_faces
  exact Finite.of_injective
    (fun c : Cell R => (⟨c.face, c.lower, c.upper⟩ : Σ s : Face K,
      Fin (R.count s) × Fin (R.count s)))
    (by
      rintro ⟨s, l, u, h⟩ ⟨s', l', u', h'⟩ eq
      have hs := congrArg Sigma.fst eq
      change s = s' at hs
      subst s'
      have he := Sigma.mk.inj_iff.mp eq
      have hpair : (l, u) = (l', u') := eq_of_heq he.2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rfl)

private def flagFaces (M : SectionModel R) : Set (Finset (Fin (n + 1) → F)) :=
  {s | ∃ T : Finset (Cell R), T.Nonempty ∧ IsCellFlag M T ∧ s = T.image (cellCenter M)}

private theorem flagFaces_downward (M : SectionModel R) {s t : Finset (Fin (n + 1) → F)}
    (hs : s ∈ flagFaces M) (ht : t ⊆ s) (hne : t.Nonempty) : t ∈ flagFaces M := by
  obtain ⟨T, _, hf, rfl⟩ := hs
  obtain ⟨U, hUT, hU⟩ := Finset.subset_image_iff.mp ht
  have hu : U.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.image_empty] at hU
    exact Finset.not_nonempty_empty (hU.symm ▸ hne)
  exact ⟨U, hu, flag_mono M hUT hf, hU.symm⟩

private theorem flagFaces_inter (M : SectionModel R) {s t : Finset (Fin (n + 1) → F)}
    (hs : s ∈ flagFaces M) (ht : t ∈ flagFaces M) :
    convexHull F ↑s ∩ convexHull F ↑t ⊆
      convexHull F ((s : Set (Fin (n + 1) → F)) ∩ (t : Set (Fin (n + 1) → F))) := by
  intro p hp
  obtain ⟨a, ha, has, hpa⟩ := exists_hull_support hp.1
  obtain ⟨b, hb, hbt, hpb⟩ := exists_hull_support hp.2
  obtain ⟨T, hT, hf, he⟩ := flagFaces_downward M hs has ha
  obtain ⟨U, hU, hg, he'⟩ := flagFaces_downward M ht hbt hb
  have hTU := flag_open_unique M T U hT hU hf hg (he ▸ hpa) (he' ▸ hpb)
  have hab : a = b := he.trans (hTU ▸ he'.symm)
  exact convexHull_mono (Set.subset_inter (by exact has) (by exact hab.symm ▸ hbt))
    (openSimplex_subset_hull a hpa)

theorem stack_triangulation : stackTriangulationStatement.{u} := by
  classical
  intro F _ _ _ n K R M hK
  have hfinite : Finite (Cell R) := finite_cells R
  let G : Geometry.SimplicialComplex F (Fin (n + 1) → F) :=
    { faces := flagFaces M
      isRelLowerSet_faces := by
        intro s hs
        exact ⟨by obtain ⟨T, hT, _, rfl⟩ := hs; exact hT.image _,
          fun _ hts ht => flagFaces_downward M hs hts ht⟩
      indep := fun hs => by
        obtain ⟨T, hT, hf, rfl⟩ := hs
        obtain ⟨c, hc, htop⟩ := exists_flag_top M hT hf
        exact (flag_geometry M T hf c hc htop).1
      inter_subset_convexHull := fun hs ht => flagFaces_inter M hs ht }
  let L : FiniteSimplicialComplex F (n + 1) :=
    { toSimplicialComplex := G
      finite_faces := (Set.finite_range (fun T : Finset (Cell R) => T.image (cellCenter M))).subset
        (by rintro _ ⟨T, _, _, rfl⟩; exact ⟨T, rfl⟩) }
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro v hv
    change {v} ∈ flagFaces M at hv
    obtain ⟨T, hT, _, he⟩ := hv
    obtain ⟨c, hc⟩ := hT
    have hv' : cellCenter M c = v := by
      have hm : cellCenter M c ∈ ({v} : Finset (Fin (n + 1) → F)) :=
        he.symm ▸ Finset.mem_image_of_mem (cellCenter M) hc
      exact Finset.mem_singleton.mp hm
    exact hv' ▸ rational_cellCenter hK M c
  · ext p
    change p ∈ G.space ↔ _
    rw [Geometry.SimplicialComplex.mem_space_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, hp⟩
      obtain ⟨T, hT, hf, rfl⟩ := hs
      obtain ⟨c, hc, htop⟩ := exists_flag_top M hT hf
      exact ⟨c, (flag_geometry M T hf c hc htop).2.1 hp⟩
    · rintro ⟨c, hp⟩
      have hpo : ∃ d, p ∈ openCell M d := by
        by_cases h : p ∈ openCell M c
        · exact ⟨c, h⟩
        · obtain ⟨d, _, _, hd⟩ := cell_boundary_decomposition M c ⟨hp, h⟩
          exact ⟨d, hd⟩
      obtain ⟨d, hd⟩ := hpo
      obtain ⟨T, hf, hT, _, hTp⟩ := exists_open_flag M d hd
      exact ⟨_, ⟨T, ⟨d, hT⟩, hf, rfl⟩, openSimplex_subset_hull _ hTp⟩
  · intro c
    let S := {s ∈ L.faces | openSimplex s ⊆ openCell M c}
    refine ⟨S, fun _ h => h.1, ?_⟩
    ext p
    change p ∈ ⋃ s ∈ S, openSimplex s ↔ p ∈ openCell M c
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨s, hs, hp⟩
      exact hs.2 hp
    · intro hp
      obtain ⟨T, hf, hc, ht, hTp⟩ := exists_open_flag M c hp
      exact ⟨_, ⟨⟨T, ⟨c, hc⟩, hf, rfl⟩, (flag_geometry M T hf c hc ht).2.2⟩, hTp⟩
  · intro s
    constructor
    · rintro ⟨T, hT, hf, rfl⟩
      exact ⟨T, hT, hf, Finset.coe_image⟩
    · rintro ⟨T, hT, hf, hs⟩
      exact ⟨T, hT, hf, Finset.coe_injective (hs.trans Finset.coe_image.symm)⟩

end Flags
/-! ## Barycentric subdivision and affine interpolation -/

private def flatEmbedding : (Fin n → F) →ₗ[F] (Fin (n + 1) → F) where
  toFun x := Fin.snoc x 0
  map_add' x y := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Pi.add_apply, Fin.snoc_last, add_zero]
    · simp only [Pi.add_apply, Fin.snoc_castSucc]
  map_smul' c x := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Pi.smul_apply, Fin.snoc_last, smul_zero]
    · simp only [Pi.smul_apply, Fin.snoc_castSucc, RingHom.id_apply]

@[simp] private theorem flatEmbedding_init (x : Fin n → F) :
    Fin.init (flatEmbedding x) = x := Fin.init_snoc _ _

@[simp] private theorem flatEmbedding_last (x : Fin n → F) :
    flatEmbedding x (Fin.last n) = 0 := by
  change @Fin.snoc n (fun _ => F) x 0 (Fin.last n) = 0
  exact @Fin.snoc_last n (fun _ => F) 0 x

private abbrev flatRanks (K : FiniteSimplicialComplex F n) : FaceRanks K where
  count _ := 1
  restrict _ i := i
  monotone _ := monotone_id
  restrict_id _ _ := rfl
  restrict_comp _ _ _ := rfl

private def flatModel (K : FiniteSimplicialComplex F n) (hK : K.HasRationalVertices) : SectionModel (flatRanks K) where
  height _ _ _ := 0
  at_center _ _ := by simp
  agrees _ _ _ _ := rfl
  strict_order s _ _ := by
    change StrictMono (fun _ : Fin 1 => (0 : F))
    intro i j hij
    exact (hij.ne (Subsingleton.elim i j)).elim
  weak_order _ _ _ := monotone_const
  along_ray _ _ _ _ _ _ := by simp [segmentPoint]
  continuous := by
    letI : TopologicalSpace F := Preorder.topology F
    intro _ _
    exact continuousOn_const
  on_flag _ _ T _ _ := by
    change flatEmbedding '' convexHull F (barycenter '' (T : Set (Face K))) =
      convexHull F ((flatEmbedding ∘ barycenter) '' (T : Set (Face K)))
    rw [LinearMap.image_convexHull, Set.image_image]
    rfl
  rational_data {t _} _ _ := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact ⟨0, by simp⟩
    · rw [Fin.snoc_castSucc]
      exact rational_barycenter hK t _


private def augmentedWeights {ι : Type*} [Fintype ι] (p : ι → Fin n → F) :
    (ι → F) →ₗ[F] (Fin (n + 1) → F) where
  toFun w := Fin.snoc (∑ i, w i • p i) (∑ i, w i)
  map_add' x y := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Fin.snoc_last, Pi.add_apply, Finset.sum_add_distrib]
    · simp [Fin.snoc_castSucc, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Fin.snoc_last, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    · simp [Fin.snoc_castSucc, Pi.smul_apply, mul_smul, Finset.mul_sum]

private theorem exists_coord_map {ι : Type*} [Fintype ι] {p : ι → Fin n → F}
    (hi : AffineIndependent F p) :
    ∃ g : (Fin (n + 1) → F) →ₗ[F] (ι → F),
      ∀ w : ι → F, g (Fin.snoc (∑ i, w i • p i) (∑ i, w i)) = w := by
  have hinj : Function.Injective (augmentedWeights p) := by
    intro v w h
    have hsum := congrArg (fun x : Fin (n + 1) → F => x (Fin.last n)) h
    have hp := congrArg (fun x : Fin (n + 1) → F => Fin.init x) h
    simp only [augmentedWeights, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last] at hsum
    simp only [augmentedWeights, LinearMap.coe_mk, AddHom.coe_mk, Fin.init_snoc] at hp
    exact funext (fun i => hi.eq_of_sum_eq_sum hsum hp i (Finset.mem_univ _))
  obtain ⟨g, hg⟩ := (augmentedWeights p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨g, fun w => LinearMap.congr_fun hg w⟩

private theorem chart_interpolation (s : Finset (Fin n → F))
    (hs : AffineIndepOn F id (s : Set (Fin n → F))) (labels : (Fin n → F) → F) :
    letI : TopologicalSpace F := Preorder.topology F
    IsClosed (convexHull F (s : Set (Fin n → F))) ∧
      ∃ g : (Fin n → F) → F, Continuous g ∧
        ∀ (w : (Fin n → F) → F), (∑ v ∈ s, w v) = 1 →
          g (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * labels v := by
  classical
  letI : TopologicalSpace F := Preorder.topology F
  letI : OrderTopology F := ⟨rfl⟩
  obtain ⟨g, hg⟩ := exists_coord_map (ι := ↥s) (p := fun j => (j : Fin n → F)) hs
  let coord (x : Fin n → F) := g (Fin.snoc x 1)
  have hcoord : Continuous coord := by
    apply g.continuous_on_pi.comp
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact continuous_const
    · simp only [Fin.snoc_castSucc]
      exact continuous_apply i
  have hweight (w : (Fin n → F) → F) (hw : (∑ v ∈ s, w v) = 1) :
      coord (∑ v ∈ s, w v • v) = fun j : ↥s => w j := by
    have h := hg (fun j : ↥s => w j)
    have h₁ : (∑ j : ↥s, w j) = 1 := by
      rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach s (fun j => w j)).trans hw
    have h₂ : (∑ j : ↥s, w j • (j : Fin n → F)) = ∑ v ∈ s, w v • v := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach s (fun j => w j • j)
    rw [h₁, h₂] at h
    exact h
  let C := {x : Fin n → F | (∀ j : ↥s, 0 ≤ coord x j) ∧ (∑ j : ↥s, coord x j) = 1 ∧
    (∑ j : ↥s, coord x j • (j : Fin n → F)) = x}
  have he : convexHull F (s : Set (Fin n → F)) = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, hs, rfl⟩ := Finset.mem_convexHull'.1 hx
      change _ ∧ _ ∧ _
      rw [hweight w hs]
      simp only [Finset.univ_eq_attach, Finset.sum_attach s (fun j => w j),
        Finset.sum_attach s (fun j => w j • j), hs, and_true]
      exact fun j => hw j j.property
    · rintro ⟨h1, h2, h3⟩
      exact mem_convexHull_of_exists_fintype (coord x) (fun j : ↥s => (j : Fin n → F))
        h1 h2 (fun j => j.property) h3
  constructor
  · rw [he]
    have hC : C = ((⋂ j : ↥s, {x | 0 ≤ coord x j}) ∩
      ({x | (∑ j : ↥s, coord x j) = 1} ∩
       {x | (∑ j : ↥s, coord x j • (j : Fin n → F)) = x})) := by
      ext x
      simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hC]
    · refine (isClosed_iInter fun j => isClosed_le continuous_const ((continuous_apply j).comp hcoord)).inter ?_
      exact (isClosed_eq (continuous_finsetSum _ (fun j _ => (continuous_apply j).comp hcoord))
        continuous_const).inter (isClosed_eq (continuous_finsetSum _ (fun j _ =>
        ((continuous_apply j).comp hcoord).smul continuous_const)) continuous_id)
  · refine ⟨fun x => ∑ j : ↥s, coord x j * labels j,
      continuous_finsetSum _ (fun j _ => ((continuous_apply j).comp hcoord).mul continuous_const),
      fun w hw => ?_⟩
    change (∑ j : ↥s, coord (∑ v ∈ s, w v • v) j * labels j) = _
    rw [hweight w hw, Finset.univ_eq_attach]
    exact Finset.sum_attach s (fun j => w j * labels j)

private theorem chart_apply_of_subface {s t : Finset (Fin n → F)}
    (hst : t ⊆ s) {g labels : (Fin n → F) → F}
    (hg : ∀ (w : (Fin n → F) → F), (∑ v ∈ s, w v) = 1 →
          g (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * labels v)
    (w : (Fin n → F) → F) (hw : (∑ v ∈ t, w v) = 1) :
    g (∑ v ∈ t, w v • v) = ∑ v ∈ t, w v * labels v := by
  classical
  let u := fun v => if v ∈ t then w v else 0
  have hzero : ∀ v ∉ t, u v = 0 := fun v hv => ite_eq_right hv
  have hsame : ∀ v ∈ t, u v = w v := fun v hv => ite_eq_left hv
  have h1 : (∑ v ∈ s, u v) = 1 := by
    rw [← Finset.sum_subset hst (fun v _ hv => hzero v hv),
      Finset.sum_congr rfl hsame]
    exact hw
  have h2 : (∑ v ∈ s, u v • v) = ∑ v ∈ t, w v • v := by
    rw [← Finset.sum_subset hst (fun v _ hv => by rw [hzero v hv, zero_smul])]
    exact Finset.sum_congr rfl (fun v hv => by rw [hsame v hv])
  have h3 : (∑ v ∈ s, u v * labels v) = ∑ v ∈ t, w v * labels v := by
    rw [← Finset.sum_subset hst (fun v _ hv => by rw [hzero v hv, zero_mul])]
    exact Finset.sum_congr rfl (fun v hv => by rw [hsame v hv])
  simpa only [h2, h3] using hg u h1

private theorem exists_interpolant (L : FiniteSimplicialComplex F n)
    (labels : (Fin n → F) → F) :
    letI : TopologicalSpace F := Preorder.topology F
    ∃ f : (Fin n → F) → F, ContinuousOn f L.realization ∧
      ∀ s ∈ L.faces, ∀ (w : (Fin n → F) → F), (∀ v ∈ s, 0 ≤ w v) →
        (∑ v ∈ s, w v) = 1 → f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * labels v := by
  classical
  letI : TopologicalSpace F := Preorder.topology F
  let A := fun s : Face L => closedBase s
  have hclosed (s : Face L) : IsClosed (A s) :=
    (chart_interpolation s.val (L.toSimplicialComplex.indep s.property) labels).1
  have hchart (s : Face L) := (chart_interpolation s.val
    (L.toSimplicialComplex.indep s.property) labels).2
  choose g hgc hgw using hchart
  have hagree (s t : Face L) (x : Fin n → F) (hs : x ∈ A s) (ht : x ∈ A t) :
      g s x = g t x := by
    have hh := L.toSimplicialComplex.inter_subset_convexHull s.property t.property ⟨hs, ht⟩
    rw [← Finset.coe_inter] at hh
    obtain ⟨w, _, hw, hx⟩ := Finset.mem_convexHull'.1 hh
    rw [← hx]
    exact (chart_apply_of_subface Finset.inter_subset_left (hgw s) w hw).trans
      (chart_apply_of_subface Finset.inter_subset_right (hgw t) w hw).symm
  let f := fun x => if hx : ∃ s : Face L, x ∈ A s then g hx.choose x else 0
  have hf (s : Face L) (x : Fin n → F) (hx : x ∈ A s) : f x = g s x := by
    have he : ∃ t : Face L, x ∈ A t := ⟨s, hx⟩
    dsimp only [f]
    rw [dite_eq_left he]
    exact hagree he.choose s x he.choose_spec hx
  refine ⟨f, ?_, ?_⟩
  · have he : L.realization = ⋃ s : Face L, A s := by
      ext x
      change x ∈ L.toSimplicialComplex.space ↔ _
      rw [Geometry.SimplicialComplex.mem_space_iff, Set.mem_iUnion]
      exact ⟨fun ⟨s, hs, hx⟩ => ⟨⟨s, hs⟩, hx⟩, fun ⟨s, hx⟩ => ⟨s.val, s.property, hx⟩⟩
    rw [he]
    haveI : Finite (Face L) := L.finite_faces
    exact (locallyFinite_of_finite A).continuousOn_iUnion hclosed
      (fun s => (hgc s).continuousOn.congr (hf s))
  · intro s hs w hwn hw
    let t : Face L := ⟨s, hs⟩
    exact (hf t _ (Finset.mem_convexHull'.2 ⟨w, hwn, hw, rfl⟩)).trans
      (hgw t w hw)

private def flatCell (s : Face K) : Cell (flatRanks K) :=
  graphCell (flatRanks K) s (0 : Fin 1)

@[simp] private theorem flatCell_face (s : Face K) : (flatCell s).face = s := rfl

private theorem flatCell_face_eq (c : Cell (flatRanks K)) : flatCell c.face = c := by
  rcases c with ⟨s, l, u, h⟩
  have hl : l = (0 : Fin 1) := Subsingleton.elim _ _
  have hu : u = (0 : Fin 1) := Subsingleton.elim _ _
  subst l u
  rfl

private theorem flatModel_closed (hK : K.HasRationalVertices) (s : Face K) :
    closedCell (flatModel K hK) (flatCell s) = flatEmbedding '' closedBase s := by
  ext p
  constructor
  · rintro ⟨hx, hlo, hhi⟩
    refine ⟨Fin.init p, hx, ?_⟩
    have he : p (Fin.last n) = 0 := le_antisymm hhi hlo
    change @Fin.snoc n (fun _ => F) (Fin.init p) 0 = p
    rw [← he, Fin.snoc_init_self]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa using hx, by simp [flatModel], by simp [flatModel]⟩

private theorem flatModel_open (hK : K.HasRationalVertices) (s : Face K) :
    openCell (flatModel K hK) (flatCell s) = flatEmbedding '' openBase s := by
  classical
  ext p
  constructor
  · rintro ⟨hx, hz⟩
    refine ⟨Fin.init p, hx, ?_⟩
    have he : p (Fin.last n) = 0 := hz
    change @Fin.snoc n (fun _ => F) (Fin.init p) 0 = p
    rw [← he, Fin.snoc_init_self]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simpa using hx, ?_⟩
    rw [ite_eq_left (show (flatCell s).lower = (flatCell s).upper from rfl)]
    exact flatEmbedding_last x

private theorem flatModel_center (hK : K.HasRationalVertices) (s : Face K) :
    cellCenter (flatModel K hK) (flatCell s) = flatEmbedding (barycenter s) := by
  have h : ((0 : Fin 1).val : F) = 0 := by simp
  change @Fin.snoc n (fun _ => F) (barycenter s)
    ((((0 : Fin 1).val : F) + ((0 : Fin 1).val : F)) / 2) =
    @Fin.snoc n (fun _ => F) (barycenter s) 0
  rw [h, add_zero, zero_div]

private theorem faceLE_of_flat_closed_subset (hK : K.HasRationalVertices) {s t : Face K}
    (h : closedCell (flatModel K hK) (flatCell s) ⊆ closedCell (flatModel K hK) (flatCell t)) :
    FaceLE s t := by
  rw [flatModel_closed, flatModel_closed] at h
  have hx := h ⟨_, openBase_subset_closedBase s (barycenter_mem_openBase s), rfl⟩
  obtain ⟨y, hy, hyx⟩ := hx
  have he : y = barycenter s := by simpa only [flatEmbedding_init] using congrArg Fin.init hyx
  exact closedBase_openBase_faceLE (barycenter_mem_openBase s) (he ▸ hy)

private theorem flatCell_boundary_of_faceLE (hK : K.HasRationalVertices) {s t : Face K}
    (h : FaceLE s t) (hne : s ≠ t) :
    closedCell (flatModel K hK) (flatCell s) ⊆ cellBoundary (flatModel K hK) (flatCell t) := by
  rw [cellBoundary, flatModel_closed, flatModel_closed, flatModel_open]
  rintro p ⟨x, hx, rfl⟩
  refine ⟨⟨x, closedBase_mono h hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, he⟩
  have hyx : y = x := by simpa only [flatEmbedding_init] using congrArg Fin.init he
  exact proper_closed_subface_excludes_openBase h hne hx (hyx ▸ hy)

private def IsBaseFlag (T : Finset (Face K)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, FaceLE a b ∨ FaceLE b a

private def baseVertex (s : Face K) : Fin (n + 1) → F := flatEmbedding (barycenter s)

private theorem baseVertex_injective : Function.Injective (baseVertex (K := K)) := by
  intro s t he
  have h : barycenter s = barycenter t := by
    simpa only [baseVertex, flatEmbedding_init] using congrArg Fin.init he
  have hst := closedBase_openBase_faceLE (barycenter_mem_openBase s)
    (h.symm ▸ openBase_subset_closedBase t (barycenter_mem_openBase t))
  have hts := closedBase_openBase_faceLE (barycenter_mem_openBase t)
    (h ▸ openBase_subset_closedBase s (barycenter_mem_openBase s))
  exact Subtype.ext (Finset.Subset.antisymm hst hts)

private theorem flatCell_face_injective :
    Function.Injective (Cell.face : Cell (flatRanks K) → Face K) := by
  intro c d h
  rw [← flatCell_face_eq c, ← flatCell_face_eq d, h]

private theorem flat_flag_faces (hK : K.HasRationalVertices)
    {L : FiniteSimplicialComplex F (n + 1)}
    (hL : ∀ s, s ∈ L.faces ↔ ∃ T : Finset (Cell (flatRanks K)), T.Nonempty ∧
      IsCellFlag (flatModel K hK) T ∧
      (s : Set (Fin (n + 1) → F)) = cellCenter (flatModel K hK) '' (T : Set (Cell (flatRanks K))))
    [DecidableEq (Fin (n + 1) → F)]
    (T : Finset (Face K)) (hT : T.Nonempty) (hf : IsBaseFlag T) :
    T.image baseVertex ∈ L.faces := by
  classical
  refine (hL _).mpr ⟨T.image flatCell, hT.image _, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    by_cases he : s = t
    · exact Or.inl (congrArg flatCell he)
    · exact Or.inr ((hf s hs t ht).imp (fun h => flatCell_boundary_of_faceLE hK h he)
        (fun h => flatCell_boundary_of_faceLE hK h (Ne.symm he)))
  · rw [Finset.coe_image, Finset.coe_image, Set.image_image]
    exact Set.image_congr (fun t _ => (flatModel_center hK t).symm)

private theorem exists_base_flag_weights (hK : K.HasRationalVertices) (s : Face K)
    {x : Fin n → F} (hx : x ∈ openBase s) :
    ∃ T : Finset (Face K), IsBaseFlag T ∧ s ∈ T ∧ (∀ t ∈ T, FaceLE t s) ∧
      ∃ w : Face K → F, (∀ t ∈ T, 0 < w t) ∧ (∑ t ∈ T, w t) = 1 ∧
        (∑ t ∈ T, w t • barycenter t) = x := by
  classical
  let M := flatModel K hK
  have hflat : flatEmbedding x ∈ openCell M (flatCell s) :=
    (flatModel_open hK s).symm ▸ ⟨x, hx, rfl⟩
  obtain ⟨U, hf, hs, htop, hmem⟩ := exists_open_flag M (flatCell s) hflat
  refine ⟨U.image Cell.face, ?_, Finset.mem_image_of_mem _ hs, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
    rcases hf c hc d hd with rfl | h | h
    · exact Or.inl (fun _ hv => hv)
    · rw [← flatCell_face_eq c, ← flatCell_face_eq d] at h
      exact Or.inl (faceLE_of_flat_closed_subset hK (h.trans Set.sdiff_subset))
    · rw [← flatCell_face_eq c, ← flatCell_face_eq d] at h
      exact Or.inr (faceLE_of_flat_closed_subset hK (h.trans Set.sdiff_subset))
  · intro t ht
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    rcases htop c hc with rfl | h
    · exact fun _ hv => hv
    · rw [← flatCell_face_eq c] at h
      exact faceLE_of_flat_closed_subset hK (h.trans Set.sdiff_subset)
  · obtain ⟨w, hw, hsum, hp⟩ := hmem
    have he (c : Cell (flatRanks K)) : cellCenter M c = baseVertex c.face :=
      (congrArg (cellCenter M) (flatCell_face_eq c).symm).trans (flatModel_center hK c.face)
    refine ⟨fun t => w (baseVertex t), ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
      change 0 < w (baseVertex c.face)
      rw [← he]
      exact hw _ (Finset.mem_image_of_mem _ hc)
    · rw [Finset.sum_image flatCell_face_injective.injOn]
      simp_rw [← he]
      rwa [Finset.sum_image (cellCenter_injective M).injOn] at hsum
    · apply (show Function.Injective (flatEmbedding (n := n) (F := F)) from by
        intro p q h
        simpa only [flatEmbedding_init] using congrArg Fin.init h)
      rw [map_sum, Finset.sum_image flatCell_face_injective.injOn]
      simp only [map_smul, ← show ∀ t : Face K, baseVertex t = flatEmbedding (barycenter t) from fun _ => rfl, ← he]
      rwa [Finset.sum_image (cellCenter_injective M).injOn] at hp

private def valueAtImage {A B : Type*} (p : A → B) (f : A → F) (b : B) : F := by
  classical
  exact if h : ∃ a, p a = b then f h.choose else 0

private theorem valueAtImage_apply {A B : Type*} {p : A → B} (hp : Function.Injective p)
    (f : A → F) (a : A) : valueAtImage p f (p a) = f a := by
  classical
  let h : ∃ a', p a' = p a := ⟨a, rfl⟩
  rw [valueAtImage, dite_eq_left h, hp h.choose_spec]

private def rankValue (R : FaceRanks K) (s : Face K) (i : Fin (R.count s)) (t : Face K) : F := by
  classical
  exact if h : FaceLE t s then (R.restrict h i).val else 0

private theorem rankValue_of_le (h : FaceLE t s) (i : Fin (R.count s)) :
    rankValue R s i t = (R.restrict h i).val := by
  classical
  rw [rankValue, dite_eq_left h]

private theorem rankValue_self (s : Face K) (i : Fin (R.count s)) :
    rankValue R s i s = i.val := by
  rw [rankValue_of_le (show FaceLE s s from fun _ h => h), R.restrict_id]

private def HeightData (R : FaceRanks K)
    (H : (s : Face K) → Fin (R.count s) → (Fin n → F) → F) : Prop :=
  ∀ s i (T : Finset (Face K)), IsBaseFlag T → (∀ t ∈ T, FaceLE t s) →
    ∀ w : Face K → F, (∀ t ∈ T, 0 ≤ w t) → (∑ t ∈ T, w t) = 1 →
    H s i (∑ t ∈ T, w t • barycenter t) = ∑ t ∈ T, w t * rankValue R s i t

private theorem exists_heightData (hK : K.HasRationalVertices) (R : FaceRanks K) :
    letI : TopologicalSpace F := Preorder.topology F
    ∃ H : (s : Face K) → Fin (R.count s) → (Fin n → F) → F, HeightData R H ∧
      ∀ s i, ContinuousOn (H s i) (closedBase s) := by
  classical
  letI : TopologicalSpace F := Preorder.topology F
  letI : OrderTopology F := ⟨rfl⟩
  let M := flatModel K hK
  obtain ⟨L, _, hL, _, hfaces⟩ := stack_triangulation M hK
  let labels (s : Face K) (i : Fin (R.count s)) := valueAtImage baseVertex (rankValue R s i)
  have hglue (s : Face K) (i : Fin (R.count s)) := exists_interpolant L (labels s i)
  choose g hgc hgw using hglue
  let H s i x := g s i (flatEmbedding x)
  refine ⟨H, ?_, ?_⟩
  · intro s i T hf ht w hw hsum
    have hT : T.Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.mp h] at hsum
    let W := valueAtImage baseVertex w
    have hs : T.image baseVertex ∈ L.faces := flat_flag_faces hK hfaces T hT hf
    have hn : ∀ x ∈ T.image baseVertex, 0 ≤ W x := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      change 0 ≤ valueAtImage baseVertex w (baseVertex t)
      rw [valueAtImage_apply baseVertex_injective]
      exact hw t ht
    have h1 : ∑ x ∈ T.image baseVertex, W x = 1 := by
      rw [Finset.sum_image baseVertex_injective.injOn]
      simpa only [W, valueAtImage_apply baseVertex_injective] using hsum
    have he := hgw s i _ hs W hn h1
    simp only [Finset.sum_image baseVertex_injective.injOn, W, labels,
      valueAtImage_apply baseVertex_injective] at he
    change g s i (flatEmbedding (∑ t ∈ T, w t • barycenter t)) = _
    rw [map_sum]
    simpa only [baseVertex, map_smul] using he
  · intro s i
    have he : Continuous (flatEmbedding (F := F) (n := n)) := flatEmbedding.continuous_on_pi
    refine (hgc s i).comp he.continuousOn ?_
    intro x hx
    change flatEmbedding x ∈ Specs.JointGeometry.GEO13_Complexes.FiniteSimplicialComplex.realization L
    rw [hL, Set.mem_iUnion]
    exact ⟨flatCell s, (flatModel_closed hK s).symm ▸ ⟨x, hx, rfl⟩⟩

private theorem height_at_center {H} (hH : HeightData R H) (s : Face K)
    (i : Fin (R.count s)) : H s i (barycenter s) = i.val := by
  classical
  have hf : IsBaseFlag ({s} : Finset (Face K)) := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact Or.inl (fun _ hv => hv)
  have hle : ∀ t ∈ ({s} : Finset (Face K)), FaceLE t s :=
    fun t ht => (Finset.mem_singleton.mp ht).symm ▸ (fun _ hv => hv)
  simpa [rankValue_self] using hH s i {s} hf hle (fun _ => 1) (fun _ _ => zero_le_one) (by simp)

private theorem height_agrees (hK : K.HasRationalVertices) {H} (hH : HeightData R H)
    {t s : Face K} (hts : FaceLE t s) (i : Fin (R.count s)) (x : Fin n → F)
    (hx : x ∈ closedBase t) : H s i x = H t (R.restrict hts i) x := by
  obtain ⟨a, hat, ha⟩ := exists_openBase_subface hx
  obtain ⟨T, hf, _, hTa, w, hw, hw1, hp⟩ := exists_base_flag_weights hK a ha
  have hTt : ∀ b ∈ T, FaceLE b t := fun b hb _ hv => hat (hTa b hb hv)
  have hTs : ∀ b ∈ T, FaceLE b s := fun b hb _ hv => hts (hTt b hb hv)
  have hnon : ∀ b ∈ T, 0 ≤ w b := fun b hb => (hw b hb).le
  rw [← hp, hH s i T hf hTs w hnon hw1, hH t (R.restrict hts i) T hf hTt w hnon hw1]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [rankValue_of_le (hTs b hb), rankValue_of_le (hTt b hb), R.restrict_comp]

private theorem height_weak_order (hK : K.HasRationalVertices) {H} (hH : HeightData R H)
    (s : Face K) (x : Fin n → F) (hx : x ∈ closedBase s) : Monotone (fun i => H s i x) := by
  obtain ⟨a, has, ha⟩ := exists_openBase_subface hx
  obtain ⟨T, hf, _, hTa, w, hw, hw1, hp⟩ := exists_base_flag_weights hK a ha
  have hTs : ∀ b ∈ T, FaceLE b s := fun b hb _ hv => has (hTa b hb hv)
  have hnon : ∀ b ∈ T, 0 ≤ w b := fun b hb => (hw b hb).le
  intro i j hij
  change H s i x ≤ H s j x
  rw [← hp, hH s i T hf hTs w hnon hw1, hH s j T hf hTs w hnon hw1]
  refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (hnon b hb)
  rw [rankValue_of_le (hTs b hb), rankValue_of_le (hTs b hb)]
  exact Nat.cast_le.mpr (R.monotone (hTs b hb) hij)

private theorem height_strict_order (hK : K.HasRationalVertices) {H} (hH : HeightData R H)
    (s : Face K) (x : Fin n → F) (hx : x ∈ openBase s) : StrictMono (fun i => H s i x) := by
  obtain ⟨T, hf, hs, hTs, w, hw, hw1, hp⟩ := exists_base_flag_weights hK s hx
  have hnon : ∀ b ∈ T, 0 ≤ w b := fun b hb => (hw b hb).le
  intro i j hij
  change H s i x < H s j x
  rw [← hp, hH s i T hf hTs w hnon hw1, hH s j T hf hTs w hnon hw1]
  refine Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left ?_ (hnon b hb)) ⟨s, hs, ?_⟩
  · rw [rankValue_of_le (hTs b hb), rankValue_of_le (hTs b hb)]
    exact Nat.cast_le.mpr (R.monotone (hTs b hb) hij.le)
  · rw [rankValue_self, rankValue_self]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (hw s hs)

private theorem height_along_ray (hK : K.HasRationalVertices) {H} (hH : HeightData R H)
    (s : Face K) (i : Fin (R.count s)) (y : Fin n → F) (hy : y ∈ closedBase s \ openBase s)
    (r : F) (hr : r ∈ Icc (0 : F) 1) :
    H s i (segmentPoint (barycenter s) y r) = segmentPoint (i.val : F) (H s i y) r := by
  classical
  obtain ⟨t, hts, ht⟩ := exists_openBase_subface hy.1
  have hne : t ≠ s := fun he => hy.2 (he ▸ ht)
  obtain ⟨T, hf, _, hTt, w, hw, hw1, hp⟩ := exists_base_flag_weights hK t ht
  have hTs : ∀ a ∈ T, FaceLE a s := fun a ha _ hv => hts (hTt a ha hv)
  have hns : s ∉ T := fun hs => hne (Subtype.ext (Finset.Subset.antisymm hts (hTt s hs)))
  let U := insert s T
  have hUF : IsBaseFlag U := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with hea | ha <;> rcases Finset.mem_insert.mp hb with heb | hb
    · exact Or.inl (hea.symm ▸ heb.symm ▸ fun _ hv => hv)
    · exact Or.inr (hea.symm ▸ hTs b hb)
    · exact Or.inl (heb.symm ▸ hTs a ha)
    · exact hf a ha b hb
  have hUs : ∀ a ∈ U, FaceLE a s := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact fun _ hv => hv
    · exact hTs a h
  let v := fun a => if a = s then 1 - r else r * w a
  have hv0 : v s = 1 - r := ite_eq_left rfl
  have hvT : ∀ a ∈ T, v a = r * w a :=
    fun a ha => ite_eq_right (fun (e : a = s) => hns (e ▸ ha))
  have hv1 : ∑ a ∈ U, v a = 1 := by
    rw [Finset.sum_insert hns, hv0, Finset.sum_congr rfl hvT, ← Finset.mul_sum, hw1, mul_one,
      sub_add_cancel]
  have hnon : ∀ a ∈ U, 0 ≤ v a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · rw [hv0]
      exact sub_nonneg.mpr hr.2
    · rw [hvT a h]
      exact mul_nonneg hr.1 (hw a h).le
  have hvp : (∑ a ∈ U, v a • barycenter a) = segmentPoint (barycenter s) y r := by
    rw [Finset.sum_insert hns, hv0, segmentPoint]
    congr 1
    trans ∑ a ∈ T, r • (w a • barycenter a)
    · exact Finset.sum_congr rfl (fun a ha => by rw [hvT a ha, mul_smul])
    · rw [← Finset.smul_sum, hp]
  rw [← hvp, hH s i U hUF hUs v hnon hv1, Finset.sum_insert hns, hv0, rankValue_self,
    segmentPoint, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [← hp, hH s i T hf hTs w (fun a ha => (hw a ha).le) hw1, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a ha => by rw [hvT a ha, mul_assoc])

private theorem mem_hull_of_finset_image {A : Type*} {V : Type*} [AddCommGroup V] [Module F V]
    (T : Finset A) {v : A → V} (hv : Function.Injective v) {p : V} :
    p ∈ convexHull F (v '' (T : Set A)) ↔ ∃ w : A → F,
      (∀ a ∈ T, 0 ≤ w a) ∧ (∑ a ∈ T, w a) = 1 ∧ (∑ a ∈ T, w a • v a) = p := by
  classical
  rw [← Finset.coe_image]
  constructor
  · intro hp
    obtain ⟨w, h0, h1, h2⟩ := Finset.mem_convexHull'.1 hp
    rw [Finset.sum_image hv.injOn] at h1 h2
    exact ⟨w ∘ v, fun a ha => h0 _ (Finset.mem_image_of_mem _ ha), h1, h2⟩
  · rintro ⟨w, h0, h1, h2⟩
    refine Finset.mem_convexHull'.2 ⟨valueAtImage v w, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      rw [valueAtImage_apply hv]
      exact h0 _ hb
    · rw [Finset.sum_image hv.injOn]
      simpa only [valueAtImage_apply hv] using h1
    · rw [Finset.sum_image hv.injOn]
      simpa only [valueAtImage_apply hv] using h2

private theorem barycenter_injective : Function.Injective (barycenter (K := K)) :=
  fun _ _ h => baseVertex_injective (congrArg flatEmbedding h)

private theorem weighted_snoc {A : Type*} (T : Finset A) (v : A → Fin n → F)
    (z w : A → F) :
    (∑ a ∈ T, w a • (@Fin.snoc n (fun _ => F) (v a) (z a))) =
      @Fin.snoc n (fun _ => F) (∑ a ∈ T, w a • v a) (∑ a ∈ T, w a * z a) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Finset.sum_apply, Pi.smul_apply, Fin.snoc_last, smul_eq_mul]
  · simp only [Finset.sum_apply, Pi.smul_apply, Fin.snoc_castSucc]

private theorem height_on_flag {H} (hH : HeightData R H)
    (s : Face K) (i : Fin (R.count s)) (T : Finset (Face K))
    (hle : ∀ t ∈ T, FaceLE t s) (hflag : IsBaseFlag T) :
    (fun x => @Fin.snoc n (fun _ => F) x (H s i x)) ''
        convexHull F (barycenter '' (T : Set (Face K))) =
      convexHull F ((fun t => @Fin.snoc n (fun _ => F) (barycenter t) (H s i (barycenter t))) ''
        (T : Set (Face K))) := by
  classical
  let p (x : Fin n → F) := @Fin.snoc n (fun _ => F) x (H s i x)
  let v (t : Face K) := p (barycenter t)
  have hv : Function.Injective v := by
    intro a b h
    apply barycenter_injective
    simpa only [v, p, Fin.init_snoc] using congrArg Fin.init h
  have he (t : Face K) (ht : t ∈ T) :
      H s i (barycenter t) = rankValue R s i t := by
    have hle' : ∀ a ∈ ({t} : Finset (Face K)), FaceLE a s :=
      fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hle t ht
    have hflag' : IsBaseFlag ({t} : Finset (Face K)) := by
      intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact Or.inl (fun _ hv => hv)
    simpa using hH s i {t} hflag' hle' (fun _ => 1) (fun _ _ => zero_le_one) (by simp)
  have hc (w : Face K → F) (hw : ∀ t ∈ T, 0 ≤ w t) (hw1 : (∑ t ∈ T, w t) = 1) :
      (∑ t ∈ T, w t • v t) = p (∑ t ∈ T, w t • barycenter t) := by
    change (∑ t ∈ T, w t • @Fin.snoc n (fun _ => F) (barycenter t) (H s i (barycenter t))) = _
    rw [weighted_snoc]
    change @Fin.snoc n (fun _ => F) _ (∑ t ∈ T, w t * H s i (barycenter t)) =
      @Fin.snoc n (fun _ => F) _ (H s i (∑ t ∈ T, w t • barycenter t))
    rw [hH s i T hflag hle w hw hw1]
    apply congrArg (fun z => @Fin.snoc n (fun _ => F) (∑ t ∈ T, w t • barycenter t) z)
    exact Finset.sum_congr rfl (fun t ht => by rw [he t ht])
  change p '' convexHull F (barycenter '' (T : Set (Face K))) =
    convexHull F (v '' (T : Set (Face K)))
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hw1, rfl⟩ := (mem_hull_of_finset_image T barycenter_injective).mp hy
    exact (mem_hull_of_finset_image T hv).mpr ⟨w, hw, hw1, hc w hw hw1⟩
  · intro hx
    obtain ⟨w, hw, hw1, rfl⟩ := (mem_hull_of_finset_image T hv).mp hx
    exact ⟨_, (mem_hull_of_finset_image T barycenter_injective).mpr ⟨w, hw, hw1, rfl⟩,
      (hc w hw hw1).symm⟩

theorem buildSectionModel : buildSectionModelStatement.{u} := by
  intro F _ _ _ _ n K hK R
  obtain ⟨H, heval, hcont⟩ := exists_heightData hK R
  refine ⟨{
    height := H
    at_center := height_at_center heval
    agrees := height_agrees hK heval
    strict_order := height_strict_order hK heval
    weak_order := height_weak_order hK heval
    along_ray := height_along_ray hK heval
    continuous := hcont
    on_flag := height_on_flag heval
    rational_data := ?_ }⟩
  intro t s h i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · refine ⟨((R.restrict h i).val : ℚ), ?_⟩
    rw [Fin.snoc_last, Rat.cast_natCast, height_agrees hK heval h i _
      (openBase_subset_closedBase t (barycenter_mem_openBase t)), height_at_center heval]
  · rw [Fin.snoc_castSucc]
    exact rational_barycenter hK t _

/-- The endpoints of a band above an open base face coincide precisely when
the two endpoint ranks restrict to the same rank on that face. -/
theorem fiber_collapses_iff (M : SectionModel R) (c : Cell R) {t : Face K}
    (h : FaceLE t c.face) {x : Fin n → F} (hx : x ∈ openBase t) :
    M.height c.face c.lower x = M.height c.face c.upper x ↔
      R.restrict h c.lower = R.restrict h c.upper := by
  have hx' := openBase_subset_closedBase t hx
  rw [M.agrees h c.lower x hx', M.agrees h c.upper x hx']
  exact (M.strict_order t x hx).injective.eq_iff

theorem isClosed_closedCell (M : SectionModel R) (c : Cell R) :
    letI : TopologicalSpace F := Preorder.topology F
    IsClosed (closedCell M c) := by
  letI : TopologicalSpace F := Preorder.topology F
  letI : OrderTopology F := ⟨rfl⟩
  let D : Set (Fin (n + 1) → F) := Fin.init ⁻¹' closedBase c.face
  have hi : Continuous (fun p : Fin (n + 1) → F => Fin.init p) :=
    continuous_pi (fun j => continuous_apply j.castSucc)
  have hD : IsClosed D := ((chart_interpolation c.face.val
    (K.toSimplicialComplex.indep c.face.property) (fun _ => 0)).1).preimage hi
  have hz : ContinuousOn (fun p : Fin (n + 1) → F => p (Fin.last n)) D :=
    (continuous_apply (Fin.last n)).continuousOn
  have hheight (i : Fin (R.count c.face)) :
      ContinuousOn (fun p => M.height c.face i (Fin.init p)) D :=
    (M.continuous c.face i).comp hi.continuousOn (fun _ hx => hx)
  have he : closedCell M c =
      {p ∈ D | M.height c.face c.lower (Fin.init p) ≤ p (Fin.last n)} ∩
      {p ∈ D | p (Fin.last n) ≤ M.height c.face c.upper (Fin.init p)} := by
    ext p
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
  rw [he]
  exact (hD.isClosed_le (hheight _) hz).inter (hD.isClosed_le hz (hheight _))

/-- Every closed graph or band is the closure of its corresponding open model. -/
theorem closure_openCell (M : SectionModel R) (c : Cell R) :
    letI : TopologicalSpace F := Preorder.topology F
    closure (openCell M c) = closedCell M c := by
  letI : TopologicalSpace F := Preorder.topology F
  letI : OrderTopology F := ⟨rfl⟩
  apply le_antisymm (closure_minimal (openCell_subset_closedCell M c) (isClosed_closedCell M c))
  intro p hp
  by_cases ho : p ∈ openCell M c
  · exact subset_closure ho
  · let C := cellCenter M c
    let f : F → Fin (n + 1) → F := segmentPoint C p
    have hf : Continuous f := by
      unfold f segmentPoint
      fun_prop
    have hray := (cell_rays M c).2.1 p ⟨hp, ho⟩
    have himage : f '' Ico (0 : F) 1 ⊆ openCell M c := by
      rintro _ ⟨t, ht, rfl⟩
      by_contra hn
      have h := hray t ht.1
      exact ht.2.ne (h.2.mp ⟨h.1.mpr ⟨ht.1, ht.2.le⟩, hn⟩)
    apply closure_mono himage
    apply image_closure_subset_closure_image hf
    refine ⟨1, ?_, segmentPoint_one _ _⟩
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩

end

end JointGeometry.GEO13.PolyhedralStacks
