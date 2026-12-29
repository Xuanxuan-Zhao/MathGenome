import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineBlocks
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C05_BSPLINE_BASIS
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace JointExpansions.AN13.KnotData
open Set Filter Topology
variable (d : KnotData)

private lemma valid (i : Fin d.n) : validIndex d.knots d.p i.val := by
  unfold validIndex
  rw [knots_length]
  omega

private lemma leftMono : Monotone d.supportLeft := by
  intro i j h
  exact (clamped_knots d d.p le_rfl).mono (Fin.le_def.mp h) (by rw [knots_length]; omega)

private lemma rightMono : Monotone d.supportRight := by
  intro i j h
  exact (clamped_knots d d.p le_rfl).mono (by omega) (d.valid j)

private lemma width (i : Fin d.n) : d.supportLeft i < d.supportRight i := by
  have he := (clamped_knots d d.p le_rfl).mono
    (show i.val ≤ i.val+d.p+1 by omega) (d.valid i)
  apply he.lt_of_ne
  intro h
  apply (clampedBasis d).1.ne_zero i
  funext x
  exact (bspline_basic (clamped_knots d d.p le_rfl) (d.valid i)).2.1 _ (.inr (.inr h))

private lemma intervalBlock (c : Fin d.n → ℝ) (z : ℝ) (hz : z ∈ d.activeUnion c) :
    ∃ l r : Fin d.n, l ≤ r ∧ c l ≠ 0 ∧ c r ≠ 0 ∧
      connectedComponentIn (d.activeUnion c) z = Ioo (d.supportLeft l) (d.supportRight r) ∧
      ∀ i, c i ≠ 0 → ((d.openSupport i ∩ Ioo (d.supportLeft l) (d.supportRight r)).Nonempty ↔
        l ≤ i ∧ i ≤ r) := by
  classical
  let S := connectedComponentIn (d.activeUnion c) z
  let A := Finset.univ.filter fun i => c i ≠ 0 ∧ (d.openSupport i ∩ S).Nonempty
  have mem (i) : i ∈ A ↔ c i ≠ 0 ∧ (d.openSupport i ∩ S).Nonempty := by simp [A]
  have ne : A.Nonempty := by
    obtain ⟨i,h,e⟩ := hz
    exact ⟨i,(mem i).2 ⟨h,z,e,mem_connectedComponentIn ⟨i,h,e⟩⟩⟩
  have sub (i) (h : i ∈ A) : d.openSupport i ⊆ S := by
    obtain ⟨hc,x,hx,hS⟩ := (mem i).1 h
    unfold S
    rw [connectedComponentIn_eq hS]
    exact isPreconnected_Ioo.subset_connectedComponentIn hx (fun y hy => ⟨i,hc,hy⟩)
  let l := A.min' ne
  let r := A.max' ne
  have hl : l ∈ A := A.min'_mem ne
  have hr : r ∈ A := A.max'_mem ne
  have ext (i) (h : i ∈ A) : l ≤ i ∧ i ≤ r := ⟨A.min'_le i h,A.le_max' i h⟩
  have eq : S = Ioo (d.supportLeft l) (d.supportRight r) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i,hi,he⟩ := connectedComponentIn_subset _ _ hx
      obtain ⟨a,b⟩ := ext i ((mem i).2 ⟨hi,x,he,hx⟩)
      exact ⟨(d.leftMono a).trans_lt he.1,he.2.trans_le (d.rightMono b)⟩
    · intro x hx
      obtain ⟨a,ha,hax⟩ := exists_between (lt_min hx.1 (d.width l))
      obtain ⟨b,hbx,hb⟩ := exists_between (max_lt hx.2 (d.width r))
      have haS := sub l hl ⟨ha,(lt_min_iff.mp hax).2⟩
      have hbS := sub r hr ⟨(max_lt_iff.mp hbx).2,hb⟩
      exact isPreconnected_connectedComponentIn.ordConnected.out haS hbS
        ⟨(lt_min_iff.mp hax).1.le,(max_lt_iff.mp hbx).1.le⟩
  refine ⟨l,r,(ext r hr).1,((mem l).1 hl).1,((mem r).1 hr).1,eq,fun i hi => ?_⟩
  constructor
  · rw [← eq]
    exact fun h => ext i ((mem i).2 ⟨hi,h⟩)
  · rintro ⟨a,b⟩
    obtain ⟨x,hx,hx'⟩ := exists_between (d.width i)
    exact ⟨x,⟨hx,hx'⟩,(d.leftMono a).trans_lt hx,hx'.trans_le (d.rightMono b)⟩

private lemma endpointOne {t : List ℝ} {p i : ℕ} {a b x : ℝ}
    (C : Clamped t p a b) (v : validIndex t p i)
    (h : bspline t p i x ≠ 0) (e : x = knot t i ∨ x = knot t (i+p+1)) :
    bspline t p i x = 1 := by
  induction p generalizing i x with
  | zero =>
    rw [bspline] at h ⊢
    split_ifs at * <;> simp_all
  | succ p ih =>
    unfold validIndex at v
    rw [bspline] at h ⊢
    rcases e with e|e
    · rw [e,sub_self,zero_div,zero_mul,zero_add] at h ⊢
      have w := right_ne_zero_of_mul h
      have vi : validIndex t p (i+1) := by unfold validIndex; omega
      have E : knot t i = knot t (i+1) := by
        apply (C.mono (by omega) (by omega)).eq_of_not_lt
        exact fun lt => w ((bspline_basic C.down vi).2.1 _ (.inl lt))
      rw [ih C.down vi w (.inl E),mul_one,E]
      rw [E] at h
      exact div_self (by intro z; simp [z] at h)
    · rw [show i+(p+1)+1 = i+p+2 by omega] at e
      rw [e,sub_self,zero_div,zero_mul,add_zero] at h ⊢
      have w := right_ne_zero_of_mul h
      have vi : validIndex t p i := by unfold validIndex; omega
      have E : knot t (i+p+1) = knot t (i+p+2) := by
        apply (C.mono (by omega) (by omega)).eq_of_not_lt
        exact fun lt => w ((bspline_basic C.down vi).2.1 _ (.inr (.inl lt)))
      rw [ih C.down vi w (.inr E.symm),mul_one,E]
      rw [E] at h
      exact div_self (by intro z; simp [z] at h)

private lemma closedSupport (i : Fin d.n) (x : ℝ) (h : bspline d.knots d.p i.val x ≠ 0) :
    d.supportLeft i ≤ x ∧ x ≤ d.supportRight i := by
  have off := (bspline_basic (clamped_knots d d.p le_rfl) (d.valid i)).2.1 x
  exact ⟨le_of_not_gt fun lt => h (off (.inl lt)),
    le_of_not_gt fun lt => h (off (.inr (.inl lt)))⟩

private lemma interiorZero (c : Fin d.n → ℝ) (i : Fin d.n) (hc : c i ≠ 0)
    (x : ℝ) (hx : x ∈ Icc d.a d.b) (hp : 0 < bspline d.knots d.p i.val x)
    (hz : d.splineSum c x = 0) : x ∈ d.openSupport i := by
  obtain ⟨a,b⟩ := d.closedSupport i x hp.ne'
  by_contra h
  have C := clamped_knots d d.p le_rfl
  have E := endpointOne C (d.valid i) hp.ne' (by
    change x = d.supportLeft i ∨ x = d.supportRight i
    exact or_iff_not_imp_left.mpr fun ne => b.eq_of_not_lt fun lt => h ⟨a.lt_of_ne (Ne.symm ne),lt⟩)
  let f := fun j : Fin d.n => bspline d.knots d.p j.val x
  have part : ∑ j, f j = 1 := by
    have H := bspline_partition C x hx
    rw [knots_length,show d.n+(d.p+1)-d.p-1 = d.n by omega] at H
    exact (Fin.sum_univ_eq_sum_range (fun j => bspline d.knots d.p j x) d.n).trans H
  have pos (j : Fin d.n) : 0 ≤ f j := (bspline_basic C (d.valid j)).1 x
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i),show f i = 1 from E] at part
  unfold splineSum at hz
  rw [Finset.sum_eq_single i, E,mul_one] at hz
  · exact hc hz
  · intro j hj ne
    apply mul_eq_zero_of_right
    have H := Finset.single_le_sum (f := f) (fun k _ => pos k) (Finset.mem_erase.mpr ⟨ne,hj⟩)
    exact le_antisymm (H.trans (by linarith)) (pos j)
  · simp

private lemma restrictSum (c : Fin d.n → ℝ) (l r : Fin d.n)
    (block : ∀ i, c i ≠ 0 → ((d.openSupport i ∩ Ioo (d.supportLeft l) (d.supportRight r)).Nonempty ↔
        l ≤ i ∧ i ≤ r)) (x : ℝ) (hx : x ∈ Ioo (d.supportLeft l) (d.supportRight r)) :
    d.splineSum c x = ∑ i ∈ Finset.Icc l r, c i * bspline d.knots d.p i.val x := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  by_contra h
  obtain ⟨a,b⟩ := d.closedSupport i x (right_ne_zero_of_mul h)
  apply hi
  rw [Finset.mem_Icc, ← block i (left_ne_zero_of_mul h)]
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt
    (lt_min (d.width i) (a.trans_lt hx.2)) (lt_min (hx.1.trans_le b) (hx.1.trans hx.2)))
  exact ⟨y,⟨(max_lt_iff.mp hy).1,(lt_min_iff.mp hy').1⟩,
    (max_lt_iff.mp hy).2,(lt_min_iff.mp hy').2⟩

private lemma nonzeroSpan (c : Fin d.n → ℝ) (j : ℕ) (hj : j+1 < d.knots.length)
    (gap : knot d.knots j < knot d.knots (j+1))
    (sub : Ioo (knot d.knots j) (knot d.knots (j+1)) ⊆ d.activeUnion c) :
    ∃ x ∈ Ioo (knot d.knots j) (knot d.knots (j+1)), d.splineSum c x ≠ 0 := by
  have C := clamped_knots d d.p le_rfl
  have len := d.knots_length
  have lo : d.p ≤ j := by
    by_contra! h
    rw [C.first j h.le,C.first (j+1) h] at gap
    exact lt_irrefl _ gap
  have hi : j < d.n := by
    by_contra! h
    rw [C.last j (by omega) (by omega),C.last (j+1) hj (by omega)] at gap
    exact lt_irrefl _ gap
  let idx : Fin (d.p+1) → Fin d.n := fun k => ⟨j-d.p+k.val,by omega⟩
  have inj : Function.Injective idx := by
    intro a b e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e : j-d.p+a.val = j-d.p+b.val))
  have active (i : Fin d.n) (x : ℝ) (hx : x ∈ Ioo (knot d.knots j) (knot d.knots (j+1)))
      (h : d.supportLeft i ≤ x ∧ x ≤ d.supportRight i) : ∃ k, idx k = i := by
    have u : i.val ≤ j := by
      by_contra! hn
      exact (hx.2.trans_le (C.mono hn (by rw [len]; omega))).not_ge h.1
    have v : j ≤ i.val+d.p := by
      by_contra! hn
      exact ((C.mono hn (by omega)).trans_lt hx.1).not_ge h.2
    exact ⟨⟨i.val-(j-d.p),by omega⟩,Fin.ext (show j-d.p+(i.val-(j-d.p)) = i.val by omega)⟩
  obtain ⟨x,hx⟩ := exists_between gap
  obtain ⟨i,hc,hs⟩ := sub hx
  obtain ⟨k,rfl⟩ := active i x hx ⟨hs.1.le,hs.2.le⟩
  by_contra! hz
  apply hc
  apply Fintype.linearIndependent_iff.mp (localIndependence d d.p le_rfl j hj gap)
    (fun m => c (idx m)) _ k
  funext y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  let f := fun i : Fin d.n => c i * bspline d.knots d.p i.val y.val
  change ∑ m, f (idx m) = 0
  rw [← Finset.sum_image inj.injOn]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans (hz y.val y.property)
  intro i _ h
  by_contra ne
  obtain ⟨m,hm⟩ := active i _ y.property (d.closedSupport i _ (right_ne_zero_of_mul ne))
  exact h (Finset.mem_image.mpr ⟨m,Finset.mem_univ _,hm⟩)

private lemma findSpan (P : ℝ → Prop) (ha : P d.a) (hb : ¬P d.b) :
    ∃ j, j+1 < d.knots.length ∧ P (knot d.knots j) ∧ ¬P (knot d.knots (j+1)) := by
  classical
  have C := clamped_knots d d.p le_rfl
  have size := C.size
  let A := (Finset.range d.knots.length).filter fun j => P (knot d.knots j)
  have ne : A.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by rwa [C.first 0 (by omega)]⟩⟩
  let j := A.max' ne
  obtain ⟨hj,hp⟩ := Finset.mem_filter.mp (A.max'_mem ne)
  have h : j < d.knots.length := Finset.mem_range.mp hj
  have hn : j+1 < d.knots.length := by
    by_contra! he
    exact hb ((C.last j h (by omega)) ▸ (show P (knot d.knots j) from hp))
  refine ⟨j,hn,hp,fun he => ?_⟩
  have hh : j+1 ≤ j := A.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,he⟩)
  omega

private lemma spanLimit (c : Fin d.n → ℝ) (j : ℕ) (hj : j+1 < d.knots.length)
    (gap : knot d.knots j < knot d.knots (j+1)) (x : ℝ) (s : Set ℝ)
    (hs : Ioo (knot d.knots j) (knot d.knots (j+1)) ∈ 𝓝[s] x) :
    ∃ a, Tendsto (d.splineSum c) (𝓝[s] x) (𝓝 a) := by
  have rep := fun i => bspline_pieces (clamped_knots d d.p le_rfl) (d.valid i) j hj gap
  choose P hP e using rep
  refine ⟨∑ i, c i * (P i).eval x, ?_⟩
  unfold splineSum
  apply tendsto_finsetSum
  intro i _
  apply tendsto_const_nhds.mul
  apply ((P i).hasDerivAt x).continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [hs] with y hy using (e i y ⟨hy.1.le,.inl hy.2⟩).symm

private lemma continuousActive (c : Fin d.n → ℝ) (x : ℝ) (hx : x ∈ d.activeUnion c) :
    ContinuousAt (d.splineSum c) x := by
  obtain ⟨i,_,hi⟩ := hx
  have C := clamped_knots d d.p le_rfl
  have len := d.knots_length
  have ax : d.a < x := by
    rw [← C.first 0 (by omega)]
    exact (C.mono (Nat.zero_le i.val) (by omega)).trans_lt hi.1
  have xb := hi.2.trans_le (C.upper (d.valid i))
  obtain ⟨j,hj,lj,rj⟩ := d.findSpan (· < x) ax xb.not_gt
  obtain ⟨k,hk,lk,rk⟩ := d.findSpan (· ≤ x) ax.le xb.not_ge
  simp only [not_lt,not_le] at rj rk
  unfold splineSum
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro m _
  apply continuousAt_const.mul
  rcases rj.eq_or_lt with e|lt
  · have jk : j+1 ≤ k := by
      by_contra! h
      exact (rk.trans_le (C.mono h (by omega))).not_ge e.ge
    have low : i.val ≤ j := by
      by_contra! h
      exact hi.1.not_ge (rj.trans (C.mono h (by omega)))
    have high : k ≤ i.val+d.p := by
      by_contra! h
      exact hi.2.not_ge ((C.mono h (by omega)).trans lk)
    have eqk := le_antisymm lk (rj.trans (C.mono jk (by omega)))
    apply (bspline_smooth C (d.valid m) j (k-j) x (by omega) (by omega)
      (by omega) lj e.symm (by rwa [Nat.add_sub_of_le (by omega : j ≤ k)])
      (by rwa [Nat.add_sub_of_le (by omega : j ≤ k)])).continuousAt
  · obtain ⟨P,_,he⟩ := bspline_pieces C (d.valid m) j hj (lj.trans lt)
    apply ((P.hasDerivAt x).continuousAt).congr
    filter_upwards [Ioo_mem_nhds lj lt] with y hy using (he y ⟨hy.1.le,.inl hy.2⟩).symm

private lemma extensionOn (c : Fin d.n → ℝ) (u v : ℝ)
    (hu : d.a ≤ u) (hv : v ≤ d.b) (uv : u < v) (sub : Ioo u v ⊆ d.activeUnion c) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc u v) ∧ EqOn f (d.splineSum c) (Ioo u v) := by
  have hc : ContinuousOn (d.splineSum c) (Ioo u v) :=
    fun x hx => (d.continuousActive c x (sub hx)).continuousWithinAt
  obtain ⟨j,hj,lj,rj⟩ := d.findSpan (· ≤ u) hu (uv.trans_le hv).not_ge
  obtain ⟨k,hk,lk,rk⟩ := d.findSpan (· < v) (hu.trans_lt uv) hv.not_gt
  simp only [not_le,not_lt] at rj rk
  obtain ⟨a,ha⟩ := d.spanLimit c j hj (lj.trans_lt rj) u (Ioi u)
    (Filter.mem_of_superset (Ioo_mem_nhdsGT rj) (Ioo_subset_Ioo lj le_rfl))
  obtain ⟨b,hb⟩ := d.spanLimit c k hk (lk.trans_le rk) v (Iio v)
    (Filter.mem_of_superset (Ioo_mem_nhdsLT lk) (Ioo_subset_Ioo le_rfl rk))
  exact ⟨_,continuousOn_Icc_extendFrom_Ioo hc ha hb,
    fun x hx => extendFrom_eq (subset_closure hx) (hc x hx)⟩

theorem splineBlocks : splineBlocksSpec := by
  intro D _ c _ z hz
  obtain ⟨l,r,lr,hl,hr,eq,block⟩ := D.intervalBlock c z hz
  have sub : Ioo (D.supportLeft l) (D.supportRight r) ⊆ D.activeUnion c := by
    rw [← eq]
    exact connectedComponentIn_subset _ _
  have C := clamped_knots D D.p le_rfl
  have hu : D.a ≤ D.supportLeft l := by
    rw [← C.first 0 (by omega)]
    exact C.mono (Nat.zero_le l.val) (by rw [knots_length]; omega)
  have hv := C.upper (D.valid r)
  have uv := (D.width l).trans_le (D.rightMono lr)
  refine ⟨l,r,lr,hl,hr,eq,block,D.restrictSum c l r block,
    D.extensionOn c _ _ hu hv uv sub,fun j hj gap h => D.nonzeroSpan c j hj gap (h.trans sub),?_⟩
  intro x mono range pos zeros i li ir
  have L := D.interiorZero c l hl _ (range l) (pos l) (zeros l)
  have R := D.interiorZero c r hr _ (range r) (pos r) (zeros r)
  exact ⟨L.1.trans_le (mono.monotone li),(mono.monotone ir).trans_lt R.2⟩

end JointExpansions.AN13.KnotData
