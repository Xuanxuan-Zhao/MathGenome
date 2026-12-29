import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_KNOT_INSERTION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineRefine
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineSupport
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN13
open Finset
open private Refinement.ins Refinement.last from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineRefine

private theorem altBound (n : ℕ) (c : ℕ → ℝ) :
    BddAbove {k | alternatingEntries n c k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨u,h,g⟩
  have aux (i) (hi : i ≤ k) : i ≤ u i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have := (g i hi).1
      specialize ih (by omega)
      omega
  exact (aux k le_rfl).trans (h k le_rfl).1.le

private theorem transfer {n m : ℕ} {d c : ℕ → ℝ} (R : ℕ → ℕ → Prop)
    (pick : ∀ i < n, d i ≠ 0 → ∃ j < m, R i j ∧ 0 < d i * c j)
    (ord : ∀ i l j p, i < l → l < n → R i j → R l p → j ≤ p) :
    signChanges n d ≤ signChanges m c := by
  classical
  apply csSup_le'
  rintro k ⟨u,h,g⟩
  have sel (i : ℕ) : ∃ j, i ≤ k → j < m ∧ R (u i) j ∧ 0 < d (u i) * c j := by
    by_cases e : i ≤ k
    · obtain ⟨j,hj⟩ := pick _ (h i e).1 (h i e).2
      exact ⟨j, fun _ => hj⟩
    exact ⟨0, fun z => (e z).elim⟩
  choose v hv using sel
  apply le_csSup (altBound m c)
  refine ⟨v, fun i hi => ⟨(hv i hi).1, right_ne_zero_of_mul (hv i hi).2.2.ne'⟩, ?_⟩
  intro i hi
  have A := hv i hi.le
  have B := hv (i+1) hi
  have le := ord _ _ _ _ (g i hi).1 (h _ hi).1 A.2.1 B.2.1
  have neg : c (v i) * c (v (i+1)) < 0 := by
    have z := mul_pos A.2.2 B.2.2
    rw [mul_mul_mul_comm] at z
    exact (mul_pos_iff.mp z).resolve_left (fun w => (g i hi).2.not_ge w.1.le) |>.2
  refine ⟨lt_of_le_of_ne le ?_, neg⟩
  intro e
  rw [e] at neg
  exact neg.not_ge (mul_self_nonneg _)

variable {t : List ℝ} {r j : ℕ} {a b y : ℝ}

private theorem indices (H : Clamped t r a b) (hj : j+1 < t.length)
    (lo : knot t j ≤ y) (hi : y < knot t (j+1)) (ha : a < y) (hb : y < b) :
    r ≤ j ∧ j < t.length - (r+1) := by
  constructor
  · by_contra! h
    rw [H.first _ h] at hi
    exact hi.not_ge ha.le
  · by_contra! h
    rw [H.last _ (by omega) (by omega)] at lo
    exact hb.not_ge lo

private theorem average (w u v : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (z : ℝ) (e : z = (1-w)*u + w*v) (hz : z ≠ 0) :
    0 < z*u ∨ 0 < z*v := by
  by_contra! h
  have A := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') h.1
  have B := mul_nonpos_of_nonneg_of_nonpos hw h.2
  have eq : z*z = (1-w)*(z*u) + w*(z*v) := by rw [e]; ring
  exact (mul_self_pos.mpr hz).not_ge (eq.trans_le (add_nonpos A B))

theorem knotInsertion : knotInsertionType := by
  intro t r a b H c y ha hb j hj lo hi
  obtain ⟨hr,hn⟩ := indices H hj lo hi ha hb
  constructor
  · intro x
    have ht : t.Pairwise (· ≤ ·) := by
      apply List.pairwise_iff_getElem.mpr
      intro i l h g e
      simpa [knot,List.getD,h,g] using H.mono e.le g
    have len : (t.insertIdx (j+1) y).length = t.length+1 := by
      simp [List.length_insertIdx,hj.le]
    unfold splineValue
    rw [len, show t.length+1-(r+1) = t.length-(r+1)+1 by omega]
    exact splineRefine t r j y ht hr hn lo hi c x
  apply transfer (fun i k => i-1 ≤ k ∧ k ≤ i)
  · intro i h nz
    by_cases e : i ≤ j
    · have wt : 0 ≤ insertionWeight t r j y i ∧ insertionWeight t r j y i ≤ 1 := by
        unfold insertionWeight
        rw [ite_eq_left e]
        split
        · simp
        next ne =>
          have L := (H.mono e (by omega)).trans lo
          have U := hi.trans_le (H.mono (show j+1 ≤ i+r by omega) (by omega))
          have pos := sub_pos.mpr (L.trans_lt U)
          exact ⟨div_nonneg (sub_nonneg.mpr L) pos.le,
            (div_le_iff₀ pos).mpr (by linarith)⟩
      rcases average _ (c (i-1)) (c i) wt.1 wt.2 _ rfl nz with hp|hp
      · exact ⟨i-1, by omega, ⟨le_rfl, by omega⟩, hp⟩
      exact ⟨i, by omega, ⟨by omega, le_rfl⟩, hp⟩
    · have eq : refinedCoeff t r j y c i = c (i-1) := by
        simp [refinedCoeff,insertionWeight,e,show ¬ i+r ≤ j by omega]
      refine ⟨i-1, by omega, ⟨le_rfl,by omega⟩, ?_⟩
      rw [← eq]
      exact mul_self_pos.mpr nz
  · rintro i l k p il _ ⟨_,hk⟩ ⟨hp,_⟩
    omega

private def Block (t : List ℝ) (k : ℕ) (y : ℝ) : Prop :=
  ∃ j : ℕ, j+1 < t.length ∧ knot t j ≤ y ∧ y < knot t (j+1) ∧
    ∀ i ≤ j, j < i+k → knot t i = y

private theorem startBlock (H : Clamped t r a b) (ha : a < y) (hb : y < b) :
    Block t 0 y := by
  let P := fun i => knot t i ≤ y
  let j := Nat.findGreatest P (t.length-1)
  have size := H.size
  have lo : knot t j ≤ y :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) ((H.first 0 (by omega)).le.trans ha.le)
  have ub : j ≤ t.length-1 := Nat.findGreatest_le _
  have hj : j+1 < t.length := by
    by_contra! he
    rw [H.last _ (by omega) (by omega)] at lo
    exact hb.not_ge lo
  exact ⟨j,hj,lo,lt_of_not_ge (Nat.findGreatest_is_greatest (P := P)
    (show j < j+1 by omega) (by omega)),fun i h e => by omega⟩

private theorem clampInsert (H : Clamped t r a b) (hj : j+1 < t.length)
    (lo : knot t j ≤ y) (hi : y < knot t (j+1)) (ha : a < y) (hb : y < b) :
    Clamped (t.insertIdx (j+1) y) r a b := by
  obtain ⟨hr,hn⟩ := indices H hj lo hi ha hb
  have len : (t.insertIdx (j+1) y).length = t.length+1 := by
    simp [List.length_insertIdx,hj.le]
  have size := H.size
  refine ⟨H.lt,by omega,?_,?_,?_,(Refinement.last hj).trans H.end_eq⟩
  · intro i l il hl
    rw [Refinement.ins hj _ (by omega),Refinement.ins hj _ (by omega)]
    split_ifs <;> first
      | omega
      | exact le_rfl
      | (apply H.mono <;> omega)
      | (apply le_trans _ lo; apply H.mono <;> omega)
      | (apply le_trans hi.le; apply H.mono <;> omega)
  · intro i h
    rw [Refinement.ins hj _ (by omega), ite_eq_left (by omega), H.first i h]
  · intro i h e
    rw [Refinement.ins hj _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact H.last _ (by omega) (by omega)

private theorem fill (H : Clamped t r a b) (c : ℕ → ℝ) (ha : a < y) (hb : y < b)
    (k : ℕ) :
    ∃ s d, Clamped s r a b ∧ splineValue t r c = splineValue s r d ∧
      signChanges (s.length-(r+1)) d ≤ signChanges (t.length-(r+1)) c ∧
      Block s k y ∧ ∀ x < y, Block t (r+1) x → Block s (r+1) x := by
  induction k with
  | zero => exact ⟨t,c,H,rfl,le_rfl,startBlock H ha hb,fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨s,d,G,eq,le,⟨j,hj,lo,hi,run⟩,keep⟩ := ih
    have len : (s.insertIdx (j+1) y).length = s.length+1 := by
      simp [List.length_insertIdx,hj.le]
    obtain ⟨idn,dec⟩ := knotInsertion G d y ha hb j hj lo hi
    have size := G.size
    refine ⟨_,_,clampInsert G hj lo hi ha hb,eq.trans (funext idn),?_,?_,?_⟩
    · rw [len, show s.length+1-(r+1) = s.length-(r+1)+1 by omega]
      exact dec.trans le
    · refine ⟨j+1,by omega,?_,?_,?_⟩
      · simp [Refinement.ins hj _ (by omega : j+1 < s.length+1)]
      · rw [Refinement.ins hj _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          Nat.add_sub_cancel]
        exact hi
      · intro i h e
        rw [Refinement.ins hj _ (by omega)]
        split
        · exact run i (by omega) (by omega)
        · rw [ite_eq_left (by omega)]
    · intro x xy hx
      obtain ⟨l,hl,L,U,E⟩ := keep x xy hx
      have lj : l ≤ j := by
        by_contra! h
        exact xy.not_ge ((hi.le.trans (G.mono h (by omega))).trans L)
      have left (i : ℕ) (h : i ≤ j) : knot (s.insertIdx (j+1) y) i = knot s i := by
        rw [Refinement.ins hj _ (by omega),ite_eq_left h]
      refine ⟨l,by omega,(left l lj).le.trans L,?_,fun i h e =>
        (left i (h.trans lj)).trans (E i h e)⟩
      rcases lj.eq_or_lt with e|e
      · subst l
        rw [Refinement.ins hj _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        exact xy
      rw [left _ e]
      exact U

private theorem realize (H : Clamped t r a b) (c : ℕ → ℝ) (ha : a < y) (hb : y < b)
    (h : Block t (r+1) y) :
    ∃ i < t.length-(r+1), knot t (i+r) = y ∧ y < knot t (i+r+1) ∧
      splineValue t r c y = c i := by
  obtain ⟨j,hj,lo,hi,run⟩ := h
  have hr := (indices H hj lo hi ha hb).1
  let i := j-r
  have ij : i+r = j := Nat.sub_add_cancel hr
  have vi : validIndex t r i := by unfold validIndex; omega
  have L := run i (by omega) (by omega)
  have U : y < knot t (i+r+1) := by rw [ij]; exact hi
  refine ⟨i,by omega,run _ (by omega) (by omega),U,?_⟩
  have one : bspline t r i y = 1 := by
    obtain ⟨P,_,val,F⟩ := bspline_leftOrder H vi (r+1) (by omega) le_rfl
      ((run _ (by omega) (by omega)).trans L.symm) (by rw [L,← Nat.add_assoc]; exact U)
    rw [L] at val F
    rw [F y le_rfl (by rw [← Nat.add_assoc]; exact U), val rfl]
    simp
  have mem : i ∈ range (t.length-(r+1)) := mem_range.mpr (by omega)
  have part := bspline_partition H y ⟨ha.le,hb.le⟩
  rw [Nat.sub_sub, ← sum_erase_add _ _ mem, one, add_eq_right] at part
  have zeros := (sum_eq_zero_iff_of_nonneg (fun l hl =>
    (bspline_basic H (i := l) (by
      have := mem_range.mp (mem_of_mem_erase hl)
      unfold validIndex
      omega)).1 y)).mp part
  unfold splineValue
  rw [sum_eq_single_of_mem i mem, one, mul_one]
  intro l hl ne
  rw [zeros l (mem_erase.mpr ⟨ne,hl⟩),mul_zero]

private theorem fillAll (H : Clamped t r a b) (c : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ)
    (inside : ∀ i < n, a < x i ∧ x i < b)
    (sorted : ∀ i j, i < j → j < n → x i ≤ x j) :
    ∃ s d, Clamped s r a b ∧ splineValue t r c = splineValue s r d ∧
      signChanges (s.length-(r+1)) d ≤ signChanges (t.length-(r+1)) c ∧
      ∀ i < n, Block s (r+1) (x i) := by
  induction n with
  | zero => exact ⟨t,c,H,rfl,le_rfl,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨s,d,G,E,D,B⟩ := ih (fun i h => inside i (by omega))
      (fun i j h g => sorted i j h (by omega))
    obtain ⟨l,u⟩ := inside n (by omega)
    obtain ⟨w,f,K,F,A,N,P⟩ := fill G d l u (r+1)
    refine ⟨w,f,K,E.trans F,A.trans D,?_⟩
    intro i h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with e|e
    · subst i
      exact N
    rcases (sorted i n e (by omega)).eq_or_lt with eq|lt
    · rw [eq]
      exact N
    exact P _ lt (B i e)

theorem splineSampling : splineSamplingType := by
  intro t r a b H c n x inside sorted
  obtain ⟨s,d,G,E,D,B⟩ := fillAll H c n x inside sorted
  simp only [E]
  refine le_trans ?_ D
  apply transfer (fun i j => j+r < s.length ∧ knot s (j+r) = x i ∧ x i < knot s (j+r+1))
  · intro i hi nz
    obtain ⟨l,u⟩ := inside i hi
    obtain ⟨j,hj,L,U,v⟩ := realize G d l u (B i hi)
    refine ⟨j,hj,⟨by omega,L,U⟩,?_⟩
    rw [← v]
    exact mul_self_pos.mpr nz
  · rintro i l j p il hl ⟨hj,L,_⟩ ⟨_,_,U⟩
    by_contra! e
    have le := G.mono (show p+r+1 ≤ j+r by omega) hj
    exact (U.trans_le le).not_ge (L.le.trans (sorted i l il hl))

end JointExpansions.AN13
