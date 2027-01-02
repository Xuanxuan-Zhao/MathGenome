import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LowCobar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SteenrodBasis

noncomputable section
namespace IndexGeometry.TOP05.LowCobar
open LowCobarSpec
set_option maxHeartbeats 1000000

@[simp] lemma d_bar (w : Bar) : d (bar w) = onBar w := by
  simp [bar, d]
@[simp] lemma prepend_bar (a : Letter) (w : Bar) :
    prepend a (bar w) = bar (a :: w) := by simp [bar, prepend]

lemma twice (x : Chains) : x + x = 0 := by
  ext w
  simp only [Finsupp.add_apply, Finsupp.zero_apply]
  exact (show ∀ a : K, a+a = 0 by decide) _

lemma one (w : Bar) : onBar ([1] :: w) = prepend [1] (onBar w) := by
  rw [onBar]
  simp [split, show reduced [1] = [] by decide +kernel]

lemma sort3 : ([1,1,1] : Letter).mergeSort = [1,1,1] := List.mergeSort_of_pairwise (by simp)

lemma two (w : Bar) : onBar ([1,1] :: w) = prepend [1,1] (onBar w) := by
  rw [onBar]
  simp [split, show reduced [1,1] = [([1],[1]),([1],[1])] by simp [reduced, diagonal, gen, List.range_succ, List.replicate_succ], twice]

lemma xi (w : Bar) : onBar ([2] :: w) =
    bar ([1,1] :: [1] :: w) + prepend [2] (onBar w) := by
  simp [onBar, split, show reduced [2] = [([1,1],[1])] by simp [reduced, diagonal, gen, List.range_succ, List.replicate_succ]]

lemma cube (w : Bar) : onBar ([1,1,1] :: w) =
    (bar ([1,1] :: [1] :: w) + bar ([1] :: [1,1] :: w)) + prepend [1,1,1] (onBar w) := by
  rw [onBar, split, show reduced [1,1,1] =
    [([1,1],[1]),([1,1],[1]),([1],[1,1]),([1,1],[1]),([1],[1,1]),([1],[1,1])]
      by simp [reduced, diagonal, gen, List.range_succ, List.replicate_succ, sort3]]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,twice]
  rw [← add_assoc, twice, zero_add, add_comm (bar ([1] :: [1,1] :: w))]

variable {s : ℕ} {t : ℤ} {x y : Chains} {w : Bar}

lemma basisPiece (h : grade s t w) : piece s t (bar w) := by
  simpa [piece, bar, Finsupp.support_single] using h

lemma addPiece (hx : piece s t x) (hy : piece s t y) : piece s t (x+y) := by
  intro w h
  exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hx w) (hy w)

lemma extendPiece {P : Chains → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (single : ∀ w, grade s t w → P (bar w))
    (hx : piece s t x) : P x := by
  induction x using Finsupp.induction with
  | zero => exact zero
  | single_add a b f ha hb ih =>
    have e : b = 1 := (show ∀ b : K, b ≠ 0 → b = 1 by decide) b hb
    subst b
    unfold piece at hx
    rw [Finsupp.support_add_eq (by simp [ha]),
      Finsupp.support_single _ one_ne_zero] at hx
    exact add _ _ (single a (hx a (by simp))) (ih fun w hw => hx w (by simp [hw]))

theorem letters : LowCobarSpec.letters := by
  have a : grade 1 3 [[2]] := by simp [LowCobarSpec.grade,valid,deg,MilnorSpec.xiDeg]
  have b : grade 1 3 [[1,1,1]] := by simp [LowCobarSpec.grade,valid,deg,MilnorSpec.xiDeg]
  have e : d (bar [[2]]) = bar (h1 ++ h0 1) := by rw [d_bar,xi,onBar,map_zero,add_zero]; rfl
  have f : d (bar [[1,1,1]]) = bar (h1 ++ h0 1) + bar (h0 1 ++ h1) := by
    rw [d_bar,cube,onBar,map_zero,add_zero]
    rfl
  refine ⟨fun w => ⟨SteenrodBasis.low.1 w, ?_⟩,fun w => ⟨SteenrodBasis.low.2.1 w, ?_⟩,
    ?_,?_,?_,?_,?_,e,f,⟨_,addPiece (basisPiece a) (basisPiece b),?_⟩,⟨_,basisPiece a,e⟩⟩
  · rw [SteenrodBasis.low.1 w]; decide +kernel
  · rw [SteenrodBasis.low.2.1 w]; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [d_bar,one,onBar,map_zero]
  · rw [d_bar,h1,two,onBar,map_zero]
  · rw [map_add,e,f,← add_assoc,twice,zero_add]

lemma mass (l : Letter) (h : ∀ i ∈ l, 0 < i) :
    l.length ≤ deg l ∧ (deg l ≤ 2 → l = List.replicate l.length 1) := by
  induction l with
  | nil => simp [deg]
  | cons i l ih =>
    obtain ⟨a,b⟩ := ih (fun j hj => h j (by simp [hj]))
    have hi := h i (by simp)
    have e : deg (i :: l) = (2^i-1) + deg l := by simp [deg,MilnorSpec.xiDeg]
    rw [e,List.length_cons]
    by_cases hi' : i = 1
    · subst i
      simp only [pow_one,List.replicate_succ,List.cons.injEq,true_and]
      exact ⟨by omega,fun hl => b (by omega)⟩
    · have p : 2^2 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      constructor <;> omega

lemma small {a : Letter} (h : valid a) :
    1 ≤ deg a ∧ (deg a = 1 → a = [1]) ∧ (deg a = 2 → a = [1,1]) := by
  obtain ⟨l,e⟩ := mass a h.2.1
  have hl := List.length_pos_iff.mpr h.1
  refine ⟨by omega,fun h1 => ?_,fun h2 => ?_⟩
  · rw [e (by omega),show a.length = 1 by omega]; rfl
  · have ne : a.length ≠ 1 := by
      intro he
      have ha := e (by omega)
      rw [he] at ha
      rw [ha] at h2
      contradiction
    rw [e (by omega),show a.length = 2 by omega]; rfl

lemma bound (h : ∀ a ∈ w, valid a) : w.length ≤ (w.map deg).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have := (small (h a (by simp))).1
    specialize ih fun b hb => h b (by simp [hb])
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

lemma minimal (h : ∀ a ∈ w, valid a) (e : (w.map deg).sum = w.length) :
    w = h0 w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha,ea,_⟩ := small (h a (by simp))
    have hw : ∀ b ∈ w, valid b := fun b hb => h b (by simp [hb])
    have := bound hw
    simp only [List.map_cons,List.sum_cons,List.length_cons] at e
    rw [List.length_cons,h0,List.replicate_succ]
    exact congrArg₂ List.cons (ea (by omega)) (ih hw (by omega))

lemma hzero (n : ℕ) : onBar (h0 n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show h0 (n+1) = [1] :: h0 n from List.replicate_succ,one,ih,map_zero]

lemma pieceZero : piece s t 0 := by simp [piece]

lemma liftOne (h : boundary (s+1) t x) :
    boundary (s+2) (t+1) (prepend [1] x) := by
  obtain ⟨y,hy,rfl⟩ := h
  refine ⟨prepend [1] y, ?_, ?_⟩
  · apply extendPiece (P := fun z => piece (s+2-1) (t+1) (prepend [1] z)) _ _ _ hy
    · rw [map_zero]; exact pieceZero
    · intro a b ha hb
      rw [map_add]; exact addPiece ha hb
    · intro w hw
      rw [prepend_bar]
      apply basisPiece
      obtain ⟨h,l,e⟩ := hw
      refine ⟨?_,by simp [l],?_⟩
      · simpa using And.intro (show valid [1] by simp [valid]) h
      · simp only [List.map_cons,List.sum_cons,show deg [1] = 1 by rfl]
        omega
  · apply extendPiece (P := fun z => d (prepend [1] z) = prepend [1] (d z)) _ _ _ hy
    · simp
    · intro a b ha hb
      simp only [map_add,ha,hb]
    · intro w _
      rw [prepend_bar,d_bar,d_bar,one]

lemma exceptional (h : ∀ a ∈ w, valid a) (e : (w.map deg).sum = w.length + 1) :
    onBar w = 0 ∧ (w.length = 1 → w = h1) ∧
    (w.length ≠ 1 → boundary w.length (w.length+1 : ℤ) (bar w)) := by
  induction w with
  | nil => simp at e
  | cons a w ih =>
    obtain ⟨ha,ea,fa⟩ := small (h a (by simp))
    have hw : ∀ b ∈ w, valid b := fun b hb => h b (by simp [hb])
    have := bound hw
    simp only [List.map_cons,List.sum_cons,List.length_cons] at e
    rcases show deg a = 1 ∨ deg a = 2 by omega with h1a|h2a
    · rw [ea h1a]
      have ew : (w.map deg).sum = w.length+1 := by omega
      obtain ⟨c,l,b⟩ := ih hw ew
      rw [one,c,map_zero]
      refine ⟨rfl,?_,fun _ => ?_⟩
      · cases w <;> simp_all
      · by_cases hl : w.length = 1
        · rw [l hl]
          exact letters.2.2.2.2.2.2.2.2.2.1
        · specialize b hl
          cases w with
          | nil => simp at ew
          | cons a w =>
            rw [← prepend_bar]
            simp only [List.length_cons,Nat.cast_succ] at b ⊢
            exact liftOne b
    · rw [fa h2a]
      have m := minimal hw (by omega)
      have c : onBar w = 0 := by rw [m,hzero]
      rw [two,c,map_zero]
      refine ⟨rfl,?_,fun hn => ?_⟩
      · cases w <;> simp [h1]
      · cases w with
        | nil => contradiction
        | cons a w =>
          rw [List.length_cons,h0,List.replicate_succ] at m
          obtain ⟨rfl,hm⟩ := List.cons.inj m
          refine ⟨bar ([2] :: w),basisPiece ?_,?_⟩
          · refine ⟨?_,by simp,?_⟩
            · simp only [List.forall_mem_cons] at hw ⊢
              exact ⟨by simp [valid],hw.2⟩
            · simp only [List.map_cons,List.sum_cons, List.length_cons,
                show deg [2] = 3 by rfl, show deg [1] = 1 by rfl] at e ⊢
              omega
          · rw [d_bar,xi,hm]
            change _ + prepend [2] (onBar (h0 w.length)) = _
            rw [hzero,map_zero,add_zero]

lemma makeLine (hw : grade s t w) (cw : onBar w = 0)
    (uniq : ∀ v, grade s t v → v = w)
    (prev : ∀ v, grade (s-1) t v → onBar v = 0) : line s t w := by
  refine ⟨basisPiece hw,by simp [bar],?_,?_⟩
  · intro x hx
    have eq : x = 0 ∨ x = bar w := by
      apply extendPiece (P := fun z => z = 0 ∨ z = bar w) (.inl rfl) _ _ hx
      · intro a b ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [twice]
      · intro v hv
        exact .inr (congrArg bar (uniq v hv))
    refine ⟨?_,eq⟩
    rcases eq with rfl|rfl <;> simp [cw]
  · rintro _ ⟨y,hy,rfl⟩
    apply extendPiece (P := fun z => d z = 0) (map_zero d) _ _ hy
    · intro a b ha hb
      rw [map_add,ha,hb,zero_add]
    · intro v hv
      rw [d_bar,prev v hv]

theorem groups : LowCobarSpec.groups := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s t lt x hx
    apply extendPiece (P := fun z => z = 0) rfl _ _ hx
    · intro a b ha hb
      rw [ha,hb,zero_add]
    · rintro w ⟨h,l,e⟩
      have := bound h
      omega
  · intro s
    apply makeLine _ (hzero s)
    · rintro v ⟨h,l,e⟩
      exact (minimal h (by omega)).trans (congrArg h0 l)
    · rintro v ⟨h,l,e⟩
      by_cases hs : s = 0
      · rw [List.length_eq_zero_iff.mp (by omega : v.length = 0)]
        rfl
      exact (exceptional h (by omega)).1
    · induction s with
      | zero => simp [LowCobarSpec.grade,h0]
      | succ s ih =>
        rw [show h0 (s+1) = [1] :: h0 s from List.replicate_succ]
        refine ⟨?_,by simp [ih.2.1],?_⟩
        · simpa using And.intro (show valid [1] by simp [valid]) ih.1
        · have := ih.2.2
          simp only [List.map_cons,List.sum_cons,show deg [1] = 1 by rfl]
          omega
  · apply makeLine (w := h1)
    · simp [LowCobarSpec.grade,h1,valid,deg,MilnorSpec.xiDeg]
    · rw [h1,two,onBar,map_zero]
    · rintro v ⟨h,l,e⟩
      exact (exceptional h (by omega)).2.1 l
    · rintro v ⟨_,l,_⟩
      rw [List.length_eq_zero_iff.mp l]
      rfl
  · intro s hs x hx
    apply extendPiece (P := fun z => d z = 0 ∧ boundary s (s+1 : ℤ) z) _ _ _ hx
    · exact ⟨map_zero d,0,pieceZero,map_zero d⟩
    · rintro a b ⟨ha,u,hu,rfl⟩ ⟨hb,v,hv,rfl⟩
      exact ⟨by rw [map_add,ha,hb,zero_add],u+v,addPiece hu hv,map_add d u v⟩
    · rintro v ⟨h,l,e⟩
      subst s
      obtain ⟨c,_,b⟩ := exceptional h (by omega)
      exact ⟨(d_bar v).trans c,b hs⟩

end IndexGeometry.TOP05.LowCobar
