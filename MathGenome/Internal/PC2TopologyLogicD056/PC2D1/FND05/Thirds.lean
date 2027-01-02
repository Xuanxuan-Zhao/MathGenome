import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Thirds
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RealOperations
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.Thirds
open SequenceTrees MetricNames RationalCodes CompactExamples Filter Topology
noncomputable section
attribute [local instance] PiNat.metricSpace
open private pointPR pad_initial from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples

lemma step (x : Cantor) (n : ℕ) : initial x (n+1) = initial x n ++ [x n] := by
  unfold initial
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

lemma snoc (w : List Bool) (b : Bool) : low (w ++ [b]) =
    low w + (if b then 2 else 0) * width (w.length+1) := by
  induction w with
  | nil => cases b <;> norm_num [low,width]
  | cons a w ih =>
    simp only [List.cons_append, low, List.foldr_cons, List.length_cons] at *
    rw [ih]
    simp only [width,pow_succ]
    ring

lemma formula (x : Cantor) (n : ℕ) : low (initial x n) =
    ∑ i ∈ Finset.range n, (if x i then 2 else 0) * width (i+1) := by
  induction n with
  | zero => simp [initial,low]
  | succ n ih => rw [step,snoc,ih,length_initial,Finset.sum_range_succ]

lemma wp (n : ℕ) : 0 < (width n : ℝ) := by unfold width; positivity
lemma ws (n : ℕ) : (width (n+1) : ℝ) = (width n : ℝ) / 3 := by
  simp [width,pow_succ]; ring

lemma children (w : List Bool) (b : Bool) (a : ℝ) :
    a ∈ interval (w ++ [b]) ↔
    (low w : ℝ) + (if b then 2 else 0) * ((width w.length : ℝ)/3) ≤ a ∧
    a ≤ (low w : ℝ) + (if b then 2 else 0) * ((width w.length : ℝ)/3) +
      (width w.length : ℝ)/3 := by
  cases b <;> simp [interval,snoc,ws]

lemma child (w : List Bool) (b : Bool) : interval (w ++ [b]) ⊆ interval w := by
  intro a ha
  rw [children] at ha
  cases b <;> simp at ha <;> constructor <;> linarith [wp w.length]

lemma nested {u v : List Bool} (h : u <+: v) : interval v ⊆ interval u := by
  obtain ⟨l,rfl⟩ := h
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [← List.append_assoc]
    exact (child _ _).trans ih

lemma gap (u v : List Bool) (h : u.length = v.length) (ne : u ≠ v)
    (a : ℝ) (ha : a ∈ interval u) (b : ℝ) (hb : b ∈ interval v) :
    (width u.length : ℝ) ≤ |a-b| := by
  induction u using List.reverseRecOn generalizing v with
  | nil => cases v <;> simp_all
  | append_singleton u i ih =>
    induction v using List.reverseRecOn with
    | nil => simp at h
    | append_singleton v j _ =>
      simp at h
      simp only [List.length_append,List.length_singleton,ws]
      by_cases e : u = v
      · subst v
        rw [children] at ha hb
        cases i <;> cases j <;> simp at ne ha hb
        · linarith [neg_le_abs (a-b)]
        · linarith [le_abs_self (a-b)]
      · linarith [ih v h e (child _ _ ha) (child _ _ hb), wp u.length]

lemma unique {u v : List Bool} (h : u.length = v.length) {a : ℝ}
    (ha : a ∈ interval u) (hb : a ∈ interval v) : u = v := by
  by_contra e
  have g := gap u v h e a ha a hb
  simpa using (wp _).trans_le g

lemma left (w : List Bool) : (low w : ℝ) ∈ interval w :=
  ⟨le_rfl, le_add_of_nonneg_right (wp _).le⟩

lemma bounds (w : List Bool) : (low w : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := nested List.nil_prefix (left w)
  simpa [interval,low,width] using h

lemma inside (x : Cantor) (n : ℕ) : embed x ∈ interval (initial x n) := by
  have anti : Antitone (fun i => interval (initial x i)) := by
    apply antitone_nat_of_succ_le
    intro i
    simp only [step]
    exact child _ _
  constructor
  · exact le_ciSup (f := fun i => (low (initial x i) : ℝ))
      ⟨1, by rintro _ ⟨i,rfl⟩; exact (bounds _).2⟩ n
  · apply ciSup_le
    intro i
    rcases le_total i n with h|h
    · exact (anti h (left _)).1.trans (left _).2
    · exact (anti h (left _)).2

lemma unit (x : Cantor) : embed x ∈ Set.Icc (0 : ℝ) 1 := by
  simpa [interval,initial,low,width] using inside x 0

lemma diam {a b : ℝ} {w : List Bool} (ha : a ∈ interval w) (hb : b ∈ interval w) :
    dist a b ≤ (width w.length : ℝ) := by
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

lemma thin (n : ℕ) : (width (n+1) : ℝ) < MetricNames.error n := by
  rw [ws]
  have h : (width n : ℝ) ≤ MetricNames.error n := by
    simp only [width, Rat.cast_pow, 
      MetricNames.error, ← inv_pow, one_div]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  linarith [wp n]

lemma same (x y : Cantor) (n : ℕ) (h : dist x y < MetricNames.error n) :
    initial x (n+1) = initial y (n+1) := by
  unfold initial
  apply congrArg List.ofFn
  funext i
  exact PiNat.apply_eq_of_dist_lt (by simpa [MetricNames.error] using h)
    (Nat.le_of_lt_succ i.isLt)

theorem geometryTheorem : geometrySpec := by
  refine ⟨formula,snoc,gap,inside,unit,?_⟩
  have c : Continuous embed := by
    rw [Metric.continuous_iff]
    intro x ε he
    obtain ⟨n,hn⟩ := (RealOperations.small.eventually (gt_mem_nhds he)).exists
    refine ⟨_,RealOperations.pos n,fun y hy => ?_⟩
    have a := inside y (n+1)
    rw [same y x n hy] at a
    have d := diam a (inside x _)
    rw [length_initial] at d
    exact (d.trans_lt (thin n)).trans hn
  apply (c.isClosedEmbedding ?_).isEmbedding
  intro x y h
  funext i
  have a := inside x (i+1)
  rw [h] at a
  have e := unique (by simp) a (inside y (i+1))
  exact congrFun (List.ofFn_inj.mp e) (Fin.last i)

theorem treeTheorem : treeSpec := by
  intro T
  refine ⟨?_,?_,?_⟩
  · intro n
    let S := {w ∈ T.val | w.length = n}
    have fin : S.Finite := (BinaryTrees.level n).finite_toSet.subset
      (fun w hw => (BinaryTrees.mem_level w n).mpr hw.2)
    have e : layer T n = ⋃ w ∈ S, interval w := by
      ext z
      simp [layer,S,and_assoc]
    rw [e]
    exact fin.isCompact_biUnion (fun _ _ => isCompact_Icc)
  · intro n m h z hz
    obtain ⟨w,hw,l,a⟩ := hz
    exact ⟨w.take n,T.property (List.take_prefix ..) hw,by simp [l,h],nested (List.take_prefix ..) a⟩
  · ext z
    rw [Set.mem_iInter]
    constructor
    · intro hz
      choose w hw len mem using (show ∀ n, ∃ w ∈ T.val, w.length = n ∧ z ∈ interval w from hz)
      let x : Cantor := fun i => pad (w (i+1)) i
      have eq (n) : initial x n = w n := by
        apply List.ext_getElem
        · simp [len]
        intro i hi hi'
        have h : i+1 ≤ n := by simpa [len] using hi'
        have e : w (i+1) = (w n).take (i+1) :=
          unique (by simp [len,h]) (mem _) (nested (List.take_prefix ..) (mem n))
        simp [initial,x,e,pad,List.getD,hi']
      refine ⟨x,fun n => by rw [eq]; exact hw n,?_⟩
      by_contra ne
      obtain ⟨n,hn⟩ := (RealOperations.small.eventually (gt_mem_nhds (dist_pos.mpr ne))).exists
      have a := inside x (n+1)
      rw [eq] at a
      have d := diam a (mem _)
      rw [len] at d
      exact (d.trans_lt (thin n)).not_ge (le_of_lt hn)
    · rintro ⟨x,hx,rfl⟩ n
      exact ⟨_,hx n,length_initial x n,inside x n⟩

lemma lowPR : Primrec (fun w => code (low w)) := by
  let f := fun (_ : List Bool) (z : Bool × ℕ) =>
    code (((if z.1 then 2 else 0) + rat z.2) * (1/3))
  have hf : Primrec₂ f := by
    have t : PrimrecPred (fun z : List Bool × Bool × ℕ => z.2.1 = true) :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
    exact (((Q.branch t (Q.const 2) (Q.const 0)).add
      (Q.read (Primrec.snd.comp Primrec.snd))).mul (Q.const (1/3))).encode
  apply (Primrec.list_foldr Primrec.id (Primrec.const (code 0)) hf).of_eq
  intro w
  dsimp only [f,id]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldr_cons,ih,rat_code,low]
    congr 1
    ring

lemma widthPR : Primrec (fun n => code (width n)) := by
  let f := fun (_ i : ℕ) => code (rat i * (1/3))
  have hf : Primrec₂ f := ((Q.read Primrec.snd).mul (Q.const (1/3))).encode
  apply (Primrec.nat_rec₁ (code 1) hf).of_eq
  intro n
  induction n with
  | zero => simp [width]
  | succ n ih =>
    change f n (Nat.rec (motive := fun _ => ℕ) (code 1) f n) = _
    rw [ih]
    simp [f,rat_code,width,pow_succ]

def recover (r : ℚ) : ℕ → List Bool
  | 0 => []
  | n+1 =>
    let w := recover r n
    w ++ [decide (low w + width w.length * (1/2) < r)]

lemma recoverPR : Primrec₂ (fun i => recover (rat i)) := by
  let f := fun (i : ℕ) (z : ℕ × List Bool) =>
    z.2 ++ [decide (low z.2 + width z.2.length * (1/2) < rat i)]
  have hf : Primrec₂ f := by
    have w : Primrec (fun z : ℕ × ℕ × List Bool => z.2.2) := Primrec.snd.comp Primrec.snd
    have a := Q.read (lowPR.comp w)
    have b := Q.read (widthPR.comp (Primrec.list_length.comp w))
    simp only [rat_code] at a b
    have p := ((Q.read Primrec.fst).le (a.add (b.mul (Q.const (1/2))))).not
    simp only [not_le] at p
    exact Primrec.list_append.comp w (Primrec.list_cons.comp p.decide (Primrec.const []))
  apply (Primrec.nat_rec (Primrec.const []) hf).of_eq
  intro i n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recover]
    exact congrArg (fun w => f i (n,w)) ih

lemma correct (x : Cantor) (r : ℚ) (n : ℕ)
    (h : |(r : ℝ) - embed x| < (width n : ℝ)/2) :
    recover r n = initial x n := by
  induction n with
  | zero => simp [recover,initial]
  | succ n ih =>
    rw [ws] at h
    rw [recover,ih (by linarith [wp n]),step]
    have a := inside x (n+1)
    rw [step,children,length_initial] at a
    rw [length_initial]
    have e : decide (low (initial x n) + width n * (1/2) < r) = x n := by
      cases t : x n
      · simp [t] at a
        apply decide_eq_false
        have d : (r : ℝ) < (low (initial x n) : ℝ) + (width n : ℝ) * (1/2) := by
          linarith [(abs_lt.mp h).2]
        apply not_lt.mpr
        apply (Rat.cast_le (K := ℝ)).mp
        push_cast
        exact d.le
      · simp [t] at a
        apply decide_eq_true
        have d : (low (initial x n) : ℝ) + (width n : ℝ) * (1/2) < (r : ℝ) := by
          linarith [(abs_lt.mp h).1]
        apply (Rat.cast_lt (K := ℝ)).mp
        push_cast
        exact d
    rw [e]

open RealOperations FND04.PairData FND04.Pair

lemma sampleRuns {g : ℕ → ℕ → ℕ} {k : ℕ → ℕ} (hg : Primrec₂ g) (hk : Primrec k) :
    Runs (fun p n => g (p (k n)) n) := by
  have a := (fixed (hg.comp fstT_pr sndT_pr)).comp
    ((readName.comp (fixed hk)).pair (fixed Primrec.id))
  simpa using a

lemma forwardPR : Primrec₂ (fun i n => code (low (initial (point i) (n+1)))) := by
  have h : Primrec₂ (fun i n => initial (point i) n) := by
    apply (Primrec.list_map (g := fun (z : ℕ × ℕ) j => point z.1 j)
      (Primrec.list_range.comp Primrec.snd)
      (pointPR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq
    intro z
    apply List.ext_getElem
    · simp
    · intros
      simp [initial]
  exact lowPR.comp (h.comp Primrec.fst (Primrec.succ.comp Primrec.snd))

def precision (n : ℕ) := n+n+3

lemma fine (n : ℕ) : MetricNames.error (precision n) < (width (n+1) : ℝ)/2 := by
  induction n with
  | zero => norm_num [MetricNames.error,precision,width]
  | succ n ih =>
    have e : MetricNames.error (precision (n+1)) = MetricNames.error (precision n) / 4 := by
      rw [show precision (n+1) = precision n + 2 by unfold precision; omega]
      simp only [MetricNames.error,pow_add,mul_inv_rev]
      ring
    rw [e,ws (n+1)]
    linarith [wp (n+1)]

lemma backwards (f : ℕ → ℚ) (hf : Primrec (fun i => code (f i))) :
    ∃ e, ∀ x p, Valid (fun i => (f i : ℝ)) p (embed x) →
      ∃ q, Oracle.computes e (graph p) q ∧ Valid point q x := by
  have pr : Primrec₂ (fun i n => Encodable.encode (recover (f i) (n+1))) := by
    have a : Primrec₂ (fun i n => Encodable.encode (recover (rat (code (f i))) (n+1))) :=
      Primrec.encode.comp (recoverPR.comp (hf.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
    simpa only [rat_code] using a
  have pk : Primrec precision := Primrec.nat_add.comp (Primrec.nat_add.comp .id .id) (.const 3)
  obtain ⟨e,he⟩ := (sampleRuns pr pk).index
  refine ⟨e,fun x p h => ⟨_,he p,?_⟩⟩
  intro n
  have a := (h (precision n)).trans (fine n)
  rw [Real.dist_eq] at a
  dsimp only
  rw [correct x _ _ a]
  exact conversionTheorem.2.2.2 x n

theorem effectiveTheorem : effectiveSpec := by
  refine ⟨?_,backwards rat (Q.read Primrec.id).encode,?_⟩
  · obtain ⟨e,he⟩ := (sampleRuns forwardPR Primrec.id).index
    refine ⟨e,fun x p h => ⟨_,he p,?_⟩⟩
    have a (n) : dist (low (initial (point (p n)) (n+1)) : ℝ) (embed x) < MetricNames.error n := by
      rw [same _ _ _ (h n)]
      have d := diam (left _) (inside x (n+1))
      rw [length_initial] at d
      exact d.trans_lt (thin n)
    constructor
    · intro n
      change dist (center (code (low (initial (point (p n)) (n+1))))) (embed x) < _
      simpa only [center,rat_code] using a n
    · intro hx n
      let w := initial (point (p n)) (n+1)
      have b : low w ∈ Set.Icc (0 : ℚ) 1 :=
        ⟨by exact_mod_cast (bounds w).1,by exact_mod_cast (bounds w).2⟩
      change dist (unitRat (code (low w)) : ℝ) (embed x) < _
      rw [unit_code _ b]
      exact a n
  · obtain ⟨e,he⟩ := backwards unitRat (Q.read Primrec.id).clipped.encode
    exact ⟨e, fun x p _ h => he x p h⟩

end
end PC2D1.FND05.Thirds
