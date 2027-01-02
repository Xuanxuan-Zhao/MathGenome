import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ClusterPaths
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Pruning
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.ClusterPaths
open Weihrauch MetricNames CompactExamples BinaryTrees SequenceTrees Pruning
open FND04.PairData FND04.Pair OracleBlocks Encodable Filter
noncomputable section
attribute [local instance] PiNat.metricSpace
open private word word_code wordPR codePR purePR applyU take_initial pass from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Pruning
open private pointPR pad_initial half from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples

private abbrev Uni (f : Name → Name) := UniformOn (fun p : Name => p) f

private theorem combine {f g : Name → Name} {h : ℕ → ℕ → ℕ}
    (a : Uni f) (b : Uni g) (c : Primrec₂ h) :
    Uni (fun p z => h (f p z) (g p z)) := by
  simpa [pack] using applyU (a.pair b) (purePR (c.comp fstT_pr sndT_pr))

private def loop (a : ℕ) (f : Name → ℕ → ℕ → ℕ → ℕ) (p : Name) (i : ℕ) : ℕ → ℕ
  | 0 => a
  | j+1 => f p i j (loop a f p i j)

private theorem loopU (a : ℕ) (f : Name → ℕ → ℕ → ℕ → ℕ)
    (hf : Uni (fun p z => f p (fstT z) (fstT (sndT z)) (sndT (sndT z)))) :
    Uni (fun p z => loop a f p (fstT z) (sndT z)) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨r,hr⟩ := recursion _ (Oracle.phi e) (OracleBlocks.basic.1 _ (Primrec.const a))
    ⟨e,fun _ _ => rfl⟩
  refine ⟨r,fun p z => ?_⟩
  simp only [hr]
  generalize fstT z = i
  generalize sndT z = j
  induction j with
  | zero => exact Part.mem_some _
  | succ j ih =>
    simp only [iteration, Part.eq_some_iff.mpr ih, Part.bind_some]
    simpa [loop] using he p (pairT i (pairT j (loop a f p i j)))

private def readWord (n v : ℕ) := initial (point v) n

private theorem readPR : Primrec₂ readWord := by
  apply (Primrec.list_map (Primrec.list_range.comp (Primrec.fst (β := ℕ)))
    (g := fun z i => point z.2 i) (pointPR.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂.of_eq
  intro n v
  apply List.ext_getElem <;> simp [readWord,initial]

private theorem read_eq {x : ℕ → Cantor} {p : Name} (h : sequenceName point p x) (i n : ℕ) :
    readWord n (p (pairT i n)) = initial (x i) n := by
  unfold readWord initial
  rw [List.ofFn_inj]
  exact funext fun j => PiNat.apply_eq_of_dist_lt (by rw [half]; exact h i n) j.isLt.le

private def visit (p : Name) (i j v : ℕ) :=
  let n := (word i).length
  if readWord n (p (pairT (n+j) n)) = word i then 1 else v

private def forward (p : Name) : Name := fun z =>
  if code (word (sndT z)) = sndT z then loop 0 visit p (sndT z) (fstT z) else 0

private theorem forwardU : Uni forward := by
  have hv : Uni (fun p z => visit p (fstT z) (fstT (sndT z)) (sndT (sndT z))) := by
    have hn := Primrec.list_length.comp (wordPR.comp fstT_pr)
    have ha := pairT_pr.comp (Primrec.nat_add.comp hn (fstT_pr.comp sndT_pr)) hn
    refine combine (h := fun z b => if readWord (word (fstT z)).length b = word (fstT z)
        then 1 else sndT (sndT z)) (purePR Primrec.id)
      (applyU (purePR ha) (UniformOn.self _)) ?_
    exact Primrec.ite (Primrec.eq.comp (readPR.comp (hn.comp Primrec.fst) Primrec.snd)
      (wordPR.comp (fstT_pr.comp Primrec.fst))) (.const 1) (sndT_pr.comp (sndT_pr.comp Primrec.fst))
  have hs := applyU (purePR (pairT_pr.comp sndT_pr fstT_pr)) (loopU 0 visit hv)
  simp at hs
  exact combine (h := fun i v => if code (word i) = i then v else 0) (purePR sndT_pr) hs
    (Primrec.ite (Primrec.eq.comp (codePR.comp (wordPR.comp Primrec.fst)) Primrec.fst)
      Primrec.snd (.const 0))

private def visited (x : ℕ → Cantor) : BitTree :=
  ⟨{w | ∃ i, w.length ≤ i ∧ initial (x i) w.length = w}, by
    intro u w huw
    rintro ⟨i,hi,he⟩
    exact ⟨i,huw.length_le.trans hi,by
      rw [← take_initial (x i) huw.length_le, he, ← List.prefix_iff_eq_take.mp huw]⟩⟩

private theorem unbounded (x : ℕ → Cantor) : IsInfinite (visited x) := by
  intro n
  exact ⟨initial (x n) n, ⟨n,by simp,by simp⟩,by simp⟩

private theorem visits_cluster {x : ℕ → Cantor} {y : Cantor} (h : IsPath (visited x) y) :
    MapClusterPt y atTop x := by
  rw [mapClusterPt_iff_frequently]
  intro U hU
  obtain ⟨_,⟨w,rfl⟩,hy,hw⟩ := cylinder_basis.mem_nhds_iff.mp hU
  rw [frequently_atTop]
  intro m
  obtain ⟨i,hi,he⟩ := h (max m w.length)
  rw [length_initial] at hi he
  refine ⟨i,(le_max_left ..).trans hi,hw ?_⟩
  change initial (x i) w.length = w
  rw [← take_initial (x i) (le_max_right m w.length), he, take_initial y (le_max_right ..)]
  exact hy

private theorem visit_eq {x : ℕ → Cantor} {p : Name} (hp : sequenceName point p x)
    (i s : ℕ) : loop 0 visit p i s =
      if ∃ j < s, initial (x ((word i).length+j)) (word i).length = word i then 1 else 0 := by
  induction s with
  | zero => simp [loop]
  | succ s ih =>
    simp only [loop,visit,read_eq hp,ih,Nat.exists_lt_succ_right]
    split <;> simp_all

private theorem forward_name {x : ℕ → Cantor} {p : Name} (hp : sequenceName point p x) :
    limitName (forward p) (visited x) := by
  classical
  constructor
  · intro z
    unfold forward
    rw [visit_eq hp]
    split_ifs <;> omega
  intro i
  have ht : treeName (visited x) i =
      if code (word i) = i ∧ word i ∈ (visited x).val then 1 else 0 := by
    have hi : characteristic (visited x) i = true ↔
        code (word i) = i ∧ word i ∈ (visited x).val := by
      rw [characteristic,bits_true]
      constructor
      · rintro ⟨w,hw,rfl⟩
        rw [word_code]
        exact ⟨rfl,hw⟩
      · exact fun ⟨he,hw⟩ => ⟨_,hw,he⟩
    unfold treeName
    simp only [← hi]
    cases characteristic (visited x) i <;> rfl
  rw [ht]
  by_cases h : word i ∈ (visited x).val
  · obtain ⟨k,hk,he⟩ := show ∃ k, (word i).length ≤ k ∧ initial (x k) (word i).length = word i from h
    filter_upwards [eventually_ge_atTop (k+1)] with s hs
    have ex : ∃ j < s, initial (x ((word i).length+j)) (word i).length = word i :=
      ⟨k - (word i).length,by omega,by rwa [Nat.add_sub_of_le hk]⟩
    simp [forward,visit_eq hp,h,ex]
  · filter_upwards with s
    have hn : ¬ ∃ j < s, initial (x ((word i).length+j)) (word i).length = word i := by
      rintro ⟨j,_,he⟩
      exact h ⟨_,Nat.le_add_right _ _,he⟩
    simp [forward,visit_eq hp,h,hn]

private def testStep (p : Name) (z k v : ℕ) :=
  if p (pairT (fstT z) (code ((word (sndT z)).take k))) = 1 then v else 0

private def test (p : Name) (s j : ℕ) :=
  loop 1 testStep p (pairT s j) ((word j).length+1)

private theorem testU : Uni (fun p z => test p (fstT z) (sndT z)) := by
  have ht : Uni (fun p z => testStep p (fstT z) (fstT (sndT z)) (sndT (sndT z))) := by
    have ha := pairT_pr.comp (fstT_pr.comp fstT_pr)
      (codePR.comp (Primrec.list_take.comp (fstT_pr.comp sndT_pr)
        (wordPR.comp (sndT_pr.comp fstT_pr))))
    exact combine (h := fun b v => if b = 1 then v else 0)
      (applyU (purePR ha) (UniformOn.self _)) (purePR (sndT_pr.comp sndT_pr))
      (Primrec.ite (Primrec.eq.comp Primrec.fst (.const 1)) Primrec.snd (.const 0))
  have ha := pairT_pr.comp (pairT_pr.comp fstT_pr sndT_pr)
    (Primrec.succ.comp (Primrec.list_length.comp (wordPR.comp sndT_pr)))
  simpa [test] using applyU (purePR ha) (loopU 1 testStep ht)

private theorem test_ok (p : Name) (s j : ℕ) :
    test p s j = 1 ↔ ∀ k ≤ (word j).length, p (pairT s (code ((word j).take k))) = 1 := by
  suffices h : ∀ n, loop 1 testStep p (pairT s j) n = 1 ↔
      ∀ k < n, p (pairT s (code ((word j).take k))) = 1 by
    simpa [test,Nat.lt_succ_iff] using h ((word j).length+1)
  intro n
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    simp only [loop,Nat.forall_lt_succ_right,testStep]
    simp
    split <;> simp_all

private def selectStep (p : Name) (s j v : ℕ) :=
  if test p s j = 1 ∧ (word v).length < (word j).length then j else v

private def best (p : Name) (s n : ℕ) := loop (code []) selectStep p s n
private def chosen (p : Name) (s : ℕ) := word (best p s s)
private def backward (p : Name) : Name := fun z => encode (chosen p (fstT z))

private theorem backwardU : Uni backward := by
  have ht : Uni (fun p z => selectStep p (fstT z) (fstT (sndT z)) (sndT (sndT z))) := by
    have hb := applyU (purePR (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr))) testU
    simp at hb
    let j := fun z => fstT (sndT z)
    let v := fun z => sndT (sndT z)
    have hj := fstT_pr.comp (sndT_pr.comp (Primrec.snd (α := ℕ) (β := ℕ)))
    have hv := sndT_pr.comp (sndT_pr.comp (Primrec.snd (α := ℕ) (β := ℕ)))
    exact combine (h := fun b z => if b = 1 ∧ (word (v z)).length < (word (j z)).length
      then j z else v z) hb (purePR Primrec.id)
      (Primrec.ite ((Primrec.eq.comp Primrec.fst (.const 1)).and (Primrec.nat_lt.comp
        (Primrec.list_length.comp (wordPR.comp hv)) (Primrec.list_length.comp (wordPR.comp hj)))) hj hv)
  have hu := applyU (purePR (pairT_pr.comp fstT_pr fstT_pr)) (loopU (code []) selectStep ht)
  simp at hu
  have hh := applyU hu (purePR (Primrec.encode.comp wordPR))
  exact hh

private theorem backward_name (p : Name) :
    sequenceName point (backward p) (fun s => pad (chosen p s)) := by
  intro i n
  simp [backward,MetricNames.error]

private theorem best_spec (p : Name) (s n : ℕ) :
    ((word (best p s n)).length = 0 ∨ test p s (best p s n) = 1) ∧
    ∀ j < n, test p s j = 1 → (word j).length ≤ (word (best p s n)).length := by
  induction n with
  | zero => simp [best,loop,word_code]
  | succ n ih =>
    rw [show best p s (n+1) = selectStep p s n (best p s n) from rfl]
    unfold selectStep
    split
    · rename_i ht
      refine ⟨Or.inr ht.1,?_⟩
      intro j hj hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact (ih.2 j h hj').trans ht.2.le
      · exact le_rfl
    · rename_i ht
      refine ⟨ih.1,?_⟩
      intro j hj hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact ih.2 j h hj'
      · exact le_of_not_gt fun e => ht ⟨hj',e⟩

private theorem named_node (T : BitTree) (w : BitWord) :
    treeName T (code w) = 1 ↔ w ∈ T.val := by
  rw [← nodeTest_true]
  simp [treeName,nodeTest]

private theorem long_enough {p : Name} {T : BitTree} (hp : limitName p T)
    (hT : IsInfinite T) (k : ℕ) :
    ∀ᶠ s in atTop, k ≤ (chosen p s).length := by
  obtain ⟨w,hw,hk⟩ := hT k
  have hall : ∀ᶠ s in atTop, ∀ i ∈ Finset.range (w.length+1),
      p (pairT s (code (w.take i))) = 1 := by
    rw [eventually_all_finset]
    intro i _
    exact (hp.2 _).mono fun s hs => hs.trans ((named_node T _).mpr
      (T.property (List.take_prefix i w) hw))
  filter_upwards [hall,eventually_gt_atTop (code w)] with s hs hgt
  have ht : test p s (code w) = 1 := by
    rw [test_ok,word_code]
    exact fun i hi => hs i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hl := (best_spec p s s).2 _ hgt ht
  rw [word_code] at hl
  exact hk.trans hl

private theorem cluster_path {p : Name} {T : BitTree} (hp : limitName p T)
    (hT : IsInfinite T) {y : Cantor}
    (hy : MapClusterPt y atTop (fun s => pad (chosen p s))) : IsPath T y := by
  intro k
  have hf := mapClusterPt_iff_frequently.mp hy (PiNat.cylinder y k)
    ((PiNat.isOpen_cylinder (fun _ => Bool) y k).mem_nhds (PiNat.self_mem_cylinder y k))
  obtain ⟨s,hc,hl,hs⟩ := (hf.and_eventually
    ((long_enough hp hT (k+1)).and (hp.2 (code (initial y k))))).exists
  rw [← cylinder_initial] at hc
  change initial (pad (chosen p s)) (initial y k).length = initial y k at hc
  rw [length_initial] at hc
  have hle := Nat.le_of_succ_le hl
  have he : (chosen p s).take k = initial y k := by
    rw [← hc,← take_initial (pad (chosen p s)) hle,pad_initial]
  have ht := (best_spec p s s).1.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt hl))
  have ha := (test_ok ..).mp ht k hle
  change p (pairT s (code ((chosen p s).take k))) = 1 at ha
  rw [he,hs] at ha
  exact (named_node T _).mp ha

theorem equivalence : equivalenceSpec := by
  constructor
  · refine ⟨forward,fun _ q => q,forwardU.reindex (fun p : (clusterChoice point).dom => p.val),
      pass _ _ forward,?_,?_⟩
    · rintro p ⟨x,hp,_⟩
      exact ⟨visited x,forward_name hp,unbounded x⟩
    · intro p _ q hq x hp _
      obtain ⟨y,hy,hpath⟩ := hq (visited x) (forward_name hp) (unbounded x)
      exact ⟨y,hy,visits_cluster hpath⟩
  · refine ⟨backward,fun _ q => q,backwardU.reindex (fun p : jumpedPath.dom => p.val),
      pass _ _ backward,?_,?_⟩
    · intro p _
      exact ⟨_,backward_name p,trivial⟩
    · intro p _ q hq T hp hT
      obtain ⟨y,hy,hcl⟩ := hq _ (backward_name p) trivial
      exact ⟨y,hy,cluster_path hp hT hcl⟩

end
end PC2D1.FND05.ClusterPaths
