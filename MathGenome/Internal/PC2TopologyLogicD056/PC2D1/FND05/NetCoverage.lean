import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.NetCoverage
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactData
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.NetCoverage
open MetricNames CompactData Oracle FND04 PairData Pair RationalCodes PrefixOpen Encodable
open OracleBlocks (Generated)
open private small positive test test_comp test_iff allB allB_comp allB_iff
  unpack unpack_pr initSeg segLen segGet bitsGen odd genComp accept accept_pr
  run_complete run_sound from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
noncomputable section
universe u
variable {X : Type u} [MetricSpace X] {a : ℕ → X}

private def every (l : List ℕ) (b : ℕ → Bool) :=
  allB (fun j => b ((l[j]?).getD 0)) l.length

private theorem every_iff (l : List ℕ) (b : ℕ → Bool) :
    every l b = true ↔ ∀ k ∈ l, b k = true := by
  rw [every,allB_iff]
  constructor
  · intro h k hk
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hk
    simpa [List.getElem?_eq_getElem hj] using h j hj
  · intro h j hj
    simpa [List.getElem?_eq_getElem hj] using h l[j] (List.getElem_mem hj)

private theorem every_comp {α : Type} [Primcodable α] {l : α → List ℕ} {b : α → ℕ → Bool}
    (hl : Computable l) (hb : Computable₂ b) : Computable fun z => every (l z) (b z) :=
  allB_comp (hb.comp .fst (Computable.option_getD
    (Computable.list_getElem?.comp (hl.comp .fst) .snd) (.const 0))).to₂
    (Computable.list_length.comp hl)

private def anyOf (l : List ℕ) (b : ℕ → Bool) :=
  !(every l fun k => !(b k))

private theorem any_iff (l : List ℕ) (b : ℕ → Bool) :
    anyOf l b = true ↔ ∃ k ∈ l, b k = true := by
  simp [anyOf, ← Bool.not_eq_true, every_iff]

private theorem negComp {α : Type} [Primcodable α] {b : α → Bool}
    (hb : Computable b) : Computable fun z => !(b z) :=
  Computable.cond hb (.const false) (.const true) |>.of_eq fun z => by cases b z <;> rfl

private theorem compact [CompleteSpace X] {f : ℕ → List ℕ} (hf : ∀ n, IsNet a n (f n)) :
    IsCompact (Set.univ : Set X) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨Metric.totallyBounded_iff.mpr ?_,
    isClosed_univ.isComplete⟩
  intro r hr
  obtain ⟨n,hn⟩ := small hr
  refine ⟨_,(f n).finite_toSet.image a,?_⟩
  intro x _
  obtain ⟨i,hi,h⟩ := hf n x
  exact Set.mem_iUnion₂.mpr ⟨a i,⟨i,hi,rfl⟩,Metric.ball_subset_ball hn.le h⟩

private abbrev DistCode := ℕ × ℕ × ℕ → ℕ
private def passes (d : DistCode) (l : List ℕ) (n : ℕ) (i : ℕ) :=
  anyOf l fun k => test d i k.unpair.1 n (2^n : ℚ)⁻¹ (radius k.unpair.2)

private theorem pass_iff (d : DistCode) (l : List ℕ) (n i : ℕ) :
    passes d l n i = true ↔ ∃ k ∈ l,
      (rat (d (i,k.unpair.1,n)) : ℝ) + error n + error n < radius k.unpair.2 := by
  simp only [passes,any_iff,test_iff,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,error]

theorem marginSearch {d : DistCode}
    (hd : ∀ i j n, |(rat (d (i,j,n)) : ℝ) - dist (a i) (a j)| ≤ error n)
    (hc : IsCompact (Set.univ : Set X)) {f : ℕ → List ℕ} (hf : ∀ n, IsNet a n (f n))
    (l : List ℕ) : BasicCover a l ↔ ∃ n, every (f n) (passes d l n) = true := by
  simp only [every_iff,pass_iff]
  constructor
  · intro h
    let U := fun n => ⋃ k ∈ l, Metric.ball (a k.unpair.1) ((radius k.unpair.2 : ℝ) - 3 * error n)
    have ho : ∀ n, IsOpen (U n) := fun _ =>
      isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hu : Set.univ ⊆ ⋃ n, U n := by
      intro x _
      obtain ⟨k,hk,hx⟩ := h x
      change dist x (a k.unpair.1) < (radius k.unpair.2 : ℝ) at hx
      obtain ⟨n,hn⟩ := small (div_pos (sub_pos.mpr hx) (show (0:ℝ) < 3 by norm_num))
      exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion₂.mpr ⟨k,hk,Metric.mem_ball.mpr (by linarith)⟩⟩
    have hm : Monotone U := by
      intro n m hnm x hx
      obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
      have he : error m ≤ error n := by
        unfold error
        exact inv_anti₀ 
          (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hnm)
      exact Set.mem_iUnion₂.mpr ⟨k,hk,Metric.ball_subset_ball (by linarith) hx⟩
    obtain ⟨n,hn⟩ := hc.elim_directed_cover U ho hu hm.directed_le
    refine ⟨n,fun i _ => ?_⟩
    obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp (hn (Set.mem_univ (a i)))
    refine ⟨k,hk,?_⟩
    linarith [Metric.mem_ball.mp hx,(abs_le.mp (hd i k.unpair.1 n)).2]
  · rintro ⟨n,hn⟩ x
    obtain ⟨i,hi,hx⟩ := hf n x
    obtain ⟨k,hk,h⟩ := hn i hi
    refine ⟨k,hk,Metric.mem_ball.mpr ?_⟩
    linarith [Metric.mem_ball.mp hx,(abs_le.mp (hd i k.unpair.1 n)).1,
      dist_triangle x (a i) (a k.unpair.1)]

theorem enumerate [CompleteSpace X] (ha : Presentation a) (hn : HasNets a) :
    CompactAndEnumerable a := by
  obtain ⟨_,d,hd,he⟩ := ha
  obtain ⟨f,hf,hn⟩ := hn
  have hc := compact hn
  let l : ℕ → List ℕ := fun z => unpack z.unpair.1
  let n : ℕ → ℕ := fun z => z.unpair.2
  have hl : Computable l := unpack_pr.to_comp.comp (Computable.fst.comp .unpair)
  have hn' : Computable n := Computable.snd.comp .unpair
  let b := fun z => every (f (n z)) (passes d (l z) (n z))
  have hb : Computable b := by
    apply every_comp (hf.comp hn')
    change Computable (fun z : ℕ × ℕ => passes d (l z.1) (n z.1) z.2)
    unfold passes anyOf
    apply negComp
    apply every_comp (hl.comp .fst)
    change Computable (fun z : (ℕ × ℕ) × ℕ => !(test d z.1.2 z.2.unpair.1 (n z.1.1) (2^(n z.1.1) : ℚ)⁻¹ (radius z.2.unpair.2)))
    apply negComp
    have hk : Computable (fun z : (ℕ × ℕ) × ℕ => z.2.unpair) := Computable.unpair.comp .snd
    have ht : Computable (fun z : (ℕ × ℕ) × ℕ => n z.1.1) := hn'.comp (Computable.fst.comp .fst)
    exact test_comp hd (Computable.snd.comp .fst) (Computable.fst.comp hk) ht
      (dyadicTheorem.2.2.1.to_comp.comp ht) (radiusTheorem.2.2.to_comp.comp (Computable.snd.comp hk))
  refine ⟨hc,_,Computable.cond hb (Computable.option_some.comp hl) (.const none),?_⟩
  intro w
  rw [marginSearch he hc hn]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨Nat.pair (encode w) m,by simp [l,n,b,unpack,hm]⟩
  · rintro ⟨z,hz⟩
    cases h : b z <;> simp [h] at hz
    subst w
    exact ⟨n z,h⟩

private def query (k t : ℕ) := 2 * pairT t (k+1) + 1

private def seen (v : List Bool) (k : ℕ) :=
  anyOf (List.range v.length) fun t => (v[query k t]?).getD false

private theorem seen_iff (p : Name) (m k : ℕ) :
    seen (initSeg (bit (join ∅ (graph p))) m) k = true ↔
      ∃ t < m, query k t < m ∧ p t = k+1 := by
  rw [seen,any_iff,segLen]
  simp only [List.mem_range]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  by_cases h : query k t < m
  · rw [segGet _ h]
    simp [bit,query,odd]
    exact fun _ => h
  · rw [List.getElem?_eq_none (by rw [segLen]; omega)]
    simp [h]

private theorem seen_comp : Computable₂ seen := by
  change Computable (fun z : List Bool × ℕ => seen z.1 z.2)
  unfold seen anyOf
  apply negComp
  apply every_comp (Primrec.list_range.to_comp.comp (Computable.list_length.comp .fst))
  have hq : Primrec (fun z : (List Bool × ℕ) × ℕ => query z.1.2 z.2) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
      (pairT_pr.comp .snd (Primrec.succ.comp (Primrec.snd.comp .fst))))
  exact (negComp (Computable.option_getD
    (Computable.list_getElem?.comp (Computable.fst.comp .fst) hq.to_comp) (.const false))).to₂

private def check (f : ℕ → Option (List ℕ)) (j : ℕ) (v : List Bool) :=
  cond (f j).isSome (cond (every ((f j).getD []) (seen v)) 0 1) (1 : ℕ)

private theorem check_iff (f : ℕ → Option (List ℕ)) (j : ℕ) (p : Name) (m : ℕ) :
    check f j (initSeg (bit (join ∅ (graph p))) m) = 0 ↔
      ∃ l, f j = some l ∧ ∀ k ∈ l, ∃ t < m, query k t < m ∧ p t = k+1 := by
  unfold check
  cases f j <;> simp [every_iff,seen_iff,cond_eq_ite]

private theorem program {f : ℕ → Option (List ℕ)} (hf : Computable f) :
    ∃ e, ∀ A, (phi e A 0).Dom ↔ ∃ j m, check f j (initSeg (bit A) m) = 0 := by
  let out := fun z => check f (fstT (fstT z)) (unpack (sndT z))
  have ho : Computable out := by
    have hj := hf.comp (fstT_pr.comp fstT_pr).to_comp
    have hv : Computable (fun z => unpack (α := Bool) (sndT z)) := (unpack_pr.comp sndT_pr).to_comp
    exact Computable.cond (Primrec.option_isSome.to_comp.comp hj)
      (Computable.cond (every_comp (Computable.option_getD hj (.const []))
        (seen_comp.comp (hv.comp .fst) .snd).to₂) (.const 0) (.const 1)) (.const 1)
  have g := ((Generated.pr _ sndT_pr).pair
    ((Generated.pr _ (sndT_pr.comp sndT_pr)).bind bitsGen)).bind (genComp ho)
  obtain ⟨e,he⟩ := (OracleBlocks.generatedSearch _ g).uniform
  refine ⟨e,fun A => ?_⟩
  rw [he,OracleBlocks.search]
  refine Nat.rfind_dom.trans ?_
  simp only [Part.bind_some,Part.map_some,OracleBlocks.Machine.right,out,unpack,encodek,
    Option.getD_some,Part.mem_some_iff,eq_comm (a := true),decide_eq_true_eq]
  constructor
  · rintro ⟨z,hz,_⟩
    exact ⟨_,_,hz⟩
  · rintro ⟨j,m,h⟩
    exact ⟨pairT j m,by simpa using h,fun _ => trivial⟩

theorem semidecide (hc : CompactAndEnumerable a) : SemidecidableCoverage a := by
  classical
  obtain ⟨hc,f,hf,hen⟩ := hc
  obtain ⟨e,he⟩ := program hf
  refine ⟨e,fun p U hp => ?_⟩
  rw [he]
  simp only [check_iff]
  constructor
  · rintro ⟨j,m,l,hj,hl⟩
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨k,hk,hx⟩ := (hen l).mpr ⟨j,hj⟩ x
    obtain ⟨t,_,_,ht⟩ := hl k hk
    exact (hp x).mpr ⟨t,k,ht,hx⟩
  · rintro rfl
    let I := {z : ℕ × ℕ // p z.1 = z.2 + 1}
    let V := fun i : I => basic a i.val.2
    have hv : Set.univ ⊆ ⋃ i, V i := by
      intro x hx
      obtain ⟨t,k,ht,hk⟩ := (hp x).mp hx
      exact Set.mem_iUnion.mpr ⟨⟨(t,k),ht⟩,hk⟩
    obtain ⟨s,hs⟩ := hc.elim_finite_subcover V (fun _ => Metric.isOpen_ball) hv
    let l := s.toList.map (fun i => i.val.2)
    have hl : BasicCover a l := by
      intro x
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      exact ⟨_,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩,hx⟩
    obtain ⟨j,hj⟩ := (hen l).mp hl
    let bound := fun i : I => i.val.1 + query i.val.2 i.val.1
    refine ⟨j,s.sup bound + 1,l,hj,?_⟩
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    have hb := Finset.le_sup (f := bound) (Finset.mem_toList.mp hi)
    unfold bound at *
    exact ⟨i.val.1,by omega,by omega,i.property⟩

private theorem segComp {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → ℕ → β} {n : α → ℕ} (hp : Computable₂ p) (hn : Computable n) :
    Computable fun z => initSeg (p z) (n z) := by
  have h := Computable.nat_rec (h := fun z v => v.2 ++ [p z v.1]) hn
    (.const ([] : List β)) (Computable.list_concat.comp (Computable.snd.comp .snd)
      (hp.comp .fst (Computable.fst.comp .snd))).to₂
  apply h.of_eq
  intro z
  induction n z with
  | zero => rfl
  | succ m ih => simp [initSeg,ih]

private def balls (n i : ℕ) := dyBall i n + 1

private def success (e n z : ℕ) :=
  accept e (initSeg (bit ∅) z.unpair.1,initSeg (balls n) z.unpair.1) 0 z.unpair.2

private theorem success_comp (e : ℕ) : Computable₂ (success e) := by
  change Computable (fun z : ℕ × ℕ => success e z.1 z.2)
  have hn : Computable (fun z : ℕ × ℕ => z.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp .snd)
  have hb : Computable₂ (fun z : ℕ × ℕ => balls z.1) := by
    change Computable (fun z : (ℕ × ℕ) × ℕ => balls z.1.1 z.2)
    exact
      (Primrec.succ.comp (Primrec₂.natPair.comp .snd
        (dyadicTheorem.2.2.1.comp (Primrec.fst.comp .fst)))).to_comp
  have h0 : Computable₂ (fun _ : ℕ × ℕ => bit ∅) := by
    change Computable (fun z : (ℕ × ℕ) × ℕ => bit ∅ z.2)
    apply (Computable.const false).of_eq
    intro z
    simp [bit]
  have ht := accept_pr.to_comp.comp ((Computable.const e).pair
    (((segComp h0 hn).pair (segComp hb hn)).pair
      ((Computable.const 0).pair (Computable.snd.comp (Computable.unpair.comp .snd)))))
  exact ht.of_eq fun _ => rfl

private theorem select {b : ℕ → ℕ → Bool} (hb : Computable₂ b)
    (h : ∀ n, ∃ z, b n z = true) : ∃ g, Computable g ∧ ∀ n, b n (g n) = true := by
  let p : ℕ → ℕ →. Bool := fun n z => Part.some (b n z)
  have hp : Partrec₂ p := hb.partrec
  have hd (n) : (Nat.rfind (p n)).Dom := by
    obtain ⟨z,hz⟩ := h n
    exact Nat.rfind_dom.mpr ⟨z,Part.mem_some_iff.mpr hz.symm,fun _ => trivial⟩
  exact ⟨_,(Partrec.rfind hp).of_eq_tot (fun n => Part.get_mem (hd n)),
    fun n => (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (hd n)))).symm⟩

theorem extractNets (ha : DenseRange a) (hs : SemidecidableCoverage a) : HasNets a := by
  obtain ⟨e,he⟩ := hs
  have total (n : ℕ) : ∃ z, success e n z = true := by
    have ho : OpenName a (balls n) Set.univ := by
      intro x
      obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp ha x _ (positive n)
      exact iff_of_true (Set.mem_univ _) ⟨i,_,rfl,(dyBall_mem i n x).mpr hi⟩
    obtain ⟨m,s,h⟩ := run_complete ∅ (balls n) e 0 ((he _ _ ho).mpr rfl)
    exact ⟨Nat.pair m s,by simpa only [success,Nat.unpair_pair] using h⟩
  obtain ⟨g,hg,h⟩ := select (success_comp e) total
  refine ⟨_,Primrec.list_range.to_comp.comp (Computable.fst.comp (Computable.unpair.comp hg)),?_⟩
  intro n
  let m := (g n).unpair.1
  let w := initSeg (balls n) m
  let q := fun i => if i < m then balls n i else 0
  have hw : w.length = m := segLen _ _
  have hq : ∀ j (hj : j < w.length), q j = w[j] := by
    intro j hj
    have hj' : j < m := hw ▸ hj
    rw [show q j = balls n j by simp [q,hj']]
    exact Option.some.inj ((segGet (balls n) hj').symm.trans (List.getElem?_eq_getElem hj))
  have hr := run_sound ∅ q w hq e 0 (g n).unpair.2 (by rw [hw]; exact h n)
  let U := {x | ∃ i k, q i = k+1 ∧ x ∈ basic a k}
  have hu := (he q U (fun _ => Iff.rfl)).mp hr
  intro x
  have hx : x ∈ U := hu.symm ▸ Set.mem_univ x
  obtain ⟨i,k,hi,hx⟩ := hx
  by_cases him : i < m
  · simp [q,him,balls] at hi
    subst k
    exact ⟨i,List.mem_range.mpr him,(dyBall_mem i n x).mp hx⟩
  · simp [q,him] at hi

theorem equivalence : equivalenceSpec.{u} := by
  intro X inst complete a ha
  exact ⟨⟨enumerate ha,fun h => extractNets ha.1 (semidecide h)⟩,
    ⟨fun h => semidecide (enumerate ha h),extractNets ha.1⟩⟩

end
end PC2D1.FND05.NetCoverage
