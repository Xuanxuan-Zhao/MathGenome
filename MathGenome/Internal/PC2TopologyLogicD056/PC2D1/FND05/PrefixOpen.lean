import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PrefixOpen
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.MetricNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

namespace PC2D1.FND05.PrefixOpen
open MetricNames Oracle FND04 PairData Pair RationalCodes Encodable
open OracleBlocks (Generated Uniform iteration)
noncomputable section
universe u
variable {X : Type u} [MetricSpace X] {a : ℕ → X}

private theorem small {r : ℝ} (hr : 0 < r) : ∃ n, error n < r := by
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one hr (show (2 : ℝ)⁻¹ < 1 by norm_num)
  exact ⟨n, by simpa [error, inv_pow] using h⟩

private theorem positive (n) : 0 < error n := by unfold error; positivity

theorem permits_iff (ha : DenseRange a) (w : List ℕ) (x : X) :
    x ∈ permits a w ↔ ∀ j (h : j < w.length), dist (a w[j]) x < error j := by
  constructor
  · rintro ⟨p,hp,hw⟩ j hj
    rw [← hw j hj]
    exact hp j
  · intro h
    choose p hp using fun j => Metric.denseRange_iff.mp ha x _ (positive j)
    refine ⟨fun j => if hj : j < w.length then w[j] else p j, ?_, fun j hj => dite_eq_left hj⟩
    intro j
    dsimp only
    split
    · exact h j ‹_›
    · rw [dist_comm]; exact hp j

private abbrev Approx := ℕ × ℕ × ℕ → ℕ

private def test (d : Approx) (i j n : ℕ) (r t : ℚ) :=
  decide (rat (d (i,j,n)) + (2^n : ℚ)⁻¹ + r < t)

private theorem test_comp {α : Type} [Primcodable α] {d : Approx} (hd : Computable d)
    {i j n : α → ℕ} {r t : α → ℚ} (hi : Computable i) (hj : Computable j)
    (hn : Computable n) (hr : Computable fun z => code (r z))
    (ht : Computable fun z => code (t z)) :
    Computable fun z => test d (i z) (j z) (n z) (r z) (t z) := by
  obtain ⟨_,_,add,_,_,_,_,_,lt,_⟩ := arithmeticTheorem
  have dy := dyadicTheorem.2.2.1.to_comp.comp hn
  have h := add.to_comp.comp (hd.comp (hi.pair (hj.pair hn))) dy
  apply (lt.decide.to_comp.comp (add.to_comp.comp h hr) ht).of_eq
  intro z
  simp only [rat_code,test]

private theorem test_iff (d : Approx) (i j n : ℕ) (r t : ℚ) :
    test d i j n r t = true ↔ (rat (d (i,j,n)) : ℝ) + error n + r < t := by
  rw [test, decide_eq_true_eq, ← Rat.cast_lt (K := ℝ)]
  simp [error]

private theorem genComp {f : ℕ → ℕ} (hf : Computable f) :
    Generated (fun _ x => Part.some (f x)) := by
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ hf.partrec
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  exact Uniform.generated ⟨k e,fun A x => ((hk e).2 (full A) x).trans (congrFun he x)⟩

private theorem odd (A : Set ℕ) (p : Name) (n i : ℕ) :
    2 * pairT n i + 1 ∈ join A (graph p) ↔ p n = i := by
  simp only [join, Set.mem_union, Set.mem_image, graph, Set.mem_range]
  constructor
  · rintro (⟨j,_,h⟩ | ⟨_,⟨j,rfl⟩,h⟩)
    · omega
    have eq : pairT j (p j) = pairT n i := by omega
    have e := congrArg fstT eq
    simp at e
    subst j
    simpa using congrArg sndT eq
  · rintro rfl
    exact Or.inr ⟨_,⟨n,rfl⟩,rfl⟩

private def checkBall (d : Approx) (z : ℕ) :=
  test d (sndT (sndT z)) (fstT z).unpair.1 (fstT (sndT z))
    (2 ^ fstT (sndT z) : ℚ)⁻¹ (radius (fstT z).unpair.2)

private theorem checkComp {d : Approx} (hd : Computable d) : Computable (checkBall d) :=
  test_comp hd (sndT_pr.comp sndT_pr).to_comp
    (Primrec.fst.comp (Primrec.unpair.comp fstT_pr)).to_comp
    (fstT_pr.comp sndT_pr).to_comp
    (dyadicTheorem.2.2.1.comp (fstT_pr.comp sndT_pr)).to_comp
    (radiusTheorem.2.2.comp (Primrec.snd.comp (Primrec.unpair.comp fstT_pr))).to_comp

theorem ballTheorem : ballSpec.{u} := by
  intro X inst a ha
  obtain ⟨_,d,hd,he⟩ := ha
  have ask := (Generated.pr _ (Primrec.succ.comp
    (Primrec.nat_mul.comp (.const 2) sndT_pr))).bind Generated.ask
  let c := fun z => cond (checkBall d (fstT z)) (if sndT z = 1 then 0 else 1) (1 : ℕ)
  have hc : Computable c := Computable.cond ((checkComp hd).comp fstT_pr.to_comp)
    (Primrec.ite (Primrec.eq.comp sndT_pr (.const 1)) (.const 0) (.const 1)).to_comp (.const 1)
  obtain ⟨e,h⟩ := (OracleBlocks.generatedSearch _
    (((Generated.pr _ Primrec.id).pair ask).bind (genComp hc))).uniform
  refine ⟨e,?_⟩
  intro A k x p hp
  rw [h, OracleBlocks.search]
  refine Nat.rfind_dom.trans ?_
  have aux (z : ℕ) : c (pairT (pairT k z) (characteristic (join A (graph p)) (2*z+1))) = 0 ↔
      p (fstT z) = sndT z ∧ checkBall d (pairT k z) = true := by
    obtain ⟨n,i,hz⟩ : ∃ n i, z = pairT n i := ⟨_,_,(reconstruction z).1.symm⟩
    subst z
    cases hh : checkBall d (pairT k (pairT n i)) <;>
      simp [c,hh,characteristic,bit,odd]
  simp only [Part.bind_some, Part.map_some, id_eq, Nat.succ_eq_add_one, OracleBlocks.Machine.right,
    Part.mem_some_iff, eq_comm (a := true), decide_eq_true_eq, aux]
  change _ ↔ dist x (a k.unpair.1) < (radius k.unpair.2 : ℝ)
  constructor
  · rintro ⟨z,⟨hz,ht⟩,_⟩
    simp only [checkBall, OracleBlocks.Machine.right, OracleBlocks.Machine.left, ← hz,
      test_iff, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] at ht
    let n := fstT z
    have hl := (abs_le.mp (he (p n) k.unpair.1 n)).1
    have hx := hp n
    rw [dist_comm] at hx
    unfold error at *
    linarith [dist_triangle x (a (p n)) (a k.unpair.1)]
  · intro hx
    obtain ⟨n,hn⟩ := small (show 0 < ((radius k.unpair.2 : ℝ) - dist x (a k.unpair.1))/4 by linarith)
    refine ⟨pairT n (p n), ⟨by simp, ?_⟩, fun _ => trivial⟩
    simp only [checkBall, OracleBlocks.Machine.right, OracleBlocks.Machine.left,
      test_iff, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
    have hu := (abs_le.mp (he (p n) k.unpair.1 n)).2
    have hh := hp n
    unfold error at *
    linarith [dist_triangle (a (p n)) x (a k.unpair.1)]

private def allB (b : ℕ → Bool) (m : ℕ) :=
  Nat.rec (motive := fun _ => Bool) true (fun j v => cond (b j) v false) m

private theorem allB_iff (b : ℕ → Bool) (m : ℕ) :
    allB b m = true ↔ ∀ j < m, b j = true := by
  induction m with
  | zero => simp [allB]
  | succ m ih =>
    change cond (b m) (allB b m) false = true ↔ _
    rw [Nat.forall_lt_succ_right, ← ih]
    cases b m <;> simp

private theorem allB_comp {α : Type} [Primcodable α] {b : α → ℕ → Bool} {m : α → ℕ}
    (hb : Computable₂ b) (hm : Computable m) : Computable fun z => allB (b z) (m z) :=
  Computable.nat_rec (h := fun z v => cond (b z v.1) v.2 false) hm (.const true)
    (Computable.cond (hb.comp .fst (Computable.fst.comp .snd))
      (Computable.snd.comp .snd) (.const false)).to₂

private def fits (d : Approx) (w : List ℕ) (t j : ℕ) :=
  test d ((w[j]?).getD 0) t.unpair.1 t.unpair.2
    (2 ^ t.unpair.2 : ℚ)⁻¹ (2 ^ j : ℚ)⁻¹

def dyBall (i n : ℕ) := Nat.pair i (code (2 ^ n : ℚ)⁻¹)

theorem dyBall_mem (i n : ℕ) (x : X) :
    x ∈ basic a (dyBall i n) ↔ dist x (a i) < error n := by
  simp [basic,dyBall,radiusTheorem.2.1 _ (show 0 < (2 ^ n : ℚ)⁻¹ by positivity),
    Metric.mem_ball,error]

private def emit (d : Approx) (w : List ℕ) (t : ℕ) : ℕ :=
  cond (allB (fits d w t) w.length) (dyBall t.unpair.1 t.unpair.2 + 1) 0

private theorem emit_comp {d : Approx} (hd : Computable d) : Computable₂ (emit d) := by
  have h : Computable₂ (fun z : List ℕ × ℕ => fits d z.1 z.2) := by
    have ht : Computable (fun z : (List ℕ × ℕ) × ℕ => z.1.2.unpair) :=
      Computable.unpair.comp (Computable.snd.comp .fst)
    have hn := Computable.snd.comp ht
    have dy := dyadicTheorem.2.2.1.to_comp
    exact test_comp hd (Computable.option_getD
      (Computable.list_getElem?.comp (Computable.fst.comp .fst) .snd) (.const 0))
      (Computable.fst.comp ht) hn (dy.comp hn) (dy.comp .snd)
  have hu : Primrec (fun z : List ℕ × ℕ => z.2.unpair) := Primrec.unpair.comp .snd
  exact Computable.cond (allB_comp h (Computable.list_length.comp .fst))
    (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp hu)
      (dyadicTheorem.2.2.1.comp (Primrec.snd.comp hu)))).to_comp (.const 0)

private theorem margin (m : ℕ) (f : ℕ → ℝ) (hf : ∀ j < m, 0 < f j) :
    ∃ r : ℝ, 0 < r ∧ ∀ j < m, r ≤ f j := by
  induction m with
  | zero => exact ⟨1,zero_lt_one,by simp⟩
  | succ m ih =>
    obtain ⟨r,hr,h⟩ := ih fun j hj => hf j (by omega)
    refine ⟨min r (f m),lt_min hr (hf m (by omega)),fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · exact (min_le_left ..).trans (h j hj)
    · exact min_le_right ..

theorem prefixTheorem : prefixSpec.{u} := by
  intro X inst a ha
  obtain ⟨ha,d,hd,he⟩ := ha
  refine ⟨permits_iff ha,Set.eq_univ_of_forall (fun x => (permits_iff ha [] x).2 (by simp)),
    emit d,emit_comp hd,?_⟩
  intro w x
  rw [permits_iff ha]
  constructor
  · intro hx
    obtain ⟨r,hr,hm⟩ := margin w.length
      (fun j => error j - dist (a ((w[j]?).getD 0)) x) (by
        intro j hj
        simpa [List.getElem?_eq_getElem hj] using sub_pos.mpr (hx j hj))
    obtain ⟨n,hn⟩ := small (show 0 < r/4 by positivity)
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp ha x _ (positive n)
    refine ⟨Nat.pair i n,dyBall i n,?_,(dyBall_mem ..).2 hi⟩
    have h : allB (fits d w (Nat.pair i n)) w.length = true := by
      apply (allB_iff ..).2
      intro j hj
      simp only [fits,Nat.unpair_pair,test_iff,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat]
      let l := (w[j]?).getD 0
      have hu := (abs_le.mp (he l i n)).2
      have hmargin := hm j hj
      unfold error at *
      linarith [dist_triangle (a l) x (a i)]
    simp [emit,h]
  · rintro ⟨t,k,ht,hx⟩ j hj
    unfold emit at ht
    cases h : allB (fits d w t) w.length <;> simp [h] at ht
    subst k
    have hi := (dyBall_mem ..).1 hx
    have hh := (allB_iff ..).1 h j hj
    simp only [fits,List.getElem?_eq_getElem hj,Option.getD_some,test_iff,
      Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat] at hh
    have hl := (abs_le.mp (he w[j] t.unpair.1 t.unpair.2)).1
    rw [dist_comm] at hi
    unfold error at *
    linarith [dist_triangle (a w[j]) (a t.unpair.1) x]

private def initSeg {α : Type} (p : ℕ → α) : ℕ → List α
  | 0 => []
  | n+1 => initSeg p n ++ [p n]

private theorem segLen {α : Type} (p : ℕ → α) (n : ℕ) : (initSeg p n).length = n := by
  induction n <;> simp [initSeg, *]

private theorem segGet {α : Type} (p : ℕ → α) {n i : ℕ} (hi : i < n) :
    (initSeg p n)[i]? = some (p i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [initSeg]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · rw [List.getElem?_append_left (by simpa [segLen] using hi),ih hi]
    · rw [List.getElem?_append_right (by simp [segLen])]
      simp [segLen]

private def unpack {α : Type} [Encodable α] (n : ℕ) : List α :=
  (decode (α := List α) n).getD []

private theorem unpack_pr {α : Type} [Primcodable α] : Primrec (unpack (α := α)) :=
  Primrec.option_getD.comp Primrec.decode (.const [])

private def push (z : ℕ) :=
  encode ((unpack (α := Bool) (fstT z)) ++ [decide (sndT z = 1)])

private theorem push_pr : Primrec push :=
  Primrec.encode.comp (Primrec.list_concat.comp (unpack_pr.comp fstT_pr)
    (Primrec.eq.comp sndT_pr (.const 1)).decide)

private theorem bitsGen :
    Generated fun A n => Part.some (encode (initSeg (bit A) n)) := by
  let g : OracleBlocks.Family := fun _ _ => Part.some (encode ([] : List Bool))
  let step : OracleBlocks.Family := fun A z =>
    Part.some (push (pairT (sndT (sndT z)) (characteristic A (fstT (sndT z)))))
  have hg : Generated g := .pr _ (.const _)
  have hs : Generated step := by
    have read := (Generated.pr _ (fstT_pr.comp sndT_pr)).bind Generated.ask
    simpa only [Part.bind_some,Part.map_some] using
      (((Generated.pr _ (sndT_pr.comp sndT_pr)).pair read).bind (.pr _ push_pr))
  have hi (A : Set ℕ) (n : ℕ) :
      iteration g step A 0 n = Part.some (encode (initSeg (bit A) n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iteration,ih,Part.bind_some]
      simp [step,push,unpack,encodek,characteristic,initSeg]
  have hh := (Generated.pr _ (pairT_pr.comp (.const 0) Primrec.id)).bind
    (OracleBlocks.generatedIteration _ _ hg hs)
  simpa only [Part.bind_some,OracleBlocks.Machine.left,OracleBlocks.Machine.right,hi,id_eq] using hh

private def answers (v : List Bool × List ℕ) (i : ℕ) : Option Bool :=
  if i % 2 = 0 then v.1[i/2]?
  else v.2[fstT (i/2)]?.map fun j => decide (j = sndT (i/2))

private theorem answers_pr : Primrec₂ answers := by
  have div : Primrec (fun z : (List Bool × List ℕ) × ℕ => z.2 / 2) :=
    Primrec.nat_div.comp .snd (.const 2)
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 2)) (.const 0))
    (Primrec.list_getElem?.comp (Primrec.fst.comp .fst) div)
    (Primrec.option_map (Primrec.list_getElem?.comp (Primrec.snd.comp .fst) (fstT_pr.comp div))
      (Primrec.eq.decide.comp .snd ((sndT_pr.comp div).comp .fst)).to₂)

private def accept (e : ℕ) (v : List Bool × List ℕ) (k s : ℕ) :=
  (bounded e (answers v) k s).isSome

private theorem accept_pr :
    Primrec fun z : ℕ × (List Bool × List ℕ) × ℕ × ℕ => accept z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  apply (Primrec.option_isSome.comp (output_pr.comp (Oracle.uniform answers answers_pr).2)).of_eq
  intro z
  rw [(correspondence ..).2]
  rfl

private theorem even (A B : Set ℕ) (n : ℕ) : 2*n ∈ join A B ↔ n ∈ A := by
  simp only [join,Set.mem_union,Set.mem_image]
  constructor
  · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
    · rwa [show n = i by omega]
    · omega
  · exact fun h => Or.inl ⟨n,h,rfl⟩

private theorem full_eq (A : Set ℕ) (p : Name) (i : ℕ) :
    full (join A (graph p)) i = if i % 2 = 0 then some (bit A (i/2))
    else some (decide (p (fstT (i/2)) = sndT (i/2))) := by
  unfold full bit
  split
  · congr 1
    apply decide_eq_decide.mpr
    exact (show i ∈ join A (graph p) ↔ 2*(i/2) ∈ join A (graph p) by
      rw [show 2*(i/2) = i by omega]).trans (even ..)
  · congr 1
    apply decide_eq_decide.mpr
    apply Iff.trans _ (odd A p (fstT (i/2)) (sndT (i/2)))
    rw [(reconstruction _).1,show 2*(i/2)+1 = i by omega]

private theorem run_sound (A : Set ℕ) (p : Name) (w : List ℕ)
    (hw : ∀ j (h : j < w.length), p j = w[j]) (e k s : ℕ)
    (h : accept e (initSeg (bit A) w.length,w) k s = true) :
    (phi e (join A (graph p)) k).Dom := by
  let b := answers (initSeg (bit A) w.length,w)
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h
  have hy' : y ∈ eval e b k := (mem_eval_iff ..).2 ⟨s,hy⟩
  obtain ⟨t,l,hv,hl⟩ := (exactness.2.2 ..).1 hy'
  apply Part.dom_iff_mem.mpr
  refine ⟨y,(exactness.2.2 ..).2 ⟨t,l,hv,?_⟩⟩
  rintro ⟨i,v⟩ hi
  have hh := hl _ hi
  change answers (initSeg (bit A) w.length,w) i = some v at hh
  change full (join A (graph p)) i = some v
  rw [full_eq]
  unfold answers at hh
  split at hh <;> rename_i he <;> simp only [he,↓reduceIte] at *
  · obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hh
    rw [segLen] at hj
    rwa [segGet _ hj] at hh
  · cases hg : w[fstT (i/2)]? with
    | none => simp [hg] at hh
    | some j =>
      obtain ⟨hj,heq⟩ := List.getElem?_eq_some_iff.mp hg
      rw [hw _ hj,heq]
      simpa only [hg,Option.map_some] using hh

private theorem run_complete (A : Set ℕ) (p : Name) (e k : ℕ)
    (h : (phi e (join A (graph p)) k).Dom) :
    ∃ n s, accept e (initSeg (bit A) n,initSeg p n) k s = true := by
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp h
  obtain ⟨s,l,hv,hl⟩ := (exactness.2.2 ..).1 hy
  refine ⟨use l,s,Option.isSome_iff_exists.mpr ⟨y,((verify_iff _ _ _ _ l _).1 ⟨hv,?_⟩).1⟩⟩
  rintro ⟨i,v⟩ hi
  have hh := hl _ hi
  change full (join A (graph p)) i = some v at hh
  have hi' : i < use l := lt_use hi
  have h₁ : i/2 < use l := by omega
  have h₂ := lt_of_le_of_lt (reconstruction (i/2)).2.1 h₁
  rw [full_eq] at hh
  simpa only [answers,segGet _ h₁,segGet _ h₂,Option.map_some] using hh

private def word (z : ℕ) : List ℕ := unpack (fstT (sndT (sndT z)))

private def stream (f : List ℕ → ℕ → ℕ) (z : ℕ) (v : List Bool) :=
  cond (accept (fstT z) (v,word z) (fstT (sndT z)) (fstT (sndT (sndT (sndT z)))))
    (f (word z) (sndT (sndT (sndT (sndT z))))) 0

private theorem stream_gen {f : List ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    Generated fun A z => Part.some (stream f z (initSeg (bit A) (word z).length)) := by
  have hw : Primrec word := unpack_pr.comp (fstT_pr.comp (sndT_pr.comp sndT_pr))
  let out := fun u => stream f (fstT u) (unpack (sndT u))
  have ho : Computable out := by
    have hz := sndT_pr.comp fstT_pr
    have ht := sndT_pr.comp (sndT_pr.comp hz)
    have hw' := hw.comp fstT_pr
    exact Computable.cond (accept_pr.comp ((fstT_pr.comp fstT_pr).pair
      (((unpack_pr.comp sndT_pr).pair hw').pair
        ((fstT_pr.comp hz).pair (fstT_pr.comp ht))))).to_comp
      (hf.comp hw'.to_comp (sndT_pr.comp ht).to_comp) (.const 0)
  have hb := (Generated.pr _ (Primrec.list_length.comp hw)).bind bitsGen
  simpa only [Part.bind_some,Part.map_some,id_eq,out,OracleBlocks.Machine.left,
    OracleBlocks.Machine.right,unpack,encodek,Option.getD_some] using
    (((Generated.pr _ Primrec.id).pair hb).bind (genComp ho))

theorem convertTheorem : convertSpec.{u} := by
  intro X inst a ha
  obtain ⟨f,hf,hopen⟩ := (prefixTheorem a ha).2.2
  obtain ⟨d,hd⟩ := (stream_gen hf).uniform
  refine ⟨d,?_⟩
  intro A e k U hU
  let q := fun z => stream f z (initSeg (bit A) (word z).length)
  refine ⟨q,fun z => Part.eq_some_iff.mp (hd A z),?_⟩
  have eq (w : List ℕ) (s t : ℕ) :
      q (pairT e (pairT k (pairT (encode w) (pairT s t)))) =
        cond (accept e (initSeg (bit A) w.length,w) k s) (f w t) 0 := by
    simp [q,stream,word,unpack,encodek]
  intro x
  constructor
  · intro hx
    choose p hp using fun j => Metric.denseRange_iff.mp ha.1 x _ (positive j)
    have hv : Valid a p x := fun j => by rw [dist_comm]; exact hp j
    obtain ⟨n,s,hs⟩ := run_complete A p e k ((hU x p hv).2 hx)
    have hxw : x ∈ permits a (initSeg p n) := by
      refine ⟨p,hv,fun j hj => ?_⟩
      have hj' := hj
      rw [segLen] at hj'
      exact Option.some.inj ((segGet p hj').symm.trans (List.getElem?_eq_getElem hj))
    obtain ⟨t,b,ht,hb⟩ := (hopen _ x).1 hxw
    refine ⟨pairT (encode (initSeg p n)) (pairT s t),b,?_,hb⟩
    dsimp only
    rw [eq,segLen,hs]
    exact ht
  · rintro ⟨z,b,hz,hb⟩
    let w : List ℕ := unpack (fstT z)
    change q (pairT e (pairT k z)) = b + 1 at hz
    simp only [q,stream,word,OracleBlocks.Machine.left,OracleBlocks.Machine.right] at hz
    change cond (accept e (initSeg (bit A) w.length,w) k (fstT (sndT z)))
      (f w (sndT (sndT z))) 0 = b+1 at hz
    cases h : accept e (initSeg (bit A) w.length,w) k (fstT (sndT z)) with
    | false => simp [h] at hz
    | true =>
      have ht : f w (sndT (sndT z)) = b+1 := by simpa [h] using hz
      obtain ⟨p,hp,hw⟩ := (hopen w x).2 ⟨_,b,ht,hb⟩
      exact (hU x p hp).1 (run_sound A p w hw e k _ h)

end
end PC2D1.FND05.PrefixOpen
