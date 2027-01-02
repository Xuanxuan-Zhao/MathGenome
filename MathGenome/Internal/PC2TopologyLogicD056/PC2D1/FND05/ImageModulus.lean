import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ImageModulus
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.NetCoverage
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.ImageModulus
open MetricNames CompactData RationalCodes Oracle PrefixOpen FND04 PairData Pair Encodable
open private small positive test test_comp test_iff full_eq unpack unpack_pr genComp
  from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
open private compact every every_comp every_iff anyOf any_iff negComp from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.NetCoverage
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  {a : ℕ → X} {b : ℕ → Y} {f : X → Y}

private abbrev Args := ℕ × ℕ × ℕ
private abbrev Data := Args → ℕ

private theorem sim {α : Type} [Primcodable α] {g : α → Answers} (hg : Primrec₂ g) :
    Primrec fun z : ℕ × α × ℕ × ℕ => bounded z.1 (g z.2.1) z.2.2.1 z.2.2.2 := by
  apply (output_pr.comp (Oracle.uniform g hg).2).of_eq
  intro z
  exact (correspondence ..).2

private theorem emptySim :
    Primrec fun z : Args => bounded z.1 (full ∅) z.2.1 z.2.2 := by
  have h : Primrec₂ (fun _ : ℕ => full ∅) := by
    apply (Primrec.const (α := ℕ × ℕ) (some false)).of_eq
    intro z
    simp [full,bit]
  have hh := (sim h).comp ((Primrec.fst : Primrec (@Prod.fst ℕ (ℕ × ℕ))).pair ((Primrec.const 0).pair .snd))
  exact hh.of_eq fun _ => rfl

private def oracleAt (i : ℕ) := join ∅ (graph fun _ => i)
private theorem pointSim : Primrec₂ fun z : Args => bounded z.1 (full (oracleAt z.2.1)) z.2.2 := by
  have h : Primrec₂ (fun i => full (oracleAt i)) := by
    change Primrec fun z : ℕ × ℕ => full (oracleAt z.1) z.2
    apply (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 2)) (.const 0))
      (.const (some false)) (Primrec.option_some.comp (Primrec.eq.decide.comp .fst
        (sndT_pr.comp (Primrec.nat_div.comp .snd (.const 2)))))).of_eq
    intro z
    simp [oracleAt,full_eq,bit]
  exact ((sim h).comp ((Primrec.fst.comp .fst).pair
    (((Primrec.fst.comp .snd).comp .fst).pair (((Primrec.snd.comp .snd).comp .fst).pair .snd)))).to₂

private def point (z : Args) :=
  Nat.rfindOpt (bounded z.1 (full (oracleAt z.2.1)) z.2.2)

private theorem point_correct {e : ℕ} (he : Realizes a b ∅ e f) :
    ∃ p : ℕ × ℕ → ℕ, Computable p ∧ (∀ i, Valid b (fun n => p (i,n)) (f (a i))) ∧
      ∀ i n, p (i,n) ∈ point (e,i,n) := by
  choose q hq hv using fun i => he (a i) (fun _ => i)
    (fun n => by simpa using positive n)
  have mem (i n) : q i n ∈ point (e,i,n) := by
    have hh := (mem_eval_iff ..).mp (hq i n)
    have hd : (point (e,i,n)).Dom := Nat.rfindOpt_dom.mpr (by
      obtain ⟨s,hs⟩ := hh
      exact ⟨s,_,hs⟩)
    have h := Part.get_mem hd
    obtain ⟨s,hs⟩ := Nat.rfindOpt_spec h
    rwa [Part.mem_unique (hq i n) ((mem_eval_iff ..).mpr ⟨s,hs⟩)]
  exact ⟨fun z => q z.1 z.2, ((Partrec.rfindOpt pointSim.to_comp).comp
    ((Computable.const e).pair Computable.id)).of_eq_tot (fun z => mem z.1 z.2),hv,mem⟩

private abbrev Witness := ℕ × ℕ × ℕ × ℕ
private def readW (w : ℕ) : Witness := (decode w).getD default
private theorem readPR : Primrec readW := Primrec.option_getD.comp Primrec.decode (.const _)

private def listed (e n : ℕ) (w : Witness) :=
  decide (bounded e (full ∅) (pairT (dyBall w.1 (n+2)) w.2.1) w.2.2.1 = some (w.2.2.2+1))

private theorem listedPR : Primrec fun z : ℕ × ℕ × Witness => listed z.1 z.2.1 z.2.2 := by
  have w : Primrec (fun z : ℕ × ℕ × Witness => z.2.2) := Primrec.snd.comp .snd
  have k := Primrec.snd.comp w
  have t := Primrec.snd.comp k
  have j := Primrec₂.natPair.comp (Primrec.fst.comp w)
    (dyadicTheorem.2.2.1.comp (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 2)))
  have hh := Primrec.eq.decide.comp (emptySim.comp (Primrec.fst.pair
    ((pairT_pr.comp j (Primrec.fst.comp k)).pair (Primrec.fst.comp t))))
    (Primrec.option_some.comp (Primrec.succ.comp (Primrec.snd.comp t)))
  exact hh.of_eq fun _ => rfl

private def good (d : Data) (e n m i w : ℕ) :=
  let v := readW w
  let k := v.2.2.2
  cond (listed e n v)
    (test d i k.unpair.1 m (2^m : ℚ)⁻¹ (radius k.unpair.2)) false

private def passes (d : Data) (e n m i : ℕ) :=
  anyOf (List.range m) (good d e n m i)

private theorem passes_iff (d : Data) (e n m i : ℕ) :
    passes d e n m i = true ↔ ∃ w < m, listed e n (readW w) = true ∧
      let k := (readW w).2.2.2
      (rat (d (i,k.unpair.1,m)) : ℝ) + error m + error m < radius k.unpair.2 := by
  simp only [passes,any_iff,List.mem_range,good]
  apply exists_congr
  intro w
  cases h : listed e n (readW w) <;> simp [test_iff,error]

private theorem passes_comp {α : Type} [Primcodable α] {d : Data} (hd : Computable d)
    {e n m i : α → ℕ} (he : Computable e) (hn : Computable n)
    (hm : Computable m) (hi : Computable i) :
    Computable fun z => passes d (e z) (n z) (m z) (i z) := by
  unfold passes anyOf
  apply negComp
  apply every_comp (Primrec.list_range.to_comp.comp hm)
  change Computable fun z : α × ℕ => !(good d (e z.1) (n z.1) (m z.1) (i z.1) z.2)
  apply negComp
  have w : Computable fun z : α × ℕ => readW z.2 := readPR.to_comp.comp .snd
  have k := Computable.unpair.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp w)))
  have t := hm.comp (Computable.fst : Computable (@Prod.fst α ℕ))
  have hh := Computable.cond (listedPR.to_comp.comp ((he.comp .fst).pair ((hn.comp .fst).pair w)))
    (test_comp hd (hi.comp .fst) (Computable.fst.comp k) t
      (dyadicTheorem.2.2.1.to_comp.comp t)
      (radiusTheorem.2.2.to_comp.comp (Computable.snd.comp k))) (.const false)
  exact hh.of_eq fun _ => rfl

private def attempt (d : Data) (z : Args) (w : ℕ) : Option (ℕ × List ℕ) :=
  let m := w.unpair.1
  let o := bounded z.2.1 (full ∅) (m+1) w.unpair.2
  let l := unpack (α := ℕ) (o.getD 0)
  cond o.isSome (cond (every l (passes d z.1 z.2.2 m)) (some (m+1,l)) none) none

private theorem attempt_comp {d : Data} (hd : Computable d) : Computable₂ (attempt d) := by
  change Computable fun z : Args × ℕ => attempt d z.1 z.2
  have u : Computable fun z : Args × ℕ => z.2.unpair := Computable.unpair.comp .snd
  have m := Computable.fst.comp u
  have t := Computable.succ.comp m
  have o := emptySim.to_comp.comp (((Computable.fst.comp .snd).comp .fst).pair
    (t.pair (Computable.snd.comp u)))
  have l := (unpack_pr (α := ℕ)).to_comp.comp (Computable.option_getD o (.const 0))
  apply Computable.cond (Primrec.option_isSome.to_comp.comp o) _ (.const none)
  apply Computable.cond _ (Computable.option_some.comp (t.pair l)) (.const none)
  apply every_comp l
  exact (passes_comp hd ((Computable.fst.comp .fst).comp .fst)
    (((Computable.snd.comp .snd).comp .fst).comp .fst) (m.comp .fst) .snd).to₂

private def accurate (a : ℕ → X) (d : Data) :=
  ∀ i j n, |(rat (d (i,j,n)) : ℝ) - dist (a i) (a j)| ≤ error n

private theorem cover {d : Data} (hd : accurate a d) (hc : IsCompact (Set.univ : Set X))
    (hb : DenseRange b) {e : ℕ} (he : D02_01.NamesPreimages a b ∅ e f) (n : ℕ) :
    ∃ m, ∀ i, passes d e n m i = true := by
  obtain ⟨q,hq,hf⟩ := he
  let ball := fun (m k : ℕ) => Metric.ball (a k.unpair.1) ((radius k.unpair.2 : ℝ) - 3 * error m)
  let U := fun m : ℕ => ⋃ w < m, ⋃ (_ : listed e n (readW w) = true), ball m (readW w).2.2.2
  have ho : ∀ m, IsOpen (U m) := fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hu : Set.univ ⊆ ⋃ m, U m := by
    intro x _
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hb (f x) _ (positive (n+2))
    obtain ⟨t,k,hk,hx⟩ := (hf (dyBall j (n+2)) x).mp ((dyBall_mem ..).mpr hj)
    have hv := hq (pairT (dyBall j (n+2)) t)
    change q _ = k+1 at hk
    rw [hk] at hv
    obtain ⟨s,hs⟩ := (mem_eval_iff ..).mp hv
    let w := encode (j,t,s,k)
    change dist x (a k.unpair.1) < (radius k.unpair.2 : ℝ) at hx
    obtain ⟨l,hl⟩ := small (div_pos (sub_pos.mpr hx) (show (0:ℝ) < 3 by norm_num))
    let m := max l (w+1)
    have hml : error m ≤ error l := inv_anti₀ (by positivity : (0:ℝ) < 2^l)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _))
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion₂.mpr ⟨w, Nat.lt_of_succ_le (le_max_right _ _),?_⟩⟩
    rw [show readW w = (j,t,s,k) by simp [w,readW]]
    exact Set.mem_iUnion.mpr ⟨decide_eq_true hs,Metric.mem_ball.mpr (by dsimp; linarith)⟩
  have hm : Monotone U := by
    intro l m hl x hx
    obtain ⟨w,hw,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨h,hx⟩ := Set.mem_iUnion.mp hx
    have hml : error m ≤ error l := inv_anti₀ (by positivity : (0:ℝ) < 2^l)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
    exact Set.mem_iUnion₂.mpr ⟨w,hw.trans_le hl,Set.mem_iUnion.mpr
      ⟨h,Metric.ball_subset_ball (by linarith) hx⟩⟩
  obtain ⟨m,hm⟩ := hc.elim_directed_cover U ho hu hm.directed_le
  refine ⟨m,fun i => (passes_iff ..).mpr ?_⟩
  obtain ⟨w,hw,hx⟩ := Set.mem_iUnion₂.mp (hm (Set.mem_univ (a i)))
  obtain ⟨h,hx⟩ := Set.mem_iUnion.mp hx
  refine ⟨w,hw,h,?_⟩
  dsimp only
  linarith [Metric.mem_ball.mp hx,(abs_le.mp (hd i (readW w).2.2.2.unpair.1 m)).2]

private theorem half (n : ℕ) : error (n+1) + error (n+1) = error n := by
  simp only [error,pow_succ,mul_inv_rev]
  ring

private theorem sound {d : Data} (hd : accurate a d) {e n m : ℕ}
    (he : D02_01.NamesPreimages a b ∅ e f) {l : List ℕ} (hl : IsNet a (m+1) l)
    (h : every l (passes d e n m) = true) :
    ∀ x y, dist x y < error (m+1) → dist (f x) (f y) < error n := by
  obtain ⟨q,hq,hf⟩ := he
  intro x y hxy
  obtain ⟨i,hi,hx⟩ := hl x
  obtain ⟨w,_,hw,ht⟩ := (passes_iff ..).mp ((every_iff ..).mp h i hi)
  generalize readW w = v at hw ht
  obtain ⟨j,t,s,k⟩ := v
  have ho : q (pairT (dyBall j (n+2)) t) = k+1 :=
    Part.mem_unique (hq _) ((mem_eval_iff ..).mpr ⟨s,of_decide_eq_true hw⟩)
  have near (z : X) (hz : dist z (a i) < error m) :
      dist (f z) (b j) < error (n+2) := by
    apply (dyBall_mem ..).mp
    apply (hf _ z).mpr
    refine ⟨t,k,ho,Metric.mem_ball.mpr ?_⟩
    dsimp only at ht
    linarith [dist_triangle z (a i) (a k.unpair.1),(abs_le.mp (hd i k.unpair.1 m)).1]
  have hx' := Metric.mem_ball.mp hx
  have h1 := near x (by linarith [half m,positive (m+1)])
  have h2 := near y (by linarith [half m,dist_triangle y x (a i),dist_comm x y])
  linarith [dist_triangle (f x) (b j) (f y),dist_comm (b j) (f y),half (n+1),half n,
    positive (n+1)]

private def search (d : Data) (z : Args) := Nat.rfindOpt (attempt d z)

private theorem search_correct {d : Data} (hd : accurate a d)
    (hc : IsCompact (Set.univ : Set X)) (hb : DenseRange b) {e r : ℕ}
    (he : D02_01.NamesPreimages a b ∅ e f) {l : ℕ → List ℕ}
    (hr : computes r ∅ (fun n => encode (l n))) (hl : ∀ n, IsNet a n (l n)) (n : ℕ) :
    ∃ m, (m,l m) ∈ search d (e,r,n) ∧
      ∀ x y, dist x y < error m → dist (f x) (f y) < error n := by
  have hd' : (search d (e,r,n)).Dom := by
    obtain ⟨m,hm⟩ := cover hd hc hb he n
    obtain ⟨s,hs⟩ := (mem_eval_iff ..).mp (hr (m+1))
    have hp := (every_iff (l (m+1)) (passes d e n m)).mpr (fun i _ => hm i)
    apply Nat.rfindOpt_dom.mpr
    refine ⟨Nat.pair m s,(m+1,l (m+1)),?_⟩
    simp [attempt,hs,unpack,hp]
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hd'
  obtain ⟨w,hw⟩ := Nat.rfindOpt_spec hv
  let m := w.unpair.1
  let s := w.unpair.2
  cases ho : bounded r (full ∅) (m+1) s with
  | none => simp [attempt,← show m = w.unpair.1 from rfl,← show s = w.unpair.2 from rfl,ho] at hw
  | some k =>
    have eq : k = encode (l (m+1)) :=
      Part.mem_unique ((mem_eval_iff ..).mpr ⟨s,ho⟩) (hr (m+1))
    subst k
    cases hp : every (l (m+1)) (passes d e n m) with
    | false => simp [attempt,← show m = w.unpair.1 from rfl,← show s = w.unpair.2 from rfl,ho,unpack,hp] at hw
    | true =>
      have eq : (m+1,l (m+1)) = v := by
        simpa [attempt,← show m = w.unpair.1 from rfl,← show s = w.unpair.2 from rfl,ho,unpack,hp] using hw
      exact ⟨m+1,eq.symm ▸ hv,sound hd he (hl _) hp⟩

theorem uniform : uniformSpec.{u,v} := by
  intro X Y instX instY complete a b ha hb
  obtain ⟨t,ht,ht'⟩ := D02_01.forward ha hb
  obtain ⟨_,d,hd,hd'⟩ := ha
  let S := fun z : Args => search d (t z.1,z.2)
  have hs : Partrec S := (Partrec.rfindOpt (attempt_comp hd)).comp ((ht.comp .fst).pair .snd)
  have hM : Partrec (fun z => (S z).map Prod.fst) := hs.map (Computable.fst.comp .snd).to₂
  have hN : Partrec (fun z => (S z).map Prod.snd) := hs.map (Computable.snd.comp .snd).to₂
  refine ⟨_,_,point,hM,hN,Partrec.rfindOpt pointSim.to_comp,?_⟩
  intro f e r l he hr hl
  have hc := compact (a := a) hl
  choose m hm h using search_correct hd' hc hb.1 (ht' ∅ f e he) hr hl
  obtain ⟨p,hp,hv,hm'⟩ := point_correct he
  have mem (n) : m n ∈ (S (e,r,n)).map Prod.fst := Part.mem_map _ (hm n)
  refine ⟨m,p,(hM.comp ((Computable.const e).pair ((Computable.const r).pair .id))).of_eq_tot mem,
    hp,h,hv,hm',fun n => ⟨mem n,Part.mem_map _ (hm n),?_⟩⟩
  rintro ⟨_,x,rfl⟩
  obtain ⟨i,hi,hx⟩ := hl (m n) x
  exact ⟨i,hi,h n _ _ hx⟩

private theorem imageDistances (hb : Presentation b) {p : ℕ × ℕ → ℕ}
    (hp : Computable p) (hv : ∀ i, Valid b (fun n => p (i,n)) (f (a i))) :
    ∃ d : Data, Computable d ∧ accurate (centers a f) d := by
  obtain ⟨_,d,hd,ha⟩ := hb
  have t : Computable (fun z : Args => z.2.2 + 2) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp .snd) (.const 2)
  refine ⟨_,hd.comp ((hp.comp (Computable.fst.pair t)).pair
    ((hp.comp ((Computable.fst.comp .snd).pair t)).pair t)),?_⟩
  intro i j n
  let x := b (p (i,n+2))
  let y := b (p (j,n+2))
  let r : ℝ := rat (d (p (i,n+2),p (j,n+2),n+2))
  change |r - dist (f (a i)) (f (a j))| ≤ error n
  have h : |r - dist x y| ≤ error (n+2) := ha _ _ _
  have hx : dist x (f (a i)) < error (n+2) := hv i _
  have hy : dist y (f (a j)) < error (n+2) := hv j _
  rw [abs_le] at h ⊢
  constructor <;> linarith [half n,half (n+1),positive (n+2),
    dist_triangle x (f (a i)) y, dist_triangle (f (a i)) (f (a j)) y,
    dist_triangle (f (a i)) x (f (a j)), dist_triangle x y (f (a j)),
    dist_comm (f (a i)) x,dist_comm (f (a j)) y]

theorem image : imageSpec.{u,v} := by
  intro X Y instX instY a b f ha hb hf
  obtain ⟨ha,complete,l,hl,hn⟩ := ha
  haveI : CompactSpace X := ⟨compact hn⟩
  have hc := isCompact_range ((D02_01.metricTheorem a b ha hb).2.1 ∅ f |>.2 hf)
  haveI : CompactSpace (Set.range f) := isCompact_iff_compactSpace.mp hc
  obtain ⟨e,he⟩ := hf
  obtain ⟨r,hr⟩ := (genComp (Primrec.encode.to_comp.comp hl)).uniform
  obtain ⟨_,_,_,_,_,_,h⟩ := uniform a b ha hb
  obtain ⟨m,p,hm,hp,hu,hv,_,hs⟩ := h f e r l he (fun n => by rw [hr]; exact Part.mem_some _) hn
  refine ⟨⟨m,hm,hu⟩,⟨⟨Metric.denseRange_iff.mpr ?_,imageDistances hb hp hv⟩,
    inferInstance,_,hl.comp hm,fun n => (hs n).2.2⟩,hc⟩
  intro x ε hε
  obtain ⟨n,hn⟩ := small hε
  obtain ⟨i,_,hi⟩ := (hs n).2.2 x
  exact ⟨i,(Metric.mem_ball.mp hi).trans hn⟩

end
end PC2D1.FND05.ImageModulus
