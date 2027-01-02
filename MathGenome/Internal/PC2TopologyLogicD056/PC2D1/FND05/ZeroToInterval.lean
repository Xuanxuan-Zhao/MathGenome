import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ZeroToInterval
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Weihrauch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RealOperations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01

namespace PC2D1.FND05.ZeroToInterval
open MetricNames RationalCodes Weihrauch RealOperations FND04.PairData FND04.Pair
open Filter Topology
noncomputable section

private def L (s : ℕ) := unitCenter (fstT s)
private def R (s : ℕ) := unitCenter (sndT s)
private def init := pairT (code 0) (code 1)

-- Stage n codes a rational point, a signed target ball tangent to zero,
-- and a position in its preimage enumeration.
private def i (n : ℕ) := fstT n
private def j (n : ℕ) := fstT (sndT n)
private def target (k : ℕ) := Nat.pair k (code |rat k|)
private def addr (n : ℕ) := pairT (target (j n)) (sndT (sndT n))
private def hit (a d : ℕ) :=
  0 < d ∧ |unitRat a - unitRat (d-1).unpair.1| < radius (d-1).unpair.2
private instance (a d : ℕ) : Decidable (hit a d) := by unfold hit; infer_instance

private def update (n s d : ℕ) :=
  if hit (i n) d ∧ unitRat (fstT s) < unitRat (i n) ∧ unitRat (i n) < unitRat (sndT s) then
    if rat (j n) < 0 then pairT (i n) (sndT s)
    else if 0 < rat (j n) then pairT (fstT s) (i n) else s
  else s

private def brackets (p : Name) : ℕ → ℕ
  | 0 => init
  | n+1 => update n (brackets p n) (p (addr n))

private theorem uQ {a : ℕ → ℕ} (h : Primrec a) : Q (fun z => unitRat (a z)) :=
  (Q.read h).clipped

private theorem hitPR {a d : ℕ → ℕ} (ha : Primrec a) (hd : Primrec d) :
    PrimrecPred (fun z => hit (a z) (d z)) := by
  have b := Primrec.unpair.comp (Primrec.nat_sub.comp hd (.const 1))
  have c := Q.read (radiusTheorem.2.2.comp (Primrec.snd.comp b))
  simp only [rat_code] at c
  exact (Primrec.nat_lt.comp (.const 0) hd).and
    (qlt ((uQ ha).sub (uQ (Primrec.fst.comp b))).absolute c)

private theorem addrPR : Primrec addr := by
  have a := fstT_pr.comp sndT_pr
  exact pairT_pr.comp (Primrec₂.natPair.comp a (Q.read a).absolute.encode)
    (sndT_pr.comp sndT_pr)

private theorem upPR {n s d : ℕ → ℕ} (hn : Primrec n) (hs : Primrec s) (hd : Primrec d) :
    Primrec (fun z => update (n z) (s z) (d z)) := by
  have a := fstT_pr.comp hn
  have b := fstT_pr.comp hs
  have c := sndT_pr.comp hs
  have r := Q.read (fstT_pr.comp (sndT_pr.comp hn))
  exact Primrec.ite ((hitPR a hd).and ((qlt (uQ b) (uQ a)).and (qlt (uQ a) (uQ c))))
    (Primrec.ite (qlt r (.const 0)) (pairT_pr.comp a c)
      (Primrec.ite (qlt (.const 0) r) (pairT_pr.comp b a) hs)) hs

private theorem bracketRuns : Runs brackets := by
  let step := fun (p : Name) z => update (fstT (sndT z)) (sndT (sndT z)) (p (addr (fstT (sndT z))))
  have h : Runs step := by
    have a := fstT_pr.comp sndT_pr
    have b := sndT_pr.comp sndT_pr
    have r := (fixed (upPR (a.comp fstT_pr) (b.comp fstT_pr) sndT_pr)).comp
      ((fixed Primrec.id).pair (readName.comp (fixed (addrPR.comp a))))
    simpa only [id,OracleBlocks.Machine.left,OracleBlocks.Machine.right] using r
  obtain ⟨⟨g,hg,eg⟩,cg⟩ := h
  constructor
  · have t := OracleBlocks.generatedIteration _ _ (.pr _ (Primrec.const init)) hg
    refine ⟨_,(OracleBlocks.Generated.pr _ (pairT_pr.comp (.const 0) .id)).bind t,?_⟩
    intro p n
    simp only [Part.bind_some,id,OracleBlocks.Machine.left,OracleBlocks.Machine.right]
    induction n with
    | zero => rfl
    | succ n ih => simp only [OracleBlocks.iteration,ih,Part.bind_some,eg,step,
        OracleBlocks.Machine.left,OracleBlocks.Machine.right,brackets]
  · intro p hp
    have hstep : Computable₂ (fun (_ : ℕ) (z : ℕ × ℕ) => step p (pairT 0 (pairT z.1 z.2))) :=
      (cg p hp).comp (pairT_pr.to_comp.comp (.const 0)
        (pairT_pr.to_comp.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd)))
    apply (Computable.nat_rec Computable.id (.const init) hstep).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [id, step,OracleBlocks.Machine.left,OracleBlocks.Machine.right,brackets] at *
      rw [ih]

private theorem uLt (a b : ℕ) : unitRat a < unitRat b ↔ unitCenter a < unitCenter b := by
  change _ ↔ (unitRat a : ℝ) < (unitRat b : ℝ)
  exact Rat.cast_lt.symm

private theorem hitBall (a k : ℕ) :
    hit a (k+1) ↔ unitCenter a ∈ basic unitCenter k := by
  simp only [hit,Nat.succ_pos,true_and,Nat.add_sub_cancel,basic,Metric.mem_ball,
    centersTheorem.2.2.2.2.2,Rat.cast_lt]

private theorem tangent (k : ℕ) (h : rat k ≠ 0) (x : ℝ) :
    x ∈ basic center (target k) ↔ |x - center k| < |center k| := by
  simp only [basic,target,Nat.unpair_pair,Metric.mem_ball,Real.dist_eq,
    radiusTheorem.2.1 _ (abs_pos.mpr h),center,Rat.cast_abs]

variable {p : Name} {f : UnitSeg → ℝ}

private theorem signs (hp : FunctionName unitCenter center p f) (n : ℕ)
    (h : hit (i n) (p (addr n))) :
    (rat (j n) < 0 → f (unitCenter (i n)) < 0) ∧
    (0 < rat (j n) → 0 < f (unitCenter (i n))) := by
  have hb : f (unitCenter (i n)) ∈ basic center (target (j n)) := by
    apply (hp _ _).mpr
    refine ⟨sndT (sndT n),p (addr n)-1, (Nat.sub_add_cancel h.1).symm, (hitBall ..).mp ?_⟩
    rwa [Nat.sub_add_cancel h.1]
  constructor
  · intro hz
    have hv := (tangent _ hz.ne _).mp hb
    rw [abs_of_neg (show center (j n) < 0 by unfold center; exact_mod_cast hz)] at hv
    linarith [(abs_lt.mp hv).2]
  · intro hz
    have hv := (tangent _ hz.ne' _).mp hb
    rw [abs_of_pos (show 0 < center (j n) by unfold center; exact_mod_cast hz)] at hv
    linarith [(abs_lt.mp hv).1]

private theorem detected (hp : FunctionName unitCenter center p f) (a : ℕ)
    (ha : f (unitCenter a) ≠ 0) :
    ∃ n, i n = a ∧ hit a (p (addr n)) ∧ rat (j n) ≠ 0 := by
  let x := f (unitCenter a)
  obtain ⟨k,hk⟩ := realTheorem.1.exists_mem_open
    (isOpen_lt (continuous_const.sub continuous_id).abs continuous_id.abs :
      IsOpen {y : ℝ | |x - y| < |y|}) ⟨x,by simpa using abs_pos.mpr ha⟩
  change |x - center k| < |center k| at hk
  have hn : rat k ≠ 0 := by
    intro e
    simp [center,e] at hk
    exact (not_lt_of_ge (abs_nonneg _)) hk
  obtain ⟨t,b,ht,hb⟩ := (hp (target k) (unitCenter a)).mp ((tangent k hn x).mpr hk)
  refine ⟨pairT a (pairT k t),by simp [i],?_,by simpa [j] using hn⟩
  simp only [addr,j,OracleBlocks.Machine.left,OracleBlocks.Machine.right]
  change p (pairT (target k) t) = b + 1 at ht
  rw [ht,hitBall]
  exact hb

private def good (f : UnitSeg → ℝ) (s : ℕ) :=
  L s ≤ R s ∧ f (L s) < 0 ∧ 0 < f (R s)

private theorem stepGood (hp : FunctionName unitCenter center p f) (n s : ℕ)
    (hs : good f s) :
    let t := update n s (p (addr n))
    good f t ∧ L s ≤ L t ∧ R t ≤ R s := by
  dsimp only [update]
  split
  · rename_i h
    have ab : L s < unitCenter (i n) := (uLt ..).mp h.2.1
    have bc : unitCenter (i n) < R s := (uLt ..).mp h.2.2
    have hh := signs hp n h.1
    split
    · rename_i hn
      simpa only [good,L,R,OracleBlocks.Machine.left,OracleBlocks.Machine.right] using
        And.intro (And.intro bc.le (And.intro (hh.1 hn) hs.2.2)) (And.intro ab.le (le_refl (R s)))
    split
    · rename_i hn
      simpa only [good,L,R,OracleBlocks.Machine.left,OracleBlocks.Machine.right] using
        And.intro (And.intro ab.le (And.intro hs.2.1 (hh.2 hn))) (And.intro (le_refl (L s)) bc.le)
    exact ⟨hs,le_rfl,le_rfl⟩
  exact ⟨hs,le_rfl,le_rfl⟩

private theorem initGood (hf : opposite f) : good f init := by
  have h0 : L init = ⟨0,by simp⟩ := by
    ext
    simp [L,init,unitCenter,unit_code 0 (by simp)]
  have h1 : R init = ⟨1,by simp⟩ := by
    ext
    simp [R,init,unitCenter,unit_code 1 (by simp)]
  rw [good,h0,h1]
  exact ⟨show (0:ℝ) ≤ 1 from zero_le_one,hf.2⟩

private def left (p : Name) (n : ℕ) := L (brackets p n)
private def right (p : Name) (n : ℕ) := R (brackets p n)
private def loEnd (p : Name) := ⨆ n, left p n
private def hiEnd (p : Name) := ⨅ n, right p n

private theorem bounds (hp : FunctionName unitCenter center p f) (hf : opposite f) :
    loEnd p ≤ hiEnd p ∧ Tendsto (left p) atTop (𝓝 (loEnd p)) ∧
    Tendsto (right p) atTop (𝓝 (hiEnd p)) ∧ f (loEnd p) ≤ 0 ∧ 0 ≤ f (hiEnd p) := by
  have g (n) : good f (brackets p n) := by
    induction n with
    | zero => exact initGood hf
    | succ n ih => exact (stepGood hp n _ ih).1
  have ml : Monotone (left p) :=
    monotone_nat_of_le_succ fun n => (stepGood hp n _ (g n)).2.1
  have mr : Antitone (right p) :=
    antitone_nat_of_succ_le fun n => (stepGood hp n _ (g n)).2.2
  have tl := tendsto_atTop_iSup ml
  have tr := tendsto_atTop_iInf mr
  refine ⟨iSup_le fun n => le_iInf fun m => ?_,tl,tr,
    le_of_tendsto (hf.1.continuousAt.tendsto.comp tl) (Eventually.of_forall fun n => (g n).2.1.le),
    ge_of_tendsto (hf.1.continuousAt.tendsto.comp tr) (Eventually.of_forall fun n => (g n).2.2.le)⟩
  exact (ml (le_max_left n m)).trans ((g (max n m)).1.trans (mr (le_max_right n m)))

private theorem interior (hp : FunctionName unitCenter center p f) (a : ℕ)
    (h : unitCenter a ∈ Set.Ioo (loEnd p) (hiEnd p)) : f (unitCenter a) = 0 := by
  by_contra ha
  obtain ⟨n,rfl,hd,hj⟩ := detected hp a ha
  have l (m) : left p m < unitCenter (i n) := lt_of_le_of_lt (le_iSup (left p) m) h.1
  have r (m) : unitCenter (i n) < right p m := lt_of_lt_of_le h.2 (iInf_le (right p) m)
  have a := (uLt (fstT (brackets p n)) (i n)).mpr (l n)
  have b := (uLt (i n) (sndT (brackets p n))).mpr (r n)
  rcases hj.lt_or_gt with neg | pos
  · have eq : left p (n+1) = unitCenter (i n) := by
      simp [left,L,brackets,update,hd,a,b,neg]
    exact (l (n+1)).ne eq
  · have eq : right p (n+1) = unitCenter (i n) := by
      simp [right,R,brackets,update,hd,a,b,pos,not_lt.mpr pos.le]
    exact (r (n+1)).ne eq.symm

private theorem vanishes (hp : FunctionName unitCenter center p f) (hf : opposite f) :
    ∀ x ∈ Set.Icc (loEnd p) (hiEnd p), f x = 0 := by
  obtain ⟨hle,_,_,hl,hr⟩ := bounds hp hf
  rcases hle.eq_or_lt with eq | lt
  · rw [← eq] at hr ⊢
    intro x hx
    rw [le_antisymm hx.2 hx.1]
    exact le_antisymm hl hr
  have sub : Set.Ioo (loEnd p) (hiEnd p) ⊆ {x | f x = 0} := by
    intro x hx
    change f x = 0
    by_contra ne
    obtain ⟨a,ha,hne⟩ := centersTheorem.2.1.exists_mem_open
      (isOpen_Ioo.inter (isOpen_ne_fun hf.1 (continuous_const (y := (0:ℝ)))))
      ⟨x,hx,ne⟩
    exact hne (interior hp a ha)
  rw [← closure_Ioo lt.ne]
  exact fun _ hx => closure_minimal sub (isClosed_eq hf.1 continuous_const) hx

-- Each stage emits the two relative balls at 0 and 1, pausing at radius zero.
private def ballOut (c : ℕ) (q : ℚ) := if 0 < q then Nat.pair c (code q) + 1 else 0
private def out (s flag : ℕ) :=
  if flag = 0 then ballOut (code 0) (unitRat (fstT s))
  else ballOut (code 1) (1 - unitRat (sndT s))
private def stream (p : Name) (z : ℕ) := out (brackets p (fstT z)) (sndT z)

private theorem outPR (c : ℕ) {q : ℕ → ℚ} (hq : Q q) :
    Primrec (fun z => ballOut c (q z)) :=
  Primrec.ite (qlt (.const 0) hq) (Primrec.succ.comp (Primrec₂.natPair.comp (.const c) hq.encode))
    (.const 0)

private theorem streamRuns : Runs stream := by
  have h : Primrec (fun z => out (fstT z) (sndT z)) :=
    Primrec.ite (Primrec.eq.comp sndT_pr (.const 0))
      (outPR _ (uQ (fstT_pr.comp fstT_pr)))
      (outPR _ ((Q.const 1).sub (uQ (sndT_pr.comp fstT_pr))))
  unfold stream
  simpa only [OracleBlocks.Machine.left,OracleBlocks.Machine.right] using
    (fixed h).comp ((bracketRuns.comp (fixed fstT_pr)).pair (fixed sndT_pr))

private theorem ballOut_iff (c : ℕ) (q : ℚ) (x : UnitSeg) :
    (∃ k, ballOut c q = k+1 ∧ x ∈ basic unitCenter k) ↔ dist x (unitCenter c) < (q : ℝ) := by
  unfold ballOut
  split
  · rename_i h
    simp [basic, radiusTheorem.2.1 _ h,Metric.mem_ball]
  · rename_i h
    have he : (q : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt h
    simp [not_lt.mpr (he.trans (dist_nonneg (x := x) (y := unitCenter c)))]

private theorem out_iff (s flag : ℕ) (x : UnitSeg) :
    (∃ k, out s flag = k+1 ∧ x ∈ basic unitCenter k) ↔
      (if flag = 0 then x < L s else R s < x) := by
  unfold out
  split
  · rw [ballOut_iff]
    change |(x : ℝ) - (unitCenter (code 0) : ℝ)| < _ ↔ (x : ℝ) < (unitRat (fstT s) : ℝ)
    simp [unitCenter,unit_code 0 (by simp),abs_of_nonneg x.property.1]
  · rw [ballOut_iff]
    change |(x : ℝ) - (unitCenter (code 1) : ℝ)| < _ ↔ (unitRat (sndT s) : ℝ) < (x : ℝ)
    simp only [unitCenter,unit_code 1 (by simp),Rat.cast_one,Rat.cast_sub,
      abs_of_nonpos (sub_nonpos.mpr x.property.2)]
    constructor <;> intro h <;> linarith

private theorem negative (p : Name) :
    NegativeName unitCenter (stream p) (Set.Icc (loEnd p) (hiEnd p)) := by
  intro x
  change ¬ (loEnd p ≤ x ∧ x ≤ hiEnd p) ↔ ∃ t k, stream p t = k+1 ∧ x ∈ basic unitCenter k
  simp only [loEnd,hiEnd,iSup_le_iff,le_iInf_iff,not_and_or,not_forall,not_le,stream,out_iff]
  constructor
  · rintro (⟨n,h⟩|⟨n,h⟩)
    · exact ⟨pairT n 0,by simpa [left] using h⟩
    · exact ⟨pairT n 1,by simpa [right] using h⟩
  · rintro ⟨z,h⟩
    split at h
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr ⟨_,h⟩

theorem forward : forwardSpec := by
  refine ⟨stream, ⟨?_,?_,?_,?_⟩, fun p f hp hf =>
    ⟨loEnd p,hiEnd p,(bounds hp hf).1,negative p,vanishes hp hf⟩⟩
  · obtain ⟨e,he⟩ := streamRuns.index
    refine ⟨e,fun p => ?_⟩
    have eq : graph p.val = OracleBlocks.graph p.val := by
      ext z
      constructor
      · rintro ⟨n,rfl⟩
        simp [OracleBlocks.graph]
      · intro h
        change p.val (fstT z) = sndT z at h
        exact ⟨fstT z, by dsimp; rw [h]; exact (reconstruction z).1⟩
    rw [← eq]
    exact he _
  · exact (UniformOn.projections (fun z : replies zeros (intervalChoice unitCenter) stream => z.val.1)
      (fun z => z.val.2)).2
  · rintro p ⟨f,hp,hf⟩
    exact ⟨_,negative p,_,_,(bounds hp hf).1,rfl⟩
  · intro p _ q hq f hp hf
    obtain ⟨x,hx,mem⟩ := hq _ (negative p) ⟨_,_,(bounds hp hf).1,rfl⟩
    exact ⟨x,hx,vanishes hp hf x mem⟩

private def width (s : ℕ) := unitRat (sndT s) - unitRat (fstT s)

private theorem narrow (hp : FunctionName unitCenter center p f) (hf : opposite f)
    (eq : loEnd p = hiEnd p) (cp : Computable p) :
    ComputablePoint unitCenter (loEnd p) := by
  let test := fun z => if width (sndT z) < eps (fstT z) then 0 else 1
  have ht : Primrec test :=
    testPR (qlt ((uQ (sndT_pr.comp sndT_pr)).sub (uQ (fstT_pr.comp sndT_pr))) (qeps fstT_pr))
  have run := (fixed ht).comp ((fixed fstT_pr).pair (bracketRuns.comp (fixed sndT_pr)))
  have ret := (fixed fstT_pr).comp (bracketRuns.comp (fixed sndT_pr))
  obtain ⟨_,h⟩ := seekResult run ret
  have he (n t : ℕ) :
      test (pairT (fstT (pairT n t)) (brackets p (sndT (pairT n t)))) = 0 ↔
      (right p t : ℝ) - (left p t : ℝ) < error n := by
    simp only [test,OracleBlocks.Machine.left,OracleBlocks.Machine.right,ite_eq_left_iff,
      one_ne_zero,imp_false,not_not]
    rw [← Rat.cast_lt (K := ℝ)]
    simp only [width,eps,Rat.cast_sub,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat]
    rfl
  obtain ⟨_,tl,tr,_⟩ := bounds hp hf
  rw [← eq] at tr
  have lim := (continuous_subtype_val.continuousAt.tendsto.comp tr).sub
    (continuous_subtype_val.continuousAt.tendsto.comp tl)
  rw [sub_self] at lim
  obtain ⟨q,_,cq,hq⟩ := h p (fun n a => dist (unitCenter a) (loEnd p) < error n)
    (fun n => by
      obtain ⟨t,ht'⟩ := (lim.eventually (gt_mem_nhds (RealOperations.pos n))).exists
      exact ⟨t,(he n t).mpr ht'⟩)
    (fun n t hs => by
      simp only [OracleBlocks.Machine.right]
      change |(left p t : ℝ) - (loEnd p : ℝ)| < error n
      have l : (left p t : ℝ) ≤ (loEnd p : ℝ) := show left p t ≤ loEnd p from le_iSup _ _
      have r : (loEnd p : ℝ) ≤ (right p t : ℝ) := by
        rw [eq]
        exact show hiEnd p ≤ right p t from iInf_le _ _
      rw [abs_of_nonpos (sub_nonpos.mpr l)]
      linarith [(he n t).mp hs])
  exact ⟨q,hq,cq cp⟩

private theorem emptyComputable {e : ℕ} (h : Oracle.computes e ∅ p) : Computable p := by
  have ha : Primrec₂ (fun (_ : ℕ) => Oracle.full ∅) := by
    unfold Oracle.full
    simpa [Oracle.bit] using
      (show Primrec₂ (fun (_ _ : ℕ) => some false) from Primrec.const _)
  have sim := (Oracle.uniform _ ha).2
  have hpr : Primrec₂ (fun x s => Oracle.bounded e (Oracle.full ∅) x s) := by
    have r := Oracle.output_pr.comp (sim.comp
      (Primrec.pair (.const e) (Primrec.pair (.const 0) (Primrec.pair Primrec.fst Primrec.snd :
        Primrec (fun z : ℕ × ℕ => (z.1,z.2))))))
    unfold Primrec₂
    simpa only [(Oracle.correspondence _ _ _ _).2] using r
  apply (Partrec.rfindOpt hpr.to_comp).of_eq_tot
  intro x
  obtain ⟨s,hs⟩ := (Oracle.mem_eval_iff _ _ _ _).mp (h x)
  have hd : (Nat.rfindOpt (Oracle.bounded e (Oracle.full ∅) x)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨s,p x,hs⟩
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨t,ht⟩ := Nat.rfindOpt_spec hy
  have eq : y = p x := Part.mem_unique ((Oracle.mem_eval_iff _ _ _ _).mpr ⟨t,ht⟩) (h x)
  exact eq ▸ hy

theorem instanceZero : instanceSpec := by
  intro f hf hc
  have named : ∃ p, FunctionName unitCenter center p f ∧ Computable p := by
    rcases hc with ⟨e,he⟩|h
    · obtain ⟨_,_,h⟩ := D02_01.forward CompactExamples.intervalTheorem.1 realTheorem
      obtain ⟨p,cp,hp⟩ := h ∅ f e he
      exact ⟨p,hp,emptyComputable cp⟩
    exact h
  obtain ⟨p,hp,cp⟩ := named
  rcases (bounds hp hf).1.eq_or_lt with eq | lt
  · exact ⟨loEnd p,narrow hp hf eq cp,vanishes hp hf _ ⟨le_rfl,eq.le⟩⟩
  · obtain ⟨a,ha⟩ := centersTheorem.2.1.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr lt)
    refine ⟨unitCenter a,⟨fun _ => a,?_,Computable.const a⟩,
      vanishes hp hf _ ⟨ha.1.le,ha.2.le⟩⟩
    intro n
    simpa using RealOperations.pos n

end
end PC2D1.FND05.ZeroToInterval
