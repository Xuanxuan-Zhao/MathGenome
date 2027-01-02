import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.IntervalClosedChoice
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Weihrauch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Thirds
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.IntervalClosedChoice
open Weihrauch SequenceTrees MetricNames RationalCodes CompactExamples Thirds
open RealOperations FND04.PairData FND04.Pair Filter Topology
open private pointPR toBallPR toWordC from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples
open private genComp from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
noncomputable section
attribute [local instance] PiNat.metricSpace
local notation "ε" => MetricNames.error

def dy (w : List Bool) : ℚ :=
  w.foldr (fun b r => ((if b then 1 else 0) + r) / 2) 0

lemma halfStep (n : ℕ) : ε (n+1) = ε n / 2 := by
  simp [MetricNames.error,pow_succ]; ring

lemma dyStep (w : List Bool) (b : Bool) :
    (dy (w ++ [b]) : ℝ) = dy w + if b then ε (w.length+1) else 0 := by
  induction w with
  | nil => cases b <;> norm_num [dy,MetricNames.error]
  | cons a w ih =>
    have eq (v : List Bool) : (dy (a :: v) : ℝ) =
        ((if a then 1 else 0) + (dy v : ℝ))/2 := by cases a <;> simp [dy]
    rw [List.cons_append,eq,eq,ih,List.length_cons,halfStep (w.length+1)]
    cases b <;> simp <;> ring

def partialSum (x : Cantor) (n : ℕ) : ℝ := dy (initial x n)

lemma psStep (x : Cantor) (n : ℕ) :
    partialSum x (n+1) = partialSum x n + if x n then ε (n+1) else 0 := by
  simp only [partialSum,step,dyStep,length_initial]

lemma monoPS (x : Cantor) : Monotone (partialSum x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [psStep]
  split <;> linarith [pos (n+1)]

lemma antiPS (x : Cantor) : Antitone (fun n => partialSum x n + ε n) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [psStep,halfStep]
  split <;> linarith [pos n]

lemma limitUpper (x : Cantor) (n m : ℕ) : partialSum x m ≤ partialSum x n + ε n := by
  rcases le_total m n with h|h
  · exact (monoPS x h).trans (le_add_of_nonneg_right (pos n).le)
  · exact (le_add_of_nonneg_right (pos m).le).trans (antiPS x h)

lemma enclosure (x : Cantor) (n : ℕ) :
    partialSum x n ≤ ⨆ i, partialSum x i ∧
    (⨆ i, partialSum x i) ≤ partialSum x n + ε n := by
  exact ⟨le_ciSup (f := partialSum x) ⟨_,Set.forall_mem_range.mpr (limitUpper x n)⟩ n,
    ciSup_le (limitUpper x n)⟩

def binaryMap (x : Cantor) : UnitSeg :=
  ⟨⨆ i, partialSum x i, by simpa [partialSum,initial,dy,MetricNames.error] using
    (show partialSum x 0 ≤ (⨆ i, partialSum x i) ∧
      (⨆ i, partialSum x i) ≤ partialSum x 0 + ε 0 from enclosure x 0)⟩

lemma tailBound (x : Cantor) (n : ℕ) :
    dist (partialSum x n) (binaryMap x).val ≤ ε n := by
  rw [Real.dist_eq,abs_le]
  have h : partialSum x n ≤ (binaryMap x).val ∧
      (binaryMap x).val ≤ partialSum x n + ε n := enclosure x n
  constructor <;> linarith [pos n]

lemma series (x : Cantor) :
    HasSum (fun i : ℕ => if x i then (2^(i+1) : ℝ)⁻¹ else 0) (binaryMap x).val := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (by intro i; split <;> positivity) _).mpr
  have e (n) : (∑ i ∈ Finset.range n, if x i then (2^(i+1) : ℝ)⁻¹ else 0) =
      partialSum x n := by
    induction n with
    | zero => simp [partialSum,dy,initial]
    | succ n ih => rw [Finset.sum_range_succ,ih,psStep]; rfl
  simp only [e]
  exact Metric.tendsto_nhds.mpr fun _ hd =>
    (RealOperations.small.eventually (gt_mem_nhds hd)).mono fun n hn =>
      (tailBound x n).trans_lt hn

lemma onto : Function.Surjective binaryMap := by
  intro z
  let a : ℕ → ℝ := Nat.rec 0 fun n r => r + if r + ε (n+1) ≤ z.val then ε (n+1) else 0
  classical
  let x : Cantor := fun n => decide (a n + ε (n+1) ≤ z.val)
  have eq (n) : partialSum x n = a n := by
    induction n with
    | zero => simp [partialSum,initial,dy,a]
    | succ n ih => rw [psStep,ih]; simp only [x,decide_eq_true_eq]; rfl
  have b (n) : a n ≤ z.val ∧ z.val ≤ a n + ε n := by
    induction n with
    | zero => simpa [a,MetricNames.error] using And.intro z.property.1 z.property.2
    | succ n ih =>
      rw [show a (n+1) = a n + if a n + ε (n+1) ≤ z.val then ε (n+1) else 0 from rfl,
        halfStep]
      split <;> constructor <;> linarith [pos n]
  refine ⟨x,Subtype.ext ?_⟩
  by_contra ne
  obtain ⟨n,hn⟩ := (RealOperations.small.eventually (gt_mem_nhds
    (abs_pos.mpr (sub_ne_zero.mpr ne)))).exists
  have h : a n ≤ (binaryMap x).val ∧ (binaryMap x).val ≤ a n + ε n := by
    rw [← eq]; exact enclosure x n
  exact hn.not_ge (abs_le.mpr (by constructor <;> linarith [b n]))

lemma graphEq (p : Name) : MetricNames.graph p = OracleBlocks.graph p := by
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    simp [OracleBlocks.graph]
  · intro h
    change p (fstT z) = sndT z at h
    exact ⟨fstT z, by dsimp; rw [h]; exact (reconstruction z).1⟩

lemma uniform {g : Op} (hg : Runs g) : UniformOn (fun p : Name => p) g := by
  obtain ⟨e,he⟩ := hg.index
  exact ⟨e,fun p => by rw [← graphEq]; exact he p⟩

lemma sample {g : ℕ → ℕ → ℕ} {k : ℕ → ℕ} (hg : Computable₂ g) (hk : Primrec k) :
    Runs (fun p n => g (p (k n)) n) := by
  have hc := hg.comp fstT_pr.to_comp sndT_pr.to_comp
  have h : Runs (fun _ n => g (fstT n) (sndT n)) :=
    ⟨⟨_,genComp hc,fun _ _ => rfl⟩,fun _ _ => hc⟩
  simpa using h.comp ((readName.comp (fixed hk)).pair (fixed Primrec.id))

lemma negClosed {X : Type} [MetricSpace X] {a : ℕ → X} {p F}
    (h : NegativeName a p F) : IsClosed F := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨t,k,e,m⟩ := (h x).mp hx
  exact ⟨_,fun y hy => (h y).mpr ⟨t,k,e,hy⟩,Metric.isOpen_ball,m⟩

lemma reduce {X Y : Type} [MetricSpace X] [MetricSpace Y] {a : ℕ → X} {b : ℕ → Y}
    {K H : Op} (hk : Runs K) (hh : Runs H)
    (h : ∀ p F, NegativeName a p F → F.Nonempty →
      ∃ G, NegativeName b (K p) G ∧ G.Nonempty ∧
        ∀ y ∈ G, ∀ q, Valid b q y → ∃ x, Valid a (H q) x ∧ x ∈ F) :
    Reduction (closedChoice a) (closedChoice b) K (fun _ q => H q) := by
  let D := replies (closedChoice a) (closedChoice b) K
  refine ⟨(uniform hk).reindex (fun p : (closedChoice a).dom => p.val),
    (UniformOn.projections (fun z : D => z.val.1) (fun z : D => z.val.2)).2.comp
      ((uniform hh).reindex (fun z : D => z.val.2)),?_,?_⟩
  · rintro p ⟨F,hf,_,hn⟩
    obtain ⟨G,hg,gn,_⟩ := h p F hf hn
    exact ⟨G,hg,negClosed hg,gn⟩
  · intro p _ q hq F hf hv
    obtain ⟨G,hg,gn,hs⟩ := h p F hf hv.2
    obtain ⟨y,hy,ym⟩ := hq G hg ⟨negClosed hg,gn⟩
    exact hs y ym q hy

lemma dyPR : Primrec (fun w => code (dy w)) := by
  let f := fun (_ : List Bool) (z : Bool × ℕ) =>
    code (((if z.1 then 1 else 0) + rat z.2) * (1/2))
  have hf : Primrec₂ f := by
    have t : PrimrecPred (fun z : List Bool × Bool × ℕ => z.2.1 = true) :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
    exact (((Q.branch t (Q.const 1) (Q.const 0)).add
      (Q.read (Primrec.snd.comp Primrec.snd))).mul (Q.const (1/2))).encode
  apply (Primrec.list_foldr Primrec.id (Primrec.const (code 0)) hf).of_eq
  intro w
  dsimp only [f,id]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldr_cons,ih,rat_code,dy]
    congr 1
    ring

lemma initPR : Primrec₂ (fun i n => initial (point i) n) := by
  apply (Primrec.list_map (g := fun (z : ℕ × ℕ) j => point z.1 j)
    (Primrec.list_range.comp Primrec.snd)
    (pointPR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq
  intro z
  apply List.ext_getElem
  · simp
  · intros; simp [initial]

def send (p : Name) (n : ℕ) := code (dy (initial (point (p n)) (n+1)))

lemma sendValid (p : Name) (x : Cantor) (h : Valid point p x) :
    Valid unitCenter (send p) (binaryMap x) := by
  intro n
  unfold send
  rw [same _ _ _ (h n)]
  have b : (0 : ℝ) ≤ partialSum x (n+1) := by
    simpa [partialSum,initial,dy] using monoPS x (Nat.zero_le (n+1))
  have c : partialSum x (n+1) ≤ 1 := (enclosure x (n+1)).1.trans (binaryMap x).property.2
  have u : dy (initial x (n+1)) ∈ Set.Icc (0 : ℚ) 1 := by
    unfold partialSum at b c
    exact ⟨by exact_mod_cast b,by exact_mod_cast c⟩
  change dist (unitRat (code (dy (initial x (n+1)))) : ℝ) (binaryMap x).val < _
  rw [unit_code _ u]
  exact (tailBound x (n+1)).trans_lt (by rw [halfStep]; linarith [pos n])

def word (i : ℕ) : List Bool := (Encodable.decode i).getD []

lemma wordPR : Primrec word := Primrec.option_getD.comp Primrec.decode (Primrec.const [])

@[simp] lemma wordEncode (w : List Bool) : word (Encodable.encode w) = w := by
  simp [word]

def emit (i j : ℕ) :=
  let k := i - 1
  let w := word j
  if i = 0 then 0 else
    if radius k.unpair.2 ≤ |dy w - unitRat k.unpair.1| + eps w.length then 0
    else toBall w + 1

lemma emitPR : Primrec₂ emit := by
  have hk : Primrec (fun z : ℕ × ℕ => (z.1-1).unpair) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp .fst (.const 1))
  have hw := wordPR.comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
  have r := Q.read (radiusTheorem.2.2.comp (Primrec.snd.comp hk))
  have d := Q.read (dyPR.comp hw)
  have c := (Q.read (Primrec.fst.comp hk)).clipped
  have e := Q.read (dyadicTheorem.2.2.1.comp (Primrec.list_length.comp hw))
  have t := r.le (((d.sub c).absolute).add e)
  simp only [rat_code] at t
  exact Primrec.ite (Primrec.eq.comp .fst (.const 0)) (.const 0)
    (Primrec.ite t (.const 0) (Primrec.succ.comp (toBallPR.comp hw)))

def pull (p : Name) (j : ℕ) := emit (p (fstT j)) (sndT j)

lemma emitted (k j l : ℕ) : emit (k+1) j = l+1 ↔
    dist (dy (word j) : ℝ) (unitCenter k.unpair.1).val + ε (word j).length <
      (radius k.unpair.2 : ℝ) ∧ toBall (word j) = l := by
  have e : dist (dy (word j) : ℝ) (unitCenter k.unpair.1).val + ε (word j).length <
      (radius k.unpair.2 : ℝ) ↔
      |dy (word j) - unitRat k.unpair.1| + eps (word j).length < radius k.unpair.2 := by
    rw [← Rat.cast_lt (K := ℝ),Real.dist_eq]
    simp [unitCenter]
  rw [e]
  simp only [emit,Nat.add_sub_cancel,Nat.succ_ne_zero,ite_false]
  split <;> simp_all

lemma pullName (p F) (h : NegativeName unitCenter p F) :
    NegativeName point (pull p) (binaryMap ⁻¹' F) := by
  intro x
  change binaryMap x ∈ Fᶜ ↔ _
  rw [h]
  constructor
  · rintro ⟨t,k,ht,hx⟩
    let c := (unitCenter k.unpair.1).val
    let r : ℝ := radius k.unpair.2
    change dist (binaryMap x).val c < r at hx
    obtain ⟨n,hn⟩ := (RealOperations.small.eventually
      (gt_mem_nhds (show 0 < (r - dist (binaryMap x).val c)/2 by linarith))).exists
    let w := initial x n
    refine ⟨pairT t (Encodable.encode w),toBall w,?_,?_⟩
    · simp only [pull, (projections t (Encodable.encode w)).1,(projections t (Encodable.encode w)).2,ht,emitted,wordEncode]
      refine ⟨?_,trivial⟩
      unfold w
      rw [length_initial]
      change dist (partialSum x n) c + ε n < r
      linarith [dist_triangle (partialSum x n) (binaryMap x).val c,tailBound x n]
    · rw [toBall_correct]
      change initial x (initial x n).length = initial x n
      rw [length_initial]
  · rintro ⟨j,l,hj,hx⟩
    unfold pull at hj
    cases e : p (fstT j) with
    | zero => simp [e,emit] at hj
    | succ k =>
      rw [e,emitted] at hj
      rw [← hj.2,toBall_correct] at hx
      let w := word (sndT j)
      change initial x w.length = w at hx
      have d := tailBound x w.length
      rw [partialSum,hx,dist_comm] at d
      refine ⟨_,k,e,?_⟩
      change dist (binaryMap x).val (unitCenter k.unpair.1).val < _
      exact (dist_triangle _ (dy w : ℝ) _).trans_lt
        ((add_le_add_left d _).trans_lt (by rw [add_comm]; exact hj.1))

theorem binaryTheorem : binarySpec := by
  have hp : Runs pull := sample (g := fun i n => emit i (sndT n))
    (emitPR.comp Primrec.fst (sndT_pr.comp Primrec.snd)).to_comp.to₂ fstT_pr
  have hs : Runs send := sampleRuns (g := fun i n => code (dy (initial (point i) (n+1))))
    (dyPR.comp (initPR.comp Primrec.fst (Primrec.succ.comp Primrec.snd))) Primrec.id
  refine ⟨binaryMap,series,onto,pull,fun _ => send,reduce hp hs ?_,pullName,
    fun _ q x => sendValid q x⟩
  intro p F hf hn
  obtain ⟨z,hz⟩ := hn
  obtain ⟨x,rfl⟩ := onto z
  exact ⟨_,pullName p F hf,⟨x,hz⟩,fun y hy q hq => ⟨_,sendValid q y hq,hy⟩⟩

lemma enlarged_iff {z : UnitSeg} {x : Cantor} (he : embed x = z.val) (w : List Bool) :
    z ∈ enlarged w ↔ x ∈ cylinder w := by
  have h := inside x w.length
  rw [he] at h
  change _ ↔ initial x w.length = w
  constructor
  · intro hz
    by_contra ne
    let m : ℝ := (low w : ℝ) + (width w.length : ℝ)/2
    have hm : m ∈ interval w := by
      unfold m
      constructor <;> linarith [wp w.length]
    have g := gap w _ (length_initial x w.length).symm (Ne.symm ne) m hm z.val h
    apply g.not_gt
    unfold m
    rw [abs_lt]
    constructor <;> linarith [hz.1,hz.2,wp w.length]
  · intro e
    rw [e] at h
    constructor <;> linarith [h.1,h.2,wp w.length]

lemma noMiddle {z : UnitSeg} {x : Cantor} (he : embed x = z.val) (w : List Bool) :
    z ∉ middle w := by
  intro hz
  have m : z ∈ enlarged w := by constructor <;> linarith [hz.1,hz.2,wp w.length]
  have e : initial x w.length = w := (enlarged_iff he w).mp m
  have a := inside x (w.length+1)
  rw [step,e,he,children] at a
  cases hb : x w.length <;> simp [hb] at a <;>
    linarith [hz.1,hz.2]

lemma survivor (z : UnitSeg) (h : ¬ ∃ w, z ∈ middle w) : ∃ x, embed x = z.val := by
  let T : BinaryTrees.BitTree := ⟨Set.univ,fun _ _ _ _ => trivial⟩
  have a : z.val ∈ ⋂ n, layer T n := by
    apply Set.mem_iInter.mpr
    intro n
    induction n with
    | zero =>
      refine ⟨[],trivial,rfl,?_⟩
      simpa [interval,low,width] using z.property
    | succ n ih =>
      obtain ⟨w,_,l,m⟩ := ih
      by_cases e : z.val ≤ (low w : ℝ) + (width w.length : ℝ)/3
      · refine ⟨w ++ [false],trivial,by simp [l],?_⟩
        rw [children]
        simp
        exact ⟨m.1,e⟩
      · have b : (low w : ℝ) + 2*(width w.length : ℝ)/3 ≤ z.val :=
          le_of_not_gt (fun r => h ⟨w,lt_of_not_ge e,r⟩)
        refine ⟨w ++ [true],trivial,by simp [l],?_⟩
        rw [children]
        simp only [ite_true]
        constructor <;> linarith [m.2]
  rw [(treeTheorem T).2.2] at a
  obtain ⟨x,_,hx⟩ := a
  exact ⟨x,hx⟩

lemma exactDelete (p F) (hf : NegativeName point p F) (z : UnitSeg) :
    z ∉ deleted p ↔ ∃ x ∈ F, embed x = z.val := by
  constructor
  · intro hz
    obtain ⟨x,he⟩ := survivor z (fun h => hz (.inl h))
    refine ⟨x,?_,he⟩
    by_contra hn
    obtain ⟨t,k,ht,hk⟩ := (hf x).mp hn
    rw [← toWord_correct] at hk
    exact hz (.inr ⟨t,k,_,ht,(toWord_correct k).symm,(enlarged_iff he _).mpr hk⟩)
  · rintro ⟨x,hx,he⟩ (⟨w,hw⟩ | ⟨t,k,w,ht,eq,hw⟩)
    · exact noMiddle he w hw
    · exact (hf x).mpr ⟨t,k,ht,eq.symm ▸ (enlarged_iff he w).mp hw⟩ hx

def mid (w : List Bool) := low w + width w.length * (1/2)

def ballCode (s : ℚ) (w : List Bool) :=
  Nat.pair (code (mid w)) (code (width w.length * s))

lemma midIn (w : List Bool) : mid w ∈ Set.Icc (0 : ℚ) 1 := by
  have m : (mid w : ℝ) ∈ interval w := by
    unfold mid
    push_cast
    constructor <;> linarith [wp w.length]
  have a := nested List.nil_prefix m
  simp [interval,low,width] at a
  exact ⟨by exact_mod_cast a.1,by exact_mod_cast a.2⟩

lemma ballCodePR (s : ℚ) : Primrec (ballCode s) := by
  have u := Q.read lowPR
  have v := Q.read (widthPR.comp (Primrec.list_length : Primrec (@List.length Bool)))
  simp only [rat_code] at u v
  exact Primrec₂.natPair.comp (u.add (v.mul (Q.const (1/2)))).encode
    (v.mul (Q.const s)).encode

lemma ballTest (s : ℚ) (hs : 0 < s) (w : List Bool) (z : UnitSeg) :
    z ∈ basic unitCenter (ballCode s w) ↔
    -((width w.length : ℝ) * s) < z.val - (mid w : ℝ) ∧
      z.val - (mid w : ℝ) < (width w.length : ℝ) * s := by
  have h : 0 < width w.length * s := mul_pos (by unfold width; positivity) hs
  simp only [basic,ballCode,Nat.unpair_pair,radiusTheorem.2.1 _ h,Metric.mem_ball]
  change dist z.val (unitRat (code (mid w)) : ℝ) < _ ↔ _
  rw [unit_code _ (midIn w),Real.dist_eq,abs_lt,Rat.cast_mul]

lemma gapBall (w : List Bool) : basic unitCenter (ballCode (1/6) w) = middle w := by
  ext z
  rw [ballTest _ (by norm_num)]
  simp only [middle,Set.mem_ofPred_eq,mid]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith

lemma bigBall (w : List Bool) : basic unitCenter (ballCode (5/6) w) = enlarged w := by
  ext z
  rw [ballTest _ (by norm_num)]
  simp only [enlarged,Set.mem_ofPred_eq,mid]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith

def listBall (i j : ℕ) :=
  if j = 0 then
    if i = 0 then 0 else ballCode (5/6) (toWord (i-1)) + 1
  else ballCode (1/6) (word (j-1)) + 1

def push (p : Name) (n : ℕ) := listBall (p (fstT n)) (sndT n)

lemma pushRuns : Runs push := by
  apply sample (g := fun i n => listBall i (sndT n)) _ fstT_pr
  have c : Computable₂ listBall := by
    have a := (ballCodePR (5/6)).to_comp.comp
      (toWordC.comp (Primrec.nat_sub.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
        (.const 1)).to_comp)
    have b := (ballCodePR (1/6)).comp
      (wordPR.comp (Primrec.nat_sub.comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ)) (.const 1)))
    apply (Computable.cond (Primrec.eq.comp Primrec.snd (.const 0)).decide.to_comp
      (Computable.cond (Primrec.eq.comp Primrec.fst (.const 0)).decide.to_comp
        (.const 0) (Primrec.succ.to_comp.comp a)) (Primrec.succ.comp b).to_comp).of_eq
    intro z
    simp [listBall,Function.uncurry]
  exact (c.comp Computable.fst (sndT_pr.to_comp.comp .snd)).to₂

lemma pushName (p : Name) : OpenName unitCenter (push p) (deleted p) := by
  intro z
  by_cases g : ∃ w, z ∈ middle w
  · obtain ⟨w,hw⟩ := g
    exact iff_of_true (.inl ⟨w,hw⟩)
      ⟨pairT 0 (Encodable.encode w + 1),ballCode (1/6) w,by simp [push,listBall],
        by rwa [gapBall]⟩
  obtain ⟨x,he⟩ := survivor z g
  constructor
  · rintro (h | ⟨t,k,w,ht,eq,hw⟩)
    · exact (g h).elim
    have m : x ∈ cylinder (toWord k) := by
      rw [toWord_correct,eq]
      exact (enlarged_iff he _).mp hw
    exact ⟨pairT t 0,ballCode (5/6) (toWord k),by simp [push,listBall,ht],
      by rw [bigBall]; exact (enlarged_iff he _).mpr m⟩
  · rintro ⟨n,k,hn,hk⟩
    unfold push listBall at hn
    split at hn
    · cases e : p (fstT n) with
      | zero => simp [e] at hn
      | succ i =>
        simp [e] at hn
        rw [← hn,bigBall] at hk
        exact .inr ⟨_,_,_,e,(toWord_correct i).symm,hk⟩
    · simp only [Nat.succ.injEq] at hn
      rw [← hn,gapBall] at hk
      exact .inl ⟨_,hk⟩

def decodeName (p : Name) (n : ℕ) :=
  Encodable.encode (recover (unitRat (p (precision n))) (n+1))

lemma decodeRuns : Runs decodeName := by
  have h : Primrec₂ (fun i n => Encodable.encode
      (recover (rat (code (unitRat i))) (n+1))) :=
    Primrec.encode.comp (recoverPR.comp
      (Q.read (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))).clipped.encode
      (Primrec.succ.comp Primrec.snd))
  simp only [rat_code] at h
  have hk : Primrec precision := Primrec.nat_add.comp (Primrec.nat_add.comp .id .id) (.const 3)
  exact sampleRuns h hk

lemma decodeValid (q x h) (hq : Valid unitCenter q (ternary x h)) :
    Valid point (decodeName q) x := by
  intro n
  have a : dist (unitRat (q (precision n)) : ℝ) (embed x) < (width (n+1) : ℝ)/2 :=
    (hq (precision n)).trans (fine n)
  rw [Real.dist_eq] at a
  rw [decodeName,correct x _ _ a]
  exact conversionTheorem.2.2.2 x n

theorem thirdsTheorem : thirdsSpec := by
  refine ⟨push,fun _ => decodeName,reduce pushRuns decodeRuns ?_,pushName,exactDelete,
    fun _ => decodeValid⟩
  intro p F hf hn
  obtain ⟨x,hx⟩ := hn
  have neg : NegativeName unitCenter (push p) (deleted p)ᶜ := by
    rw [NegativeName,compl_compl]
    exact pushName p
  refine ⟨_,neg,⟨ternary x (Thirds.unit x),(exactDelete p F hf _).mpr ⟨x,hx,rfl⟩⟩,?_⟩
  intro z hz q hq
  obtain ⟨y,hy,ey⟩ := (exactDelete p F hf z).mp hz
  have e : ternary y (Thirds.unit y) = z := Subtype.ext ey
  exact ⟨y,decodeValid q y _ (e.symm ▸ hq),hy⟩

theorem equivalenceTheorem : equivalenceSpec := by
  obtain ⟨_,_,_,K,H,h,_,_⟩ := binaryTheorem
  obtain ⟨L,G,g,_,_,_⟩ := thirdsTheorem
  exact ⟨⟨K,H,h⟩,⟨L,G,g⟩⟩

end
end PC2D1.FND05.IntervalClosedChoice
