import Mathlib.Data.List.GetD
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DenseDecEq
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01

namespace PC2D1.FND05.DenseDecEq
open MetricNames RationalCodes Oracle Encodable FND04 PairData Pair
open OracleBlocks (Generated Uniform Family)
open private genComp positive small odd margin allB allB_iff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
open private liftIndex from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01
noncomputable section
universe u v

private theorem emptyPart {F : Family} (h : Generated F) : Partrec (F ∅) := by
  induction h with
  | pr f h => exact h.to_comp
  | ask => exact (Computable.const 0).of_eq fun x => by simp [characteristic,bit]
  | bind _ _ ih ig => exact ih.bind (ig.comp Computable.snd).to₂
  | pair _ _ ih ig =>
    exact ih.bind ((ig.comp Computable.fst).map
      (pairT_pr.to_comp.comp (Computable.snd.comp .fst) .snd).to₂).to₂
  | loop _ ih =>
    apply Partrec.fix
    exact ih.map (Primrec.ite (Primrec.eq.comp (fstT_pr.comp .snd) (.const 0))
      (Primrec.sumInl.comp (sndT_pr.comp .snd))
      (Primrec.sumInr.comp (sndT_pr.comp .snd))).to_comp.to₂

variable {I : Type v} {A : I → Set ℕ}
  {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

private def R (A : I → Set ℕ) (f : I → α → β) : Prop :=
  ∃ F : Family, Generated F ∧ ∀ i x, F (A i) (encode x) = Part.some (encode (f i x))

private theorem pureR [Inhabited α] {f : α → β} (hf : Computable f) :
    R A (fun _ => f) := by
  refine ⟨_,genComp (Computable.encode.comp (hf.comp
    (Primrec.option_getD_default.to_comp.comp Computable.decode))),?_⟩
  intro i x
  simp

private theorem R.comp {f : I → β → γ} {g : I → α → β}
    (hf : R A f) (hg : R A g) : R A (fun i x => f i (g i x)) := by
  obtain ⟨_,h,e⟩ := hf
  obtain ⟨_,k,d⟩ := hg
  exact ⟨_,k.bind h,fun i x => by simp only [d,Part.bind_some,e]⟩

private theorem R.map [Inhabited β] {g : I → α → β} (hg : R A g)
    {f : β → γ} (hf : Computable f) : R A (fun i x => f (g i x)) :=
  (pureR hf).comp hg

private theorem R.pair {f : I → α → β} {g : I → α → γ}
    (hf : R A f) (hg : R A g) : R A (fun i x => (f i x,g i x)) := by
  obtain ⟨_,h,e⟩ := hf
  obtain ⟨_,k,d⟩ := hg
  refine ⟨_,(h.pair k).bind (.pr _ (Primrec₂.natPair.comp fstT_pr sndT_pr)),?_⟩
  intro i x
  simp only [d,e,Part.bind_some,Part.map_some,OracleBlocks.Machine.left,OracleBlocks.Machine.right]
  rfl

private theorem R.run {f : I → ℕ → ℕ} (h : R A f) :
    ∃ e, ∀ i, computes e (A i) (f i) := by
  obtain ⟨_,hg,he⟩ := h
  obtain ⟨e,h⟩ := hg.uniform
  exact ⟨e,fun i x => Part.eq_some_iff.mp ((h _ _).trans (he i x))⟩

private abbrev Rel (B : Set ℕ) (f : α → β) := R (fun _ : Unit => B) (fun _ => f)

private theorem ofOracle {B : Set ℕ} {f : ℕ → ℕ} (h : functionReducible f B) : Rel B f := by
  obtain ⟨e,he⟩ := h
  exact ⟨phi e, Uniform.generated ⟨e,fun _ _ => rfl⟩,fun _ x => Part.eq_some_iff.mpr (he x)⟩

private theorem searchR {b : I → α × ℕ → Bool} (hb : R A b)
    (ht : ∀ i x, ∃ n, b i (x,n) = true) :
    ∃ f : I → α → ℕ, R A f ∧ ∀ i x, b i (x,f i x) = true := by
  classical
  let c (v : Bool) := cond v 0 (1 : ℕ)
  have hc : Computable c := Computable.cond .id (.const 0) (.const 1)
  obtain ⟨g,hg,eg⟩ := hb.map hc
  let f i x := Nat.find (ht i x)
  refine ⟨f,⟨_,OracleBlocks.generatedSearch _
    ((Generated.pr _ (Primrec₂.natPair.comp fstT_pr sndT_pr)).bind hg),?_⟩,
    fun i x => Nat.find_spec (ht i x)⟩
  intro i x
  have e (n : ℕ) : g (A i) (Nat.pair (encode x) n) = Part.some (c (b i (x,n))) := eg i (x,n)
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  constructor
  · simp [e,c,show b i (x,f i x) = true from Nat.find_spec (ht i x)]
  · intro m hm
    have hn : b i (x,m) ≠ true := Nat.find_min (ht i x) hm
    simp [e,c,hn]

variable {B : Set ℕ}

private theorem recR {g : α → β} {h : α × ℕ × β → β}
    (hg : Rel B g) (hh : Rel B h) :
    Rel B (fun z : α × ℕ => Nat.rec (motive := fun _ => β) (g z.1)
      (fun j v => h (z.1,j,v)) z.2) := by
  obtain ⟨G,hG,eG⟩ := hg
  obtain ⟨H,hH,eH⟩ := hh
  let k z := Nat.pair (fstT z) (Nat.pair (fstT (sndT z)) (sndT (sndT z)))
  have hk : Primrec k := Primrec₂.natPair.comp fstT_pr
    (Primrec₂.natPair.comp (fstT_pr.comp sndT_pr) (sndT_pr.comp sndT_pr))
  refine ⟨_,(Generated.pr _ (pairT_pr.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair))).bind
    (OracleBlocks.generatedIteration _ _ hG ((Generated.pr k hk).bind hH)),?_⟩
  rintro i ⟨x,n⟩
  simp only [encode_prod_val,Nat.unpair_pair,Part.bind_some,OracleBlocks.Machine.left,
    OracleBlocks.Machine.right,encode_nat]
  induction n with
  | zero => exact eG i x
  | succ n ih =>
    rw [OracleBlocks.iteration,ih,Part.bind_some]
    simp only [k,OracleBlocks.Machine.left,OracleBlocks.Machine.right]
    exact eH i (x,n,_)

private theorem allR [Inhabited α] {b : α → ℕ → Bool} {m : α → ℕ}
    (hb : Rel B (fun z : α × ℕ => b z.1 z.2)) (hm : Computable m) :
    Rel B (fun x => allB (b x) (m x)) := by
  have h : Rel B (fun z : α × ℕ × Bool => cond (b z.1 z.2.1) z.2.2 false) :=
    ((hb.comp (pureR (Computable.fst.pair (Computable.fst.comp .snd)))).pair
      (pureR (Computable.snd.comp .snd))).map (Computable.cond .fst .snd (.const false))
  exact (recR (pureR (.const true)) h).comp (pureR (Computable.id.pair hm))

private abbrev Task := ℕ × List ℕ
private abbrev Trial := Task × ℕ
private def idx (z : Trial) := z.1.1.unpair.1
private def prec (z : Trial) := z.2.unpair.2
private def old (z : Trial) := z.2.unpair.1
private def level (z : Trial) := z.1.1.unpair.2
private def size (z : Trial) := z.1.2.length
private def entry (z : Trial) (j : ℕ) := z.1.2.getD j 0

private theorem idxC : Computable idx :=
  Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp (Computable.fst.comp .fst))
private theorem precC : Computable prec :=
  Computable.snd.comp (Primrec.unpair.to_comp.comp .snd)
private theorem oldC : Computable old :=
  Computable.fst.comp (Primrec.unpair.to_comp.comp .snd)
private theorem levelC : Computable level :=
  Computable.snd.comp (Primrec.unpair.to_comp.comp (Computable.fst.comp .fst))
private theorem sizeC : Computable size :=
  Primrec.list_length.to_comp.comp (Computable.snd.comp .fst)
private theorem entryC : Computable₂ entry :=
  ((Primrec.list_getD 0).to_comp.comp (Computable.snd.comp (Computable.fst.comp .fst)) .snd).to₂

private def fresh (d : ℕ → ℕ) (z : Trial) :=
  allB (fun j => decide ((2 ^ prec z : ℚ)⁻¹ <
    rat (d (encode (idx z,entry z j,prec z))))) (size z)

private def hit (d : ℕ → ℕ) (z : Trial) :=
  decide (old z < size z) && decide
    (rat (d (encode (idx z,entry z (old z),prec z))) + (2 ^ prec z : ℚ)⁻¹ <
      (2 ^ level z : ℚ)⁻¹)

private theorem tests {d : ℕ → ℕ} (hd : Rel B d) :
    Rel B (fresh d) ∧ Rel B (hit d) := by
  obtain ⟨_,_,add,_,_,_,_,_,lt,_⟩ := arithmeticTheorem
  have dy := dyadicTheorem.2.2.1.to_comp
  have h : Rel B (fun z : Trial × ℕ => d (encode (idx z.1,entry z.1 z.2,prec z.1))) :=
    hd.comp (pureR (Computable.encode.comp ((idxC.comp .fst).pair
      ((entryC.comp .fst .snd).pair (precC.comp .fst)))))
  constructor
  · apply allR (m := size) _ sizeC
    have t := ((pureR (dy.comp (precC.comp (Computable.fst (β := ℕ))))).pair h).map
      (lt.decide.to_comp.comp .fst .snd)
    simpa only [rat_code] using t
  · have u := h.comp (pureR (Computable.id.pair oldC))
    have w := (u.pair (pureR (dy.comp precC))).map (add.to_comp.comp .fst .snd)
    have v := (w.pair (pureR (dy.comp levelC))).map (lt.decide.to_comp.comp .fst .snd)
    have t := ((pureR (Primrec.nat_lt.decide.to_comp.comp oldC sizeC)).pair v).map
      (Computable.cond .fst .snd (.const false))
    have eq (a b : Bool) : cond a b false = (a && b) := by cases a <;> rfl
    simp only [rat_code,eq,id_eq] at t
    convert t using 1
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [hit]

variable {X : Type u} [MetricSpace X] {a : ℕ → X}
private def Accurate (a : ℕ → X) (d : ℕ → ℕ) := ∀ i j n : ℕ,
  |(rat (d (encode (i,j,n))) : ℝ) - dist (a i) (a j)| ≤ error n

private theorem testTotal {d : ℕ → ℕ} (he : Accurate a d) (t : Task) :
    ∃ n, (fresh d (t,n) || hit d (t,n)) = true := by
  let i := t.1.unpair.1
  let k := t.1.unpair.2
  by_cases h : ∀ j < t.2.length, 0 < dist (a i) (a (t.2.getD j 0))
  · obtain ⟨r,hr,hm⟩ := margin _ _ h
    obtain ⟨n,hn⟩ := small (half_pos hr)
    refine ⟨Nat.pair 0 n,?_⟩
    rw [Bool.or_eq_true]
    left
    rw [fresh,allB_iff]
    intro j hj
    rw [decide_eq_true_eq,← Rat.cast_lt (K := ℝ)]
    simp only [prec,idx,entry,Nat.unpair_pair,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat]
    change error n < (rat (d (encode (i,t.2.getD j 0,n))) : ℝ)
    linarith [(abs_le.mp (he i (t.2.getD j 0) n)).1,hm j hj]
  · push Not at h
    obtain ⟨j,hj,h⟩ := h
    obtain ⟨n,hn⟩ := small (half_pos (positive k))
    refine ⟨Nat.pair j n,?_⟩
    rw [Bool.or_eq_true]
    right
    simp only [hit,old,prec,idx,entry,size,level,Nat.unpair_pair,hj,decide_true,
      Bool.true_and,decide_eq_true_eq,← Rat.cast_lt (K := ℝ),Rat.cast_add,Rat.cast_inv,
      Rat.cast_pow,Rat.cast_ofNat]
    change (rat (d (encode (i,t.2.getD j 0,n))) : ℝ) + error n < error k
    linarith [(abs_le.mp (he i (t.2.getD j 0) n)).2]

private def StepOK (a : ℕ → X) (s : Task → List ℕ) := ∀ n l,
  (s (n,l) = l ∧ ∃ j ∈ l, dist (a n.unpair.1) (a j) < error n.unpair.2) ∨
  (s (n,l) = l ++ [n.unpair.1] ∧ a n.unpair.1 ∉ l.map a)

private theorem makeStep {d : ℕ → ℕ} (hd : Rel B d) (he : Accurate a d) :
    ∃ s, Rel B s ∧ StepOK a s := by
  obtain ⟨hf,hh⟩ := tests hd
  have hc : Computable (fun z : Bool × Bool => z.1 || z.2) :=
    (Computable.cond .fst (.const true) .snd).of_eq fun ⟨b,c⟩ => by cases b <;> rfl
  obtain ⟨f,hf',ht⟩ := searchR ((hf.pair hh).map hc) (fun _ t => testTotal he t)
  let g t := f () t
  let s (t : Task) := cond (fresh d (t,g t)) (t.2 ++ [t.1.unpair.1]) t.2
  have hg : Rel B g := hf'
  refine ⟨s,?_,?_⟩
  · have ht' := hf.comp ((pureR Computable.id).pair hg)
    have ha : Computable (fun t : Task => t.2 ++ [t.1.unpair.1]) :=
      Primrec.list_append.to_comp.comp .snd (Primrec.list_cons.to_comp.comp
        (Computable.fst.comp (Primrec.unpair.to_comp.comp .fst)) (.const []))
    exact (ht'.pair (pureR (ha.pair .snd))).map
      (Computable.cond .fst (Computable.fst.comp .snd) (Computable.snd.comp .snd))
  intro n l
  let t := (n,l)
  let z := (t,g t)
  have hor : (fresh d z || hit d z) = true := ht () t
  cases e : fresh d z with
  | true =>
    right
    refine ⟨by change cond (fresh d z) _ _ = _; rw [e]; rfl,?_⟩
    rw [fresh,allB_iff] at e
    intro h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    obtain ⟨m,hm,rfl⟩ := List.getElem_of_mem hj
    have hq := e m hm
    rw [decide_eq_true_eq,← Rat.cast_lt (K := ℝ)] at hq
    simp only [Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat] at hq
    have hu := (abs_le.mp (he (idx z) (entry z m) (prec z))).2
    have heq : a (entry z m) = a (idx z) := by
      change a (l.getD m 0) = _
      rw [List.getD_eq_getElem _ _ hm]
      exact eq
    rw [heq,dist_self,sub_zero] at hu
    exact (not_lt_of_ge hu) hq
  | false =>
    left
    rw [e,Bool.false_or,hit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
      ← Rat.cast_lt (K := ℝ),Rat.cast_add,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat] at hor
    simp only [Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat] at hor
    refine ⟨by change cond (fresh d z) _ _ = _; rw [e]; rfl,entry z (old z),?_,?_⟩
    · change l.getD (old z) 0 ∈ l
      rw [List.getD_eq_getElem _ _ (show old z < l.length from hor.1)]
      exact List.getElem_mem _
    · change dist (a (idx z)) (a (entry z (old z))) < error (level z)
      apply lt_of_le_of_lt _ hor.2
      have h := (abs_le.mp (he (idx z) (entry z (old z)) (prec z))).1
      unfold error at h
      linarith


private def stages (s : Task → List ℕ) : ℕ → List ℕ :=
  Nat.rec [] (fun n l => s (n,l))

private theorem build (ha : DenseRange a) {s : Task → List ℕ}
    (hs : Rel B s) (hok : StepOK a s) :
    ∃ l : ℕ → List ℕ, Rel B l ∧ (∀ m n, m ≤ n → List.IsPrefix (l m) (l n)) ∧
      (∀ n, ((l n).map a).Nodup) ∧ Dense {x | ∃ n, x ∈ (l n).map a} := by
  let l := stages s
  have e (n) : l (n+1) = s (n,l n) := rfl
  have next (n) : List.IsPrefix (l n) (l (n+1)) := by
    rw [e]
    rcases hok n (l n) with h|h <;> rw [h.1]; simp
  refine ⟨l,?_,?_,?_,?_⟩
  · have hh : Rel B (fun z : ℕ × ℕ × List ℕ => s z.2) := hs.comp (pureR .snd)
    exact (recR (pureR (.const [])) hh).comp (pureR ((Computable.const 0).pair .id))
  · intro m n h
    induction h with
    | refl => exact List.prefix_refl _
    | step h ih => exact ih.trans (next _)
  · intro n
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      rw [e]
      rcases hok n (l n) with h|h
      · rwa [h.1]
      · rw [h.1,List.map_append]
        simpa [List.nodup_append,ih] using h.2
  · rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp ha x _ (half_pos hr)
    obtain ⟨k,hk⟩ := small (half_pos hr)
    let n := Nat.pair i k
    have h := hok n (l n)
    rw [← e] at h
    simp only [n,Nat.unpair_pair] at h
    rcases h with ⟨_,j,hj,hj'⟩|⟨eq,_⟩
    · refine ⟨a j,?_,n,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
      rw [Metric.mem_ball,dist_comm]
      linarith [dist_triangle x (a i) (a j)]
    · refine ⟨a i,?_,n+1,?_⟩
      · rw [Metric.mem_ball,dist_comm]; linarith
      · rw [eq]; simp

omit [MetricSpace X] in
private theorem distinct {l : List ℕ} (h : (l.map a).Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    a (l.getD i 0) = a (l.getD j 0) ↔ i = j := by
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
  simpa using (h.getElem_inj (hi := show i < (l.map a).length by simpa)
    (hj := show j < (l.map a).length by simpa))



private theorem select {l : ℕ → List ℕ} (hl : Rel B l)
    (hp : ∀ m n, m ≤ n → List.IsPrefix (l m) (l n))
    (hn : ∀ n, ((l n).map a).Nodup) (hd : Dense {x | ∃ n, x ∈ (l n).map a}) :
    ∃ p : ℕ → ℕ, Rel B p ∧ DenseRange (a ∘ p) ∧
      (Infinite X → Function.Injective (a ∘ p)) ∧
      ∃ t : ℕ × ℕ → Bool, Computable t ∧ ∀ i j, t (i,j) = true ↔ a (p i) = a (p j) := by
  have ranks : ∃ r : ℕ → ℕ, Computable r ∧ (∀ i, ∃ n, r i < (l n).length) ∧
      (∀ n i, i < (l n).length → r i = i) ∧ (Infinite X → Function.Injective r) := by
    by_cases h : ∀ i : ℕ, ∃ n, i < (l n).length
    · exact ⟨id,.id,h,fun _ _ _ => rfl,fun _ => Function.injective_id⟩
    push Not at h
    obtain ⟨b,hb⟩ := h
    let S := Set.range (fun n => (l n).length)
    have hB : BddAbove S := ⟨b,by rintro _ ⟨n,rfl⟩; exact hb n⟩
    obtain ⟨m,hm⟩ := Nat.sSup_mem (s := S) (Set.range_nonempty _) hB
    have hmax (n) : (l n).length ≤ (l m).length := by
      change (l m).length = sSup S at hm
      rw [hm]
      exact le_csSup hB (Set.mem_range_self n)
    have hd' : Dense {x | x ∈ (l m).map a} := by
      apply hd.mono
      rintro x ⟨n,hx⟩
      rcases le_total n m with h|h
      · exact ((hp n m h).map a).subset hx
      · rwa [(hp m n h).eq_of_length_le (hmax n)]
    have fin := List.finite_toSet ((l m).map a)
    have eq := hd'.closure_eq
    rw [fin.isClosed.closure_eq] at eq
    have pos : 0 < (l m).length := by
      have hx : a 0 ∈ (l m).map a := Set.eq_univ_iff_forall.mp eq _
      cases e : l m <;> simp [e] at hx ⊢
    refine ⟨fun i => i % (l m).length,(Primrec.nat_mod.comp .id (.const _)).to_comp,
      fun i => ⟨m,Nat.mod_lt i pos⟩,fun n i hi => Nat.mod_eq_of_lt (hi.trans_le (hmax n)),?_⟩
    intro inf
    rw [eq] at fin
    exact (Set.infinite_univ fin).elim
  obtain ⟨r,hr,ht,hfix,hinj⟩ := ranks
  have check : Rel B (fun z : ℕ × ℕ => decide (r z.1 < (l z.2).length)) := by
    have c := ((pureR (hr.comp (Computable.fst (β := ℕ)))).pair
      ((hl.comp (pureR .snd)).map Primrec.list_length.to_comp)).map
        (Primrec.nat_lt.decide.to_comp.comp .fst .snd)
    convert c using 1
  obtain ⟨f,hf,hw⟩ := searchR check (by
    intro _ i
    simpa using ht i)
  let w := f ()
  have hw' (i) : r i < (l (w i)).length := of_decide_eq_true (hw () i)
  let p i := (l (w i)).getD (r i) 0
  have hwc : Rel B w := hf
  have ep (i n) (h : r i < (l n).length) : p i = (l n)[r i] := by
    unfold p
    rw [List.getD_eq_getElem _ _ (hw' i)]
    rcases le_total (w i) n with h'|h'
    · exact (hp _ _ h').getElem _
    · exact ((hp _ _ h').getElem _).symm
  have iffEq (i j) : a (p i) = a (p j) ↔ r i = r j := by
    let n := max (w i) (w j)
    have hi := (hw' i).trans_le (hp _ n (le_max_left ..)).length_le
    have hj := (hw' j).trans_le (hp _ n (le_max_right ..)).length_le
    rw [ep i n hi,ep j n hj]
    simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] using
      distinct (hn n) hi hj
  refine ⟨p,((hl.comp hwc).pair (pureR hr)).map ((Primrec.list_getD 0).to_comp.comp .fst .snd),
    ?_,fun inf i j h => hinj inf ((iffEq i j).mp h),_,
    Primrec.eq.decide.to_comp.comp (hr.comp .fst) (hr.comp .snd),?_⟩
  · apply hd.mono
    rintro x ⟨n,hx⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
    refine ⟨i,congrArg a ?_⟩
    rw [ep i n (by rwa [hfix n i hi])]
    simp [hfix n i hi]
  · intro i j
    simpa using (iffEq i j).symm


private abbrev Inputs (a : ℕ → X) := {z : X × Name // Valid a z.2 z.1}
private def auxOracle (B : Set ℕ) (a : ℕ → X) (i : Inputs a) :=
  join B (graph i.val.2)

private theorem liftR {f : ℕ → ℕ} (hf : Rel B f) (a : ℕ → X) :
    R (auxOracle B a) (fun _ => f) := by
  obtain ⟨d,hd⟩ := hf.run
  obtain ⟨l,_,hl⟩ := liftIndex
  exact ⟨phi (l d),Uniform.generated ⟨_,fun _ _ => rfl⟩,
    fun i x => Part.eq_some_iff.mpr (hl d B (graph i.val.2) f (hd ()) x)⟩

private theorem readR (B : Set ℕ) (a : ℕ → X) :
    R (auxOracle B a) (fun i => i.val.2) := by
  let ask (z : ℕ × ℕ) := 2 * pairT z.1 z.2 + 1
  have hc : Computable ask := (Primrec.succ.comp
    (Primrec.nat_mul.comp (.const 2) (pairT_pr.comp .fst .snd))).to_comp
  have query : R (auxOracle B a) (fun i => characteristic (auxOracle B a i)) :=
    ⟨_,Generated.ask,fun _ _ => rfl⟩
  have check := (query.comp (pureR hc)).map
    (Primrec.eq.decide.to_comp.comp .id (.const 1))
  have eq (i : Inputs a) (n j : ℕ) :
      decide (characteristic (auxOracle B a i) (ask (n,j)) = 1) = true ↔ i.val.2 n = j := by
    simp [characteristic,bit,auxOracle,ask,odd]
  obtain ⟨f,hf,he⟩ := searchR check (fun i n => ⟨_,(eq i n _).mpr rfl⟩)
  have e : (fun i : Inputs a => i.val.2) = f :=
    funext fun i => funext fun n => (eq i n _).mp (he i n)
  rwa [e]

private theorem reverseMap {p : ℕ → ℕ} (hp : Rel B p) (a : ℕ → X) :
    ComputableMap (a ∘ p) a B id := by
  obtain ⟨e,he⟩ := ((liftR hp (a ∘ p)).comp (readR B (a ∘ p))).run
  exact ⟨e,fun x q hq => ⟨p ∘ q,he ⟨(x,q),hq⟩,hq⟩⟩

private def closeTest (d p q : ℕ → ℕ) (z : ℕ × ℕ) :=
  let m := z.2.unpair.2
  decide (rat (d (encode (q m,p z.2.unpair.1,m))) + (2^m : ℚ)⁻¹ + (2^m : ℚ)⁻¹ <
    (2^z.1 : ℚ)⁻¹)

private theorem closeR {p d : ℕ → ℕ} (hp : Rel B p) (hd : Rel B d) (a : ℕ → X) :
    R (auxOracle B a) (fun i => closeTest d p i.val.2) := by
  obtain ⟨_,_,add,_,_,_,_,_,lt,_⟩ := arithmeticTheorem
  have dy := dyadicTheorem.2.2.1.to_comp
  have hm : Computable (fun z : ℕ × ℕ => z.2.unpair.2) :=
    Computable.snd.comp (Primrec.unpair.to_comp.comp .snd)
  have hj : Computable (fun z : ℕ × ℕ => z.2.unpair.1) :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp .snd)
  have q := (readR B a).comp (pureR hm)
  have j := (liftR hp a).comp (pureR hj)
  have u := (liftR hd a).comp ((q.pair (j.pair (pureR hm))).map Computable.encode)
  have v := (u.pair (pureR (dy.comp hm))).map (add.to_comp.comp .fst .snd)
  have w := (v.pair (pureR (dy.comp hm))).map (add.to_comp.comp .fst .snd)
  have t := (w.pair (pureR (dy.comp .fst))).map (lt.decide.to_comp.comp .fst .snd)
  simp only [rat_code] at t
  exact t


private theorem closeIff (d p q : ℕ → ℕ) (n v : ℕ) :
    closeTest d p q (n,v) = true ↔
    (rat (d (encode (q v.unpair.2,p v.unpair.1,v.unpair.2))) : ℝ) +
      error v.unpair.2 + error v.unpair.2 < error n := by
  simp only [closeTest,decide_eq_true_eq,← Rat.cast_lt (K := ℝ)]
  simp [error]

private theorem forwardMap {p d : ℕ → ℕ} (hp : Rel B p) (hd : Rel B d)
    (he : Accurate a d) (hb : DenseRange (a ∘ p)) :
    ComputableMap a (a ∘ p) B id := by
  have total (i : Inputs a) (n : ℕ) : ∃ v, closeTest d p i.val.2 (n,v) = true := by
    rcases i with ⟨⟨x,q⟩,hq⟩
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hb x _ (positive n)
    change dist x (a (p j)) < error n at hj
    obtain ⟨m,hm⟩ := small (show 0 < (error n - dist x (a (p j))) / 4 by linarith)
    refine ⟨Nat.pair j m,(closeIff ..).mpr ?_⟩
    simp only [Nat.unpair_pair]
    linarith [(abs_le.mp (he (q m) (p j) m)).2,hq m,dist_triangle (a (q m)) x (a (p j))]
  obtain ⟨f,hf,ht⟩ := searchR (closeR hp hd a) total
  obtain ⟨e,hr⟩ := (hf.map (Computable.fst.comp Primrec.unpair.to_comp)).run
  refine ⟨e,?_⟩
  intro x q hq
  let i : Inputs a := ⟨(x,q),hq⟩
  refine ⟨fun n => (f i n).unpair.1,hr i,?_⟩
  intro n
  let j := (f i n).unpair.1
  let m := (f i n).unpair.2
  have h : (rat (d (encode (q m,p j,m))) : ℝ) + error m + error m < error n :=
    (closeIff ..).mp (ht i n)
  change dist (a (p j)) x < error n
  have tri := dist_triangle (a (p j)) (a (q m)) x
  rw [dist_comm (a (p j)) (a (q m))] at tri
  linarith [(abs_le.mp (he (q m) (p j) m)).1,hq m]

private theorem main {d : ℕ → ℕ} (ha : DenseRange a) (hd : Rel B d) (he : Accurate a d) :
    ∃ p : ℕ → ℕ, Rel B p ∧ DenseRange (a ∘ p) ∧ Properties a (a ∘ p) B := by
  obtain ⟨s,hs,hok⟩ := makeStep hd he
  obtain ⟨l,hl,hp,hn,hdense⟩ := build ha hs hok
  obtain ⟨p,hc,hb,hi,ht⟩ := select hl hp hn hdense
  exact ⟨p,hc,hb,hi,ht,forwardMap hc hd he hb,reverseMap hc a⟩

private theorem ordinary {f : ℕ → ℕ} (h : Rel ∅ f) : Computable f := by
  obtain ⟨F,hF,he⟩ := h
  exact (emptyPart hF).of_eq_tot fun x => Part.eq_some_iff.mp (he () x)

private abbrev Triple := ℕ × ℕ × ℕ

theorem denseTheorem : denseSpec.{u} := by
  rintro X inst a ⟨ha,d,hd,he⟩
  let D (n : ℕ) := d ((decode (α := Triple) n).getD default)
  have hD : Computable D :=
    hd.comp (Primrec.option_getD_default.to_comp.comp Computable.decode)
  have h : Accurate a D := by
    intro i j n
    simpa [D] using he i j n
  obtain ⟨p,hp,hb,hprop⟩ := main ha (B := ∅) (pureR hD) h
  have hc := ordinary hp
  exact ⟨p,hc,⟨hb,fun z => d (p z.1,p z.2.1,z.2.2),
    hd.comp ((hc.comp .fst).pair ((hc.comp (Computable.fst.comp .snd)).pair
      (Computable.snd.comp .snd))),fun i j n => he _ _ n⟩,hprop⟩

theorem relativeTheorem : relativeSpec.{u} := by
  rintro X inst a B ⟨ha,d,hd,he⟩
  have hc := ofOracle hd
  obtain ⟨p,hp,hb,hprop⟩ := main ha hc he
  obtain ⟨e,he'⟩ := hp.run
  let u (n : ℕ) := (decode (α := Triple) n).getD default
  have hu : Computable u := Primrec.option_getD_default.to_comp.comp Computable.decode
  let D n := d (encode (p (u n).1,p (u n).2.1,(u n).2.2))
  have hD : Rel B D :=
    hc.comp (((hp.comp (pureR (Computable.fst.comp hu))).pair
      ((hp.comp (pureR (Computable.fst.comp (Computable.snd.comp hu)))).pair
        (pureR (Computable.snd.comp (Computable.snd.comp hu))))).map Computable.encode)
  obtain ⟨k,hk⟩ := hD.run
  refine ⟨p,⟨e,he' ()⟩,⟨hb,D,⟨k,hk ()⟩,?_⟩,hprop⟩
  intro i j n
  simpa [D,u] using he (p i) (p j) n

end
end PC2D1.FND05.DenseDecEq

