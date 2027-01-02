import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ConstrainedBaire
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SmoothEnvelope

namespace PC2D1.FND06.ConstrainedBaire
open EffectiveBases SmoothEnvelope FND05 SequenceTrees Lightface C05_01 FastCodes Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {s : Set Baire} {z : Base} {k n : ℕ}

def agree (n : ℕ) (x y : Baire) := ∀ i, i < n → x i = y i

lemma agreeA (z : Base) (j : Fin 2) (y : Baire) (n : ℕ) :
    A z (fun a : Args 0 2 => agree n (a.2 j) y) := by
  induction n with
  | zero =>
    exact (relA (z := z) (m := 0) (r := 2) Primrec.eq (C.const _ 0) (C.const _ 0)).iff
      fun a => by simp [agree]
  | succ n ih =>
    apply (ih.and (relA Primrec.eq ((parts z 0 2 j).atIndex (C.const _ n))
      (C.const _ (y n)))).iff
    exact fun a => ⟨fun ⟨h,e⟩ i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (h i) (fun q => q.symm ▸ e),fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩⟩

abbrev Ticket (z : Base) (s : Set Baire) (k : ℕ) := ↥(basis z s k)
def cut (R : Set (Baire × Baire)) (u v : Baire) (m n : ℕ) : Set (Power s k) :=
  {x | agree m (pack x) u ∧ ∃ w, (pack x,w) ∈ R ∧ agree n w v}

structure Good (B : Ticket z s k) (R : Set (Baire × Baire)) : Prop where
  closed : IsClosed R
  image : ∀ y, y ∈ pack '' B.val ↔ ∃ w, (y,w) ∈ R
  restrict : ∀ u v m n, basic z (cut (s := s) (k := k) R u v m n)

lemma represent (B : Ticket z s k) : ∃ R, Good B R := by
  have hb : basic z B.val := B.property
  obtain ⟨T,⟨e,he⟩,eq⟩ := (trees z _).mp hb
  let R := D03_01.pack ⁻¹' body (T Fin.elim0)
  have im (y : Baire) : y ∈ pack '' B.val ↔ ∃ w, (y,w) ∈ R :=
    (Iff.of_eq (congrFun (congrFun eq Fin.elim0) (fun _ => y))).trans
      (D03_01.projectRows _ _ _)
  refine ⟨R,(D03_01.closedPaths _).preimage D03_01.packCont,im,?_⟩
  intro u v m n
  obtain ⟨l,_,p⟩ := path 0 1
  have ht : RecursiveTest (m := 1) (r := 2) z
      (fun a x => SequenceTrees.initial (rows x) (a 0) ∈ (T (Fin.tail a)).val) :=
    ⟨l e,p z T e he⟩
  have ar : A z (fun a : Args 0 2 => rows a.2 ∈ body (T Fin.elim0)) := by
    have h := allArith (Arith.atom ht)
    simpa only [A,Arithmetic,body,Set.mem_ofPred_eq,Fin.cons_zero,Fin.tail_cons,
      show ∀ a : Numbers 0, T a = T Fin.elim0 from fun a => congrArg T (Subsingleton.elim _ _)] using h
  refine ⟨_,(ar.and ((agreeA z 1 u m).and (agreeA z 0 v n))),?_⟩
  intro a x
  have ex : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim _ _)
  generalize hx : x 0 = y at ex
  rw [ex]
  change y ∈ pack '' cut (s := s) (k := k) R u v m n ↔
    ∃ w, (y,w) ∈ R ∧ agree m y u ∧ agree n w v
  constructor
  · rintro ⟨t,⟨h,w,hw,g⟩,rfl⟩
    exact ⟨w,hw,h,g⟩
  · rintro ⟨w,hw,h,g⟩
    obtain ⟨t,_,rfl⟩ := (im y).mpr ⟨w,hw⟩
    exact ⟨t,⟨h,w,hw,g⟩,rfl⟩

lemma univBasic (hd : domain z s) : basic z (Set.univ : Set (Power s k)) := by
  unfold basic
  rw [Set.image_univ]
  exact (hd k).1

structure Log (z : Base) (s : Set Baire) (k n : ℕ) where
  u : Baire
  B : ℕ → Ticket z s k
  v : ℕ → Baire

def depth (k n : ℕ) := n * (k+1)
variable {R : Ticket z s k → Set (Baire × Baire)}
def region (R : Ticket z s k → Set (Baire × Baire)) (a : Log z s k n) :=
  {x : Power s k | ∀ i, i < n → x ∈ cut (R (a.B i)) a.u (a.v i) (depth k n) n}

def nextLog (R : Ticket z s k → Set (Baire × Baire))
    (a : Log z s k n) (b : Log z s k (n+1)) :=
  agree (depth k n) b.u a.u ∧
  (∀ i, i < n → b.B i = a.B i ∧ agree n (b.v i) (a.v i)) ∧
  ∀ i, i < n+1 → (b.u,b.v i) ∈ R (b.B i)

lemma regionBasic (hd : domain z s) (hR : ∀ B, Good B (R B)) (a : Log z s k n) :
    basic z (region R a) := by
  suffices ∀ m, basic z {x : Power s k | ∀ i, i < m →
      x ∈ cut (R (a.B i)) a.u (a.v i) (depth k n) n} from this n
  intro m
  induction m with
  | zero => simpa using (univBasic (k := k) hd)
  | succ m ih =>
    convert (EffectiveBases.topology z s hd k).2.2.1 _ _ ih
      ((hR (a.B m)).restrict a.u (a.v m) (depth k n) n) using 1
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff, Nat.forall_lt_succ_right]

lemma shrink (hR : ∀ B, Good B (R B)) (a : Log z s k n)
    (B : Set (Power s k)) (hb : basic z B) (x : Power s k) (hx : x ∈ region R a ∩ B) :
    ∃ b : Log z s k (n+1), nextLog R a b ∧ x ∈ region R b ∧ region R b ⊆ region R a ∩ B := by
  let C (i : ℕ) : Ticket z s k := if i < n then a.B i else ⟨B,hb⟩
  have h (i : ℕ) : ∃ w, (pack x,w) ∈ R (C i) ∧ (i < n → agree n w (a.v i)) := by
    unfold C
    split
    · rename_i hi
      obtain ⟨w,p,q⟩ := (hx.1 i hi).2
      exact ⟨w,p,fun _ => q⟩
    · rename_i hi
      obtain ⟨w,p⟩ := (hR ⟨B,hb⟩).image (pack x) |>.mp ⟨x,hx.2,rfl⟩
      exact ⟨w,p,fun h => (hi h).elim⟩
  choose v hv using h
  have hu : agree (depth k n) (pack x) a.u := by
    by_cases hn : 0 < n
    · exact (hx.1 0 hn).1
    · simp [agree,depth,show n = 0 by omega]
  refine ⟨⟨pack x,C,v⟩,⟨hu,fun i hi => ⟨ite_eq_left hi,(hv i).2 hi⟩,
    fun i _ => (hv i).1⟩,fun i _ => ⟨fun _ _ => rfl,v i,(hv i).1,fun _ _ => rfl⟩,?_⟩
  intro y hy
  constructor
  · intro i hi
    obtain ⟨p,w,q,r⟩ := hy i (by omega)
    change (pack y,w) ∈ R (C i) at q
    rw [show C i = a.B i from ite_eq_left hi] at q
    exact ⟨fun j hj => (p j (hj.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ n)))).trans
      (hu j hj), w,q,fun j hj => (r j (by omega)).trans ((hv i).2 hi j hj)⟩
  · obtain ⟨w,q,_⟩ := (hy n (by omega)).2
    obtain ⟨t,ht,e⟩ := ((hR (C n)).image _).mpr ⟨w,q⟩
    have : t = y := inj e
    subst t
    simpa [C] using ht

lemma smallRegion (a : Log z s k n) (x y : Power s k) (hx : x ∈ region R a)
    (hy : y ∈ region R a) (i : Fin k) (j : ℕ) (hj : j < n) :
    (x i).val j = (y i).val j := by
  have e (x : Power s k) : pack x (address 0 k j i.val) = (x i).val j :=
    congrFun (congrFun (Lightface.unpack (m := 0) Fin.elim0 (fun i => (x i).val)).2 i) j
  have lt : address 0 k j i.val < depth k n := by
    have := Nat.mul_le_mul_right k hj
    unfold address depth
    rw [Nat.mul_succ]
    rw [Nat.succ_mul] at this
    omega
  rw [← e x,← e y]
  exact ((hx j hj).1 _ lt).trans ((hy j hj).1 _ lt).symm

lemma stable {α : Type} (f : ℕ → α) (l : ℕ) (h : ∀ m, l ≤ m → f (m+1) = f m)
    {n : ℕ} (hn : l ≤ n) : f n = f l := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (h m hm).trans ih

lemma diagonal (f : ℕ → Baire) (d : ℕ → ℕ) (hd : Monotone d) (le : ∀ n, n ≤ d n)
    (l : ℕ) (h : ∀ m, l ≤ m → agree (d m) (f (m+1)) (f m)) :
    ∃ u, Tendsto f atTop (𝓝 u) ∧ ∀ n, l ≤ n → agree (d n) u (f n) := by
  let u : Baire := fun i => f (l+i+1) i
  have eq (i n : ℕ) (hn : l+i+1 ≤ n) : f n i = u i :=
    stable (fun m => f m i) (l+i+1)
      (fun m hm => h m (by omega) i (lt_of_lt_of_le (by omega : i < m) (le m))) hn
  refine ⟨u,tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq
    ((eventually_ge_atTop (l+i+1)).mono (eq i)),?_⟩
  intro n hn i hi
  exact (eq i (n+l+i+1) (by omega)).symm.trans
    (stable (fun m => f m i) n (fun m hm => h m (hn.trans hm) i (hi.trans_le (hd hm)))
      (by omega : n ≤ n+l+i+1))

lemma common (hR : ∀ B, Good B (R B)) (a : ∀ n, Log z s k n)
    (h : ∀ n, nextLog R (a n) (a (n+1))) :
    ∃ x, ∀ n, x ∈ region R (a n) := by
  obtain ⟨u,tu,hu⟩ := diagonal (fun n => (a n).u) (depth k)
    (fun _ _ h => Nat.mul_le_mul_right _ h)
    (fun n => by simp [depth,Nat.mul_succ]) 0 (fun n _ => (h n).1)
  have keep (i n : ℕ) (hi : i < n) :
      ∃ w, (u,w) ∈ R ((a n).B i) ∧ agree n w ((a n).v i) := by
    obtain ⟨w,tw,hw⟩ := diagonal (fun m => (a m).v i) id monotone_id (fun _ => le_rfl)
      n (fun m hm => ((h m).2.1 i (hi.trans_le hm)).2)
    refine ⟨w,(hR _).closed.mem_of_tendsto (tu.prodMk_nhds tw) ?_,hw n le_rfl⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    have eq : (a m).B i = (a n).B i :=
      stable (fun j => (a j).B i) n (fun j hj => ((h j).2.1 i (hi.trans_le hj)).1) hm
    rw [← eq]
    cases m with
    | zero => omega
    | succ j => exact (h j).2.2 i (by omega)
  obtain ⟨w,hw,_⟩ := keep 0 1 (by decide)
  obtain ⟨x,_,hx⟩ := ((hR _).image u).mpr ⟨w,hw⟩
  subst u
  exact ⟨x,fun n i hi => ⟨hu n (Nat.zero_le _),keep i n hi⟩⟩

theorem fusion : Expected.fusion := by
  intro s z hd k
  choose R hR using (represent (z := z) (s := s) (k := k))
  refine ⟨⟨Log z s k,⟨0,fun _ => ⟨_,univBasic hd⟩,fun _ => 0⟩,region R,?_,
    regionBasic hd hR,nextLog R,shrink hR,smallRegion,?_⟩⟩
  · ext
    simp [region]
  · intro a h
    obtain ⟨x,hx⟩ := common hR a h
    refine ⟨x,hx,fun y hy => tendsto_pi_nhds.mpr fun i =>
      tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun j =>
        tendsto_nhds_of_eventually_eq ?_)⟩
    filter_upwards [eventually_gt_atTop j] with n hn
    exact smallRegion (a n) _ _ (hy n) (hx n) i j hn

lemma coordinateBasic (hd : domain z s) (i : Fin k) {B : Set (Point s)} (hb : basic z B) :
    basic z {x : Power s k | (fun _ : Fin 1 => x i) ∈ B} := by
  let j := fun _ : Fin 1 => i
  let H := ctx z 0 1
  have rc : RC H (fun a => EffectiveBases.select j (a.2 0)) := by
    apply combine (x := fun a : Args 0 1 => fun _ : Fin 1 => columns 0 k (a.2 0) i)
    intro b
    have t := ((C.last H).bin (C.const _ k) Primrec.nat_mul).bin
      (C.const _ i.val) Primrec.nat_add
    simpa only [RC,columns,address,Nat.zero_add] using
      (C.pull (D := H.more) (parts z 0 1 0) (fun a => (a.1,a.2*k+i.val)) (fun _ => rfl)
        ((C.input H).lift.pair t))
  have p := pullSigma (m := 0) (r := 1) hb Prod.fst
    (fun a _ => EffectiveBases.select j (a.2 0)) (C.input _) (fun _ => rc)
  apply FastCodes.sigmaEq (C05_01.finite z _ _ (hd k).1 p).1
  intro a x
  change (x 0 ∈ Set.range (@pack s k) ∧ EffectiveBases.select j (x 0) ∈ pack '' B) ↔ _
  constructor
  · rintro ⟨⟨v,hv⟩,h⟩
    rw [← hv,selectPack] at h
    obtain ⟨b,bh,eq⟩ := h
    rw [inj eq] at bh
    exact ⟨v,bh,hv⟩
  · rintro ⟨v,hv,e⟩
    exact ⟨⟨v,e⟩,_,hv,((selectPack j v).symm.trans (congrArg _ e))⟩

def fixes (B : Set (Point s)) (x : Power s k) : Set (Power s k) :=
  {y | ∀ j : Fin k, ((fun _ : Fin 1 => y j) ∈ B ↔ (fun _ : Fin 1 => x j) ∈ B)}

lemma fixesOpen (hd : domain z s) {B : Set (Point s)} (hb : effective z B) (x : Power s k) :
    @IsOpen _ (tau z s k) (fixes B x) := by
  let : TopologicalSpace (Power s k) := tau z s k
  have t := (EffectiveBases.topology z s hd k).2.1
  unfold fixes
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : (fun _ : Fin 1 => x j) ∈ B
  · simpa only [h,iff_true] using t.isOpen (coordinateBasic hd j hb.1)
  · simpa only [h,iff_false,Set.mem_compl_iff] using
      t.isOpen (coordinateBasic hd j (complBasic hd hb))

variable {ι : Type} [Finite ι] {r : ι → ℕ}

lemma boxOpen {U : ∀ i, Set (Power s (r i))} (hd : domain z s)
    (h : ∀ i, basic z (U i)) :
    @IsOpen _ (blockTopology z s r) (Set.univ.pi U) :=
  @isOpen_set_pi ι (fun i => Power s (r i)) (fun i => tau z s (r i)) _ U
    Set.finite_univ (fun i _ => by
      let : TopologicalSpace (Power s (r i)) := tau z s (r i)
      exact (EffectiveBases.topology z s hd _).2.1.isOpen (h i))

lemma boxAt (hd : domain z s) {P : Set (Blocks s r)} {U : Set P}
    (ho : @IsOpen _ (TopologicalSpace.induced Subtype.val (blockTopology z s r)) U)
    (x : P) (hx : x ∈ U) {B : Set (Point s)} (hb : effective z B) :
    ∃ V : ∀ i, Set (Power s (r i)), (∀ i, basic z (V i) ∧ x.val i ∈ V i ∧
      V i ⊆ fixes B (x.val i)) ∧ ∀ y : P, (∀ i, y.val i ∈ V i) → y ∈ U := by
  obtain ⟨W,hw,rfl⟩ := ho
  obtain ⟨T,ht,sub⟩ := (@isOpen_pi_iff' ι (fun i => Power s (r i))
    (fun i => tau z s (r i)) _ W).mp hw x.val hx
  have refineOne (i : ι) :
      ∃ V : Set (Power s (r i)), basic z V ∧ x.val i ∈ V ∧ V ⊆ T i ∩ fixes B (x.val i) := by
    let : TopologicalSpace (Power s (r i)) := tau z s (r i)
    exact (EffectiveBases.topology z s hd _).2.1.exists_subset_of_mem_open
      ⟨(ht i).2,fun _ => Iff.rfl⟩ ((ht i).1.inter (fixesOpen hd hb _))
  choose V hv using refineOne
  exact ⟨V,fun i => ⟨(hv i).1,(hv i).2.1,fun _ h => ((hv i).2.2 h).2⟩,
    fun y h => sub (show y.val ∈ Set.univ.pi T from fun i _ => ((hv i).2.2 (h i)).1)⟩

theorem baire : Expected.baire := by
  intro s z E hd he ι fi r D
  let T := {B : Set (Point s) | effective z B ∧ invariant E B}
  have ht : T.Countable := (EffectiveBases.topology z s hd 1).1.mono fun _ h => h.1.1
  have hu : T.Nonempty := by
    refine ⟨Set.univ,?_,fun _ _ _ => Iff.rfl⟩
    unfold SmoothEnvelope.effective
    rw [Set.image_univ]
    exact hd 1
  obtain ⟨test,surj⟩ := ht.exists_surjective hu
  let P := constrained z E r D
  let : TopologicalSpace (Blocks s r) := blockTopology z s r
  let F (i : ι) := Classical.choice (fusion z hd (r i))
  constructor
  intro f op dense
  apply dense_iff_inter_open.mpr
  rintro U oU ⟨u,hu⟩
  let State (n : ℕ) := ∀ i, (F i).State n
  let inside (n : ℕ) (a : State n) (x : Blocks s r) := ∀ i, x i ∈ (F i).region (a i)
  let Stage (n : ℕ) := {a : State n // ∃ x : P, x ∈ U ∧ inside n a x.val}
  let start : Stage 0 := ⟨fun i => (F i).start,u,hu,fun i => by
    rw [(F i).initial]
    exact Set.mem_univ _⟩
  have advance (n : ℕ) (a : Stage n) : ∃ b : Stage (n+1),
      (∀ i, (F i).step (a.val i) (b.val i)) ∧
      (∀ y : P, inside (n+1) b.val y.val → y ∈ U ∩ f n) ∧
      ∀ y, inside (n+1) b.val y → ∀ p ∈ D, ∀ q ∈ D,
        (atSlot y p ∈ (test n).val ↔ atSlot y q ∈ (test n).val) := by
    let W := {x : P | inside n a.val x.val}
    have ow : IsOpen W := by
      have h := boxOpen (r := r) hd (U := fun i => (F i).region (a.val i))
        (fun i => (F i).isBasic _)
      refine ⟨_,h,?_⟩
      ext x
      exact ⟨fun p i => p i (Set.mem_univ i),fun p i _ => p i⟩
    obtain ⟨x,hx,hxa⟩ := a.property
    obtain ⟨y,⟨hy,hya⟩,hyf⟩ := dense_iff_inter_open.mp (dense n) (U ∩ W)
      (oU.inter ow) ⟨x,hx,hxa⟩
    obtain ⟨V,hv,sub⟩ := boxAt (r := r) (P := P) hd (U := U ∩ f n)
      (oU.inter (op n)) y ⟨hy,hyf⟩ (test n).property.1
    choose b step mem smaller using fun i =>
      (F i).refineAt (a.val i) (V i) (hv i).1 (y.val i) ⟨hya i,(hv i).2.1⟩
    refine ⟨⟨b,y,hy,mem⟩,step,fun t h => sub t (fun i => (smaller i (h i)).2),?_⟩
    intro t h p hp q hq
    have same (j : Slot r) : atSlot t j ∈ (test n).val ↔ atSlot y.val j ∈ (test n).val :=
      (hv j.1).2.2 (smaller j.1 (h j.1)).2 j.2
    exact (same p).trans (((agreement z E hd he _ _).mp (y.property p hp q hq) _
      (test n).property.1 (test n).property.2).trans (same q).symm)
  choose move good using advance
  let a : ∀ n, Stage n := Nat.rec start move
  choose x hx using fun i => (F i).limit (fun n => (a n).val i)
    (fun n => (good n (a n)).1 i)
  have all (n) : inside n (a n).val x := fun i => (hx i).1 n
  have xp : x ∈ P := by
    intro p hp q hq
    apply (agreement z E hd he _ _).mpr
    intro B hb hi
    obtain ⟨n,e⟩ := surj ⟨B,hb,hi⟩
    have h := (good n (a n)).2.2 x (all (n+1)) p hp q hq
    rwa [e] at h
  have meets (n) : (⟨x,xp⟩ : P) ∈ U ∩ f n :=
    (good n (a n)).2.1 _ (all (n+1))
  exact ⟨⟨x,xp⟩,(meets 0).1,Set.mem_iInter.mpr fun n => (meets n).2⟩

end
end PC2D1.FND06.ConstrainedBaire
