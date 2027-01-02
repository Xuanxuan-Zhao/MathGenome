import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.FiniteGraphs
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_04
import Mathlib.Data.Finset.Sort

namespace PC2D1.FND05.C02_05
open Enumeration Register C02_01 EnumConversions FND04 PairData

@[simp] theorem table_encode (l : Table) : table (encode l) = l := by
  simp only [table, encode, StringCodes.decode_code, List.map_map]
  simp [Function.comp_def, (Pair.projections _ _).1, (Pair.projections _ _).2]
@[simp] theorem encode_table (n : ℕ) : encode (table n) = n := by
  simp [encode, table, Function.comp_def, (Pair.reconstruction _).1]

theorem tablePR : Primrec table :=
  Primrec.list_map StringCodes.decode_pr
    ((Pair.fstT_pr.comp Primrec.snd).pair (Pair.sndT_pr.comp Primrec.snd)).to₂

theorem validPR : PrimrecPred Valid := by
  classical
  have r : PrimrecRel (fun a : ℕ × ℕ => fun x : ℕ => x < a.1) :=
    Primrec.nat_lt.comp .snd (.comp .fst .fst)
  let step := fun (_ : Table) (z : (ℕ × ℕ) × Table × Bool) =>
    decide (∀ a ∈ z.2.1, z.1.1 < a.1) && z.2.2
  have hs : Primrec₂ step :=
    (Primrec.and.comp (r.forall_mem_list.decide.comp (.comp (.comp .fst .snd) .snd)
      (.comp (.comp .fst .fst) .snd)) (.comp (.comp .snd .snd) .snd)).to₂
  apply Primrec.primrecPred
  apply (Primrec.list_rec .id (.const true) hs).of_eq
  intro l
  induction l with
  | nil => simp [Valid]
  | cons a l ih =>
    simp only [id, step] at ih ⊢
    rw [ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    simp only [Valid,List.pairwise_cons]

theorem lookup_mem (l : Table) (h : Valid l) (x y : ℕ) :
    y ∈ lookup l x ↔ (x,y) ∈ l := by
  unfold lookup
  rw [Part.mem_ofOption]
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨k,v⟩ := p
    obtain ⟨lt,hl⟩ := List.pairwise_cons.mp h
    by_cases eq : x = k
    · subst x
      have hn : (k,y) ∉ l := fun m => Nat.lt_irrefl k (lt _ m)
      simp [hn,eq_comm]
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr eq]
      simpa [eq] using ih hl

theorem effectiveLookup : Spec.effectiveLookup := by
  refine ⟨table_encode,encode_table,lookup_mem,?_⟩
  have h : Partrec₂ (fun n => lookup (table n)) :=
    (Primrec.listLookup.comp .snd (tablePR.comp .fst)).to_comp.ofOption
  obtain ⟨t,c,ht⟩ := uniformIndex h
  exact ⟨t,c,fun n => funext (ht n)⟩

private theorem searchCE {R : ℕ × ℕ → Prop} (h : PrimrecPred R) :
    CE {x | ∃ u, R (x,u)} := by
  obtain ⟨d,c⟩ := h
  let p : ℕ → (ℕ →. Bool) := fun x u => Part.some (decide (R (x,u)))
  have hp : Partrec₂ p := c.to_comp
  refine ((presentations _).1).mpr ⟨_,Partrec.rfind hp,fun x => ?_⟩
  rw [Nat.rfind_dom]
  simp [p]

private theorem asTable (d : ℕ) (h : (W d).Finite) :
    ∃ l, Valid l ∧ lookup l = phi d := by
  classical
  let row := fun x => (x, (phi d x).toOption.getD 0)
  let l := (h.toFinset.sort).map row
  have hv : Valid l := List.pairwise_map.mpr h.toFinset.sortedLT_sort.pairwise
  refine ⟨l,hv,funext fun x => Part.ext fun y => ?_⟩
  rw [lookup_mem l hv,List.mem_map]
  constructor
  · rintro ⟨z,hz,he⟩
    have hx : z = x := congrArg Prod.fst he
    subst z
    have hd : (phi d x).Dom := h.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hz)
    have hy : (phi d x).toOption.getD 0 = y := congrArg Prod.snd he
    rw [hd.toOption] at hy
    exact hy ▸ Part.get_mem hd
  · intro hy
    refine ⟨x,(Finset.mem_sort (· ≤ ·)).mpr (h.mem_toFinset.mpr (Part.dom_iff_mem.mpr ⟨y,hy⟩)),?_⟩
    simp [row,Part.toOption_eq_some_iff.mpr hy]

private theorem inclusion {l : Table} (h : Valid l) (f : ℕ → Part ℕ) :
    Included l f ↔ graph (lookup l) ⊆ graph f := by
  constructor
  · exact fun hi u hu => hi (_,_) ((lookup_mem l h _ _).mp hu)
  · exact fun hs p hp => (memGraph _ _ _).mp
      (hs ((memGraph _ _ _).mpr ((lookup_mem l h _ _).mpr hp)))

private theorem forward (P) (hi : CE (indexSet P)) :
    ∃ D, CE D ∧ Witnesses P D := by
  obtain ⟨t,ct,ht⟩ := effectiveLookup.2.2.2
  let D := {n | Valid (table n) ∧ lookup (table n) ∈ P}
  refine ⟨D,?_,fun _ h => h.1,?_⟩
  · obtain ⟨a,ha⟩ := operations.2.1 t ct _ hi
    have test : PrimrecPred (fun q : ℕ × ℕ => Valid (table q.1) ∧ q.1 ∈ WStage a q.2) :=
      (validPR.comp (tablePR.comp .fst)).and
        (stagesProof.1.comp (.pair (.const a) (.pair .snd .fst)))
    convert searchCE test using 1
    ext n
    change Valid (table n) ∧ lookup (table n) ∈ P ↔ ∃ s, Valid (table n) ∧ n ∈ WStage a s
    rw [exists_and_left, ← Set.mem_iUnion, (stagesProof.2 a).2.2, ha]
    change _ ↔ Valid (table n) ∧ phi (t n) ∈ P
    rw [ht]
  · intro f hf
    obtain ⟨b,rfl⟩ := C01_06.acceptable.1 _ hf
    constructor
    · intro hb
      obtain ⟨d,hd,fin,sub⟩ := FiniteGraphs.finiteRestriction _ hi (extensionalIndex P) b hb
      obtain ⟨l,hl,eq⟩ := asTable d fin
      refine ⟨encode l,?_,?_⟩
      · change Valid (table _) ∧ lookup (table _) ∈ P
        rw [table_encode,eq]
        exact ⟨hl,hd⟩
      · rw [table_encode,inclusion hl,eq]
        exact sub
    · rintro ⟨n,⟨hv,hm⟩,hs⟩
      apply FiniteGraphs.upward _ hi (extensionalIndex P) (t n) b
      · change phi (t n) ∈ P
        rwa [ht]
      · rw [ht]
        exact (inclusion hv _).mp hs

private theorem eventuallyStage (a x : ℕ) : x ∈ W a ↔ ∃ s, x ∈ WStage a s := by
  rw [← Set.mem_iUnion,(stagesProof.2 a).2.2]

private theorem commonStage (a : ℕ) (l : Table)
    (h : ∀ p ∈ l, pairT p.1 p.2 ∈ W a) :
    ∃ s, ∀ p ∈ l, pairT p.1 p.2 ∈ WStage a s := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨s,hs⟩ := (eventuallyStage _ _).mp (h p (by simp))
    obtain ⟨t,ht⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨max s t,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl|hm
    · exact (stagesProof.2 a).2.1 (le_max_left _ _) hs
    · exact (stagesProof.2 a).2.1 (le_max_right _ _) (ht q hm)

private theorem backward (P) (D) (hd : CE D) (hw : Witnesses P D) :
    CE (indexSet P) := by
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨g,cg,hg⟩ := graphs.1
  let R := fun q : ℕ × ℕ => fstT q.2 ∈ WStage d (sndT q.2) ∧
    ∀ p ∈ table (fstT q.2), pairT p.1 p.2 ∈ WStage q.1 (sndT q.2)
  have row : PrimrecRel (fun p : ℕ × ℕ => fun z : ℕ × ℕ =>
      pairT p.1 p.2 ∈ WStage z.1 z.2) :=
    stagesProof.1.comp (.pair (.comp .fst .snd) (.pair (.comp .snd .snd)
      (Pair.pairT_pr.comp (.comp .fst .fst) (.comp .snd .fst))))
  have test : PrimrecPred R :=
    (stagesProof.1.comp (.pair (.const d) (.pair (Pair.sndT_pr.comp .snd)
      (Pair.fstT_pr.comp .snd)))).and
        (row.forall_mem_list.comp (tablePR.comp (Pair.fstT_pr.comp .snd))
          (.pair .fst (Pair.sndT_pr.comp .snd)))
  convert operations.2.1 g cg _ (searchCE test) using 1
  ext e
  change phi e ∈ P ↔ ∃ u, R (g e,u)
  refine (hw.2 (phi e) (C01_06.universal.comp (.const e) .id)).trans ?_
  constructor
  · rintro ⟨n,hn,inc⟩
    obtain ⟨s,hs⟩ := (eventuallyStage d n).mp hn
    obtain ⟨t,ht⟩ := commonStage (g e) (table n) (by
      rw [hg]
      exact fun p hp => (memGraph _ _ _).mpr (inc p hp))
    refine ⟨pairT n (max s t),?_⟩
    simp only [R,(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact ⟨(stagesProof.2 d).2.1 (le_max_left _ _) hs,
      fun p hp => (stagesProof.2 (g e)).2.1 (le_max_right _ _) (ht p hp)⟩
  · rintro ⟨u,hn,rows⟩
    refine ⟨fstT u,?_,?_⟩
    · exact (eventuallyStage _ _).mpr ⟨_,hn⟩
    · intro p hp
      apply (memGraph _ _ _).mp
      rw [← hg]
      exact (eventuallyStage _ _).mpr ⟨_,rows p hp⟩

theorem riceShapiro : Spec.riceShapiro :=
  fun P => ⟨forward P,fun ⟨D,hd,hw⟩ => backward P D hd hw⟩

private theorem singletonCode (v : ℕ) : Computable (fun x => encode [(x,v)]) :=
  (StringCodes.code_pr.comp (Primrec.list_cons.comp
    (Pair.pairT_pr.comp .id (.const v)) (.const []))).to_comp

private theorem singletonValid (x y : ℕ) : Valid [(x,y)] := by simp [Valid]

theorem arbitrary : Spec.arbitrary := by
  constructor
  · constructor
    · rintro n ⟨x,_,y,rfl⟩
      rw [table_encode]
      exact singletonValid _ _
    · intro f _
      constructor
      · rintro ⟨x,hx,h⟩
        obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp h
        exact ⟨_,⟨x,hx,y,rfl⟩,by simp [Included,hy]⟩
      · rintro ⟨_,⟨x,hx,y,rfl⟩,h⟩
        rw [table_encode] at h
        exact ⟨x,hx,Part.dom_iff_mem.mpr ⟨y,h (x,y) (by simp)⟩⟩
  · intro hi
    obtain ⟨t,c,ht⟩ := effectiveLookup.2.2.2
    apply C02_02.notCEComplK
    convert operations.2.1 _ (c.comp (singletonCode 0)) _ hi using 1
    ext x
    change x ∉ K ↔ phi (t (encode [(x,0)])) ∈ meets
    rw [ht,table_encode]
    simp [meets,Part.dom_iff_mem,lookup_mem _ (singletonValid x 0)]

theorem valueSeven : Spec.valueSeven := by
  let D := Set.range (fun x => encode [(x,7)])
  have hd : CE D := ((totalRanges.2 D).mpr ⟨_,singletonCode 7,rfl⟩).1
  have hw : Witnesses seven D := by
    constructor
    · rintro _ ⟨x,rfl⟩
      rw [table_encode]
      exact singletonValid _ _
    · intro f _
      constructor
      · rintro ⟨x,h⟩
        exact ⟨_,⟨x,rfl⟩,by simp [Included,h]⟩
      · rintro ⟨_,⟨x,rfl⟩,h⟩
        rw [table_encode] at h
        exact ⟨x,h (x,7) (by simp)⟩
  refine ⟨hd,hw,backward _ _ hd hw,C02_04.rice _ ?_ ?_⟩
  · exact ⟨fun _ => Part.some 7,⟨0,by simp⟩,(Computable.const 7).partrec⟩
  · exact ⟨fun _ => Part.none,by simp [seven],Partrec.none⟩

theorem infiniteDomain : Spec.infiniteDomain := by
  have basic (l : Table) (hv : Valid l) :
      Partrec (lookup l) ∧ Included l (lookup l) ∧ lookup l ∉ infDom := by
    refine ⟨(Primrec.listLookup.comp .id (.const l)).to_comp.ofOption,
      fun p hp => (lookup_mem l hv _ _).mpr hp,?_⟩
    intro hi
    apply hi
    apply (List.finite_toSet (l.map Prod.fst)).subset
    intro x hx
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hx
    exact List.mem_map.mpr ⟨(x,y),(lookup_mem l hv _ _).mp hy,rfl⟩
  constructor
  · intro l hv
    obtain ⟨c,h,fin⟩ := basic l hv
    refine ⟨c,h,fin,fun x => (l.lookup x).getD 0,
      (Primrec.option_getD.comp (Primrec.listLookup.comp .id (.const l)) (.const 0)).to_comp,
      ?_,fun _ => rfl⟩
    intro p hp
    have eq : l.lookup p.1 = some p.2 := Part.mem_ofOption.mp (h p hp)
    simp [eq]
  · rintro ⟨D,hw⟩
    have hi : (fun _ => Part.some 0) ∈ infDom := by
      simpa [infDom] using (Set.infinite_univ (α := ℕ))
    obtain ⟨n,hn,_⟩ := (hw.2 _ (Computable.const 0).partrec).mp hi
    obtain ⟨c,h,fin⟩ := basic _ (hw.1 n hn)
    exact fin ((hw.2 _ c).mpr ⟨n,hn,h⟩)

end PC2D1.FND05.C02_05
