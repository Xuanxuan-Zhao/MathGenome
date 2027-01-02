import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Hierarchy

namespace PC2D1.FND05.C03_05
open Enumeration Hierarchy FND04 PairData Pair EnumConversions
open private emptyEval charOne charZero from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
noncomputable section

private theorem oracleOfPr {D : Set ℕ} (h : PrimrecPred (fun x => x ∈ D)) :
    Oracle.turingLE D ∅ := by
  obtain ⟨b,hb,hv⟩ := (decisionBridgeProof D).mpr h.computablePred
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ hb.partrec
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  refine ⟨k e,fun x => ?_⟩
  change Oracle.characteristic D x ∈ Oracle.eval (k e) (Oracle.full ∅) x
  rw [(hk e).2,he]
  apply Part.mem_some_iff.mpr
  by_cases hx : x ∈ D
  · exact ((charOne D x).mpr hx).trans ((hv x).1 hx).symm
  · exact ((charZero D x).mpr hx).trans ((hv x).2 hx).symm

private theorem decOfOracle {D : Set ℕ} (h : Oracle.turingLE D ∅) :
    ComputablePred (fun x => x ∈ D) := by
  obtain ⟨e,he⟩ := h
  apply (decisionBridgeProof D).mp
  refine ⟨Oracle.characteristic D,?_,fun x => ⟨(charOne D x).mpr,(charZero D x).mpr⟩⟩
  exact (emptyEval.comp (.const e) .id).of_eq fun x => Part.eq_some_iff.mpr (he x)

private theorem probe {P : ℕ → Prop} (hp : ComputablePred P)
    {c : (ℕ × ℕ) × ℕ → ℕ} (hc : Computable c) :
    ∃ f : ℕ → ℕ → Part ℕ, Partrec₂ f ∧ ∀ x n, (f x n).Dom ↔ ∃ t, P (c ((x,n),t)) := by
  obtain ⟨d,hd⟩ := hp
  let g : ℕ × ℕ → ℕ →. Bool := fun p t => Part.some (decide (P (c (p,t))))
  have hg : Partrec₂ g := (hd.comp hc).partrec.to₂
  refine ⟨_,(Partrec.rfind hg).to₂,fun x n => ?_⟩
  rw [Nat.rfind_dom]
  simp [g]

private def initialChecks (f : ℕ → ℕ → Part ℕ) (x n : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (Part.some 0) (fun i prev => prev.bind fun _ => f x i) n

private theorem initialPart {f : ℕ → ℕ → Part ℕ} (hf : Partrec₂ f) :
    Partrec₂ (initialChecks f) :=
  Partrec.nat_rec (h := fun p : ℕ × ℕ => fun q : ℕ × ℕ => f p.1 q.1)
    Computable.snd (Computable.const (0 : ℕ)).partrec
    (hf.comp (.comp .fst .fst) (.comp .fst .snd)).to₂

private theorem initialDom (f : ℕ → ℕ → Part ℕ) (x n : ℕ) :
    (initialChecks f x n).Dom ↔ ∀ i < n, (f x i).Dom := by
  induction n with
  | zero => exact ⟨fun _ i hi => False.elim (Nat.not_lt_zero i hi), fun _ => trivial⟩
  | succ n ih =>
    constructor
    · rintro ⟨h,h'⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact ih.mp h i lt
      · exact h'
    · intro h
      exact ⟨ih.mpr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self _)⟩

private theorem indexDomain {f : ℕ → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ k : ℕ → ℕ, Computable k ∧ ∀ x n, n ∈ W (k x) ↔ (f x n).Dom := by
  obtain ⟨k,hk,h⟩ := uniformIndex hf
  refine ⟨k,hk,fun x n => ?_⟩
  change (Register.phi (k x) n).Dom ↔ _
  rw [h]

open BoundedRun (H H_pr)

theorem emptiness : Spec.emptiness := by
  constructor
  · let D : Set ℕ := {z | ¬ H (fstT z) (fstT (sndT z)) (sndT (sndT z)) = 1}
    refine ⟨by decide,D,oracleOfPr ?_,fun v => ?_⟩
    · exact (Primrec.eq.comp (H_pr.comp (fstT_pr.pair
        ((fstT_pr.comp sndT_pr).pair (sndT_pr.comp sndT_pr)))) (.const 1)).not
    · simp only [unary, EMP, Set.mem_ofPred_eq, List.ofFn_succ, List.ofFn_zero,
        search, List.cons_append, List.nil_append, tupleT,D,
        OracleBlocks.Machine.left, OracleBlocks.Machine.right]
      constructor
      · intro he t ht
        have hm := (memW (v 0) (fstT t)).mpr ⟨sndT t,ht⟩
        rw [he] at hm
        exact hm
      · intro h
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨s,hs⟩ := (memW _ _).mp hi
        exact h (pairT i s) (by simpa using hs)
  · rintro A ⟨_,D,hd,hA⟩
    obtain ⟨f,hf,h⟩ := probe (decOfOracle hd).not
      (c := fun p => pairT p.1.1 p.2)
      (pairT_pr.comp (.comp .fst .fst) .snd).to_comp
    obtain ⟨k,hk,he⟩ := indexDomain hf
    refine ⟨k,hk,fun x => ?_⟩
    have ha := hA (fun _ => x)
    simp only [unary, Set.mem_ofPred_eq, List.ofFn_succ, List.ofFn_zero,
      search, List.cons_append, List.nil_append, tupleT] at ha
    change x ∈ A ↔ W (k x) = ∅
    rw [ha,Set.eq_empty_iff_forall_notMem]
    constructor
    · intro hx n hn
      obtain ⟨t,ht⟩ := (h x n).mp ((he x n).mp hn)
      exact ht (hx t)
    · intro hx t
      by_contra ht
      exact hx 0 ((he x 0).mpr ((h x 0).mpr ⟨t,ht⟩))

private theorem tripleProbe {P : ℕ → Prop} (hp : ComputablePred P) :
    ∃ f : ℕ → ℕ → Part ℕ, Partrec₂ f ∧
      ∀ x n, (f x n).Dom ↔ ∃ t, P (pairT x (pairT n t)) :=
  probe hp (c := fun p => pairT p.1.1 (pairT p.1.2 p.2))
    (pairT_pr.comp (.comp .fst .fst) (pairT_pr.comp (.comp .snd .fst) .snd)).to_comp

theorem totality : Spec.totality := by
  constructor
  · let D : Set ℕ := {z | H (fstT z) (fstT (sndT z)) (sndT (sndT z)) = 1}
    refine ⟨by decide,D,oracleOfPr ?_,fun v => ?_⟩
    · exact Primrec.eq.comp (H_pr.comp (fstT_pr.pair
        ((fstT_pr.comp sndT_pr).pair (sndT_pr.comp sndT_pr)))) (.const 1)
    · simp only [unary,TOT,Set.mem_ofPred_eq,List.ofFn_succ,List.ofFn_zero,
        search,List.cons_append,List.nil_append,tupleT,D,
        OracleBlocks.Machine.left,OracleBlocks.Machine.right]
      rw [Set.eq_univ_iff_forall]
      exact forall_congr' (memW _)
  · rintro A ⟨_,D,hd,hA⟩
    obtain ⟨f,hf,h⟩ := tripleProbe (decOfOracle hd)
    obtain ⟨k,hk,he⟩ := indexDomain hf
    refine ⟨k,hk,fun x => ?_⟩
    have ha := hA (fun _ => x)
    simp only [unary,Set.mem_ofPred_eq,List.ofFn_succ,List.ofFn_zero,
      search,List.cons_append,List.nil_append,tupleT] at ha
    change x ∈ A ↔ W (k x) = Set.univ
    rw [ha,Set.eq_univ_iff_forall]
    exact forall_congr' fun n => ((he x n).trans (h x n)).symm

theorem finiteness : Spec.finiteness := by
  constructor
  · let D : Set ℕ := {z | fstT (sndT (sndT z)) ≤ fstT (sndT z) ∨
        ¬ H (fstT z) (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) = 1}
    refine ⟨by decide,D,oracleOfPr ?_,fun v => ?_⟩
    · have r := sndT_pr.comp sndT_pr
      exact (Primrec.nat_le.comp (fstT_pr.comp r) (fstT_pr.comp sndT_pr)).or
        (Primrec.eq.comp (H_pr.comp (fstT_pr.pair
          ((fstT_pr.comp r).pair (sndT_pr.comp r)))) (.const 1)).not
    · simp only [unary,FIN,Set.mem_ofPred_eq,List.ofFn_succ,List.ofFn_zero,
        search,List.cons_append,List.nil_append,tupleT,D,
        OracleBlocks.Machine.left,OracleBlocks.Machine.right]
      constructor
      · intro hf
        obtain ⟨b,hb⟩ := hf.bddAbove
        refine ⟨b,fun t => or_iff_not_imp_right.mpr ?_⟩
        intro ht
        exact hb ((memW _ _).mpr ⟨sndT t,not_not.mp ht⟩)
      · rintro ⟨b,hb⟩
        apply (Set.finite_Iic b).subset
        intro i hi
        obtain ⟨s,hs⟩ := (memW _ _).mp hi
        have q := hb (pairT i s)
        simp only [OracleBlocks.Machine.left,OracleBlocks.Machine.right] at q
        exact q.resolve_right (not_not.mpr hs)
  · rintro A ⟨_,D,hd,hA⟩
    obtain ⟨f,hf,h⟩ := tripleProbe (decOfOracle hd).not
    obtain ⟨k,hk,he⟩ := indexDomain (initialPart hf)
    refine ⟨k,hk,fun x => ?_⟩
    have ha := hA (fun _ => x)
    simp only [unary,Set.mem_ofPred_eq,List.ofFn_succ,List.ofFn_zero,
      search,List.cons_append,List.nil_append,tupleT] at ha
    change x ∈ A ↔ (W (k x)).Finite
    rw [ha]
    constructor
    · rintro ⟨i,hi⟩
      apply (Set.finite_Iic i).subset
      intro n hn
      change n ≤ i
      apply le_of_not_gt
      intro lt
      have dom := (initialDom f x n).mp ((he x n).mp hn) i lt
      obtain ⟨t,ht⟩ := (h x i).mp dom
      exact ht (hi t)
    · intro fin
      obtain ⟨b,hb⟩ := fin.bddAbove
      by_contra hn
      apply Nat.not_succ_le_self b
      apply hb
      apply (he x (b+1)).mpr
      apply (initialDom f x (b+1)).mpr
      intro i _
      exact (h x i).mpr (not_forall.mp fun hi => hn ⟨i,hi⟩)
end
end PC2D1.FND05.C03_05
