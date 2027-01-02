import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C03_07
open Enumeration Hierarchy FND04 PairData Pair EnumConversions
open private oracleDecision checkH from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_06
noncomputable section

-- The universal argument codes an input and two independent observation times.
private def verify (e j p t : ℕ) : Prop :=
  (BoundedRun.H e (fstT p) t = 1 ∨ BoundedRun.H j (fstT p) t = 1) ∧
  ¬ (BoundedRun.H e (fstT p) (fstT (sndT p)) = 1 ∧
     BoundedRun.H j (fstT p) (sndT (sndT p)) = 1)

private theorem complement (e j : ℕ) :
    W j = (W e)ᶜ ↔ ∀ p, ∃ t, verify e j p t := by
  constructor
  · intro h p
    have dis : ¬ (BoundedRun.H e (fstT p) (fstT (sndT p)) = 1 ∧
        BoundedRun.H j (fstT p) (sndT (sndT p)) = 1) := by
      rintro ⟨a,b⟩
      have b' := (memW j _).mpr ⟨_,b⟩
      rw [h] at b'
      exact b' ((memW e _).mpr ⟨_,a⟩)
    by_cases a : fstT p ∈ W e
    · obtain ⟨t,ht⟩ := (memW _ _).mp a
      exact ⟨t,.inl ht,dis⟩
    obtain ⟨t,ht⟩ := (memW j (fstT p)).mp (by rw [h]; exact a)
    exact ⟨t,.inr ht,dis⟩
  · intro h
    ext x
    have obs (s u : ℕ) := h (pairT x (pairT s u))
    simp only [verify,(projections _ _).1,(projections _ _).2] at obs
    constructor
    · intro hj he
      obtain ⟨s,hs⟩ := (memW _ _).mp he
      obtain ⟨u,hu⟩ := (memW _ _).mp hj
      obtain ⟨_,_,hn⟩ := obs s u
      exact hn ⟨hs,hu⟩
    · intro hn
      obtain ⟨t,ht,_⟩ := obs 0 0
      exact (memW _ _).mpr ⟨t, ht.resolve_left (fun a => hn ((memW e x).mpr ⟨t,a⟩))⟩

private theorem upper : sigma 3 ∅ (unary REC) := by
  let D : Set ℕ := {u | verify (fstT u) (fstT (sndT u))
    (fstT (sndT (sndT u))) (sndT (sndT (sndT u)))}
  have hd : PrimrecPred fun u => u ∈ D := by
    have j := fstT_pr.comp sndT_pr
    have p := fstT_pr.comp (sndT_pr.comp sndT_pr)
    have x := fstT_pr.comp p
    have t := sndT_pr.comp (sndT_pr.comp sndT_pr)
    exact ((checkH fstT_pr x t).or (checkH j x t)).and
      (((checkH fstT_pr x (fstT_pr.comp (sndT_pr.comp p))).and
        (checkH j x (sndT_pr.comp (sndT_pr.comp p)))).not)
  refine ⟨by decide,D,oracleDecision hd,fun x => ?_⟩
  change DecidableSet (W (x 0)) ↔ _
  rw [C02_01.decisions.2.2, and_iff_right (show CE (W (x 0)) from ⟨_,rfl⟩)]
  simp only [CE,search,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    tupleT,D,Set.mem_ofPred_eq,(projections _ _).1,(projections _ _).2,complement]

-- Column m is filled completely when m enters W e. Until then only
-- the initial segment through m can have gaps, precisely at nonhalting n.
private def columns (e : ℕ) : Set ℕ :=
  {z | sndT z < fstT z ∨ sndT z ∈ W e ∨ fstT z ∈ K}

private def observe (e z s : ℕ) : Prop :=
  sndT z < fstT z ∨ BoundedRun.H e (sndT z) s = 1 ∨
    BoundedRun.H (fstT z) (fstT z) s = 1

private def emit (e v : ℕ) : ℕ := by
  classical
  exact if observe e (fstT v) (sndT v) then fstT v + 1 else 0

private theorem emit_pr : Primrec₂ emit := by
  classical
  have n : Primrec fun a : ℕ × ℕ => fstT (fstT a.2) := fstT_pr.comp (fstT_pr.comp .snd)
  have m : Primrec fun a : ℕ × ℕ => sndT (fstT a.2) := sndT_pr.comp (fstT_pr.comp .snd)
  have s : Primrec fun a : ℕ × ℕ => sndT a.2 := sndT_pr.comp .snd
  exact Primrec.ite ((Primrec.nat_lt.comp m n).or
    ((Primrec.eq.comp (BoundedRun.H_pr.comp (.pair .fst (.pair m s))) (.const 1)).or
     (Primrec.eq.comp (BoundedRun.H_pr.comp (.pair n (.pair n s))) (.const 1))))
    (Primrec.succ.comp (fstT_pr.comp .snd)) (.const 0)

private theorem uniform : ∃ f : ℕ → ℕ, Computable f ∧ ∀ e, W (f e) = columns e := by
  obtain ⟨d,cd,hd⟩ := uniformIndex (f := fun e v => Part.some (emit e v)) emit_pr.to_comp
  obtain ⟨b,cb,hb⟩ := streamToDomainProof
  refine ⟨b ∘ d,cb.comp cd,fun e => ?_⟩
  rw [Function.comp_apply,hb _ _ (hd e)]
  ext z
  have obs : z ∈ columns e ↔ ∃ s, observe e z s := by
    change (sndT z < fstT z ∨ sndT z ∈ W e ∨ fstT z ∈ W (fstT z)) ↔ _
    simp only [memW,observe]
    grind
  rw [obs]
  constructor
  · rintro ⟨v,hv⟩
    unfold emit at hv
    split at hv
    · rename_i h
      rw [← Nat.succ.inj hv]
      exact ⟨_,h⟩
    · omega
  · rintro ⟨s,hs⟩
    refine ⟨pairT z s,?_⟩
    unfold emit
    split
    · exact congrArg Nat.succ (projections z s).1
    · rename_i h
      rw [(projections z s).1,(projections z s).2] at h
      exact False.elim (h hs)

private theorem positive {e : ℕ} (hf : (W e)ᶜ.Finite) : DecidableSet (columns e) := by
  classical
  obtain ⟨b,hb⟩ := hf.bddAbove
  have fin : (columns e)ᶜ.Finite := by
    apply (((Set.finite_Iic b).prod (Set.finite_Iic b)).image
      (fun p : ℕ × ℕ => pairT p.1 p.2)).subset
    intro z hz
    have hm : sndT z ≤ b := hb (show sndT z ∉ W e from fun h => hz (.inr (.inl h)))
    have hn : fstT z ≤ sndT z := le_of_not_gt (fun h => hz (.inl h))
    exact ⟨(fstT z,sndT z),⟨hn.trans hm,hm⟩,(reconstruction z).1⟩
  have pr : PrimrecPred fun x => x ∈ (columns e)ᶜ :=
    (Primrec.eq.exists_mem_list.comp (.const fin.toFinset.toList) .id).of_eq
      fun x => by simp
  exact (decisionBridgeProof _).mpr (pr.not.of_eq fun x => by simp).computablePred

private theorem negative {e : ℕ} (hi : (W e)ᶜ.Infinite) : ¬ DecidableSet (columns e) := by
  intro dec
  obtain ⟨j,hj⟩ := ((C02_01.decisions.2.2 _).mp dec).2
  obtain ⟨t,_,ht⟩ := C02_01.dovetail
  apply C02_02.notCEComplK
  refine ⟨t j,Set.ext fun n => ?_⟩
  change (Register.phi (t j) n).Dom ↔ n ∉ K
  rw [(ht j n).1,hj]
  simp only [Set.mem_compl_iff,columns,Set.mem_ofPred_eq,(projections _ _).1,
    (projections _ _).2]
  constructor
  · rintro ⟨m,h⟩ hk
    exact h (.inr (.inr hk))
  · intro hk
    by_contra h
    apply hi
    apply (Set.finite_Iio n).subset
    intro m hm
    by_contra hn
    exact h ⟨m,fun a => a.elim hn (fun b => b.elim hm hk)⟩

theorem complete : Spec.complete := by
  refine ⟨upper,fun A ha => ?_⟩
  obtain ⟨g,hg⟩ := C03_06.complete.2 A ha
  obtain ⟨f,cf,hf⟩ := uniform
  refine ⟨f ∘ g,manyOneComp hg ⟨cf,fun e => ?_⟩⟩
  change (W e)ᶜ.Finite ↔ DecidableSet (W (f e))
  rw [hf]
  exact ⟨positive,fun d => by by_contra h; exact negative h d⟩

end
end PC2D1.FND05.C03_07
