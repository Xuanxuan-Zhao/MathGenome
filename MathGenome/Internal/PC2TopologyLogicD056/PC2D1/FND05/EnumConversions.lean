import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EnumConversions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Enumeration
import Mathlib.Order.Interval.Finset.Nat

namespace PC2D1.FND05.EnumConversions
open Enumeration Register FND04 PairData
open BoundedRun (V stable H_pr V_pr correct)
noncomputable section

theorem uniformIndex {f : ℕ → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e x, phi (t e) x = f e x := by
  obtain ⟨all,_,s,cs,hs⟩ := C01_06.acceptable
  obtain ⟨d,hd⟩ := all _ (hf.comp Pair.fstT_pr.to_comp Pair.sndT_pr.to_comp)
  refine ⟨s d, cs.comp (.const _) .id, fun e x => ?_⟩
  simp only [hs,hd,(Pair.projections e x).1,(Pair.projections e x).2]

theorem ceBridgeProof : ceBridge := by
  intro A
  constructor
  · rintro ⟨e,rfl⟩
    exact (C01_06.universal.comp (.const e) .id).dom_re
  · intro h
    obtain ⟨all,_⟩ := C01_06.acceptable
    unfold REPred at h
    obtain ⟨e,he⟩ := all _ (h.map (Computable.const (0 : ℕ)).to₂)
    refine ⟨e, Set.ext fun x => ?_⟩
    change (phi e x).Dom ↔ _
    rw [he]
    simp [Part.dom_iff_mem]

theorem decisionBridgeProof : decisionBridge := by
  intro A
  constructor
  · rintro ⟨b,hb,h⟩
    apply (ComputablePred.of_eq (p := fun x => b x = 1) _)
    · intro x
      exact ⟨fun he => by by_contra hn; simp [(h x).2 hn] at he, (h x).1⟩
    · exact ((Primrec.eq.decide.to_comp.comp hb (.const 1))).computablePred
  · rintro ⟨d,h⟩
    exact ⟨_, Computable.cond h (.const 1) (.const 0), fun x =>
      ⟨fun hx => by simp [hx], fun hx => by simp [hx]⟩⟩

theorem memW (e x : ℕ) : x ∈ W e ↔ ∃ s, BoundedRun.H e x s = 1 := by
  change (∃ s, haltsAt (decodeProgram e) (initial x) s) ↔ _
  apply exists_congr
  intro s
  rw [(correct e x s).1, haltsAt]
  split <;> simp_all

theorem stagesProof : stages := by
  refine ⟨(Primrec.nat_le.comp (.comp .snd .snd) (.comp .fst .snd)).and
    (Primrec.eq.comp (H_pr.comp (.pair .fst (.pair (.comp .snd .snd) (.comp .fst .snd)))) (.const 1)), ?_⟩
  intro e
  refine ⟨fun s => (Set.finite_Iic s).subset fun x hx => hx.1, ?_, ?_⟩
  · intro s t h x hx
    exact ⟨hx.1.trans h, (stable e x s t h hx.2).1⟩
  · ext x
    rw [Set.mem_iUnion, memW]
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨s,hs.2⟩
    · rintro ⟨s,hs⟩
      exact ⟨max x s,le_max_left _ _, (stable e x s _ (le_max_right _ _) hs).1⟩

private def literal : ℕ → PRScheme 2
  | 0 => .zero
  | n+1 => .comp .succ (fun _ => literal n)

private theorem literal_eval (n : ℕ) (v : Fin 2 → ℕ) : (literal n).eval v = n := by
  induction n <;> simp [literal, PRScheme.eval, *]

private theorem pack_pr : Primrec PRScheme.pack := Primrec.succ.comp Primrec.encode

private theorem literal_pr : Primrec fun n => (literal n).code := by
  let step := fun (_ : ℕ) (z : ℕ) => PRScheme.pack (2,3,PRScheme.succ.code,[z])
  have hs : Primrec₂ step := pack_pr.comp (.pair (.const _) (.pair (.const _)
    (.pair (.const _) (Primrec.list_cons.comp .snd (.const [])))))
  apply (Primrec.nat_rec₁ (literal 0).code hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [literal, PRScheme.code]
    exact congrArg (step n) ih

theorem domainToTestProof : domainToTest := by
  obtain ⟨⟨h,hh⟩,_⟩ := BoundedRun.schemes
  let r := fun e => PRScheme.comp h ![literal e, .proj 0, .proj 1]
  have pr : Primrec fun e => (r e).code := by
    simp only [r, PRScheme.code, List.ofFn_succ,List.ofFn_zero]
    exact pack_pr.comp (.pair (.const _) (.pair (.const _) (.pair (.const _)
      (Primrec.list_cons.comp literal_pr (.const [(PRScheme.proj (0 : Fin 2)).code,(PRScheme.proj (1 : Fin 2)).code])))))
  refine ⟨_,pr.to_comp,fun e => ⟨r e,rfl,?_⟩⟩
  have eq (x u : ℕ) : (r e).eval ![x,u] = BoundedRun.H e x u := by
    simp [r,PRScheme.eval, hh,literal_eval]
  refine ⟨eq,fun x u => ?_,Set.ext fun x => ?_⟩
  · rw [eq, (correct e x u).1]
    split <;> simp
  · simp only [Set.mem_ofPred_eq,eq,memW]

private theorem lift_code {n} (r : PRScheme n) : (PartialTree.liftPR r).code = r.code := by
  induction r <;> simp [PartialTree.liftPR, PartialTree.code, PRScheme.code, *]

theorem compileTestProof : compileTest := by
  obtain ⟨c,hc,h,_⟩ := C01_02.forward
  refine ⟨c,hc,fun r x u => ?_⟩
  rw [← lift_code r,h]
  have hp := PartialTree.packed_eval (PartialTree.liftPR r) ![x,u]
  rw [PartialTree.eval_liftPR] at hp
  exact hp

private theorem waitFor {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ}
    (ha : Computable₂ a) (hb : Computable b) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e x (v : ℕ → ℕ),
      (∀ u, phi e (a x u) = Part.some (v u)) →
      ∀ y, y ∈ phi (t e) x ↔ y = x ∧ ∃ u, v u = b x := by
  let p := fun (z : ℕ × ℕ) (u : ℕ) =>
    (phi z.1 (a z.2 u)).map (fun w => decide (w = b z.2))
  have hp : Partrec₂ p := by
    have h : Partrec fun q : (ℕ × ℕ) × ℕ => phi q.1.1 (a q.1.2 q.2) :=
      C01_06.universal.comp (.comp .fst .fst) (ha.comp (.comp .snd .fst) .snd)
    exact h.map (g := fun q w => decide (w = b q.1.2))
      (Primrec.eq.decide.to_comp.comp .snd (hb.comp (.comp .snd (.comp .fst .fst))))
  let f := fun e x => (Nat.rfind (p (e,x))).map (fun _ => x)
  have hg : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) := Computable.snd.comp Computable.fst
  have hf : Partrec₂ f := (Partrec.rfind hp).map hg.to₂
  obtain ⟨t,ct,ht⟩ := uniformIndex hf
  refine ⟨t,ct,fun e x v hv y => ?_⟩
  rw [ht]
  have hd : (Nat.rfind (p (e,x))).Dom ↔ ∃ u, v u = b x := by
    constructor
    · rintro ⟨u,hu,_⟩
      exact ⟨u,by simpa [p,hv] using hu⟩
    · rintro ⟨u,hu⟩
      refine ⟨u,by simp [p,hv,hu],?_⟩
      intro i _
      simp [p,hv]
  change y ∈ Part.map (fun _ => x) (Nat.rfind (p (e,x))) ↔ _
  rw [← hd]
  exact ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩

theorem searchTestProof : searchTest := by
  obtain ⟨t,ct,ht⟩ := waitFor Pair.pairT_pr.to_comp (.const 1)
  refine ⟨t,ct,fun e b h => ?_⟩
  have eq := fun x => ht e x (b x) (h x)
  refine ⟨eq,Set.ext fun x => ?_,Set.ext fun y => ?_⟩
  · change (phi (t e) x).Dom ↔ ∃ u, b x u = 1
    simp [Part.dom_iff_mem,eq]
  · simp [eq]

theorem streamToDomainProof : streamToDomain := by
  obtain ⟨t,ct,ht⟩ := waitFor (a := fun _ u => u) Computable.snd Primrec.succ.to_comp
  refine ⟨t,ct,fun e f h => Set.ext fun x => ?_⟩
  change (phi (t e) x).Dom ↔ ∃ s, f s = x+1
  simp [Part.dom_iff_mem,ht e x f h]

theorem memPhi (e x y : ℕ) : y ∈ phi e x ↔
    ∃ s, BoundedRun.H e x s = 1 ∧ V e x s = y := by
  classical
  have halt (s) : BoundedRun.H e x s = 1 ↔ haltsAt (decodeProgram e) (initial x) s := by
    rw [(correct e x s).1, haltsAt]
    split <;> simp_all
  rw [C01_03.normal,Part.mem_map_iff]
  constructor
  · rintro ⟨s,hs,hy⟩
    exact ⟨s,(halt s).mpr ((C01_03.least e x s).mp hs).1,hy⟩
  · rintro ⟨s,hs,rfl⟩
    have h : ∃ t, haltsAt (decodeProgram e) (initial x) t := ⟨s,(halt s).mp hs⟩
    exact ⟨Nat.find h, (C01_03.least _ _ _).mpr ⟨Nat.find_spec h,fun _ => Nat.find_min h⟩,
      (stable e x _ s (Nat.find_min' h ((halt s).mp hs))
        ((halt _).mpr (Nat.find_spec h))).2.symm⟩

theorem rangeToStreamProof : rangeToStream := by
  let f := fun e n => if BoundedRun.H e (fstT n) (sndT n) = 1 then
    V e (fstT n) (sndT n) + 1 else 0
  have hp : Primrec (fun z : ℕ × ℕ => (z.1, fstT z.2, sndT z.2)) :=
    .pair .fst (.pair (Pair.fstT_pr.comp .snd) (Pair.sndT_pr.comp .snd))
  have hf : Primrec₂ f := Primrec.ite (Primrec.eq.comp (H_pr.comp hp) (.const 1))
    (Primrec.succ.comp (V_pr.comp hp)) (.const 0)
  obtain ⟨t,ct,ht⟩ := uniformIndex (f := fun e n => Part.some (f e n)) hf.to_comp.partrec
  refine ⟨t,ct,fun e => ⟨f e,ht e,hf.to_comp.comp (.const _) .id,Set.ext fun y => ?_⟩⟩
  change (∃ n, f e n = y + 1) ↔ ∃ x, y ∈ phi e x
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨fstT n,(memPhi _ _ _).mpr ⟨sndT n,?_⟩⟩
    unfold f at hn
    split at hn
    · exact ⟨by assumption,Nat.succ.inj hn⟩
    · contradiction
  · rintro ⟨x,hx⟩
    obtain ⟨s,hs,hy⟩ := (memPhi _ _ _).mp hx
    exact ⟨pairT x s,by simp [f,(Pair.projections x s).1,(Pair.projections x s).2,hs,hy]⟩

end
end PC2D1.FND05.EnumConversions
