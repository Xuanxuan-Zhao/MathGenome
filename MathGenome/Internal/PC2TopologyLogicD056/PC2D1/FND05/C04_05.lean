import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.UniformDLO
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.InsertGaps

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C04_05
open EffectiveSyntax Presentation C04_01
noncomputable section

theorem dense : Expected.dense := UniformDLO.uniform
theorem pureOrder : Expected.pureOrder := InsertGaps.obstruction

private lemma transport {L : Language.{0,0}} {D E : Type} [B : L.Structure D]
    [A : L.Structure E] (S : Signature L) (d : D ↪ ℕ) (e : E ↪ ℕ)
    (f : D ≃[L] E) (hf : ∀ x, e (f x) = d x) :
    diagram S d B true ⊆ diagram S e A true := by
  let g : D ⊕ Fin 0 → E ⊕ Fin 0 := Sum.map f id
  have code (t : L.Term (D ⊕ Fin 0)) :
      tc S (vc e) (t.relabel g) = tc S (vc d) t := by
    induction t with
    | var x =>
      cases x with
      | inl x => exact congrArg free (hf x)
      | inr i => exact Fin.elim0 i
    | func a ts ih => simp [Term.relabel,tc,ih]
  have val (t : L.Term (D ⊕ Fin 0)) :
      (t.relabel g).realize (Sum.elim id Fin.elim0) =
        f (t.realize (Sum.elim id Fin.elim0)) := by
    rw [Term.realize_relabel, ← HomClass.realize_term f]
    congr 1
    funext x
    cases x with
    | inl => rfl
    | inr i => exact Fin.elim0 i
  rintro _ ⟨p,rfl,hp,hr⟩
  cases hp rfl with
  | equal t u =>
    refine ⟨.equal (t.relabel g) (u.relabel g),?_,fun _ => .equal _ _,?_⟩
    · simp [Term.bdEqual,fc,code]
    · change (t.relabel g).realize (Sum.elim id Fin.elim0) =
        (u.relabel g).realize (Sum.elim id Fin.elim0)
      rw [val,val]
      exact congrArg f hr
  | rel r ts =>
    refine ⟨.rel r (fun i => (ts i).relabel g),?_,fun _ => .rel _ _,?_⟩
    · simp [Relations.boundedFormula,fc,code]
    · change Structure.RelMap r (fun i => ((ts i).relabel g).realize (Sum.elim id Fin.elim0))
      simp only [val]
      exact (f.map_rel' r (fun i => (ts i).realize (Sum.elim id Fin.elim0))).mpr hr

private def liftNat : ℕ ≃ {n : ℕ // (fun _ => true) n = true} :=
  ⟨fun n => ⟨n,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩

private def totalModel (B : expanded.Structure ℕ) : Model expanded :=
  ⟨fun _ => true,⟨0,rfl⟩,@_root_.Equiv.inducedStructure expanded _ _ B liftNat⟩

private lemma access_iff (S : Signature expanded) (B : expanded.Structure ℕ) :
    fullComputable S B ↔ Access S (fun _ : Unit => ∅) (fun _ => totalModel B) := by
  let := B
  let := (totalModel B).interp
  let f : ℕ ≃[expanded] (totalModel B).domain :=
    @_root_.Equiv.inducedStructureEquiv expanded _ _ B liftNat
  have he : fullAtomic S B = atomic S (totalModel B) :=
    Set.Subset.antisymm
      (transport S (.refl _) ⟨Subtype.val,Subtype.val_injective⟩ f (fun _ => rfl))
      (transport S ⟨Subtype.val,Subtype.val_injective⟩ (.refl _) f.symm (fun _ => rfl))
  unfold fullComputable
  rw [he, ← diagrams S (fun _ : Unit => ∅) (fun _ => totalModel B) (U.ofComp (.const true))]
  exact (ordinary (answer S (totalModel B))).symm

private lemma standard_comp (S : Signature expanded) : fullComputable S standard := by
  apply (access_iff S standard).mpr
  let F := fun a : Args => Nat.succ (a.2.getD 0 0)
  let R := fun a : Args => decide (a.2.getD 0 0 < a.2.getD 1 0)
  have get (n : ℕ) : Computable (fun a : Args => a.2.getD n 0) :=
    (Primrec.list_getD 0).to_comp.comp .snd (.const n)
  have hF : Computable F := Computable.succ.comp (get 0)
  have hR : Computable R := Primrec.nat_lt.decide.to_comp.comp (get 0) (get 1)
  refine ⟨fun _ => F,fun _ => R,U.ofComp hF,U.ofComp hR,fun _ => ⟨?_,?_⟩⟩
  · intro n g
    cases g
    intro a
    change F (_,args Subtype.val a) = Nat.succ (a 0).val
    simp [F,args,List.ofFn_succ,List.getD]
  · intro n g
    cases g
    intro a
    change R (_,args Subtype.val a) = true ↔ (a 0).val < (a 1).val
    simp [R,args,List.ofFn_succ,List.getD,Fin.succ_zero_eq_one]

private def step (B : expanded.Structure ℕ) (x : ℕ) :=
  @Structure.funMap expanded ℕ B 1 Fn.succ (fun _ => x)

private lemma step_comp (S : Signature expanded) (B : expanded.Structure ℕ)
    (h : fullComputable S B) : Computable (step B) := by
  obtain ⟨f,_,hf,_,hop⟩ := (access_iff S B).mp h
  have cf : Computable (f ()) := (ordinary _).mp hf
  have q : Computable (fun n : ℕ => (S.fn.num Fn.succ,[n])) :=
    (Computable.const _).pair (Primrec.list_cons.to_comp.comp .id (.const []))
  apply (cf.comp q).of_eq
  intro n
  have he := (hop ()).1 Fn.succ (fun _ => liftNat n)
  change f () (_,args Subtype.val (fun _ : Fin 1 => liftNat n)) = step B n at he
  simpa [args,List.ofFn_succ,liftNat] using he

private lemma signature_exists : Nonempty (Signature expanded) := by
  obtain ⟨S⟩ := InsertGaps.signature_exists
  refine ⟨⟨⟨fun _ => 0,?_,fun c => if c = 0 then 2 else 0,
    (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 2) (.const 0)).to_comp,?_⟩,S.rel⟩⟩
  · intro n a b _
    cases a
    cases b
    rfl
  · intro c n
    constructor
    · intro h
      split at h
      · have : n = 1 := by omega
        subst n
        exact ⟨Fn.succ,by omega⟩
      · omega
    · rintro ⟨g,rfl⟩
      cases g
      rfl

-- The starting value is a constant chosen separately for each copy.
private lemma iterate_comp (B : expanded.Structure ℕ) (e : Iso standard B)
    (h : Computable (step B)) : Computable (isoFn e) := by
  let f := isoFn e
  have recEq (n : ℕ) : f (n+1) = step B (f n) :=
    @Language.Equiv.map_fun expanded ℕ ℕ standard B e 1 Fn.succ (fun _ => n)
  have iter := Computable.nat_rec (h := fun _ : ℕ => fun p : ℕ × ℕ => step B p.2)
    Computable.id (Computable.const (f 0)) (h.comp (Computable.snd.comp Computable.snd)).to₂
  apply iter.of_eq
  intro n
  change Nat.rec (motive := fun _ => ℕ) (f 0) (fun _ x => step B x) n = f n
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (step B) ih).trans (recEq n).symm

private lemma inverse_comp (e : ℕ ≃ ℕ) (h : Computable e) : Computable e.symm := by
  apply (ordinary _).mp
  have test : Computable (fun p : ℕ × ℕ => p.1 == e p.2) :=
    Primrec.beq.to_comp.comp .fst (h.comp .snd)
  apply (U.ofComp test).search
  intro _ a
  refine ⟨by simp,fun m hm => Bool.eq_false_iff.mpr fun he => ?_⟩
  have ha : a = e m := beq_iff_eq.mp he
  exact hm.ne (by rw [ha,e.symm_apply_apply])

theorem successor : Expected.successor := by
  refine ⟨signature_exists,fun S => ⟨standard_comp S,?_⟩⟩
  rintro B ⟨e⟩ hB
  let g := @Language.Equiv.symm expanded ℕ ℕ B standard e
  exact ⟨e,inverse_comp (@Language.Equiv.toEquiv expanded ℕ ℕ standard B g)
    (iterate_comp B g (step_comp S B hB))⟩

end
end PC2D1.FND05.C04_05
