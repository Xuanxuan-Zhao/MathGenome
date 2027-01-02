import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Kleene

namespace PC2D1.FND04.Programs
open Kleene PairData Encodable

/-- Compile a fixed body uniformly in a parameter record. -/
theorem compileBody {α : Type} [Primcodable α] [Inhabited α]
    {H : α → ℕ → Part ℕ} (h : Partrec₂ H) :
    ∃ c : α → ℕ, Computable c ∧ ∀ a x, app (c a) x = H a x := by
  have hd : Computable (fun n : ℕ => (decode (α := α) n).getD default) :=
    Computable.option_getD .decode (.const _)
  have hp : Partrec (fun n => H ((decode (fstT n)).getD default) (sndT n)) :=
    h.comp (hd.comp Pair.fstT_pr.to_comp) Pair.sndT_pr.to_comp
  obtain ⟨e, he⟩ := (representation _).mp hp
  obtain ⟨s, hs, es⟩ := specialization
  refine ⟨fun a => s e (encode a), hs.comp (.const _) .encode, fun a x => ?_⟩
  rw [(es _ _ _).1, he]
  simp [(Pair.projections _ _).1, (Pair.projections _ _).2, encodek]

theorem abstraction : Spec.abstraction := by
  obtain ⟨s, hs, es⟩ := specialization
  exact ⟨Kleene.abstraction, s, hs, fun e a b => (es e a b).1, compileBody hs.partrec₂⟩

theorem totalCode {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e, ∀ x, app e x = Part.some (f x) := by
  obtain ⟨e, he⟩ := (representation _).mp hf.partrec
  exact ⟨e, congrFun he⟩

theorem elementary : Spec.elementary := by
  obtain ⟨l, hl⟩ := totalCode Pair.fstT_pr.to_comp
  obtain ⟨r, hr⟩ := totalCode Pair.sndT_pr.to_comp
  obtain ⟨p, hp⟩ := totalCode .id
  obtain ⟨z, hz⟩ := totalCode (.const 0)
  obtain ⟨s, hs⟩ := totalCode Primrec.succ.to_comp
  obtain ⟨a, ha⟩ := totalCode (Primrec.nat_add.comp Pair.fstT_pr Pair.sndT_pr).to_comp
  obtain ⟨m, hm⟩ := totalCode (Primrec.nat_mul.comp Pair.fstT_pr Pair.sndT_pr).to_comp
  refine ⟨fun _ h => totalCode h.to_comp, l,r,p,z,s,a,m,hl,hr,fun x y => hp _,hz,hs,?_,?_⟩
  · intro x y
    rw [ha, (Pair.projections _ _).1, (Pair.projections _ _).2]
  · intro x y
    rw [hm, (Pair.projections _ _).1, (Pair.projections _ _).2]

private theorem univ : Partrec₂ app := universal

theorem composition : Spec.composition := by
  have h : Partrec₂ (fun p : ℕ × ℕ => fun x => (app p.2 x).bind (app p.1)) :=
    Partrec.bind (univ.comp (Computable.snd.comp .fst) .snd)
      (univ.comp (Computable.fst.comp (Computable.fst.comp .fst)) .snd)
  obtain ⟨c, hc, ec⟩ := compileBody h
  exact ⟨fun f g => c (f,g), hc, fun f g => ec (f,g)⟩

theorem strictBinary {B : ℕ → ℕ → Part ℕ} (hb : Partrec₂ B) :
    ∃ d : ℕ → ℕ → ℕ, Computable₂ d ∧
    ∀ f g x, app (d f g) x =
      ((app f x).bind fun a => (app g x).bind fun b => B a b) := by
  have h : Partrec₂ (fun p : ℕ × ℕ => fun x =>
      (app p.1 x).bind fun a => (app p.2 x).bind fun b => B a b) :=
    Partrec.bind (univ.comp (Computable.fst.comp .fst) .snd)
      (Partrec.bind (univ.comp (Computable.snd.comp (Computable.fst.comp .fst)) (Computable.snd.comp .fst))
        (hb.comp (Computable.snd.comp .fst) .snd))
  obtain ⟨c, hc, ec⟩ := compileBody h
  exact ⟨fun f g => c (f,g), hc, fun f g => ec (f,g)⟩

theorem pairing : Spec.pairing := strictBinary Pair.pairT_pr.to_comp.partrec₂

theorem application : Spec.application := strictBinary univ

private theorem selectIndex {α : Type} [Primcodable α] {b f g : α → ℕ}
    (hb : Primrec b) (hf : Primrec f) (hg : Primrec g) :
    Computable (fun a => if b a = 0 then f a else g a) := by
  apply Primrec.to_comp
  refine (Primrec.cond (Primrec.beq.comp hb (.const 0)) hf hg).of_eq fun a => ?_
  by_cases h : b a = 0 <;> simp [h]

theorem branching : Spec.branching := by
  have h : Partrec₂ (fun p : ℕ × ℕ × ℕ => fun x =>
      (app p.1 x).bind fun b => app (if b = 0 then p.2.1 else p.2.2) x) :=
    Partrec.bind (univ.comp (Computable.fst.comp .fst) .snd)
      (univ.comp (selectIndex .snd
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp .fst)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .fst))))
        (Computable.snd.comp .fst))
  obtain ⟨c, hc, ec⟩ := compileBody h
  exact ⟨c, hc, fun t f g => ec (t,f,g)⟩

theorem convergence : Spec.convergence := by
  intro p f
  simp only [Part.dom_iff_mem, Part.mem_bind_iff]
  exact ⟨fun ⟨y,x,hx,hy⟩ => ⟨x,hx,y,hy⟩, fun ⟨x,hx,y,hy⟩ => ⟨y,x,hx,hy⟩⟩

theorem runPartrec : Partrec₂ (fun p : ℕ × ℕ => run p.1 p.2) := by
  let step := fun (a : (ℕ × ℕ) × ℕ) (iv : ℕ × ℕ) =>
    (app a.1.1 iv.1).bind fun e => app e iv.2
  have hs : Partrec₂ step :=
    Partrec.bind (univ.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.fst.comp .snd))
      (univ.comp .snd (Computable.snd.comp (Computable.snd.comp .fst)))
  exact Partrec.nat_rec (f := fun a : (ℕ × ℕ) × ℕ => a.2)
    (g := fun a => Part.some a.1.2) .snd (Computable.snd.comp .fst).partrec hs

theorem iteration : Spec.iteration := by
  obtain ⟨c, hc, ec⟩ := compileBody runPartrec
  refine ⟨fun h u => c (h,u), hc, fun h u => ec (h,u), fun _ _ => rfl,
    fun _ _ _ => rfl, ?_⟩
  intro h u n calls
  rw [ec]
  change (run h u n).Dom
  induction n with
  | zero => exact Part.some_dom _
  | succ n ih =>
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (ih fun i hi => calls i (Nat.lt_succ_of_lt hi))
    obtain ⟨e,he,hd⟩ := calls n (Nat.lt_succ_self n) v hv
    exact (convergence _ _).mpr ⟨v,hv,(convergence _ _).mpr ⟨e,he,hd⟩⟩

theorem combinators : Spec.combinators := by
  obtain ⟨k, hk, ek⟩ := compileBody (H := fun a _ => Part.some a)
    (Computable.fst (α := ℕ) (β := ℕ)).partrec
  obtain ⟨K, eK⟩ := totalCode hk
  obtain ⟨t, ht, et⟩ := application
  obtain ⟨s, hs, es⟩ := compileBody ht.partrec₂
  obtain ⟨S, eS⟩ := totalCode hs
  exact ⟨⟨K,k,hk,eK,ek⟩,S,s,t,hs,ht,eS,es,et⟩

end PC2D1.FND04.Programs
