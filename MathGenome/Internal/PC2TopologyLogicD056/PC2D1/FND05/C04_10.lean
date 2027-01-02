import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.KnightCoding

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C04_10
open EffectiveSyntax Presentation Oracle C04_01 Computable
open KnightCoding (R)
noncomputable section
universe u v w
variable {L : Language.{u,v}} {M : Type w} {A B : L.Structure ℕ} {X : Set ℕ}
set_option maxHeartbeats 800000

def inv {A B : L.Structure ℕ} (f : Iso A B) : Iso B A :=
  @Language.Equiv.symm L ℕ ℕ A B f

lemma inverseR (f : Iso A B) (hf : R X (isoFn f)) : R X (isoFn (inv f)) := by
  exact U.throughIso (fun _ => @Language.Equiv.refl L ℕ B) (fun _ => f)
    (U.ofComp Computable.id) hf

def ren (f : ℕ → ℕ) := edit (free ∘ f) bound

lemma renR {f : ℕ → ℕ} (hf : R X f) : R X (ren f) := by
  let k : Input ℕ → ℕ := Prod.fst
  let a : Input ℕ → ℕ := fun p => p.2.1
  have hk : Computable k := fst
  have ha : Computable a := fst.comp snd
  have l : Computable (fun p : Input ℕ => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have r : Computable (fun p : Input ℕ => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have test := fun i : ℕ => Primrec.beq.to_comp.comp hk (const i)
  have rest := cond (test 2) (bound_comp.comp ha)
    (cond (test 3) (node_pr.to_comp.comp ((const 3).pair (ha.pair r)))
      (cond (test 6) (node_pr.to_comp.comp ((const 6).pair (ha.pair r)))
        (node_pr.to_comp.comp (hk.pair (l.pair r)))))
  exact U.foldCode 0 (((U.ofComp (test 1)).pair
    (((hf.pre ha).map free_comp).pair (U.ofComp rest))).map
      (cond fst (fst.comp snd) (snd.comp snd)))

lemma ren_fc (S : Signature L) (f : ℕ → ℕ) (p : L.Formula ℕ) :
    ren f (fc S id p) = fc S id (Formula.relabel f p) := by
  unfold ren Formula.relabel
  apply edit_fc
  rintro n (i|i) <;> simp [vc,BoundedFormula.relabelAux]

lemma forward (S : Signature L) (f : Iso A B) {c : ℕ} (h : c ∈ fullAtomic S A) :
    ren (isoFn f) c ∈ fullAtomic S B ∧ ren (isoFn (inv f)) (ren (isoFn f) c) = c := by
  obtain ⟨p,rfl,hp,hr⟩ := h
  change ren (isoFn f) (fc S id p) ∈ fullAtomic S B ∧
    ren (isoFn (inv f)) (ren (isoFn f) (fc S id p)) = fc S id p
  rw [ren_fc]
  constructor
  · refine ⟨Formula.relabel (isoFn f) p,rfl,fun _ => (hp rfl).relabel _,?_⟩
    rw [Formula.realize_relabel]
    exact (@StrongHomClass.realize_formula L ℕ ℕ A B _ _ _ _ f p id).mpr hr
  · rw [← ren_fc]
    have he (i : ℕ) : isoFn (inv f) (isoFn f i) = i :=
      (@Language.Equiv.toEquiv L ℕ ℕ A B f).symm_apply_apply _
    have ht (t : L.Term (ℕ ⊕ Fin 0)) :
        ren (isoFn (inv f)) (ren (isoFn f) (tc S (vc id) t)) = tc S (vc id) t := by
      induction t with
      | var i => cases i <;> simp [ren,tc,vc,he]
      | func g ts ih => simp [ren,Function.comp_def] at ih; simp [ren,tc,List.map_ofFn,Function.comp_def,ih]
    simp only [ren,Function.comp_def] at ht ⊢
    cases hp rfl <;> simp [Term.bdEqual,Relations.boundedFormula,fc,List.map_ofFn,Function.comp_def,ht]

lemma transfer (S : Signature L) (f : Iso A B) (hf : R X (isoFn f))
    (h : turingLE (fullAtomic S B) X) : turingLE (fullAtomic S A) X := by
  have a := renR hf
  have b := renR (inverseR f hf)
  apply toLE
  apply ((((toU h).comp a).pair (((b.comp a).pair (U.ofComp Computable.id)).map
    Primrec.beq.to_comp)).map Primrec.and.to_comp).eq
  intro i c
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,bit_true,beq_iff_eq]
  refine ⟨fun ⟨hc,he⟩ => ?_,forward S f⟩
  simp only [id_eq] at he
  rw [← he]
  exact (forward S (inv f) hc).1

lemma transLE {Y Z : Set ℕ} (h : turingLE X Y) (k : turingLE Y Z) : turingLE X Z :=
  toLE ((toU h).changeOracle (toU k))

lemma degreeEq {Y : Set ℕ} (h : turingLE X Y) (k : turingLE Y X) : degree X = degree Y := by
  ext Z
  exact ⟨fun ⟨a,b⟩ => ⟨transLE a h,transLE k b⟩,
    fun ⟨a,b⟩ => ⟨transLE a k,transLE h b⟩⟩

lemma finiteMatch (e : Equiv.Perm ℕ) (p : List ℕ) :
    ∃ d : Equiv.Perm ℕ, Computable d ∧ ∀ x ∈ p, d x = e x := by
  induction p with
  | nil => exact ⟨.refl _,Computable.id,by simp⟩
  | cons x p ih =>
    obtain ⟨d,hd,hp⟩ := ih
    have hs (a b : ℕ) : Computable (Equiv.swap a b) := by
      apply Computable.of_eq (cond (Primrec.beq.to_comp.comp Computable.id (const a))
        (const b) (cond (Primrec.beq.to_comp.comp Computable.id (const b))
          (const a) Computable.id))
      intro n
      simp [Equiv.swap_apply_def, Bool.cond_eq_ite]
    refine ⟨d.trans (Equiv.swap (d x) (e x)), (hs _ _).comp hd,?_⟩
    intro y hy
    by_cases h : y = x
    · simp [h]
    have hy' := hp y ((List.mem_cons.mp hy).resolve_left h)
    exact (Equiv.swap_apply_of_ne_of_ne (d.injective.ne h)
      (by rw [hy']; exact e.injective.ne h)).trans hy'

def up (D : L.Structure M) (g : ℕ ≃ M) : @Language.Equiv L ℕ M (pullback D g) D :=
  @Language.Equiv.symm L M ℕ D (pullback D g) (@Equiv.inducedStructureEquiv L M ℕ D g.symm)

def down (D : L.Structure M) (g : ℕ ≃ M) : @Language.Equiv L M ℕ D (pullback D g) :=
  @Equiv.inducedStructureEquiv L M ℕ D g.symm

lemma move (D : L.Structure M) (g : ℕ ≃ M) (hm : mobile D) :
    KnightCoding.Mobile (pullback D g) := by
  intro p
  obtain ⟨e,he,hn⟩ := hm (p.map g)
  refine ⟨(g.trans e).trans g.symm,fun x hx => ?_,?_⟩
  · simp [he _ (List.mem_map_of_mem hx)]
  rintro ⟨f,hf⟩
  apply hn
  let C := pullback D g
  refine ⟨@Language.Equiv.comp L M ℕ D C M D (up D g)
    (@Language.Equiv.comp L M ℕ D C ℕ C f (down D g)),?_⟩
  ext x
  change g (isoFn f (g.symm x)) = e x
  rw [hf]
  simp

lemma fixed (D : L.Structure M) (hm : ¬ mobile D) (g h : ℕ ≃ M) :
    ∃ f : Iso (pullback D g) (pullback D h), Computable (isoFn f) := by
  unfold mobile at hm
  push Not at hm
  obtain ⟨p,hp⟩ := hm
  obtain ⟨d,hd,he⟩ := finiteMatch (g.trans h.symm) (p.map g.symm)
  obtain ⟨a,ha⟩ := hp ((g.symm.trans d).trans h) (by
    intro x hx
    simp [he _ (List.mem_map_of_mem hx)])
  let C := pullback D g
  refine ⟨@Language.Equiv.comp L ℕ M C D ℕ (pullback D h) (down D h)
    (@Language.Equiv.comp L ℕ M C D M D a (up D g)),?_⟩
  apply hd.of_eq
  intro x
  change d x = h.symm ((@Language.Equiv.toEquiv L M M D D a) (g x))
  rw [ha]
  simp

theorem knight : Expected.knight := by
  intro L S M hM D
  constructor
  · rintro hm X ⟨g,hg⟩
    obtain ⟨d,hd,hx⟩ := KnightCoding.coding S _ X (move D g hm) hg
    refine ⟨d.trans g,degreeEq ?_ hx⟩
    exact transfer S (up (pullback D g) d) (liftU hd) hg
  intro hm
  refine ⟨fixed D hm,?_⟩
  obtain ⟨g⟩ := hM
  refine ⟨degree (fullAtomic S (pullback D g)),?_⟩
  ext d
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨f,hf⟩ := fixed D hm h g
    exact degreeEq (transfer S f (U.ofComp hf) (toLE U.ask))
      (transfer S (inv f) (inverseR f (U.ofComp hf)) (toLE U.ask))
  · rintro rfl
    exact ⟨g,rfl⟩

lemma parity (X : Set ℕ) (n : ℕ) : 2*n ∈ dom X ∧ (2*n+1 ∈ dom X ↔ n ∈ X) := by
  simp only [dom,Set.mem_ofPred_eq]
  rw [show (2*n+1)/2 = n by omega]
  simp [show (2*n+1)%2 = 1 by omega]

lemma selfQuery (X : Set ℕ) (k : ℕ) : query k ∈ diag X ↔ k ∈ dom X := by
  constructor
  · rintro ⟨p,hp,ha,_⟩
    cases ha rfl with
    | rel g ts => cases g
    | equal t u =>
      cases t with
      | func g ts => cases g
      | var i =>
        rcases i with x|i
        · change node 5 (free x.val) _ = node 5 (free k) (free k) at hp
          have he := (node_eq.mp (node_eq.mp hp).2.1).2.1
          rw [← he]
          exact (bit_true _ _).mp x.property
        · exact Fin.elim0 i
  · intro h
    let x : (pureModel X).domain := ⟨k,(bit_true _ _).mpr h⟩
    exact ⟨_,rfl,fun _ => .equal (name _ x) (name _ x),rfl⟩

lemma domainU : U id (fun X => bit (dom X)) := by
  have div := Primrec.nat_div.to_comp.comp Computable.id (const 2)
  have even := Primrec.beq.to_comp.comp
    (Primrec.nat_mod.to_comp.comp Computable.id (const 2)) (const 0)
  apply (((U.ofComp even).pair (U.ask.pre div)).map Primrec.or.to_comp).eq
  intro X k
  apply Bool.eq_iff_iff.mpr
  simp [dom]

lemma diagramU : U dom (fun X => bit (diag X)) := by
  apply (diagrams sig dom pureModel U.ask).mpr
  refine ⟨fun _ _ => 0,fun _ _ => false,U.ofComp (const _),U.ofComp (const _),?_⟩
  intro i
  constructor <;> intro n g <;> cases g

lemma readDomainU : U diag (fun X => bit (dom X)) := by
  have h : Computable query := node_pr.to_comp.comp ((const 5).pair (free_comp.pair free_comp))
  apply (U.ask.pre h).eq
  intro X k
  exact Bool.eq_iff_iff.mpr (by simp only [bit_true,selfQuery])

lemma readOddU : U dom (fun X => bit X) := by
  have h : Computable (fun n : ℕ => 2*n+1) :=
    succ.comp (Primrec.nat_mul.to_comp.comp (const 2) Computable.id)
  apply (U.ask.pre h).eq
  intro X n
  exact Bool.eq_iff_iff.mpr (by simp only [bit_true,(parity X n).2])

theorem variableDomains : Expected.variableDomains := by
  have h := diagramU.changeOracle domainU
  have k := readOddU.changeOracle readDomainU
  letI : Language.empty.Structure ℕ := Language.emptyStructure
  refine ⟨?_,fun e => ⟨{toEquiv := e},rfl⟩,domainU,diagramU,readDomainU,readOddU,h,k⟩
  intro X
  let f : ℕ → (pureModel X).domain := fun n => ⟨2*n,(bit_true _ _).mpr (parity X n).1⟩
  have hi : Function.Injective f := by
    intro a b hab
    have he : 2*a = 2*b := congrArg Subtype.val hab
    omega
  letI := Infinite.of_injective f hi
  obtain ⟨e⟩ := (inferInstance : Nonempty ((pureModel X).domain ≃ ℕ))
  letI : Language.empty.Structure (pureModel X).domain := (pureModel X).interp
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨parity X,⟨e⟩,⟨{toEquiv := e}⟩,selfQuery X,
    toLE ⟨i,fun _ => hi X⟩,toLE ⟨j,fun _ => hj X⟩⟩

end
end PC2D1.FND05.C04_10
