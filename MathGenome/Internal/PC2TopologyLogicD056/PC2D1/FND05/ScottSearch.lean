import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ScottSearch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ScottFamily

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.ScottSearch
open Presentation EffectiveSyntax C04_01 Oracle FND04.PairData FND04.Pair StringCodes
noncomputable section
universe u v w
variable {L : Language.{u,v}} {k n m : ℕ}
set_option maxHeartbeats 1500000

theorem forget : Expected.forget := by
  rintro L S A k p ⟨ha,e,he⟩
  obtain ⟨s,_,_,hs⟩ := OraclePrograms.specialization
  refine ⟨ha, ?_⟩
  rintro B ⟨g⟩
  let t := @Language.Equiv.toEquiv L ℕ ℕ B A g
  let q := t.symm ∘ p
  obtain ⟨f,_,hf⟩ := he B q ⟨g,fun i => t.apply_symm_apply _⟩
  exact ⟨f,s e (code (List.ofFn q)),fun i => by rw [hs]; exact hf i⟩

theorem empty : Expected.empty := by
  rintro L S A p ⟨ha,e,he⟩
  obtain ⟨s,_,_,hs⟩ := OraclePrograms.specialization
  refine ⟨ha,s e (code (List.ofFn p)),?_⟩
  rintro B ⟨g⟩
  obtain ⟨f,_,hf⟩ := he B p ⟨g,fun i => Fin.elim0 i⟩
  exact ⟨f,fun i => by rw [hs]; exact hf i⟩

open Computable
-- After grounding variables, use a proposed witness at every binder.
-- In an existential prefix each universal is surrounded by two negations.
private def step (d : ℕ → Bool) (p : Input Bool) :=
  bif p.1 == 7 then (!p.2.2.2.1 || p.2.2.2.2) else
  bif p.1 == 8 then p.2.2.2.2 else
  bif p.1 == 4 then false else d (node p.1 p.2.1 p.2.2.1)

private def run (d : ℕ → Bool) := fold false (step d)

private lemma uniformRun {I : Type w} {X : I → Set ℕ} {d : I → ℕ → Bool}
    (hd : U X d) : U X (fun i => run (d i)) := by
  apply U.foldCode
  have x : Computable (fun p : Input Bool => p) := Computable.id
  have a := fst.comp x
  have b := snd.comp x
  have t := snd.comp b
  have l := fst.comp (snd.comp t)
  have r := snd.comp (snd.comp t)
  have test (i : ℕ) := Primrec.beq.to_comp.comp a (const i)
  have h := hd.pre (node_pr.to_comp.comp (a.pair ((fst.comp b).pair (fst.comp t))))
  exact ((U.ofComp x).pair h).map (Computable.cond ((test 7).comp fst)
    ((Primrec.or.to_comp.comp (Primrec.not.to_comp.comp l) r).comp fst)
    (Computable.cond ((test 8).comp fst) (r.comp fst)
      (Computable.cond ((test 4).comp fst) (const false) snd)))

variable (S : Signature L) (B : L.Structure ℕ)
private lemma atom (φ : L.Formula ℕ) (h : φ.IsAtomic) :
    bit (fullAtomic S B) (fc S _root_.id φ) = true ↔
      @Formula.Realize L ℕ B _ φ _root_.id := by
  rw [bit_true]
  constructor
  · rintro ⟨ψ,e,_,hr⟩
    have h' : ψ = φ := fc_inj S Function.injective_id e
    exact h' ▸ hr
  · exact fun hr => ⟨φ,rfl,fun _ => h,hr⟩

variable {α : Type} (c : α → ℕ) (a : ℕ → ℕ)
private def test (d : ℕ → Bool) (a : ℕ → ℕ) (w f : ℕ) :=
  run d (edit (free ∘ a) (free ∘ read w) f)

private lemma qf (φ : L.BoundedFormula α m) (h : φ.IsQF) (w : ℕ) :
    test (bit (fullAtomic S B)) a w (fc S c φ) = true ↔
      @BoundedFormula.Realize L ℕ B _ _ φ (a ∘ c) (fun i => read w i.val) := by
  letI := B
  let v := Sum.elim (a ∘ c) (fun i : Fin m => read w i.val)
  let σ : α ⊕ Fin m → L.Term (ℕ ⊕ Fin 0) := fun x => .var (.inl (v x))
  have ht (t : L.Term (α ⊕ Fin m)) :
      edit (free ∘ a) (free ∘ read w) (tc S (vc c) t) =
        tc S (vc _root_.id) (t.subst σ) := by
    apply edit_tc
    rintro (x|i) <;> simp [vc,σ,v,tc]
  induction h with
  | falsum => simp [test,fc,run,step,BoundedFormula.Realize]
  | imp _ _ ih ij =>
    simp only [BoundedFormula.realize_imp,← ih,← ij]
    have aux (b d : Bool) : (!b || d) = true ↔ (b = true → d = true) := by cases b <;> cases d <;> decide
    simp only [test,fc,edit7,run,fold_node]
    exact aux _ _
  | of_isAtomic h =>
    cases h with
    | equal t u =>
      have H := atom S B _ (.equal (t.subst σ) (u.subst σ))
      simp only [Formula.Realize,BoundedFormula.Realize,Term.realize_subst,fc,Term.bdEqual,Relations.boundedFormula] at H
      simp only [Term.bdEqual,Relations.boundedFormula,test,fc,edit5,ht,run,fold_node]
      exact H
    | rel r ts =>
      have H := atom S B _ (.rel r (fun i => (ts i).subst σ))
      simp only [Formula.Realize,BoundedFormula.Realize,Term.realize_subst,fc,Term.bdEqual,Relations.boundedFormula] at H
      have eq : edit (free ∘ a) (free ∘ read w) ∘ (fun i => tc S (vc c) (ts i)) =
          (fun i => tc S (vc _root_.id) ((ts i).subst σ)) := funext fun i => ht _
      simp only [Relations.boundedFormula,test,fc,edit6,edit_pack,List.map_ofFn,eq,run,fold_node]
      exact H

private lemma readVec (x : Fin n → ℕ) (i : Fin n) :
    read (code (List.ofFn x)) i.val = x i := by simp [read_code,List.getD]

private lemma exTest (φ : L.BoundedFormula α m) (h : φ.IsExistential) (xs : Fin m → ℕ) :
    @BoundedFormula.Realize L ℕ B _ _ φ (a ∘ c) xs ↔
      ∃ w, (∀ j : Fin m, read w j.val = xs j) ∧
        test (bit (fullAtomic S B)) a w (fc S c φ) = true := by
  letI := B
  induction h with
  | of_isQF h =>
    simp only [qf S B c a _ h]
    constructor
    · intro hr
      exact ⟨_,readVec xs, by simpa only [readVec] using hr⟩
    · rintro ⟨w,hw,h⟩
      rwa [← funext hw]
  | @ex m ψ h ih =>
    have eq (w : ℕ) : test (bit (fullAtomic S B)) a w (fc S c ψ.ex) =
        test (bit (fullAtomic S B)) a w (fc S c ψ) := by
      change test _ _ _ (fc S c ((ψ.imp .falsum).all.imp .falsum)) = _
      simp [test,fc,run,step]
    simp only [BoundedFormula.realize_ex,eq]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨w,hw,H⟩ := (ih _).mp hy
      exact ⟨w,fun j => by simpa using hw j.castSucc,H⟩
    · rintro ⟨w,hw,H⟩
      refine ⟨read w m,(ih _).mpr ⟨w,?_,H⟩⟩
      intro j
      cases j using Fin.lastCases with
      | last => simp
      | cast i => simpa using hw i

private def assign (side : ℕ → ℕ) (q l i : ℕ) :=
  bif i.unpair.1 == 0 then read q i.unpair.2 else side (read l i.unpair.2)

private def slots : Fin k ⊕ Fin n → ℕ :=
  Sum.elim (fun i => Nat.pair 0 i.val) (fun j => Nat.pair 1 j.val)

private def holds (B : L.Structure ℕ) (q : Fin k → ℕ) (x : Fin n → ℕ)
    (φ : L.Formula (Fin k ⊕ Fin n)) :=
  @Formula.Realize L ℕ B _ φ (Sum.elim q x)

private lemma checkFormula (side : ℕ → ℕ) (q : Fin k → ℕ) (l : List ℕ)
    (φ : L.Formula (Fin k ⊕ Fin l.length)) (h : φ.IsExistential) :
    holds B q (side ∘ l.get) φ ↔ ∃ w, test (bit (fullAtomic S B))
      (assign side (code (List.ofFn q)) (code l)) w (fc S slots φ) = true := by
  have eq : assign side (code (List.ofFn q)) (code l) ∘ slots =
      Sum.elim q (side ∘ l.get) := by
    funext i
    cases i with
    | inl j => simp [assign,slots,readVec]
    | inr j => simp [assign,slots,read_code,List.getD,j.isLt]
  have H := exTest S B slots (assign side (code (List.ofFn q)) (code l)) φ h default
  rw [eq] at H
  simp only [IsEmpty.forall_iff,true_and] at H
  unfold holds Formula.Realize
  refine Iff.trans ?_ H
  exact iff_of_eq (congrArg (@BoundedFormula.Realize L ℕ B _ _ φ (Sum.elim q (side ∘ l.get))) (Subsingleton.elim _ _))

private def printAt (out : ℕ → ℕ) (d b : ℕ → Bool) (p q l s w v : ℕ) :=
  let t := out s
  let c := t.pred.unpair
  bif (t == 0) then 0 else
    bif (c.1 == length l) && test d (assign fstT q l) w c.2 &&
        test b (assign sndT p l) v c.2 then l+1 else 0

private def stream (out : ℕ → ℕ) (d b : ℕ → Bool) (p z : ℕ) :=
  let y := sndT z
  let x := sndT y
  let r := sndT x
  printAt out d b p (fstT z) (fstT y) (fstT x) (fstT r) (sndT r)

private lemma groundComp {side : ℕ → ℕ} (hs : Computable side)
    {q l w f : ℕ → ℕ} (hq : Computable q) (hl : Computable l)
    (hw : Computable w) (hf : Computable f) :
    Computable (fun z => edit (free ∘ assign side (q z) (l z)) (free ∘ read (w z)) (f z)) := by
  have i := unpair.comp (snd (α := ℕ) (β := ℕ))
  have j := snd.comp i
  have r := read_pr.to_comp
  exact (edit_comp (f := fun z => free ∘ assign side (q z) (l z))
    (g := fun z => free ∘ read (w z))
    (free_comp.comp (Computable.cond (Primrec.beq.to_comp.comp (fst.comp i) (const 0))
      (r.comp (hq.comp fst) j) (hs.comp (r.comp (hl.comp fst) j)))).to₂
    (free_comp.comp (r.comp (hw.comp fst) snd)).to₂).comp Computable.id hf

private lemma streamU {I : Type w} {X : I → Set ℕ} {out : ℕ → ℕ}
    (ho : Computable out) {b : ℕ → Bool} (hb : Computable b) (p : ℕ) :
    U X (fun i => stream out (bit (X i)) b p) := by
  have left := fstT_pr.to_comp
  have right := sndT_pr.to_comp
  have l := left.comp right
  have x := right.comp right
  have r := right.comp x
  have t := ho.comp (left.comp x)
  have c := unpair.comp (pred.comp t)
  have a := (uniformRun (U.ask (X := X))).pre
    (groundComp left left l (left.comp r) (snd.comp c))
  have h := (uniformRun (X := X) (U.ofComp hb)).pre
    (groundComp right (const p) l (right.comp r) (snd.comp c))
  have eq := (Primrec.beq (α := ℕ)).to_comp
  have both := Primrec.and.to_comp
  exact (((U.ofComp (Computable.id (α := ℕ))).pair a).pair h).map
    (Computable.cond ((eq.comp t (const 0)).comp (fst.comp fst)) (const 0)
      (Computable.cond (both.comp (both.comp
        ((eq.comp (fst.comp c) (length_pr.to_comp.comp l)).comp (fst.comp fst))
        (snd.comp fst)) snd) ((succ.comp l).comp (fst.comp fst)) (const 0)))

variable (A : L.Structure ℕ) (p q : Fin k → ℕ) (F : ScottFamily.Family L k)
private def common (l : List ℕ) :=
  ∃ φ ∈ F l.length, holds B q (fstT ∘ l.get) φ ∧ holds A p (sndT ∘ l.get) φ

private abbrev vec (p : Fin k → ℕ) := code (List.ofFn p)

private lemma printEq (out : ℕ → ℕ) (d b : ℕ → Bool) (p q l s w v x : ℕ) :
    printAt out d b p q l s w v = x+1 ↔
    l = x ∧ ∃ f, out s = Nat.pair (length x) f + 1 ∧
      test d (assign fstT q x) w f = true ∧ test b (assign sndT p x) v f = true := by
  cases h : out s with
  | zero => simp [printAt,h]
  | succ t =>
    obtain ⟨⟨i,j⟩,rfl⟩ : ∃ z : ℕ × ℕ, Nat.pair z.1 z.2 = t :=
      ⟨t.unpair,Nat.pair_unpair _⟩
    by_cases hx : l = x
    · subst l
      simp [printAt,h,Nat.pair_eq_pair, Bool.cond_eq_ite]
      <;> grind
    · simp [printAt,h,hx,Bool.cond_eq_ite]
      <;> grind

private lemma streamCorrect {out : ℕ → ℕ}
    (ho : ∀ c, (∃ s, out s = c+1) ↔ ∃ n, ∃ φ ∈ F n, ScottFamily.code S φ = c)
    (hex : ∀ n, ∀ φ ∈ F n, φ.IsExistential) (x : ℕ) :
    x ∈ StringCodes.code '' {l | common B A p q F l} ↔
      ∃ y, stream out (bit (fullAtomic S B)) (bit (fullAtomic S A)) (vec p)
        (pairT (vec q) y) = x+1 := by
  constructor
  · rintro ⟨l,⟨φ,hφ,hb,ha⟩,rfl⟩
    obtain ⟨s,hs⟩ := (ho _).mpr ⟨_,φ,hφ,rfl⟩
    obtain ⟨w,hw⟩ := (checkFormula S B fstT q l φ (hex _ φ hφ)).mp hb
    obtain ⟨v,hv⟩ := (checkFormula S A sndT p l φ (hex _ φ hφ)).mp ha
    refine ⟨pairT (code l) (pairT s (pairT w v)),?_⟩
    simp only [stream,OracleBlocks.Machine.left,OracleBlocks.Machine.right,printEq,length_code]
    exact ⟨trivial,_,hs,hw,hv⟩
  · obtain ⟨l,rfl⟩ := code_surjective x
    rintro ⟨y,hy⟩
    simp only [stream,OracleBlocks.Machine.left,OracleBlocks.Machine.right,printEq,length_code] at hy
    obtain ⟨_,f,hs,hw,hv⟩ := hy
    obtain ⟨n,φ,hφ,H⟩ := (ho _).mp ⟨_,hs⟩
    change Nat.pair n (fc S slots φ) = Nat.pair l.length f at H
    have he := congrArg Nat.unpair H
    simp only [Nat.unpair_pair,Prod.mk.injEq] at he
    obtain ⟨rfl',rfl''⟩ := he
    subst n f
    exact ⟨l,⟨φ,hφ,(checkFormula S B fstT q l φ (hex _ φ hφ)).mpr ⟨_,hw⟩,
      (checkFormula S A sndT p l φ (hex _ φ hφ)).mpr ⟨_,hv⟩⟩,rfl⟩

private lemma transferAux {M N : Type} [L.Structure M] [L.Structure N]
    (f : M ≃[L] N) (φ : L.Formula α) (x : α → M) :
    φ.Realize x ↔ φ.Realize (f.toEquiv.toFun ∘ x) :=
  (StrongHomClass.realize_formula f φ).symm

private lemma transfer (f : Iso B A) (φ : L.Formula α) (x y : α → ℕ)
    (h : ∀ i, isoFn f (x i) = y i) :
    @Formula.Realize L ℕ B _ φ x ↔ @Formula.Realize L ℕ A _ φ y := by
  rw [show y = isoFn f ∘ x from (funext h).symm]
  exact @transferAux L α ℕ ℕ B A f φ x

private def matched (l : List ℕ) := ∃ f : Iso B A, (∀ j, isoFn f (q j) = p j) ∧
  ∀ z ∈ l, isoFn f (fstT z) = sndT z

private lemma matchIff (hs : ScottFamily.isScott A p F)
    (hc : ∃ f : Iso B A, ∀ j, isoFn f (q j) = p j) (l : List ℕ) :
    common B A p q F l ↔ matched B A p q l := by
  obtain ⟨_,cover,orbit⟩ := hs
  constructor
  · rintro ⟨φ,hφ,hb,ha⟩
    obtain ⟨f,hf⟩ := hc
    let x := isoFn f ∘ fstT ∘ l.get
    have hx : holds A p x φ :=
      (transfer B A f φ (Sum.elim q (fstT ∘ l.get)) (Sum.elim p x)
        (by rintro (j|i); exact hf j; rfl)).mp hb
    obtain ⟨g,hg,h⟩ := orbit _ φ hφ x (sndT ∘ l.get) hx ha
    refine ⟨@Language.Equiv.comp L ℕ ℕ B A ℕ A g f,?_,?_⟩
    · intro i
      change isoFn g (isoFn f (q i)) = _
      rw [hf]
      exact hg i
    · intro z hz
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
      exact h i
  · rintro ⟨f,hf,hl⟩
    obtain ⟨φ,hφ,ha⟩ := cover _ (sndT ∘ l.get)
    refine ⟨φ,hφ,(transfer B A f φ (Sum.elim q (fstT ∘ l.get))
      (Sum.elim p (sndT ∘ l.get)) ?_).mpr ha,ha⟩
    rintro (i|i)
    · exact hf i
    · exact hl _ (List.get_mem _ _)

private lemma sys (hs : ScottFamily.isScott A p F)
    (hc : ∃ f : Iso B A, ∀ j, isoFn f (q j) = p j) :
    C04_04.system B A {l | common B A p q F l} := by
  intro l hl
  have H := matchIff B A p q F hs hc
  obtain ⟨f,hf,h⟩ := (H l).mp hl
  let t := @Language.Equiv.toEquiv L ℕ ℕ B A f
  have ext (x : ℕ) : common B A p q F (pairT x (t x) :: l) := by
    refine (H _).mpr ⟨f,hf,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · rw [OracleBlocks.Machine.left,OracleBlocks.Machine.right]; rfl
    · exact h z hz
  refine ⟨fun φ _ => transfer B A f φ _ _ (fun i => h _ (List.get_mem _ i)),
    fun x => ⟨_,ext x⟩,fun y => ⟨t.symm y,?_⟩⟩
  simpa only [Set.mem_setOf_eq,t.apply_symm_apply] using ext (t.symm y)

private def initial (p : Fin k → ℕ) (u : ℕ) :=
  (List.range k).map (fun i => pairT (read u i) (read (vec p) i))

private lemma initialPR : Primrec (fun u => code (initial p u)) :=
  code_pr.comp (Primrec.list_map (.const (List.range k))
    (pairT_pr.comp (read_pr.comp .fst .snd) (read_pr.comp (.const (vec p)) .snd)).to₂)

private lemma initMem (z : ℕ) : z ∈ initial p (vec q) ↔ ∃ i, pairT (q i) (p i) = z := by
  rw [initial,List.mem_map]
  constructor
  · rintro ⟨j,h,rfl⟩
    let i : Fin k := ⟨j,List.mem_range.mp h⟩
    exact ⟨i,congrArg₂ pairT (readVec q i).symm (readVec p i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,List.mem_range.mpr i.isLt,congrArg₂ pairT (readVec q i) (readVec p i)⟩

theorem search : Expected.search.{u,v} := by
  rintro L S A k p ⟨F,ha,⟨out,ho,he⟩,hs⟩
  obtain ⟨e,hu⟩ := streamU (X := fun B : L.Structure ℕ => fullAtomic S B) ho ha (vec p)
  obtain ⟨s,hpr,_,hsp⟩ := OraclePrograms.specialization
  obtain ⟨prog,hprog⟩ := C04_04.search.{u,v}
  let input := fun z => pairT (pairT (s e (fstT z)) (code (initial p (fstT z)))) (sndT z)
  have hi : Primrec input := pairT_pr.comp (pairT_pr.comp
    (hpr.comp (.const e) fstT_pr) ((initialPR p).comp fstT_pr)) sndT_pr
  obtain ⟨a,hpre⟩ := OracleBlocks.basic.1 _ hi
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  refine ⟨ha,c a prog,?_⟩
  intro B q hcopy
  let D := {l | common B A p q F l}
  have henum : enumerates (s e (vec q)) (fullAtomic S B) (StringCodes.code '' D) := by
    refine ⟨fun y => stream out (bit (fullAtomic S B)) (bit (fullAtomic S A))
      (vec p) (pairT (vec q) y),?_,streamCorrect S B A p q F he hs.1⟩
    intro y
    rw [hsp]
    exact hu B _
  have hinit : initial p (vec q) ∈ D := by
    apply (matchIff B A p q F hs hcopy _).mpr
    obtain ⟨f,hf⟩ := hcopy
    refine ⟨f,hf,?_⟩
    intro z hz
    obtain ⟨i,rfl⟩ := (initMem p q z).mp hz
    rw [OracleBlocks.Machine.left,OracleBlocks.Machine.right]
    exact hf i
  obtain ⟨f,hf,hg⟩ := hprog B A D _ _ _ henum (sys B A p q F hs hcopy) hinit
  refine ⟨f,?_,?_⟩
  · intro i
    have h := hf _ ((initMem p q _).mpr ⟨i,rfl⟩)
    rw [OracleBlocks.Machine.left,OracleBlocks.Machine.right] at h
    exact h
  · intro i
    rw [hc,hpre,Part.bind_some]
    unfold input
    rw [OracleBlocks.Machine.left,OracleBlocks.Machine.right]
    exact hg i

private def diag (v : ℕ → ℕ) : Set ℕ :=
  {c | ∃ φ : L.Formula ℕ, fc S _root_.id φ = c ∧ φ.IsAtomic ∧
    @Formula.Realize L ℕ B _ φ v}

private lemma baseDiag : diag S B _root_.id = fullAtomic S B := by
  ext c
  simp [diag,fullAtomic,diagram]
  rfl

private lemma diagAt (v : ℕ → ℕ) (φ : L.Formula ℕ) :
    bit (diag S B v) (form S φ) = true ↔
    φ.IsAtomic ∧ @Formula.Realize L ℕ B _ φ v := by
  rw [bit_true]
  constructor
  · rintro ⟨ψ,h,ha,hr⟩
    have : ψ = φ := fc_inj S Function.injective_id h
    subst ψ
    exact ⟨ha,hr⟩
  · exact fun h => ⟨φ,rfl,h⟩

private lemma relabelAtom (φ : L.Formula ℕ) (g : ℕ → ℕ) :
    (Formula.relabel g φ).IsAtomic ↔ φ.IsAtomic := by
  refine ⟨?_,fun h => h.relabel (Sum.inl ∘ g)⟩
  cases φ with
  | equal => exact fun _ => .equal _ _
  | rel => exact fun _ => .rel _ _
  | _ => intro h; cases h

private lemma translate {ok : ℕ → Bool}
    (hok : ∀ c, ok c = true ↔ c ∈ Set.range (form S)) (v g : ℕ → ℕ) (x : ℕ) :
    (ok x && bit (diag S B v) (edit (free ∘ g) bound x)) =
      bit (diag S B (v ∘ g)) x := by
  letI := B
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,hok]
  by_cases h : x ∈ Set.range (form S)
  · obtain ⟨φ,rfl⟩ := h
    have he : edit (free ∘ g) bound (form S φ) = form S (Formula.relabel g φ) := by
      apply edit_fc
      rintro n (i|i) <;> simp [vc,BoundedFormula.relabelAux]
    rw [he,diagAt,diagAt,relabelAtom,Formula.realize_relabel]
    exact and_iff_right ⟨φ,rfl⟩
  · simp only [h,false_and,bit_true]
    exact iff_of_false id (fun ⟨φ,e,_⟩ => h ⟨φ,e⟩)

private def lookupName (k z i : ℕ) := if i < k then read z i else i - k

private lemma lookupVec (q : Fin k → ℕ) : lookupName k (vec q) = valuation q := by
  funext i
  unfold lookupName valuation
  split
  · rename_i h
    exact readVec q ⟨i,h⟩
  · rfl

private lemma simulate (k : ℕ) :
    ∃ d, ∀ (B : L.Structure ℕ) (q : Fin k → ℕ) x,
      characteristic (expandedAtomic S B q) x ∈ phi d (fullAtomic S B) (pairT (vec q) x) := by
  obtain ⟨_,ok,_,_,hc,_,_,hok,_⟩ := tests S
  have hl : Primrec₂ (lookupName k) :=
    (Primrec.ite (Primrec.nat_lt.comp .snd (.const k)) (read_pr.comp .fst .snd)
      (Primrec.nat_sub.comp .snd (.const k))).to₂
  have hu := (U.ask (X := fun B : L.Structure ℕ => fullAtomic S B)).pre
    ((edit_comp (f := fun z => free ∘ lookupName k z) (g := fun _ => bound)
      (free_comp.comp (hl.to_comp.comp fst snd)).to₂ (bound_comp.comp snd).to₂).comp
        fstT_pr.to_comp sndT_pr.to_comp)
  obtain ⟨d,hd⟩ := ((U.ofComp (hc.comp sndT_pr.to_comp)).pair hu).map (Primrec.and.to_comp.comp fst snd)
  refine ⟨d,fun B q x => ?_⟩
  have h := hd B (pairT (vec q) x)
  simp only [OracleBlocks.Machine.left,OracleBlocks.Machine.right,← baseDiag,
    translate S B hok,lookupVec,Function.id_comp] at h
  rw [← encode_bit]
  rw [baseDiag] at h
  exact h

private abbrev Instances (L : Language.{u,v}) (k : ℕ) :=
  L.Structure ℕ × (Fin k → ℕ)

private def X (k : ℕ) (i : Instances L k) := expandedAtomic S i.1 i.2

private lemma reduct (k : ℕ) :
    U (X S k) (fun i => bit (fullAtomic S i.1)) := by
  obtain ⟨_,ok,_,_,hc,_,_,hok,_⟩ := tests S
  let g := fun i : ℕ => k + i
  have hg : Computable g := Primrec.nat_add.to_comp.comp (const k) Computable.id
  have hed : Computable (edit (free ∘ g) bound) :=
    (edit_comp (f := fun _ : ℕ => free ∘ g) (g := fun _ => bound)
      (free_comp.comp (hg.comp snd)).to₂ (bound_comp.comp snd).to₂).comp (const 0) Computable.id
  apply (((U.ofComp hc).pair ((U.ask (X := X S k)).pre hed)).map
    (Primrec.and.to_comp.comp fst snd)).eq
  intro i x
  have e : valuation i.2 ∘ g = _root_.id := by
    funext j
    simp [valuation,g]
  rw [← baseDiag,← e]
  exact translate S i.1 hok _ _ _

private lemma recover (j : Fin k) :
    U (X S k) (fun i (_ : ℕ) => i.2 j) := by
  let query := fun a : ℕ × ℕ => node 5 (free j.val) (free (k + a.2))
  have h : Computable query := node_pr.to_comp.comp ((const 5).pair
    ((const (free j.val)).pair (free_comp.comp (Primrec.nat_add.to_comp.comp (const k) snd))))
  apply ((U.ask (X := X S k)).pre h).search
  intro i a
  have iffQ (m : ℕ) : bit (X S k i) (query (a,m)) = true ↔ i.2 j = m := by
    let t (n : ℕ) : L.Term (ℕ ⊕ Fin 0) := .var (.inl n)
    have H := diagAt S i.1 (valuation i.2) ((t j.val).bdEqual (t (k+m)))
    rw [and_iff_right (BoundedFormula.IsAtomic.equal _ _)] at H
    change _ ↔ valuation i.2 j.val = valuation i.2 (k+m) at H
    simp [valuation,j.isLt] at H
    rw [bit_true]
    exact H
  exact ⟨(iffQ _).mpr rfl,fun m hm =>
    Bool.eq_false_iff.mpr (fun ht => (Nat.ne_of_lt hm) ((iffQ m).mp ht).symm)⟩

private lemma collect {I : Type w} {Y : I → Set ℕ} (q : I → Fin n → ℕ)
    (h : ∀ j, U Y (fun i (_ : ℕ) => q i j)) :
    U Y (fun i (_ : ℕ) => List.ofFn (q i)) := by
  induction n with
  | zero => simpa using (U.ofComp (X := Y) (const (α := ℕ) ([] : List ℕ)))
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact ((h 0).pair (ih (fun i j => q i j.succ) (fun j => h j.succ))).map
      (list_cons.comp fst snd)

theorem conversions : Expected.conversions.{u,v} := by
  intro L S A k p
  obtain ⟨d,hd⟩ := simulate S k
  obtain ⟨s,hs,_,hsp⟩ := OraclePrograms.specialization
  have sim (B : L.Structure ℕ) (q : Fin k → ℕ) :
      computes (s d (vec q)) (fullAtomic S B) (characteristic (expandedAtomic S B q)) :=
    fun x => by rw [hsp]; exact hd B q x
  obtain ⟨sub,hsub,hsubst⟩ := OraclePrograms.substitution
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  constructor
  · rintro ⟨ha,e,he⟩
    have hb : Computable (bit (expandedAtomic S A p)) := by
      apply (ordinary _).mp
      exact (toU (Y := expandedAtomic S A p) (X := fullAtomic S A)
        ⟨_,sim A p⟩).changeOracle ((ordinary _).mpr ha)
    obtain ⟨r,hr⟩ := reduct S k
    have red (i : Instances L k) :
        computes r (X S k i) (characteristic (fullAtomic S i.1)) :=
      fun x => by rw [← encode_bit]; exact hr i x
    have hv := (collect (fun i : Instances L k => i.2) (recover S)).map code_pr.to_comp
    obtain ⟨a,ha'⟩ := (hv.pair (U.ofComp (Computable.id (α := ℕ)))).map
      (pairT_pr.to_comp.comp fst snd)
    refine ⟨ha,hb,c a (sub r e),?_⟩
    intro B q h
    obtain ⟨f,hf,hg⟩ := he B q h
    refine ⟨f,hf,fun x => ?_⟩
    have hpre : pairT (vec q) x ∈ phi a (expandedAtomic S B q) x := ha' (B,q) x
    rw [hc,Part.eq_some_iff.mpr hpre,Part.bind_some,
      hsubst r e (expandedAtomic S B q) (fullAtomic S B) (red (B,q))]
    exact hg x
  · rintro ⟨ha,_,e,he⟩
    obtain ⟨u,hu⟩ := OraclePrograms.universal
    obtain ⟨a,ha'⟩ := OracleBlocks.basic.1 _ (pairT_pr.comp
      (hsub.comp (hs.comp (.const d) fstT_pr) (.const e)) sndT_pr)
    refine ⟨ha,c a u,?_⟩
    intro B q h
    obtain ⟨f,hf,hg⟩ := he B q h
    refine ⟨f,hf,fun x => ?_⟩
    rw [hc,ha',Part.bind_some,OracleBlocks.Machine.left,OracleBlocks.Machine.right,
      hu,hsubst _ _ _ _ (sim B q)]
    exact hg x

theorem expandedSearch : Expected.expandedSearch.{u,v} :=
  by intro L S A k p h; exact (conversions S A p).mp (search S A p h)

theorem expandedForget : Expected.expandedForget.{u,v} :=
  by intro L S A k p h; exact forget S A p ((conversions S A p).mpr h)

theorem expandedEmpty : Expected.expandedEmpty.{u,v} :=
  fun S A p h => empty S A p ((conversions S A p).mpr h)

end
end PC2D1.FND05.ScottSearch
