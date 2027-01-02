import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BinaryLanguage
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D01_03

namespace PC2D1.FND04.BinaryLanguage
open BinaryTheory PairData Programs Kleene

@[simp] private theorem same (ρ : Env) (k x) (v : Val k) :
    setVar ρ k x v k x = v := by simp [setVar]

private theorem overwrite (ρ : Env) (k x) (v w : Val k) :
    setVar (setVar ρ k x v) k x w = setVar ρ k x w := by
  funext j y
  by_cases h : (j,y) = (k,x)
  · cases Prod.mk.inj h with
    | intro a b => subst j; subst y; simp
  rw [setVar_other _ _ h,setVar_other _ _ h,setVar_other _ _ h]

private def valid (A : Form) := ∃ e, ∀ ρ, realizes ρ e A

private theorem closeValid (k : Kind) {A : Form} (h : valid A) :
    valid (closeSort k A) := by
  suffices ∀ xs : List Nat, valid (xs.foldr (.all k) A) from this _
  intro xs
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := totalCode (Computable.const d)
    refine ⟨e,fun ρ => ?_⟩
    rw [List.foldr_cons,realizes]
    exact fun i a _ => ⟨d,by rw [he]; exact Part.mem_some _,hd _⟩

private theorem indValid (x : Nat) (A : Form) : valid (inductionAxiom x A) := by
  apply closeValid
  apply closeValid
  obtain ⟨it,hit,hi,_⟩ := iteration
  obtain ⟨e,he⟩ := totalCode (hit.comp Pair.sndT_pr.to_comp Pair.fstT_pr.to_comp)
  refine ⟨e,fun ρ => ?_⟩
  rw [realizes]
  intro d hd
  refine ⟨_,by rw [he]; exact Part.mem_some _,?_⟩
  simp only [realizes] at hd ⊢
  obtain ⟨base,step⟩ := hd
  intro n a ha
  change n = a at ha
  subst a
  rw [hi]
  induction n with
  | zero =>
    exact ⟨_,Part.mem_some _,(realizes_inst A x (numeral 0) ρ _).mp base⟩
  | succ i ih =>
    obtain ⟨v,hv,rv⟩ := ih
    obtain ⟨b,hb,rb⟩ := step i i rfl
    obtain ⟨w,hw,rw'⟩ := rb v rv
    refine ⟨w,Part.mem_bind hv (Part.mem_bind hb hw),?_⟩
    erw [realizes_inst,overwrite] at rw'
    change realizes (setVar ρ .num x (Nat.succ (setVar ρ .num x i .num x))) w A at rw'
    erw [same] at rw'
    exact rw'

theorem validatesAxioms : validatesAxiomsExpected := by
  intro B h
  rcases h with h | rfl | rfl | rfl | ⟨x,A,rfl⟩
  · obtain ⟨A,hA,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,he⟩ := InductionRealizers.axioms A (Or.inl hA)
    exact ⟨e,fun ρ => (ordinary_lift A ρ e).mpr (he false _)⟩
  · obtain ⟨c,hc⟩ := totalCode (Computable.const 0)
    obtain ⟨d,hd⟩ := totalCode (Computable.const c)
    refine ⟨d,fun ρ => ?_⟩
    unfold evenAxiom
    rw [realizes]
    intro i a ha
    refine ⟨c,by rw [hd]; exact Part.mem_some _,?_⟩
    rw [realizes]
    exact fun n b _ => ⟨0,by rw [hc]; exact Part.mem_some _,by rw [realizes]; rfl⟩
  · obtain ⟨c,hc⟩ := totalCode (Pair.pairT_pr.to_comp.comp Computable.id (Computable.const 0))
    obtain ⟨s,hs,es⟩ := Programs.composition
    obtain ⟨d,hd⟩ := totalCode (hs.comp (Computable.const c) Computable.id)
    refine ⟨d,fun ρ => ?_⟩
    unfold rangeAxiom
    rw [realizes]
    intro i a ha
    refine ⟨s c i,by rw [hd]; exact Part.mem_some _,?_⟩
    rw [realizes]
    intro n b hn
    change n = b at hn
    subst b
    obtain ⟨hv,bit⟩ := ha n
    refine ⟨pairT (a n) 0,?_,?_⟩
    · rw [es]
      apply Part.mem_bind hv
      rw [hc]
      exact Part.mem_some _
    rw [realizes,realizes,realizes,(Pair.projections _ _).1]
    exact bit.imp (fun h => ⟨h,h⟩) (fun h => ⟨h,h⟩)
  · obtain ⟨c,hc⟩ := totalCode (Computable.const 0)
    obtain ⟨d,hd⟩ := totalCode (Computable.const c)
    obtain ⟨e,he⟩ := totalCode (Computable.const d)
    refine ⟨e,fun ρ => ?_⟩
    unfold extAxiom
    rw [realizes]
    intro i a _
    refine ⟨d,by rw [he]; exact Part.mem_some _,?_⟩
    rw [realizes]
    intro j b _
    refine ⟨c,by rw [hd]; exact Part.mem_some _,?_⟩
    rw [realizes]
    intro f hf
    refine ⟨0,by rw [hc]; exact Part.mem_some _,?_⟩
    simp only [realizes] at hf ⊢
    change a = b
    funext n
    obtain ⟨v,_,hv⟩ := hf n n rfl
    exact hv
  · exact indValid x A

private def shift (η : Env) (k : Kind) (a : Val k) : Env :=
  setVar (fun j y => η j (if y % 2 = 0 then y else y - 2)) k 1 a

private def matchesEnv (L : List BinaryTheory.Name) (ρ η : Env) :=
  ∀ j y, eval η (leaf L j y) = ρ j y

private theorem extendMatch {L ρ η} (h : matchesEnv L ρ η) (k x) (a : Val k) :
    matchesEnv ((k,x)::L) (setVar ρ k x a) (shift η k a) := by
  intro j y
  by_cases e : (j,y) = (k,x)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [leaf,eval,shift]
  rw [setVar_other _ _ e,← h j y]
  by_cases m : (j,y) ∈ L
  · simp only [leaf,List.mem_cons,e,false_or,m,ite_true,List.idxOf_cons_ne L (Ne.symm e),eval,shift]
    rw [setVar_other _ _ (by intro he; have := (Prod.mk.inj he).2; omega)]
    congr 1
    split <;> omega
  · simp only [leaf,List.mem_cons,e,false_or,m,ite_false,eval,shift]
    rw [setVar_other _ _ (by intro he; have := (Prod.mk.inj he).2; omega)]
    congr 1
    split <;> omega

private def coded (η : Env) (e : Nat) : Form → Prop
  | .equal s t => eval η s = eval η t
  | .bot => False
  | .conj A B => coded η (fstT e) A ∧ coded η (sndT e) B
  | .disj A B => (fstT e = 0 ∧ coded η (sndT e) A) ∨
      (fstT e = 1 ∧ coded η (sndT e) B)
  | .imp A B => ∀ d, coded η d A → ∃ v ∈ app e d, coded η v B
  | .all k _ A => ∀ i a, Names k i a → ∃ v ∈ app e i, coded (shift η k a) v A
  | .ex k _ A => ∃ a, Names k (fstT e) a ∧ coded (shift η k a) (sndT e) A

private theorem codeReal (A : Form) (L ρ η) (h : matchesEnv L ρ η) (e : Nat) :
    coded η e (A.alphaCode L) ↔ realizes ρ e A := by
  induction A generalizing L ρ η e with
  | equal s t =>
    have u : (fun j y => eval η (leaf L j y)) = ρ := funext fun j => funext (h j)
    rw [Form.alphaCode,coded,realizes,eval_subst,eval_subst,u]
  | all k x A ih | ex k x A ih =>
    have q := fun a => ih _ _ _ (extendMatch h k x a)
    simp only [Form.alphaCode,coded,realizes,q]
  | conj A B l r | disj A B l r | imp A B l r =>
    simp only [Form.alphaCode,coded,realizes,l _ _ _ h,r _ _ _ h]
  | bot => simp only [Form.alphaCode,coded,realizes]

private theorem alphaReal {A B : Form} (h : A.Alpha B) (ρ e) :
    realizes ρ e A ↔ realizes ρ e B := by
  have m : matchesEnv [] ρ (fun j y => ρ j (y/2)) := by
    intro j y
    simp [leaf,eval]
  unfold Form.Alpha at h
  rw [← codeReal A _ _ _ m,← codeReal B _ _ _ m,h]

private abbrev Domain := Nat → Env → Prop
private def Produces (G : Domain) (P : Env → Nat → Prop) :=
  ∃ e : Nat, ∀ u ρ, G u ρ → ∃ v ∈ app e u, P ρ v
private abbrev R (A : Form) := fun ρ e => realizes ρ e A
private abbrev Inputs (G : Domain) (Γ : Context) :=
  ∀ h ∈ Γ, Produces G (R h.2)
private def Named (G : Domain) :=
  ∀ j x, ∃ f : Nat → Nat, Computable f ∧ ∀ u ρ, G u ρ → Names j (f u) (ρ j x)

variable {G H : Domain} {P Q T : Env → Nat → Prop} {Γ : Context} {A B C : Form}

private theorem total {f : Nat → Nat} (hf : Computable f)
    (h : ∀ u ρ, G u ρ → P ρ (f u)) : Produces G P := by
  obtain ⟨e,he⟩ := totalCode hf
  exact ⟨e, fun u ρ hu => ⟨_,by rw [he]; exact Part.mem_some _,h u ρ hu⟩⟩

private theorem Produces.pull (p : Produces G P) {f : Nat → Nat} (hf : Computable f)
    (h : ∀ w η, H w η → ∃ ρ, G (f w) ρ ∧ ∀ v, P ρ v → Q η v) : Produces H Q := by
  obtain ⟨e,he⟩ := p
  obtain ⟨d,hd⟩ := (representation _).mp
    ((show Partrec₂ app from universal).comp (Computable.const e) hf)
  refine ⟨d,fun w η hw => ?_⟩
  obtain ⟨ρ,hu,q⟩ := h w η hw
  obtain ⟨v,hv,r⟩ := he _ _ hu
  rw [hd]
  exact ⟨v,hv,q v r⟩

private theorem Produces.map (p : Produces G P) {f : Nat → Nat} (hf : Computable f)
    (h : ∀ ρ v, P ρ v → Q ρ (f v)) : Produces G Q := by
  obtain ⟨e,he⟩ := p
  obtain ⟨d,hd⟩ := totalCode hf
  obtain ⟨c,_,hc⟩ := Programs.composition
  refine ⟨c d e,fun u ρ hu => ?_⟩
  obtain ⟨v,hv,r⟩ := he u ρ hu
  rw [hc]
  exact ⟨_,Part.mem_bind hv (by rw [hd]; exact Part.mem_some _),h ρ v r⟩

private theorem Produces.both (p : Produces G P) (q : Produces G Q)
    {f : Nat → Nat → Part Nat} (hf : Partrec₂ f)
    (h : ∀ ρ v w, P ρ v → Q ρ w → ∃ y ∈ f v w, T ρ y) : Produces G T := by
  obtain ⟨e,he⟩ := p
  obtain ⟨d,hd⟩ := q
  obtain ⟨c,_,hc⟩ := strictBinary hf
  refine ⟨c e d,fun u ρ hu => ?_⟩
  obtain ⟨v,hv,r⟩ := he u ρ hu
  obtain ⟨w,hw,s⟩ := hd u ρ hu
  obtain ⟨y,hy,t⟩ := h ρ v w r s
  rw [hc]
  exact ⟨y,Part.mem_bind hv (Part.mem_bind hw hy),t⟩

private theorem term {k} (t : Tm k) (n : Named G) :
    Produces G (fun ρ i => Names k i (eval ρ t)) := by
  choose f hf h using n
  obtain ⟨g,hg,q⟩ := compileTerm t f hf
  obtain ⟨e,he⟩ := (representation _).mp hg
  exact ⟨e, fun u ρ hu => by rw [he]; exact q u ρ (fun j x _ => h j x u ρ hu)⟩

private def extend (G : Domain) (P : Env → Nat → Prop) : Domain :=
  fun w ρ => G (fstT w) ρ ∧ P ρ (sndT w)

private theorem liftNames (n : Named G) (P) : Named (extend G P) := by
  intro j x
  obtain ⟨f,hf,h⟩ := n j x
  exact ⟨_,hf.comp Pair.fstT_pr.to_comp,fun w ρ hw => h _ ρ hw.1⟩

private theorem push (g : Inputs G Γ) (i A) :
    Inputs (extend G (R A)) ((i,A)::Γ) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|m
  · exact total Pair.sndT_pr.to_comp (fun _ _ h => h.2)
  exact (g b m).pull Pair.fstT_pr.to_comp (fun _ ρ h => ⟨ρ,h.1,fun _ r => r⟩)

private theorem Produces.bind (p : Produces G P) (q : Produces (extend G P) Q) :
    Produces G Q := by
  obtain ⟨d,hd⟩ := p
  obtain ⟨e,he⟩ := q
  obtain ⟨i,hi⟩ := totalCode (Computable.id (α := Nat))
  obtain ⟨b,_,hb⟩ := pairing
  obtain ⟨c,_,hc⟩ := Programs.composition
  refine ⟨c e (b i d),fun u ρ hu => ?_⟩
  obtain ⟨v,hv,r⟩ := hd u ρ hu
  obtain ⟨y,hy,s⟩ := he (pairT u v) ρ (by
    simp only [extend,(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact ⟨hu,r⟩)
  rw [hc,hb,hi]
  exact ⟨y,Part.mem_bind_iff.mpr ⟨_,Part.mem_bind (Part.mem_some u) (Part.mem_bind hv (Part.mem_some _)),hy⟩,s⟩

private theorem freshReal (ρ : Env) {k a} (b : Val k) (h : (k,a) ∉ A.fv) (e) :
    realizes (setVar ρ k a b) e A ↔ realizes ρ e A :=
  realizes_congr A _ _ (fun _ _ m => setVar_other ρ b (fun z => h (z ▸ m))) e

private theorem eigen (ρ : Env) {k a x} (b : Val k) (h : (k,a) ∉ A.fv.erase (k,x)) (e) :
    realizes (setVar ρ k a b) e (A.inst x (.var (k := k) a)) ↔
    realizes (setVar ρ k x b) e A := by
  rw [realizes_inst,eval,same]
  apply realizes_congr
  intro j y m
  by_cases q : (j,y) = (k,x)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    simp
  rw [setVar_other _ _ q,setVar_other ρ b q]
  exact setVar_other ρ b (fun z => h (z ▸ Finset.mem_erase.mpr ⟨q,m⟩))

private def introduced (G : Domain) (k : Kind) (a : Nat) (f : Nat → Nat)
    (D : Env → Val k → Nat → Prop) : Domain :=
  fun w η => ∃ ρ b, G (fstT w) ρ ∧ Names k (f w) b ∧ D ρ b w ∧ η = setVar ρ k a b

private theorem introNames (n : Named G) (k a) {f : Nat → Nat} (hf : Computable f) (D) :
    Named (introduced G k a f D) := by
  intro j y
  by_cases h : (j,y) = (k,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    refine ⟨_,hf,?_⟩
    rintro w _ ⟨ρ,b,_,hb,_,rfl⟩
    rwa [same]
  obtain ⟨g,hg,q⟩ := n j y
  refine ⟨_,hg.comp Pair.fstT_pr.to_comp,?_⟩
  rintro w _ ⟨ρ,b,hu,_,_,rfl⟩
  rw [setVar_other ρ b h]
  exact q _ _ hu

private theorem introInputs (g : Inputs G Γ) {k a} (fr : Fresh k a Γ) (f D) :
    Inputs (introduced G k a f D) Γ := by
  intro h m
  apply (g h m).pull Pair.fstT_pr.to_comp
  rintro w _ ⟨ρ,b,hu,_,_,rfl⟩
  exact ⟨ρ,hu,fun v => (freshReal ρ b (fr h m) v).mpr⟩

private theorem splitReal (m : Produces G (R (.disj A B)))
    (l : Produces (extend G (R A)) (R C)) (r : Produces (extend G (R B)) (R C)) :
    Produces G (R C) := by
  apply m.bind
  obtain ⟨t,ht⟩ := totalCode (Pair.fstT_pr.comp Pair.sndT_pr).to_comp
  obtain ⟨b,_,hb⟩ := branching
  have adapt (D : Form) (s : Produces (extend G (R D)) (R C)) :
      Produces (fun w ρ => G (fstT w) ρ ∧ realizes ρ (sndT (sndT w)) D) (R C) := by
    apply s.pull (Pair.pairT_pr.comp Pair.fstT_pr (Pair.sndT_pr.comp Pair.sndT_pr)).to_comp
    intro w ρ h
    refine ⟨ρ,?_,fun _ v => v⟩
    simpa only [extend,R,(Pair.projections _ _).1,(Pair.projections _ _).2] using h
  obtain ⟨i,hi⟩ := adapt A l
  obtain ⟨j,hj⟩ := adapt B r
  refine ⟨b (t,i,j),?_⟩
  rintro w ρ ⟨hw,h⟩
  rw [hb,ht,Part.bind_some]
  simp only [R,realizes] at h
  rcases h with ⟨e,q⟩ | ⟨e,q⟩
  · rw [ite_eq_left e]
    exact hi w ρ ⟨hw,q⟩
  · rw [ite_eq_right (by omega)]
    exact hj w ρ ⟨hw,q⟩

private theorem compile (t : Proof Γ C) (n : Named G) (g : Inputs G Γ) : Produces G (R C) := by
  induction t generalizing G with
  | hyp _ h => exact g _ h
  | pair _ _ l r =>
    apply (l n g).both (r n g) Pair.pairT_pr.to_comp.partrec₂
    intro ρ v w a b
    refine ⟨_,Part.mem_some _,?_⟩
    simp only [R,realizes,(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact ⟨a,b⟩
  | fst _ ih =>
    apply (ih n g).map Pair.fstT_pr.to_comp
    intro ρ v r
    simp only [R,realizes] at r
    exact r.1
  | snd _ ih =>
    apply (ih n g).map Pair.sndT_pr.to_comp
    intro ρ v r
    simp only [R,realizes] at r
    exact r.2
  | inl _ ih =>
    apply (ih n g).map (Pair.pairT_pr.to_comp.comp (Computable.const 0) Computable.id)
    intro ρ v r
    simp only [R,realizes,(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact Or.inl ⟨trivial,r⟩
  | inr _ ih =>
    apply (ih n g).map (Pair.pairT_pr.to_comp.comp (Computable.const 1) Computable.id)
    intro ρ v r
    simp only [R,realizes,(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact Or.inr ⟨trivial,r⟩
  | split _ _ _ _ _ m l r =>
    exact splitReal (m n g) (l (liftNames n _) (push g _ _)) (r (liftNames n _) (push g _ _))
  | lam _ _ ih =>
    obtain ⟨e,he⟩ := ih (liftNames n _) (push g _ _)
    obtain ⟨s,hs,es⟩ := specialization
    apply total (hs.comp (.const e) Computable.id)
    intro u ρ hu
    simp only [R,realizes]
    intro v hv
    rw [(es _ _ _).1]
    exact he (pairT u v) ρ (by
      simp only [extend,(Pair.projections _ _).1,(Pair.projections _ _).2]
      exact ⟨hu,hv⟩)
  | app _ _ l r =>
    apply (l n g).both (r n g) (show Partrec₂ app from universal)
    intro ρ v w a b
    simp only [R,realizes] at a
    exact a w b
  | abort _ ih =>
    apply (ih n g).map Computable.id
    intro ρ v r
    simp only [R,realizes] at r
  | @gen Γ k x A a fr ha _ ih =>
    obtain ⟨e,he⟩ := ih (introNames n k a Pair.sndT_pr.to_comp (fun _ _ _ => True))
      (introInputs g fr _ _)
    obtain ⟨s,hs,es⟩ := specialization
    apply total (hs.comp (.const e) Computable.id)
    intro u ρ hu
    simp only [R,realizes]
    intro i b hb
    rw [(es _ _ _).1]
    obtain ⟨v,hv,r⟩ := he (pairT u i) (setVar ρ k a b) (by
      refine ⟨ρ,b,?_,?_,trivial,rfl⟩
      · rwa [(Pair.projections _ _).1]
      · rwa [(Pair.projections _ _).2])
    exact ⟨v,hv,(eigen (A := A) ρ b ha v).mp r⟩
  | @spec Γ k x A t _ ih =>
    apply (ih n g).both (term t n) (show Partrec₂ app from universal)
    intro ρ v i r hi
    simp only [R,realizes] at r
    obtain ⟨w,hw,q⟩ := r i _ hi
    exact ⟨w,hw,(realizes_inst A x t ρ w).mpr q⟩
  | @pack Γ k x A t _ ih =>
    apply (term t n).both (ih n g) Pair.pairT_pr.to_comp.partrec₂
    intro ρ i w hi r
    refine ⟨_,Part.mem_some _,?_⟩
    simp only [R,realizes,(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact ⟨_,hi,(realizes_inst A x t ρ w).mp r⟩
  | @unpack Γ k x A a i C _ fr ha hc _ _ m l =>
    apply (m n g).bind
    let D := fun ρ b w => realizes (setVar ρ k x b) (sndT (sndT w)) A
    let H := introduced G k a (fun w => fstT (sndT w)) D
    have hn : Named H := introNames n k a (Pair.fstT_pr.comp Pair.sndT_pr).to_comp D
    have hg : Inputs H ((i,A.inst x (.var (k := k) a))::Γ) := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · apply total (Pair.sndT_pr.comp Pair.sndT_pr).to_comp
        rintro w _ ⟨ρ,b,_,_,q,rfl⟩
        exact (eigen (A := A) ρ b ha _).mpr q
      exact introInputs g fr _ D j h
    apply (l hn hg).pull Computable.id
    rintro w ρ ⟨hu,r⟩
    simp only [R,realizes] at r
    obtain ⟨b,hb,q⟩ := r
    exact ⟨_,⟨ρ,b,hu,hb,q,rfl⟩,fun v => (freshReal ρ b hc v).mp⟩
  | refl t =>
    apply total (Computable.const 0)
    intros
    simp [R,realizes]
  | @replace Γ k x A s t _ _ l r =>
    apply (l n g).both (r n g) (f := fun _ w => Part.some w) Computable.snd.partrec
    intro ρ v w eq q
    refine ⟨w,Part.mem_some _,?_⟩
    simp only [R,realizes] at eq
    apply (realizes_inst A x t ρ w).mpr
    rw [← eq]
    exact (realizes_inst A x s ρ w).mp q
  | alpha _ h ih =>
    exact (ih n g).map Computable.id (fun ρ v => (alphaReal h ρ v).mp)

private theorem readTuple {α : Type} (xs : List α) (p : α) (h : p ∈ xs) :
    ∃ f : Nat → Nat, Computable f ∧ ∀ r : α → Nat, f (tupleT (xs.map r)) = r p := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases xs with
    | nil =>
      obtain rfl := List.mem_singleton.mp h
      exact ⟨id,.id,fun _ => rfl⟩
    | cons y ys =>
      rcases List.mem_cons.mp h with rfl | m
      · exact ⟨_,Pair.fstT_pr.to_comp,fun r => (Pair.projections (r p)
          (tupleT ((y::ys).map r))).1⟩
      obtain ⟨f,hf,q⟩ := ih m
      refine ⟨_,hf.comp Pair.sndT_pr.to_comp,fun r => ?_⟩
      change f (sndT (pairT (r x) (tupleT ((y::ys).map r)))) = r p
      rw [(Pair.projections _ _).2,q]

private def defaultVal : (k : Kind) → Val k
  | .num => (0 : Nat)
  | .seq => fun _ => 0

private theorem defaultName (k : Kind) : ∃ i, Names k i (defaultVal k) := by
  cases k with
  | num => exact ⟨0,rfl⟩
  | seq =>
    obtain ⟨i,hi⟩ := totalCode (Computable.const 0)
    exact ⟨i,fun n => ⟨by rw [hi]; exact Part.mem_some _,Or.inl rfl⟩⟩

theorem uniformBinary : uniformBinaryExpected := by
  intro Γ C _ hd xs hc hg
  obtain ⟨Δ,_,hΔ,⟨d⟩⟩ := hd
  let trim := fun (ρ : Env) (k : Kind) (x : Nat) =>
    if (k,x) ∈ xs then ρ k x else defaultVal k
  let G : Domain := fun u η => ∃ (ρ : Env) (names : BinaryTheory.Name → Nat) (r : Nat → Nat),
    η = trim ρ ∧ u = pairT (tupleT (xs.map names)) (tupleT ((Γ.map Prod.fst).map r)) ∧
    (∀ p ∈ xs, Names p.1 (names p) (ρ p.1 p.2)) ∧
    (∀ h ∈ Γ, realizes ρ (r h.1) h.2)
  have named : Named G := by
    intro k x
    by_cases hx : (k,x) ∈ xs
    · obtain ⟨f,hf,q⟩ := readTuple xs _ hx
      refine ⟨_,hf.comp Pair.fstT_pr.to_comp,?_⟩
      rintro _ _ ⟨ρ,names,r,rfl,rfl,hn,_⟩
      simp only [trim,hx,ite_true,(Pair.projections _ _).1,q]
      exact hn _ hx
    obtain ⟨i,hi⟩ := defaultName k
    refine ⟨_,Computable.const i,?_⟩
    rintro _ _ ⟨ρ,names,r,rfl,rfl,_,_⟩
    simpa only [trim,hx,ite_false] using hi
  have agree (ρ : Env) (A : Form) (s : ∀ p ∈ A.fv, p ∈ xs) (v) :
      realizes (trim ρ) v A ↔ realizes ρ v A :=
    realizes_congr A _ _ (fun j y m => ite_eq_left (s (j,y) m)) v
  have inputs : Inputs G Δ := by
    intro h m
    rcases hΔ h m with ha | ⟨i,hi⟩
    · obtain ⟨a,q⟩ := validatesAxioms _ ha
      exact total (Computable.const a) (fun _ ρ _ => q ρ)
    obtain ⟨f,hf,q⟩ := readTuple (Γ.map Prod.fst) i (List.mem_map.mpr ⟨_,hi,rfl⟩)
    apply total (hf.comp Pair.sndT_pr.to_comp)
    rintro _ _ ⟨ρ,names,r,rfl,rfl,_,hr⟩
    apply (agree ρ _ (hg (i,h.2) hi) _).mpr
    rw [(Pair.projections _ _).2,q]
    exact hr _ hi
  obtain ⟨e,he⟩ := compile d named inputs
  refine ⟨e,fun ρ names r hn hr => ?_⟩
  obtain ⟨v,hv,q⟩ := he _ _ ⟨ρ,names,r,rfl,rfl,hn,hr⟩
  exact ⟨v,hv,(agree ρ C hc v).mp q⟩

end PC2D1.FND04.BinaryLanguage
