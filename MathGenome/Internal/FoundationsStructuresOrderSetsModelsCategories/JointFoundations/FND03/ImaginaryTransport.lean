import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImaginaryTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImaginaryCodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ambient

open FirstOrder Cardinal Filter Set
namespace JointFoundations.FND03.Imaginary
open Sorted
universe u v w z i k t
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N] {V : Type i} {τ : V → Kind L}
  {s : Kind L} {α : Type t} {Γ : List (Kind L)} {κ : Cardinal.{k}}
set_option linter.unusedSectionVars false
lemma onto (s : Kind L) : Function.Surjective (pack (M := M) s) := by
  cases s with
  | real => exact fun x => ⟨fun _ => x,rfl⟩
  | classes p => exact code_surjective p

theorem representatives (τ : V → Kind L) : Function.Surjective (assemble (M := M) τ) := by
  intro a
  choose x hx using fun j => onto (M := M) (τ j) (a j)
  exact ⟨fun j => x j.1 j.2,funext hx⟩

abbrev Block (α : Type t) (s : Kind L) := Fin (width s) → L.Term α
abbrev real0 : Fin 1 := 0

def op : ∀ {n a s}, Func L n a s → ((j : Fin n) → Block α (a j)) → Block α s
  | _, _, _, .original f, x => fun _ => .func f (fun j => x j real0)
  | _, _, _, .projection _, x => fun j => x j real0

def terms (r : Slots τ → α) : ∀ {s}, Term (signature L) τ s → Block α s
  | _, .var j => fun l => .var (r ⟨j,l⟩)
  | _, .app f x => op f (fun j => terms r (x j))

def val (v : α → M) (x : Block α s) := pack s (fun j => (x j).realize v)

lemma evalTerms (v : α → M) (r : Slots τ → α) (a : Assignment (expansion L M) τ)
    (h : ∀ j, pack (τ j) (fun l => v (r ⟨j,l⟩)) = a j)
    {s : (signature L).S} (x : Term (signature L) τ s) :
    val v (terms r x) = eval (expansion L M) a x := by
  induction x with
  | var j => exact h j
  | @app n b s f x ih =>
    erw [eval, terms, ← funext ih]
    change Func L n b s at f
    cases f <;> rfl

def test (p : Template L) (x : Fin p.objects → L.Term α) (b : Fin p.params → L.Term α) :
    L.Formula α := p.formula.subst (Sum.elim x b)

lemma test_ok (p : Template L) (x : Fin p.objects → L.Term α) (b : Fin p.params → L.Term α)
    (v : α → M) : (test p x b).Realize v ↔ p.formula.Realize
    (Sum.elim (fun j => (x j).realize v) (fun j => (b j).realize v)) := by
  unfold test Language.Formula.Realize
  rw [Language.BoundedFormula.realize_subst]
  apply iff_of_eq
  congr 1
  funext j
  cases j <;> rfl

noncomputable def same : (s : Kind L) → Block α s → Block α s → L.Formula α
  | .real, x, y => (x real0).equal (y real0)
  | .classes p, x, y =>
    let t := fun b : Block α (.classes p) => test p (fun j => .var (Sum.inr j))
      (fun j => (b j).relabel Sum.inl)
    ((t x).iff (t y)).iAlls (Fin p.objects)

lemma same_ok (v : α → M) (s : Kind L) (x y : Block α s) :
    (same s x y).Realize v ↔ val v x = val v y := by
  cases s with
  | real => exact Language.Formula.realize_equal
  | classes p =>
    simp only [same, Language.Formula.realize_iAlls, Language.Formula.realize_iff, test_ok,
      Language.Term.realize_relabel, Sum.elim_comp_inl, val, pack]
    exact (code_eq p _ _).symm

def atom : ∀ {n a}, Rel L n a → ((j : Fin n) → Block α (a j)) → L.Formula α
  | _, _, .original R, x => R.formula (fun j => x j real0)
  | _, _, .incidence p, x => test p (fun j => x j.succ real0) (x 0)

lemma atom_ok (v : α → M) {n a} (R : Rel L n a) (x : (j : Fin n) → Block α (a j)) :
    (atom R x).Realize v ↔ (expansion L M).rel R (fun j => val v (x j)) := by
  cases R with
  | original R => exact Language.Formula.realize_rel
  | incidence p => exact test_ok p _ _ v

abbrev C (τ : V → Kind L) (Γ : List (Kind L)) := context (L := signature L) τ Γ

def more (r : Slots (C τ Γ) → α) (s : Kind L) :
    Slots (C τ (s :: Γ)) → α ⊕ Fin (width s)
  | ⟨.inl j,l⟩ => .inl (r ⟨.inl j,l⟩)
  | ⟨.inr j,l⟩ => Fin.cases (motive := fun i => Fin (width ((s :: Γ).get i)) → _)
      (fun k => .inr k) (fun i k => .inl (r ⟨.inr i,k⟩)) j l

noncomputable def tr : ∀ {Γ : List (signature L).S}, BFormula (signature L) τ Γ →
    ∀ {α : Type t}, (Slots (C τ Γ) → α) → L.Formula α
  | _, .bot, _, _ => ⊥
  | _, .eq x y, _, r => same _ (terms r x) (terms r y)
  | _, .rel R x, _, r => atom R (fun j => terms r (x j))
  | _, .imp p q, _, r => (tr p r).imp (tr q r)
  | _, .ex s p, _, r => (tr p (more r s)).iExs (Fin (width s))

lemma tr_ok (a : Assignment (expansion L M) τ) {Γ : List (signature L).S}
    (p : BFormula (signature L) τ Γ) (b : Bound (expansion L M) Γ)
    (r : Slots (C τ Γ) → α) (v : α → M)
    (h : ∀ j, pack (C τ Γ j) (fun l => v (r ⟨j,l⟩)) = env (expansion L M) a b j) :
    (tr p r).Realize v ↔ Satisfies (expansion L M) a p b := by
  induction p generalizing α with
  | bot => exact Language.Formula.realize_bot
  | eq x y =>
    erw [tr, same_ok, evalTerms v r _ h, evalTerms v r _ h, Satisfies]
    rfl
  | rel R x =>
    erw [tr, atom_ok, Satisfies]
    exact iff_of_eq (congrArg _ (funext fun j => evalTerms v r _ h (x j)))
  | imp p q ih ik =>
    erw [tr, Language.Formula.realize_imp, ih b r v h, ik b r v h, Satisfies]
  | @ex Γ s p ih =>
    erw [tr, Language.Formula.realize_iExs, Satisfies]
    have aux (x : Fin (width s) → M) := ih (cons _ (s := s) (pack s x) b)
      (more r s) (Sum.elim v x) (by
        rintro (j|j)
        · exact h (.inl j)
        · cases j using Fin.cases with
          | zero => rfl
          | succ j => exact h (.inr j))
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨_,(aux x).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := onto (M := M) s y
      exact ⟨x,(aux x).mpr hy⟩

noncomputable def pull (p : Formula (signature L) τ) : L.Formula (Slots τ) :=
  tr p (fun | ⟨.inl j,l⟩ => ⟨j,l⟩ | ⟨.inr j,_⟩ => Fin.elim0 j)

lemma pull_ok (p : Formula (signature L) τ) (x : Slots τ → M) :
    (pull p).Realize x ↔ Holds (expansion L M) p (assemble τ x) := by
  unfold pull Holds
  apply tr_ok
  rintro (j|j)
  · rfl
  · exact Fin.elim0 j

theorem pullback (p : Formula (signature L) τ) : ∃ q : L.Formula (Slots τ),
    ∀ {M : Type w} [L.Structure M] [Nonempty M] (x : Slots τ → M),
      q.Realize x ↔ Holds (expansion L M) p (assemble τ x) :=
  ⟨pull p,fun x => pull_ok p x⟩

lemma pack_map (e : M ↪ₑ[L] N) (s : Kind L) (x y : Fin (width s) → M)
    (h : pack s x = pack s y) : pack s (e ∘ x) = pack s (e ∘ y) := by
  let a : Block M s := fun j => .var (x j)
  let b : Block M s := fun j => .var (y j)
  exact (same_ok (⇑e) s a b).mp ((e.map_formula (same s a b) id).mpr
    ((same_ok id s a b).mpr h))

theorem induced (e : M ↪ₑ[L] N) :
    ∃ f : Sorted.Map (expansion L M) (expansion L N), Elementary f ∧
      ∀ s (x : Fin (width s) → M), f s (pack s x) = pack s (e ∘ x) := by
  choose r hr using fun (s : Kind L) y => onto (M := M) s y
  let f : Sorted.Map (expansion L M) (expansion L N) := fun s y => pack s (e ∘ r s y)
  have hf (s : Kind L) (x : Fin (width s) → M) : f s (pack s x) = pack s (e ∘ x) :=
    pack_map e s _ _ (hr s _)
  refine ⟨f,?_,hf⟩
  have aux {V : Type (max u v w)} {τ : V → Kind L} (a : Assignment (expansion L M) τ) :
      Agree (N := expansion L N) (τ := τ) a (fun j => f _ (a j)) := by
    obtain ⟨x,rfl⟩ := representatives τ a
    have E : (fun j => f _ (assemble τ x j)) = assemble τ (e ∘ x) := funext fun j => hf _ _
    rw [E]
    intro p
    exact (pull_ok p x).symm.trans ((e.map_formula _ x).symm.trans (pull_ok p _))
  exact aux (τ := fun a : Point L M => a.1) (Sorted.names _)

lemma smallSlots (hk : ℵ₀ ≤ κ) (hv : HasCardinalLT V κ) (τ : V → Kind L) :
    HasCardinalLT (Slots τ) κ := by
  rcases hk.eq_or_lt with h|h
  · subst κ
    have : Finite V := (hasCardinalLT_aleph0_iff V).mp hv
    exact hasCardinalLT_of_finite _ _ le_rfl
  · have hn : HasCardinalLT ℕ κ := by simpa [HasCardinalLT] using h
    apply (hasCardinalLT_prod hk hv hn).of_injective (fun j => (j.1,j.2.val))
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨rfl,e⟩ := Prod.mk.inj e
    exact congrArg (Sigma.mk a) (Fin.ext e)

open Language in
lemma limits (hs : IsSaturated L M κ) {I : Type z} (U : Ultrafilter I)
    (x : α → I → M) (ha : HasCardinalLT α κ) :
    ∃ y : α → M, (∀ j m, x j = (fun _ => m) → y j = m) ∧
      ∀ p : L.Formula α, p.Realize y ↔ ∀ᶠ i in U.toFilter, p.Realize (fun j => x j i) := by
  let D := fun _ : I => M
  let Y := U.toFilter.Product D
  let : L.Structure Y := Ultraproduct.«structure» (L := L) (u := U) (M := D)
  let c : M → Y := fun m => classOf U.toFilter (D := D) (fun _ => m)
  let d : α → Y := fun j => classOf U.toFilter (D := D) (x j)
  let i := Classical.choice (Eventually.of_forall (f := U.toFilter) (fun _ => trivial)).exists.nonempty
  let r := fun j => (c (x j i),x j i)
  have g : BF.Good L (range r) := by
    intro n a b h p
    have E : a = fun j => c (b j) := by
      funext j
      obtain ⟨l,hl⟩ := h j
      exact (congrArg Prod.fst hl).symm.trans (congrArg c (congrArg Prod.snd hl))
    rw [E]
    exact (Ultraproduct.realize_formula_cast (u := U) (M := D) p (fun j _ => b j)).trans
      ⟨fun h => h.exists.choose_spec, fun h => Eventually.of_forall fun _ => h⟩
  obtain ⟨S,H,sub,_,cov⟩ := JointFoundations.FND03.Ambient.extendLeft g hs
    (BF.Below.rng ha r) (range d) (BF.Below.rng ha d)
  choose y hy using fun j => cov (d j) (mem_range_self j)
  refine ⟨y,?_,fun p => (H.all d y hy p).symm.trans
    (Ultraproduct.realize_formula_cast (u := U) (M := D) p x)⟩
  intro j m hm
  have h : (c m,m) ∈ S := sub ⟨j,by simp [r,hm]⟩
  exact (H.eq (hy j) h).mp (by simp [d,hm,c])

theorem saturated (hs : IsSaturated L M κ) : Saturated (expansion L M) κ := by
  intro A ha s p hp
  obtain ⟨b,hb⟩ := finiteWitness hp.1
  let σ : A → Kind L := fun a => a.val.1
  let ρ := extend σ s
  obtain ⟨r,hr⟩ := representatives σ (M := M) (fun a => a.val.2)
  choose t ht using fun q => onto (M := M) s (b q)
  let x : Slots ρ → Finset p → M
    | ⟨none,l⟩ => fun q => t q l
    | ⟨some a,l⟩ => fun _ => r ⟨a,l⟩
  obtain ⟨y,fix,hy⟩ := limits hs (Ultrafilter.of atTop) x
    (smallSlots hs.1 ((hasCardinalLT_option_iff _ _ hs.1).mpr ha) ρ)
  refine ⟨assemble ρ y none,fun φ hφ => ?_⟩
  have E : assemble ρ y = push (expansion L M) (τ := σ) (fun a => a.val.2)
      (s := s) (assemble ρ y none) := by
    funext j
    cases j with
    | none => rfl
    | some a => exact (congrArg (pack (M := M) (σ a)) (funext fun l =>
        fix ⟨some a,l⟩ (r ⟨a,l⟩) rfl)).trans (congrFun hr a)
  apply (show Holds _ φ (assemble ρ y) → _ from fun h => E ▸ h)
  apply (pull_ok (τ := ρ) φ y).mp
  apply (hy _).mpr
  filter_upwards [hb φ hφ] with q hq
  apply (pull_ok (τ := ρ) φ _).mpr
  have D : assemble ρ (fun j => x j q) = push (expansion L M) (τ := σ)
      (fun a => a.val.2) (s := s) (b q) := by
    funext j
    cases j with
    | none => exact ht q
    | some a => exact congrFun hr a
  rw [D]
  exact hq

abbrev RT (τ : V → Kind L) (Γ : List (Kind L)) :=
  Sorted.Term (signature L) (C τ Γ) Kind.real

def rt (r : α → RT τ Γ) : L.Term α → RT τ Γ
  | .var j => r j
  | .func f x => .app (Func.original f) (fun j => rt r (x j))

lemma rt_ok (a : Assignment (expansion L M) (C τ Γ)) (r : α → RT τ Γ)
    (v : α → M) (h : ∀ j, eval (expansion L M) a (r j) = v j) (x : L.Term α) :
    eval (expansion L M) a (rt r x) = x.realize v := by
  induction x with
  | var j => exact h j
  | func f x ih =>
    erw [rt,eval,funext ih]
    rfl

def up : Ren (L := signature L) (C τ Γ) (C τ (.real :: Γ)) :=
  ⟨shift V _, shift_sort (L := signature L) (τ := τ) (Γ := Γ) .real⟩

def nextR {n : ℕ} (r : α ⊕ Fin n → RT τ Γ) : α ⊕ Fin (n+1) → RT τ (.real :: Γ) :=
  Sum.elim (fun j => up.term (r (.inl j)))
    (Fin.snoc (fun j => up.term (r (.inr j))) (Term.var (τ := C τ (Kind.real :: Γ)) (Sum.inr 0)))

def rf : ∀ {n}, L.BoundedFormula α n → ∀ {Γ}, (α ⊕ Fin n → RT τ Γ) →
    BFormula (signature L) τ Γ
  | _, .falsum, _, _ => .bot
  | _, .equal x y, _, r => .eq (rt r x) (rt r y)
  | _, .rel R x, _, r => .rel (Rel.original R) (fun j => rt r (x j))
  | _, .imp p q, _, r => .imp (rf p r) (rf q r)
  | _, .all p, _, r => .all Kind.real (rf p (nextR r))

lemma rf_ok (a : Assignment (expansion L M) τ) (v : α → M) {n}
    (p : L.BoundedFormula α n) (w : Fin n → M) (b : Bound (expansion L M) Γ)
    (r : α ⊕ Fin n → RT τ Γ)
    (h : ∀ j, eval (expansion L M) (env _ a b) (r j) = Sum.elim v w j) :
    Satisfies (expansion L M) a (rf p r) b ↔ p.Realize v w := by
  induction p generalizing Γ with
  | falsum => rfl
  | equal x y =>
    erw [rf,Satisfies,rt_ok _ r _ h,rt_ok _ r _ h]
    rfl
  | rel R x =>
    erw [rf,Satisfies,funext (fun j => rt_ok _ r _ h (x j))]
    rfl
  | imp p q ih ik => exact imp_congr (ih w b r h) (ik w b r h)
  | @all n p ih =>
    have aux (m : M) := ih (Fin.snoc w m) (cons (expansion L M) (s := Kind.real (L := L)) m b) (nextR r) (by
      have E (j) := (Ren.eval (r := up) (a := env _ a b)
        (b := env _ a (cons (expansion L M) (s := Kind.real (L := L)) m b)) (shift_env a b (s := Kind.real) m)
        (r j)).trans (h j)
      rintro (j|j)
      · exact E (.inl j)
      · cases j using Fin.lastCases with
        | last => simp only [nextR,Sum.elim_inr,Fin.snoc_last]; erw [Fin.snoc_last]; rfl
        | cast j =>
          simp only [nextR,Sum.elim_inr,Fin.snoc_castSucc]
          erw [Fin.snoc_castSucc]
          exact E (.inr j))
    change (¬ ∃ m : M, ¬ Satisfies _ a (rf p (nextR r)) (cons (expansion L M) (s := Kind.real (L := L)) m b)) ↔
      ∀ m : M, p.Realize v (Fin.snoc w m)
    simp only [not_exists,not_not]
    exact forall_congr' aux

abbrev plus (τ : V → Kind L) (I : Type t) : V ⊕ I → Kind L := Sum.elim τ (fun _ => .real)

def joinR (a : Assignment (expansion L M) τ) (x : α → M) :
    Assignment (expansion L M) (plus τ α)
  | .inl j => a j
  | .inr i => x i

variable {a b : Assignment (expansion L M) τ}

lemma reind {W : Type t} {σ : W → Kind L} {c d : Assignment (expansion L M) σ}
    (h : Agree a b) (r : Ren (L := signature L) σ τ) (hc : r.OK c a) (hd : r.OK d b) :
    Agree c d := fun p => (reindex_holds r p c a hc).symm.trans
      ((h _).trans (reindex_holds r p d b hd))

lemma support (p : Formula (signature L) τ) :
    ∃ F : Finset V, ∀ c : Assignment (expansion L M) τ, ∀ d : Assignment (expansion L M) τ,
      (∀ j ∈ F, c j = d j) → (Holds _ p c ↔ Holds _ p d) := by
  classical
  obtain ⟨H,_,_,h⟩ := encode.{max u v,max u v,w,i} (expansion L M)
  let q := translate p
  refine ⟨q.freeVarFinset,fun c d e => (h V τ p c).symm.trans (Iff.trans ?_ (h V τ p d))⟩
  let v := fun j => tag (expansion L M) (τ j) (c j)
  let u := fun j => tag (expansion L M) (τ j) (d j)
  exact (Language.BoundedFormula.realize_restrictFreeVar (φ := q) (f := Subtype.val)
    (v := v) v (fun _ => rfl)).symm.trans
    (Language.BoundedFormula.realize_restrictFreeVar u (fun j => congrArg (tag (expansion L M) (τ j)) (e j j.property)))

def compatible (a b : Assignment (expansion L M) τ) (R : Set (M × M)) :=
  Agree (joinR a (fun j : R => j.val.1)) (joinR b (fun j : R => j.val.2))

lemma unionCompat (D : Set (Set (M × M))) (hc : IsChain (· ⊆ ·) D)
    (h : ∀ R ∈ D, compatible a b R) (hn : D.Nonempty) : compatible a b (⋃₀ D) := by
  classical
  let R := ⋃₀ D
  let A := joinR a (fun j : R => j.val.1)
  let B := joinR b (fun j : R => j.val.2)
  intro p
  obtain ⟨F,hF⟩ := support (M := M) p
  have : Nonempty D := hn.to_subtype
  have ex (j : V ⊕ R) : ∃ S : D, ∀ r, j = Sum.inr r → r.val ∈ S.val := by
    cases j with
    | inl => exact ⟨Classical.arbitrary _,by simp⟩
    | inr r =>
      obtain ⟨S,hS,hr⟩ := mem_sUnion.mp r.property
      exact ⟨⟨S,hS⟩,by simpa using hr⟩
  choose g hg using ex
  by_cases he : Nonempty R
  · let z := Classical.choice he
    obtain ⟨S,hS⟩ := hc.directedOn.directed_val.finite_le
      (fun j : Option F => j.elim (g (.inr z)) (fun i => g i))
    have hz : z.val ∈ S.val := hS none (hg _ z rfl)
    let f : R → S.val := fun r => if h : r.val ∈ S.val then ⟨_,h⟩ else ⟨_,hz⟩
    let r : Ren (L := signature L) (plus τ R) (plus τ S.val) :=
      ⟨Sum.map id f, by rintro (j|j) <;> rfl⟩
    let X := joinR a (fun j : R => (f j).val.1)
    let Y := joinR b (fun j : R => (f j).val.2)
    have hx : Agree X Y := reind (h S S.property) r (by rintro (j|j) <;> rfl)
      (by rintro (j|j) <;> rfl)
    have hf (j : R) (hj : Sum.inr j ∈ F) : (f j).val = j.val := by
      have t : j.val ∈ S.val := hS (some ⟨_,hj⟩) (hg _ j rfl)
      simp [f,t]
    refine (hF A X ?_).trans ((hx p).trans (hF Y B ?_))
    · rintro (j|j) hj
      · rfl
      · exact congrArg Prod.fst (hf j hj).symm
    · rintro (j|j) hj
      · rfl
      · exact congrArg Prod.snd (hf j hj)
  · obtain ⟨S,hS⟩ := hn
    have E : S = R := Set.Subset.antisymm (subset_sUnion_of_mem hS)
      (fun x hx => (he ⟨x,hx⟩).elim)
    exact (show compatible a b R from E ▸ h S hS) p

lemma compatible.good {R : Set (M × M)} (h : compatible a b R) : BF.Good L R := by
  intro n x y hxy p
  let z : Fin n → R := fun j => ⟨_,hxy j⟩
  let r : Fin n ⊕ Fin 0 → RT (plus τ R) [] :=
    Sum.elim (fun j => Term.var (τ := C (plus τ R) []) (.inl (.inr (z j)))) Fin.elim0
  have e (c : Assignment (expansion L M) τ) (g : R → M) (t : Fin n → M)
      (he : ∀ j, g (z j) = t j) :
      Holds _ (rf p r) (joinR c g) ↔ p.Realize t := by
    apply rf_ok
    rintro (j|j)
    · exact he j
    · exact Fin.elim0 j
  exact (e a (fun j => j.val.1) x (fun _ => rfl)).symm.trans
    ((h _).trans (e b (fun j => j.val.2) y (fun _ => rfl)))

lemma addPair (hs : IsSaturated L M κ) (hv : HasCardinalLT V κ)
    {R : Set (M × M)} (h : compatible a b R) (hr : HasCardinalLT R κ) (x : M) :
    ∃ y : M, compatible a b (insert (x,y) R) := by
  classical
  obtain ⟨y,hy⟩ := forth κ hs.1 (saturated hs)
    ((hasCardinalLT_sum_iff _ _ _ hs.1).mpr ⟨hv,hr⟩) _ _ h (Kind.real (L := L)) x
  let S := insert (x,(y : M)) R
  let f : V ⊕ S → Option (V ⊕ R) := Sum.elim (fun j => some (.inl j))
    (fun j => if hj : j.val ∈ R then some (.inr ⟨_,hj⟩) else none)
  let r : Ren (L := signature L) (plus τ S) (extend (plus τ R) Kind.real) :=
    ⟨f, by
      rintro (j|j)
      · rfl
      · simp only [f,Sum.elim_inr]; split <;> rfl⟩
  refine ⟨y,reind hy r ?_ ?_⟩
  all_goals
    rintro (j|j)
    · rfl
    · obtain ⟨j,hj⟩ := j
      by_cases e : j ∈ R
      · have E : r.idx (.inr ⟨j,hj⟩) = some (.inr ⟨j,e⟩) := by simp [r,f,e]
        erw [E]; rfl
      · obtain rfl := (mem_insert_iff.mp hj).resolve_right e
        have E : r.idx (.inr ⟨(x,y),hj⟩) = none := by simp [r,f,e]
        erw [E]; rfl

lemma liftPairs (hs : IsSaturated L M κ) (hv : HasCardinalLT V κ)
    (h : Agree a b) (A : Set M) (ha : HasCardinalLT A κ) :
    ∃ f : A → M, IsPartialElementary L A f ∧
      Agree (joinR a (fun j : A => j.val)) (joinR b f) := by
  let D : Set (Set (M × M)) := {R | compatible a b R ∧ ∀ p ∈ R, p.1 ∈ A}
  have init : ∅ ∈ D := by
    let r : Ren (L := signature L) (plus τ ↥(∅ : Set (M × M))) τ :=
      ⟨Sum.elim id (fun j => j.property.elim),by rintro (j|j); rfl; exact j.property.elim⟩
    exact ⟨reind h r (by rintro (j|j); rfl; exact j.property.elim)
      (by rintro (j|j); rfl; exact j.property.elim),by simp⟩
  have upper (c : Set (Set (M × M))) (hc : c ⊆ D) (ch : IsChain (· ⊆ ·) c) (ne : c.Nonempty) :
      ∃ S ∈ D, ∀ R ∈ c, R ⊆ S := by
    refine ⟨⋃₀ c,⟨unionCompat c ch (fun _ r => (hc r).1) ne,?_⟩,
      fun _ r => subset_sUnion_of_mem r⟩
    intro p hp
    obtain ⟨R,hr,e⟩ := mem_sUnion.mp hp
    exact (hc hr).2 p e
  obtain ⟨R,_,⟨hr,maxi⟩⟩ := zorn_subset_nonempty D upper ∅ init
  obtain ⟨g,sub⟩ := hr
  have H := compatible.good g
  have small : HasCardinalLT R κ := by
    apply ha.of_injective (fun j => ⟨j.val.1,sub _ j.property⟩)
    intro j l e
    have E : j.val.1 = l.val.1 := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext E ((H.eq j.property l.property).mp E))
  have cov (j : A) : ∃ y, (j.val,y) ∈ R := by
    obtain ⟨y,hy⟩ := addPair hs hv g small j.val
    have m : insert (j.val,y) R ∈ D := by
      refine ⟨hy,fun p hp => ?_⟩
      rcases mem_insert_iff.mp hp with rfl|hp
      · exact j.property
      · exact sub p hp
    exact ⟨y,maxi m (subset_insert _ _) (mem_insert _ _)⟩
  choose f hf using cov
  let r : Ren (L := signature L) (plus τ A) (plus τ R) :=
    ⟨Sum.map id (fun j => ⟨_,hf j⟩),by rintro (j|j) <;> rfl⟩
  exact ⟨f,fun _ x => H _ _ (fun j => hf (x j)),reind g r
    (by rintro (j|j) <;> rfl) (by rintro (j|j) <;> rfl)⟩

def packTerm (s : Kind L) (x : Fin (width s) → RT τ []) : Term (signature L) (C τ []) s :=
  match s with
  | .real => x real0
  | .classes p => .app (Func.projection p) x

lemma prescribed {x y : α → M} (h : Agree (joinR a x) (joinR b y)) (j : V)
    (l : Fin (width (τ j)) → α) (e : pack (τ j) (x ∘ l) = a j) :
    pack (τ j) (y ∘ l) = b j := by
  let r : α → RT (plus τ α) [] := fun i =>
    Term.var (τ := C (plus τ α) []) (.inl (.inr i))
  have E (c : Assignment (expansion L M) τ) (z : α → M) (s : Kind L)
      (k : Fin (width s) → α) :
      eval (expansion L M) (env (Γ := []) _ (joinR c z) (fun i : Fin 0 => Fin.elim0 i))
        (packTerm s (r ∘ k)) = pack s (z ∘ k) := by
    cases s <;> rfl
  let p : Formula (signature L) (plus τ α) :=
    .eq (packTerm (τ j) (r ∘ l)) (Term.var (τ := C (plus τ α) []) (.inl (.inl j)))
  exact (E b y _ l).symm.trans ((h p).mp ((E a x _ l).trans e))

theorem homogeneous (hs : IsSaturated L M κ) (hh : IsStronglyHomogeneous L M κ)
    {V : Type i} {τ : V → Kind L} (hv : HasCardinalLT V κ)
    (a b : Assignment (expansion L M) τ) (h : Agree a b) :
    ∃ (e : M ≃[L] M) (f : Sorted.Map (expansion L M) (expansion L M)),
      Elementary f ∧ (∀ s, Function.Bijective (f s)) ∧
      (∀ s (x : Fin (width s) → M), f s (pack s x) = pack s (e ∘ x)) ∧
      ∀ j, f (τ j) (a j) = b j := by
  obtain ⟨x,rfl⟩ := representatives τ a
  have ha : HasCardinalLT (range x) κ := BF.Below.rng (smallSlots hs.1 hv τ) x
  obtain ⟨g,hg,hag⟩ := liftPairs hs hv h (range x) ha
  obtain ⟨e,he⟩ := hh _ g hg ha
  obtain ⟨f,hf,hp⟩ := induced e.toElementaryEmbedding
  refine ⟨e,f,hf,fun s => ⟨hf.injective s,?_⟩,hp,?_⟩
  · intro c
    obtain ⟨y,rfl⟩ := onto (M := M) s c
    refine ⟨pack s (e.symm ∘ y),(hp s _).trans (congrArg (pack (M := M) s) ?_)⟩
    exact funext fun i => e.apply_symm_apply (y i)
  · intro j
    let l : Fin (width (τ j)) → range x := fun i => rangeFactorization x ⟨j,i⟩
    have t := prescribed hag j l rfl
    exact (hp _ (fun i => x ⟨j,i⟩)).trans
      ((congrArg (pack (M := M) (τ j)) (funext fun i => he (l i))).trans t)

end JointFoundations.FND03.Imaginary
