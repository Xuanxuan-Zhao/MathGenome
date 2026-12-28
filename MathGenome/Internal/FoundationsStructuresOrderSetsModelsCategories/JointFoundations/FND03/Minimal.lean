import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Minimal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Pair
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Acl
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Data.Set.Card

open FirstOrder FirstOrder.Language Filter
universe u v w z
namespace JointFoundations.FND03
variable {L : Language.{u,v}}

noncomputable section
open Ultrafilter
private abbrev U := hyperfilter ℕ
private abbrev ProdM (M : ℕ → Type w) := U.toFilter.Product M
private def pack {M : ℕ → Type w} {α : Type*} (a : ∀ i, α → M i) : α → ProdM M :=
  fun j => ↑(fun i => a i j)

private theorem unpack {M : ℕ → Type w} {α : Type*} (a : α → ProdM M) :
    ∃ x : ∀ i, α → M i, pack x = a :=
  ⟨fun i j => (Quotient.out (a j)) i, funext fun _ => Quotient.out_eq _⟩

private theorem pack_eq {M : ℕ → Type w} {α : Type*} [Finite α] (a b : ∀ i, α → M i) :
    pack a = pack b ↔ ∀ᶠ i in U, a i = b i := by
  simp only [funext_iff, pack, eventually_all]
  exact forall_congr' fun _ => Quotient.eq''

variable {M N : ℕ → Type w} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
  [∀ i, L.Structure (N i)] [∀ i, Nonempty (N i)] {n m : ℕ}

private theorem los {α : Type*} (φ : L.Formula α) (a : ∀ i, α → M i) :
    φ.Realize (pack a) ↔ ∀ᶠ i in U, φ.Realize (a i) :=
  Ultraproduct.realize_formula_cast φ (fun j i => a i j)

private theorem fiberLos (δ : L.Formula (Fin n ⊕ Fin m)) (a : ∀ i, Fin n → M i)
    (b : ∀ i, Fin m → M i) :
    pack a ∈ formulaFiber δ (pack b) ↔ ∀ᶠ i in U, a i ∈ formulaFiber δ (b i) := by
  have h : Sum.elim (pack a) (pack b) = pack (M := M) (fun i => Sum.elim (a i) (b i)) :=
    funext fun j => by cases j <;> rfl
  change δ.Realize _ ↔ _
  rw [h]
  exact los _ _

private def diag (L : Language.{u,v}) (A : Type w) [L.Structure A] [Nonempty A] :
    A ↪ₑ[L] ProdM (fun _ => A) where
  toFun x := ↑(fun _ : ℕ => x)
  map_formula' _ φ x := (los (M := fun _ => A) φ (fun _ => x)).trans eventually_const

private def prodMap (e : ∀ i, M i ↪ₑ[L] N i) (x : ProdM M) : ProdM N :=
  ↑(fun i => e i (Quotient.out x i))

omit [∀ i, Nonempty (M i)] [∀ i, Nonempty (N i)] in
private theorem prod_pack (e : ∀ i, M i ↪ₑ[L] N i) {α : Type*} (a : ∀ i, α → M i) :
    prodMap e ∘ pack a = pack (M := N) (fun i => e i ∘ a i) := by
  funext j
  have h : ∀ᶠ i in U, Quotient.out (pack a j) i = a i j :=
    Quotient.eq''.mp (Quotient.out_eq (pack a j))
  exact Quotient.sound' (h.mono fun i hi => congrArg (e i) hi)

private def prodEmb (e : ∀ i, M i ↪ₑ[L] N i) : ProdM M ↪ₑ[L] ProdM N where
  toFun := prodMap e
  map_formula' _ φ x := by
    obtain ⟨a, rfl⟩ := unpack x
    rw [prod_pack, los, los]
    simp only [ElementaryEmbedding.map_formula]

private theorem diag_finite (A : Type w) [L.Structure A] [Nonempty A]
    (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → A) (h : (formulaFiber δ b).Finite)
    (x : Fin n → ProdM (fun _ => A)) (hx : x ∈ formulaFiber δ (diag L A ∘ b)) :
    ∃ a ∈ formulaFiber δ b, diag L A ∘ a = x := by
  obtain ⟨y,rfl⟩ := unpack x
  have hy := (fiberLos (M := fun _ => A) δ y (fun _ => b)).mp hx
  obtain ⟨a,ha,he⟩ := (eventually_exists_mem_iff (f := U)
    (P := fun a i => a = y i) h).mp (hy.mono fun i hi => ⟨_, hi, rfl⟩)
  exact ⟨a,ha,(pack_eq (M := fun _ => A) (fun _ => a) y).mpr he⟩

private theorem diag_proper (L : Language.{u,v}) (A : Type w) [L.Structure A] [Infinite A] :
    ∃ y, ∀ x, diag L A x ≠ y := by
  let g := Infinite.natEmbedding A
  refine ⟨↑(fun i => g i), fun x h => ?_⟩
  have he : ∀ᶠ i in U, x = g i := Quotient.eq''.mp h
  obtain ⟨i,hi⟩ := he.exists
  obtain ⟨j,hj,lt⟩ := (he.and ((eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact lt.ne (g.injective (hi.symm.trans hj))

private theorem largeProduct (δ : L.Formula (Fin n ⊕ Fin m)) (b : ∀ i, Fin m → M i)
    (h : ∀ i, i < (formulaFiber δ (b i)).ncard) :
    (formulaFiber δ (pack b)).Infinite := by
  classical
  intro hf
  let S := formulaFiber δ (pack b)
  let := hf.fintype
  choose y hy using fun x : S => unpack x.val
  have outside (i : ℕ) (hi : Nat.card S ≤ i) :
      ∃ a ∈ formulaFiber δ (b i), a ∉ Set.range (fun x : S => y x i) := by
    by_contra! hh
    exact (h i).not_ge ((Set.ncard_le_ncard (show formulaFiber δ (b i) ⊆
      Set.range (fun x : S => y x i) from hh)).trans (by rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans ((Set.ncard_le_card _).trans hi)))
  let : ∀ i, Inhabited (M i) := fun _ => Classical.inhabited_of_nonempty'
  let a (i : ℕ) := if hi : Nat.card S ≤ i then (outside i hi).choose else default
  have ha : ∀ᶠ i in U, a i ∈ formulaFiber δ (b i) ∧
      a i ∉ Set.range (fun x : S => y x i) := by
    filter_upwards [(eventually_ge_atTop (Nat.card S)).filter_mono Nat.hyperfilter_le_atTop] with i hi
    simpa only [a, dite_eq_left hi] using (outside i hi).choose_spec
  let x : S := ⟨pack a, (fiberLos δ a b).mpr (ha.mono fun _ h' => h'.1)⟩
  obtain ⟨i,hi,he⟩ := (ha.and ((pack_eq (y x) a).mp (hy x))).exists
  exact hi.2 ⟨x,he⟩

private theorem productPair (δ : L.Formula (Fin n ⊕ Fin m)) (b : ∀ i, Fin m → M i)
    (h : ∀ i, i < (formulaFiber δ (b i)).ncard)
    (e : ∀ i, M i ↪ₑ[L] N i) (hp : ∀ i, ∃ y, ∀ x, e i x ≠ y)
    (hc : ∀ i x, x ∈ formulaFiber δ (e i ∘ b i) →
      ∃ a ∈ formulaFiber δ (b i), e i ∘ a = x) :
    IsVaughtPair (prodEmb e) δ (pack b) := by
  classical
  refine ⟨?_,largeProduct δ b h,?_⟩
  · choose y hy using hp
    intro hs
    obtain ⟨x,hx⟩ := hs (↑y : ProdM N)
    have he : ∀ᶠ i in U, e i (Quotient.out x i) = y i := Quotient.eq''.mp hx
    obtain ⟨i,hi⟩ := he.exists
    exact hy i _ hi
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    change δ.Realize (Sum.elim (prodEmb e ∘ a) (prodEmb e ∘ pack b))
    rw [← Sum.comp_elim, ElementaryEmbedding.map_formula]
    exact ha
  · intro x hx
    obtain ⟨y,rfl⟩ := unpack x
    change pack y ∈ formulaFiber δ (prodMap e ∘ pack b) at hx
    rw [prod_pack, fiberLos] at hx
    let : ∀ i, Inhabited (M i) := fun _ => Classical.inhabited_of_nonempty'
    let a (i : ℕ) := if hi : y i ∈ formulaFiber δ (e i ∘ b i) then
      (hc i _ hi).choose else default
    have ha : ∀ᶠ i in U, a i ∈ formulaFiber δ (b i) ∧ e i ∘ a i = y i := by
      filter_upwards [hx] with i hi
      simpa only [a, dite_eq_left hi] using (hc i _ hi).choose_spec
    refine ⟨pack a,(fiberLos δ a b).mpr (ha.mono fun _ hi => hi.1),?_⟩
    exact (prod_pack e a).trans ((pack_eq _ _).mpr (ha.mono fun _ hi => hi.2))

theorem uniformFiniteFibers :
  ∀ {L : Language.{u,v}} (T : L.Theory),
    (∀ (M N : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      [L.Structure N] [Nonempty N] [N ⊨ T] (e : M ↪ₑ[L] N)
      (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
      ¬ IsVaughtPair e δ b) →
    ∀ (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)), ∃ K : ℕ,
      ∀ (M : Type w) [L.Structure M] [Infinite M] [M ⊨ T] (b : Fin m → M),
        (formulaFiber δ b).Finite → (formulaFiber δ b).ncard ≤ K := by
  classical
  intro L T noPair n m δ
  by_contra! h
  choose M st inf mod b hf hl using h
  let e := fun i => diag L (M i)
  have ht : ProdM M ⊨ T := (Theory.model_iff T).mpr fun φ hφ =>
    (Ultraproduct.sentence_realize φ).mpr (Eventually.of_forall fun i =>
      (Theory.model_iff T).mp (mod i) φ hφ)
  have ht' := ((prodEmb e).theory_model_iff T).mp ht
  exact noPair _ _ (prodEmb e) n m δ (pack b)
    (productPair δ b hl e (fun i => diag_proper L (M i))
      (fun i => diag_finite (M i) δ (b i) (hf i)))

variable {A : Type w} [L.Structure A] {k : ℕ}

private def cut (δ : TupleFormula L (n+1)) (ψ : TupleFormula L (k+1)) :
    TupleFormula L (n+k+1) :=
  δ.relabel (Fin.cons 0 (fun i => (i.castAdd k).succ)) ⊓
  ψ.relabel (Fin.cons 0 (fun i => (i.natAdd n).succ))

private theorem cut_set (δ : TupleFormula L (n+1)) (ψ : TupleFormula L (k+1))
    (c : Fin n → A) (d : Fin k → A) :
    unarySolutions (cut δ ψ) (Fin.append c d) = unarySolutions δ c ∩ unarySolutions ψ d := by
  ext x
  simp only [unarySolutions, Set.mem_ofPred_eq, cut, Formula.realize_inf,
    Formula.realize_relabel, Fin.comp_cons, Fin.cons_zero]
  simp only [Function.comp_def,
    Fin.cons_succ, Fin.append_left, Fin.append_right, Set.mem_inter_iff]
  rfl

private theorem neg_set (ψ : TupleFormula L (k+1)) (d : Fin k → A) :
    unarySolutions ψ.not d = (unarySolutions ψ d)ᶜ := by
  ext x
  exact Formula.realize_not

private def many (δ : TupleFormula L (n+1)) (r : ℕ) : L.Formula (Fin n) :=
  Formula.iExs (Fin r) ((Formula.iInf fun i : Fin r =>
    δ.relabel (Fin.cons (Sum.inr i) Sum.inl)) ⊓
    (Formula.iInf fun i : Fin r => Formula.iInf fun j : Fin r =>
      ((Term.var (Sum.inr i)).equal (Term.var (Sum.inr j))).imp
        (if i = j then ⊤ else ⊥)))

private theorem many_iff (δ : TupleFormula L (n+1)) (r : ℕ) (c : Fin n → A) :
    (many δ r).Realize c ↔ ∃ a : Fin r → A, (∀ i, a i ∈ unarySolutions δ c) ∧
      Function.Injective a := by
  rw [many, Formula.realize_iExs]
  apply exists_congr
  intro a
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
    Fin.comp_cons, Sum.elim_inr, Sum.elim_comp_inl, Formula.realize_imp,
    Formula.realize_equal, Term.realize_var, unarySolutions, Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h i j he
    by_contra hn
    exact Formula.realize_bot.mp (by simpa only [ite_eq_right hn] using h i j he)
  · intro h i j he
    rw [ite_eq_left (h he)]
    exact Formula.realize_top.mpr trivial

private theorem many_of_inf (δ : TupleFormula L (n+1)) (r : ℕ) (c : Fin n → A)
    (h : (unarySolutions δ c).Infinite) : (many δ r).Realize c := by
  let g := h.natEmbedding _
  exact (many_iff _ _ _).mpr ⟨fun i => (g i).val, fun i => (g i).property,
    fun _ _ he => Fin.ext (g.injective (Subtype.ext he))⟩

private def asFiber (δ : TupleFormula L (n+1)) : L.Formula (Fin 1 ⊕ Fin n) :=
  δ.relabel (Fin.cons (Sum.inl 0) Sum.inr)

private theorem fiber_one (δ : TupleFormula L (n+1)) (c : Fin n → A) :
    formulaFiber (asFiber δ) c = (fun x _ => x) '' unarySolutions δ c := by
  ext a
  have ha : (fun _ : Fin 1 => a 0) = a := funext fun i => congrArg a (Subsingleton.elim _ _)
  simp only [formulaFiber, asFiber, Set.mem_ofPred_eq, Formula.realize_relabel,
    Fin.comp_cons, Sum.elim_inl, Sum.elim_comp_inr, Set.mem_image]
  exact ⟨fun h => ⟨a 0,h,ha⟩, by rintro ⟨x,h,rfl⟩; exact h⟩

private theorem unary_def (δ : TupleFormula L (n+1)) (c : Fin n → A) :
    (Set.univ : Set A).Definable L {a : Fin 1 → A | a 0 ∈ unarySolutions δ c} := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨δ.relabel (Fin.cons (Sum.inr 0) (fun i => Sum.inl ⟨c i,Set.mem_univ _⟩)),?_⟩
  ext a
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, Fin.comp_cons, Sum.elim_inr]
  rfl

private abbrev Node (L : Language.{u,v}) (A : Type w) [L.Structure A] :=
  {s : Set A // s.Infinite ∧ ∃ (n : ℕ) (δ : TupleFormula L (n+1)) (c : Fin n → A),
    s = unarySolutions δ c}

private theorem nonsplit [Infinite A] (h : IsTotallyTranscendental L A) :
    ∃ (n : ℕ) (δ : TupleFormula L (n+1)) (c : Fin n → A),
      (unarySolutions δ c).Infinite ∧
      ∀ (k : ℕ) (ψ : TupleFormula L (k+1)) (d : Fin k → A),
        (unarySolutions δ c ∩ unarySolutions ψ d).Finite ∨
        (unarySolutions δ c \ unarySolutions ψ d).Finite := by
  classical
  by_contra! bad
  have split (s : Node L A) : ∃ t : Bool → Node L A,
      (∀ i, (t i).val ⊆ s.val) ∧ Disjoint (t false).val (t true).val := by
    obtain ⟨hs,n,δ,c,he⟩ := s.property
    rw [he] at hs ⊢
    obtain ⟨k,ψ,d,hp,hn⟩ := bad n δ c hs
    let p : Node L A := ⟨_,hp,_,cut δ ψ,Fin.append c d,(cut_set ..).symm⟩
    let q : Node L A := ⟨_,hn,_,cut δ ψ.not,Fin.append c d,by rw [cut_set,neg_set]; rfl⟩
    refine ⟨fun i => if i then q else p,?_,?_⟩
    · intro i x hx
      cases i <;> exact hx.1
    · exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  choose step sub dis using split
  let root : Node L A := ⟨Set.univ,Set.infinite_univ,0,⊤,Fin.elim0,by
    ext x
    exact iff_of_true (Set.mem_univ _) (Formula.realize_top.mpr trivial)⟩
  let t (s : List Bool) := s.foldl step root
  apply h 1 (fun s => {a | a 0 ∈ (t s).val})
  intro s
  obtain ⟨x,hx⟩ := (t s).property.1.nonempty
  refine ⟨⟨fun _ => x,hx⟩,?_,?_,?_,?_⟩
  · obtain ⟨n,δ,c,he⟩ := (t s).property.2
    change (Set.univ : Set A).Definable L {a : Fin 1 → A | a 0 ∈ (t s).val}
    rw [he]
    exact unary_def δ c
  · simp only [t,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact fun _ hx' => sub (t s) false hx'
  · simp only [t,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact fun _ hx' => sub (t s) true hx'
  · simp only [t,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp (dis (t s)) ha hb

private theorem append_ex (φ : TupleFormula L (n+k)) {D : Type*} [L.Structure D] (v : Fin n → D) :
      ((φ.relabel (finSumFinEquiv (m := n) (n := k)).symm).iExs (Fin k)).Realize v ↔ ∃ a : Fin k → D, φ.Realize (Fin.append v a) := by
    rw [Formula.realize_iExs]
    apply exists_congr
    intro a
    rw [Formula.realize_relabel]
    have eq : Sum.elim v a ∘ finSumFinEquiv.symm = Fin.append v a := by
      funext i
      obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
      cases j <;> simp
    rw [eq]

private theorem reflect (B : Type z) [L.Structure B] (e : A ↪ₑ[L] B)
    (φ : TupleFormula L (n+k)) (c : Fin n → A) (d : Fin k → B)
    (h : φ.Realize (Fin.append (e ∘ c) d)) :
    ∃ a : Fin k → A, φ.Realize (Fin.append c a) := by
  let θ := (φ.relabel (finSumFinEquiv (m := n) (n := k)).symm).iExs (Fin k)
  exact (append_ex φ c).mp ((e.map_formula θ c).mp ((append_ex φ (e ∘ c)).mpr ⟨d,h⟩))

private theorem finite_bound (δ : TupleFormula L (n+1)) (c : Fin n → A) (r : ℕ)
    (h : (formulaFiber (asFiber δ) c).Finite → (formulaFiber (asFiber δ) c).ncard ≤ r)
    (hm : (many δ (r+1)).Realize c) : (unarySolutions δ c).Infinite := by
  intro hf
  rw [fiber_one, Set.ncard_image_of_injective _ (show Function.Injective
    (fun x : A => fun _ : Fin 1 => x) from fun _ _ he => congrFun he 0)] at h
  obtain ⟨a,ha,hi⟩ := (many_iff _ _ _).mp hm
  have le := Set.ncard_le_ncard (show Set.range a ⊆ unarySolutions δ c by
    rintro _ ⟨i,rfl⟩; exact ha i) hf
  rw [Set.ncard_range_of_injective hi, Nat.card_fin] at le
  exact (Nat.lt_irrefl r) (le.trans (h (hf.image _)))

theorem existsStronglyMinimal :
  ∀ {L : Language.{u,v}} (T : L.Theory),
    (∀ (M N : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      [L.Structure N] [Nonempty N] [N ⊨ T] (e : M ↪ₑ[L] N)
      (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
      ¬ IsVaughtPair e δ b) →
    ∀ (P : Type w) [L.Structure P] [Infinite P] [P ⊨ T],
      IsTotallyTranscendental L P →
      ∃ (n : ℕ) (δ : TupleFormula L (n + 1)) (c : Fin n → P), StronglyMinimal δ c := by
  intro L T noPair P st inf mod ht
  obtain ⟨n,δ,c,hδ,hmin⟩ := nonsplit ht
  refine ⟨n,δ,c,hδ,?_⟩
  intro B stB ne e k ψ d
  by_contra! h
  obtain ⟨r,hr⟩ := uniformFiniteFibers T noPair 1 _ (asFiber (cut δ ψ))
  obtain ⟨s,hs⟩ := uniformFiniteFibers T noPair 1 _ (asFiber (cut δ ψ.not))
  obtain ⟨a,ha⟩ := reflect B e (many (cut δ ψ) (r+1) ⊓ many (cut δ ψ.not) (s+1)) c d
    (Formula.realize_inf.mpr ⟨many_of_inf _ _ _ (by rw [cut_set]; exact h.1),
      many_of_inf _ _ _ (by rw [cut_set,neg_set]; exact h.2)⟩)
  obtain ⟨hp,hn⟩ := Formula.realize_inf.mp ha
  have ip := finite_bound _ _ r (hr P (Fin.append c a)) hp
  have ineg := finite_bound _ _ s (hs P (Fin.append c a)) hn
  rw [cut_set] at ip
  rw [cut_set,neg_set] at ineg
  exact (hmin k ψ a).elim ip ineg

end
end JointFoundations.FND03
