import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ChangeParam
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.UnionIndisc
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coheir
import Batteries.Tactic.OpenPrivate
open FirstOrder FirstOrder.Language Cardinal Order Set Filter
universe u t z w i
namespace JointFoundations.FND03
open BF Witness Relative Simple Copies
open private sampling paramRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
open private finiteNames finiteNamesRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Nonfork
namespace Change
variable {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
  {κ μ : Cardinal.{u}} {A B : Set M} {α : Type t} {β : Type z} {γ : Type w}
  {I : Type i} [LinearOrder I] [Infinite I]

omit [Nonempty M] in
lemma projection {D : Type*} {U : Ultrafilter D} {b : D → ℕ × β → M}
    {y : ℕ × β → M} (hy : ∀ φ : L.Formula (A ⊕ (ℕ × β)),
      φ.Realize (Sum.elim Subtype.val y) ↔ ∀ᶠ d in (U : Filter D),
        φ.Realize (Sum.elim Subtype.val (b d))) {δ : Type*} (g : δ → ℕ × β) (φ : L.Formula (A ⊕ δ)) :
      φ.Realize (Sum.elim Subtype.val (y ∘ g)) ↔
        ∀ᶠ d in (U : Filter _), φ.Realize (Sum.elim Subtype.val (b d ∘ g)) := by
    have eq (w : ℕ × β → M) : Sum.elim (Subtype.val : A → M) w ∘ Sum.map id g =
        Sum.elim Subtype.val (w ∘ g) := by funext j; cases j <;> rfl
    simpa only [Formula.realize_relabel,eq] using hy (φ.relabel (Sum.map id g))

/-- Extract over any infinite order, retaining specified coordinates of
the two initial rows whenever their joint type is constant. -/
lemma extractPair (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    (hd : Below κ γ) (s : I → β → M) (p : γ → ℕ × β) (v : γ → M)
    (h : ∀ f : ℕ → I, f 0 < f 1 →
      ∃ e : M ≃[L] M, (∀ m ∈ A, e m = m) ∧
        ∀ j, e (v j) = s (f (p j).1) (p j).2) :
    ∃ r : ℕ → β → M, IsIndiscernibleOver L A r ∧ ∀ j, r (p j).1 (p j).2 = v j := by
  let Q := Σ n : ℕ, L.Formula (A ⊕ (Fin n × β))
  let test (q : Q) (x : Fin q.1 → I) := q.2.Realize (Sum.elim Subtype.val (subtuple s x))
  obtain ⟨U,f,hf,ht⟩ := sampling ℕ Sigma.fst test
  let b := fun d => Function.uncurry (s ∘ f d)
  obtain ⟨y,hy⟩ := Relative.limit hm ha (countSmall hm hb) U b
  have ir : IsIndiscernibleOver L A (Function.curry y) := by
    intro n x z hx hz
    apply over.mpr
    intro φ
    exact (projection hy (Prod.map x id) φ).trans
      ((eventually_congr (ht ⟨n,φ⟩ x z hx hz)).trans (projection hy (Prod.map z id) φ).symm)
  have eq : (namedTheory L A).typeOf (y ∘ p) = (namedTheory L A).typeOf v := by
    apply over.mpr
    intro φ
    refine (projection hy p φ).trans ((eventually_congr ?_).trans eventually_const)
    filter_upwards [hf 2 Fin.val (fun _ _ h => h)] with d hd'
    obtain ⟨e,fix,he⟩ := h (f d) (hd' (show (0 : Fin 2) < 1 by decide))
    exact (over.mp (byAuto e fix (x := v) (y := b d ∘ p) (funext he)) φ).symm
  obtain ⟨e,fix,he⟩ := move hm ha hd eq
  refine ⟨fun i => ⇑e ∘ Function.curry y i,?_,fun j => congrFun he j⟩
  intro n x z hx hz
  have h (g : Fin n → ℕ) := byAuto e fix (x := subtuple (Function.curry y) g)
    (y := subtuple (fun i => ⇑e ∘ Function.curry y i) g) rfl
  exact (h x).symm.trans ((ir n x z hx hz).trans (h z))

omit [Infinite I] in
lemma pairMove (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    {s : I → β → M} (hs : IsIndiscernibleOver L A s)
    {j k l m : I} (jk : j < k) (lm : l < m) :
    ∃ e : M ≃[L] M, (∀ x ∈ A, e x = x) ∧ (∀ x, e (s j x) = s l x) ∧
      ∀ x, e (s k x) = s m x := by
  let g (a b : I) (i : Fin 2) := if i = 0 then a else b
  have inc {a b : I} (ab : a < b) : StrictMono (g a b) := by
    intro i j h
    rw [show i = 0 by omega,show j = 1 by omega]
    exact ab
  have sm : Below κ (Fin 2 × β) := by
    unfold Below at *
    rw [mk_prod,lift_mul]
    simp only [lift_lift,mk_fin,lift_natCast]
    have hh : ℵ₀ < lift.{z} κ := by simpa using lift_lt.{_,z}.mpr hm.2.2.1
    exact mul_lt_of_lt hh.le (natCast_lt_aleph0.trans hh) hb
  obtain ⟨e,fix,he⟩ := move hm ha sm (hs 2 _ _ (inc jk) (inc lm))
  exact ⟨e,fix,fun x => congrFun he (0,x),fun x => congrFun he (1,x)⟩

omit [Infinite I] in
lemma stretchPair (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    {s : I → β → M} (hs : IsIndiscernibleOver L A s) {j k : I} (jk : j < k)
    {J : Type*} [LinearOrder J] [Infinite J] (g : J → I) (rev : Bool)
    (hg : ∀ x y, x < y → if rev then g y < g x else g x < g y) :
    ∃ r : ℕ → β → M, IsIndiscernibleOver L A r ∧
      r 0 = (if rev then s k else s j) ∧ r 1 = (if rev then s j else s k) := by
  let p : β ⊕ β → ℕ × β := Sum.elim (0,·) (1,·)
  let v := Sum.elim (if rev then s k else s j) (if rev then s j else s k)
  suffices ∃ r : ℕ → β → M, IsIndiscernibleOver L A r ∧ ∀ x, r (p x).1 (p x).2 = v x by
    obtain ⟨r,hr,h⟩ := this
    exact ⟨r,hr,funext fun x => h (.inl x),funext fun x => h (.inr x)⟩
  apply extractPair hm ha hb (sumSmall hm hb hb) (s ∘ g)
  intro f hf
  have lt := hg _ _ hf
  cases rev
  · obtain ⟨e,fix,h₁,h₂⟩ := pairMove hm ha hb hs jk (show g (f 0) < g (f 1) from lt)
    exact ⟨e,fix,Sum.rec h₁ h₂⟩
  · obtain ⟨e,fix,h₁,h₂⟩ := pairMove hm ha hb hs jk (show g (f 1) < g (f 0) from lt)
    exact ⟨e,fix,Sum.rec h₂ h₁⟩

lemma tail (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    {s : ℕ → β → M} (hs : IsIndiscernibleOver L A s) :
    IsIndiscernibleOver L (A ∪ range (s 0)) (fun i : ULift.{u} ℕ => s (i.down+1)) := by
  intro n
  let r := fun i : ULift.{u} ℕ => s (i.down+1)
  have step (x : Fin n → ULift.{u} ℕ) (hx : StrictMono x) :
      (namedTheory L (A ∪ range (s 0))).typeOf (subtuple r (fun j => ⟨j.val⟩)) =
      (namedTheory L (A ∪ range (s 0))).typeOf (subtuple r x) := by
    obtain ⟨f,hf,fx⟩ := extendIndex (x := ULift.down ∘ x) (fun _ _ h => hx h)
    let g : ℕ → ℕ := fun i => if i = 0 then 0 else f (i-1)+1
    have hg : StrictMono g := by
      intro i j ij
      unfold g
      split_ifs <;> first | omega | exact Nat.add_lt_add_right (hf (by omega)) _
    obtain ⟨e,fix,he⟩ := shift hm ha hb hs g hg
    apply byAuto e
    · rintro m (h|⟨j,rfl⟩)
      · exact fix m h
      · exact he 0 j
    · funext p
      change e (s (p.1.val+1) p.2) = s ((x p.1).down+1) p.2
      rw [he]
      simp [g,fx]
  exact fun x y hx hy => (step x hx).symm.trans (step y hy)

-- Move the relatively indiscernible tail back to the original one.
-- Each shift then gives a decoration with constant forward triple type.
lemma liftNat (hm : IsAmbient T M κ) (ha : #A < κ) (hx : Below κ α) (hb : Below κ β)
    {s : ℕ → β → M} (hs : IsIndiscernibleOver L A s) (a : α → M)
    (hi : IndependentOver L κ (A ∪ range (s 0)) a (range (s 1))) :
    ∃ (r : ℕ → β ⊕ α → M) (a' : α → M), IsIndiscernibleOver L A r ∧
      r 0 = Sum.elim (s 0) a ∧ r 1 = Sum.elim (s 1) a' := by
  have sm := enlarge hm ha hb (s 0)
  have cnt : #(ULift.{u} ℕ) < κ := by simpa using hm.2.2.1
  obtain ⟨r,hr,eq,ir⟩ := replaceSeq hm sm hx hb (nondividing_of_independent hi) cnt
    _ ⟨0⟩ (fun i => Nat.zero_le i.down) rfl (tail hm ha hb hs)
  obtain ⟨d,fd,ed⟩ := move hm (enlarge hm sm hb (s 1)) (prodSmall hm cnt hb) eq
  choose e fix he using fun i : ℕ => shift hm ha hb hs (i+·) (by intro j k h; exact Nat.add_lt_add_left h i)
  let t (i : ℕ) := Sum.elim (s i) (⇑(e i) ∘ ⇑d ∘ a)
  let p : (β ⊕ α) ⊕ β → ℕ × (β ⊕ α) := Sum.elim (0,·) (fun j => (1,.inl j))
  let v := Sum.elim (Sum.elim (s 0) a) (s 1)
  have sz := sumSmall hm hb hx
  suffices ∃ u : ℕ → β ⊕ α → M, IsIndiscernibleOver L A u ∧ ∀ j, u (p j).1 (p j).2 = v j by
    obtain ⟨u,hu,h⟩ := this
    refine ⟨u,u 1 ∘ Sum.inr,hu,funext fun j => h (.inl j),?_⟩
    funext j
    cases j with
    | inl j => exact h (.inr j)
    | inr => rfl
  apply extractPair hm ha sz (sumSmall hm sz hb) t
  intro f lt
  let n := f 1 - (f 0 + 1)
  obtain ⟨c,fc,ec⟩ := move hm (enlarge hm sm hx a) hb
    (show (namedTheory L ((A ∪ range (s 0)) ∪ range a)).typeOf (s 1) =
      (namedTheory L _).typeOf (r ⟨n⟩) from by
        rw [← hr]
        exact single ir _ _)
  refine ⟨(e (f 0)).comp (d.comp c),?_,?_⟩
  · intro m g
    change e _ (d (c m)) = m
    rw [fc m (.inl (.inl g)),fd m (.inl (.inl g)),fix _ m g]
  · rintro ((j|j)|j)
    · change e (f 0) (d (c (s 0 j))) = s (f 0) j
      rw [fc _ (.inl (.inr (mem_range_self j))),fd _ (.inl (.inr (mem_range_self j))),he,Nat.add_zero]
    · change e (f 0) (d (c (a j))) = e (f 0) (d (a j))
      rw [fc _ (.inr (mem_range_self j))]
    · change e (f 0) (d (c (s 1 j))) = s (f 1) j
      rw [show c (s 1 j) = r ⟨n⟩ j from congrFun ec j,
        show d (r ⟨n⟩ j) = s (n+1) j from congrFun ed (⟨n⟩,j),he,
        show f 0 + (n+1) = f 1 by unfold n; omega]
end Change
open Change

theorem liftIndiscPair :
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient T M κ → SimpleTheory T →
    tau L ≤ μ → μ < κ → succ (tau L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ {I : Type i} [LinearOrder I] [Infinite I] (s : I → β → M) (j k : I), j < k →
    IsIndiscernibleOver L A s → ∀ a : α → M,
    IndependentOver L κ (A ∪ range (s j)) a (range (s k)) →
    ∃ (r : ℕ → β ⊕ α → M) (a' : α → M), IsIndiscernibleOver L A r ∧
      r 0 = Sum.elim (s j) a ∧ r 1 = Sum.elim (s k) a' := by
  intro L T M _ _ κ μ hm _ _ hk _ _ A ha α β hx hb I _ _ s j k jk hs a hi
  have sm : Below κ β := hb.trans_lt (lift_lt.mpr hk)
  obtain ⟨r,hr,h₀,h₁⟩ := stretchPair hm (ha.trans_lt hk) sm hs jk (id : I → I)
    false (fun _ _ h => h)
  change r 0 = s j at h₀
  change r 1 = s k at h₁
  rw [← h₀,← h₁] at hi ⊢
  exact liftNat hm (ha.trans_lt hk) (hx.trans_lt (lift_lt.mpr hk)) sm hr a hi

namespace Change
variable {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
  {κ μ : Cardinal.{u}} {A B : Set M} {α : Type t} {β : Type z} {γ : Type w}

omit [Nonempty M] in
lemma specialize (ab : A ⊆ B) (a : α → M) (ha : range a ⊆ B)
    (φ : L.Formula (A ⊕ (γ ⊕ α))) :
    ∃ θ : L[[B]].Formula γ, ∀ x : γ → M, θ.Realize x ↔
      φ.Realize (Sum.elim Subtype.val (Sum.elim x a)) := by
  let p : A ⊕ (γ ⊕ α) → B ⊕ γ := Sum.elim (Sum.inl ∘ Set.inclusion ab)
    (Sum.elim Sum.inr (fun j => .inl ⟨a j,ha (mem_range_self j)⟩))
  refine ⟨BoundedFormula.constantsVarsEquiv.symm (φ.relabel p),fun x => ?_⟩
  rw [paramRealize,Equiv.apply_symm_apply,Formula.realize_relabel]
  have eq : Sum.elim (Subtype.val : B → M) x ∘ p =
      Sum.elim (Subtype.val : A → M) (Sum.elim x a) := by
    funext j
    rcases j with j|(j|j) <;> rfl
  rw [eq]

lemma escape (a : α → M) (b : β → M) (ha : range a ⊆ B) (hb : range b ⊆ B)
    (φ : L.Formula (A ⊕ (γ ⊕ α))) (ψ : L.Formula (A ⊕ (γ ⊕ β)))
    (x : γ → M) (hi : IndependentOver L κ A x B)
    (hφ : φ.Realize (Sum.elim Subtype.val (Sum.elim x a)))
    (hψ : ψ.Realize (Sum.elim Subtype.val (Sum.elim x b))) :
    NonforkingConjunction L κ A φ a ψ b := by
  classical
  obtain ⟨P,hP⟩ := specialize (A := A) (B := A ∪ B) subset_union_left a
    (ha.trans subset_union_right) φ
  obtain ⟨Q,hQ⟩ := specialize (A := A) (B := A ∪ B) subset_union_left b
    (hb.trans subset_union_right) ψ
  let θ : L.Formula (↥(A ∪ B) ⊕ γ) := BoundedFormula.constantsVarsEquiv (P ⊓ Q)
  obtain ⟨n,p,f,hf⟩ := finiteNames θ
  let χ : L.Formula (γ ⊕ Fin n) := θ.restrictFreeVar f
  have eq (y : γ → M) : χ.Realize (Sum.elim y (Subtype.val ∘ p)) ↔
      P.Realize y ∧ Q.Realize y :=
    (finiteNamesRealize θ hf Subtype.val y).trans ((paramRealize (P ⊓ Q) y).symm.trans
      Formula.realize_inf)
  intro d m θ' c hd
  by_contra bad
  apply independent_iff_nonforking.mp hi
  refine forks_typeOf_iff.mpr ⟨n,χ,Subtype.val ∘ p,fun i => (p i).property,
    (eq x).mpr ⟨(hP x).mpr hφ,(hQ x).mpr hψ⟩,d,m,θ',c,hd,?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := (eq y).mp hy
  by_contra h
  exact bad ⟨y,(hP y).mp h₁,(hQ y).mp h₂,fun i g => h ⟨i,g⟩⟩

lemma sumSize (inf : ℵ₀ ≤ μ) (hx : lift.{u} (#α) ≤ lift.{t} μ)
    (hb : lift.{u} (#β) ≤ lift.{z} μ) :
    lift.{u} (#(α ⊕ β)) ≤ lift.{max t z} μ := by
  rw [mk_sum,lift_add]
  simp only [lift_lift]
  apply add_le_of_le (by simpa using lift_le.{max t z}.mpr inf)
  · simpa only [lift_lift] using lift_le.{z}.mpr hx
  · simpa only [lift_lift] using lift_le.{t}.mpr hb

end Change

theorem changeParamIndisc :
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient T M κ → SimpleTheory T →
    tau L ≤ μ → μ < κ → succ (tau L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ {I : Type i} [LinearOrder I] [Infinite I] (s : I → β → M) (j k : I), j < k →
    IsIndiscernibleOver L A s → ∀ a : α → M,
    IndependentOver L κ (A ∪ range (s j)) a (range (s k)) →
    ∀ {γ : Type w}, lift.{u} (#γ) ≤ lift.{w} μ →
    ∀ (φ : L.Formula (A ⊕ (γ ⊕ α))) (ψ : L.Formula (A ⊕ (γ ⊕ β))),
    NonforkingConjunction L κ A φ a ψ (s j) → NonforkingConjunction L κ A φ a ψ (s k) := by
  intro L T M _ _ κ μ hm hT ht hk hκ hl A ha α β hx hb I _ _ s j k jk hs a hi γ hg φ ψ nf
  obtain ⟨r,a',hr,h₀,h₁⟩ := liftIndiscPair hm hT ht hk hκ hl ha hx hb s j k jk hs a hi
  have sz := sumSize ((le_max_right _ _ : ℵ₀ ≤ tau L).trans ht) hb hx
  let B := A ∪ range (r 0)
  obtain ⟨P,hP⟩ := Change.specialize (B := B) subset_union_left a
    (by rintro _ ⟨i,rfl⟩; exact Or.inr ⟨.inr i,by rw [h₀]; rfl⟩) φ
  obtain ⟨Q,hQ⟩ := Change.specialize (B := B) subset_union_left (s j)
    (by rintro _ ⟨i,rfl⟩; exact Or.inr ⟨.inl i,by rw [h₀]; rfl⟩) ψ
  let p : Set (L[[B]].Formula γ) := {P ⊓ Q}
  have avoid : ∀ (F : Finset p) (d : ℕ) (m : Fin d → ℕ) (θ : ∀ i, L.Formula (γ ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M), (∀ i, DividesOver L κ A (θ i) (c i)) →
      ∃ x : γ → M, (∀ χ ∈ F, χ.val.Realize x) ∧ ∀ i, ¬ (θ i).Realize (Sum.elim x (c i)) := by
    intro F d m θ c hd
    obtain ⟨x,u,v,h⟩ := nf d m θ c hd
    refine ⟨x,fun χ _ => ?_,h⟩
    rw [show χ.val = P ⊓ Q from χ.property]
    exact Formula.realize_inf.mpr ⟨(hP x).mpr u,(hQ x).mpr v⟩
  obtain ⟨x,ix,g⟩ := unionIndisc hm hT ht hk hκ hl ha hg sz r hr p avoid
  apply escape a (s k) _ _ φ ψ x ix
  · exact (hP x).mp (Formula.realize_inf.mp (g 0 (Language.Equiv.refl L M)
      (fun _ _ => rfl) rfl _ (mem_singleton _))).1
  · obtain ⟨e,fix,he⟩ := move hm (ha.trans_lt hk) (sz.trans_lt (lift_lt.mpr hk)) (single hr 0 1)
    have h := (hQ _).mp (Formula.realize_inf.mp (g 1 e fix he _ (mem_singleton _))).2
    rw [h₀,h₁] at he
    have eq : ⇑e ∘ Sum.elim (Subtype.val : A → M) (Sum.elim (⇑e.symm ∘ x) (s j)) =
        Sum.elim Subtype.val (Sum.elim x (s k)) := by
      funext i
      rcases i with i|(i|i)
      · exact fix _ i.property
      · exact e.apply_symm_apply _
      · exact congrFun he (.inl i)
    rw [← eq,StrongHomClass.realize_formula]
    exact h
  · rintro _ ⟨i,rfl⟩
    exact ⟨(0,.inr i),by change r 0 _ = _; rw [h₀]; rfl⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨(1,.inl i),by change r 1 _ = _; rw [h₁]; rfl⟩

namespace Change
variable {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
  {κ μ : Cardinal.{u}} {A B : Set M} {α : Type t} {β : Type z} {γ : Type w}

lemma smaller {q : (namedTheory L (Set.univ : Set M)).CompleteType β}
    {x : β → M} (h : (namedTheory L B).typeOf x = restrictParameters (Set.subset_univ _) q)
    (ab : A ⊆ B) :
    (namedTheory L A).typeOf x = restrictParameters (Set.subset_univ _) q := by
  rw [← restrict_typeOf ab x,h]
  apply SetLike.ext
  intro σ
  let f := (L.lhomWithConstantsMap (Set.inclusion ab)).addConstants β
  let g := (L.lhomWithConstantsMap (Set.inclusion (Set.subset_univ B))).addConstants β
  let k := (L.lhomWithConstantsMap (Set.inclusion (Set.subset_univ A))).addConstants β
  change (g.onBoundedFormula ∘ f.onBoundedFormula) σ ∈ q ↔ k.onBoundedFormula σ ∈ q
  rw [← LHom.comp_onBoundedFormula]
  have eq : g.comp f = k := by
    apply LHom.funext <;> funext n j <;> rcases j with (j|j)|j <;> try rfl
    cases n with
    | zero => rfl
    | succ n => cases j
  rw [eq]

-- Realize each successive restriction over both possible heads and all prior rows.
lemma commonTail (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    {q : (namedTheory L (Set.univ : Set M)).CompleteType β} (hq : FinitelySatisfiedIn A q)
    (b b' : β → M) (h : (namedTheory L A).typeOf b = restrictParameters (Set.subset_univ _) q)
    (h' : (namedTheory L A).typeOf b' = restrictParameters (Set.subset_univ _) q) :
    ∃ s r : ℕ → β → M, IsIndiscernibleOver L A s ∧ IsIndiscernibleOver L A r ∧
      s 0 = b ∧ r 0 = b' ∧ r 1 = s 1 := by
  let B := A ∪ range b ∪ range b'
  have sm : #B < κ := enlarge hm (enlarge hm ha hb b) hb b'
  have step (i : ℕ) (g : ∀ j : ℕ, j < i → β → M) :
      ∃ x : β → M, (namedTheory L (B ∪ ⋃ j, ⋃ hj : j < i, range (g j hj))).typeOf x =
        restrictParameters (Set.subset_univ _) q := by
    apply IsSaturated.realizeSmallTuple hm.2.2.2.1 _ hb
    let v (p : ℕ × β) := if l : p.1 < i then g p.1 l p.2 else b p.2
    refine (mk_le_mk_of_subset ?_).trans_lt (enlarge hm sm (countSmall hm hb) v)
    apply union_subset_union_right
    intro m hm'
    obtain ⟨j,hj,k,rfl⟩ := mem_iUnion₂.mp hm'
    exact ⟨(j,k),dite_eq_left hj⟩
  choose f hf using step
  let t := (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop)).fix f
  let s (d : β → M) : ℕ → β → M := fun i => Nat.casesOn i d t
  have good (d : β → M) (hd : range d ⊆ B)
      (eq : (namedTheory L A).typeOf d = restrictParameters (Set.subset_univ _) q) :
      IsIndiscernibleOver L A (s d) := by
    apply coheir_indiscernible hq
    intro i
    cases i with
    | zero =>
      apply smaller eq
      simp
    | succ i =>
      have ht : (namedTheory L (B ∪ ⋃ j < i, range (t j))).typeOf (t i) =
          restrictParameters (Set.subset_univ _) q := by
        have e : t i = f i (fun j _ => t j) := WellFounded.fix_eq _ _ _
        rw [e]
        exact hf i (fun j _ => t j)
      apply smaller ht
      rintro x (hx|hx)
      · exact Or.inl (.inl (.inl hx))
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
      cases j with
      | zero => exact Or.inl (hd hx)
      | succ j => exact Or.inr (mem_iUnion₂.mpr ⟨j,Nat.lt_of_succ_lt_succ hj,hx⟩)
  exact ⟨s b,s b',good b (fun _ g => .inl (.inr g)) h,good b' subset_union_right h',rfl,rfl,rfl⟩

lemma transportSeq {s : ℕ → β → M} (hs : IsIndiscernibleOver L A s)
    (e : M ≃[L] M) (fix : ∀ x ∈ A, e x = x) :
    IsIndiscernibleOver L A (fun i => ⇑e ∘ s i) := by
  intro n x y hx hy
  have h (g : Fin n → ℕ) := byAuto e fix (x := subtuple s g)
    (y := subtuple (fun i => ⇑e ∘ s i) g) rfl
  exact (h x).symm.trans ((hs n x y hx hy).trans (h y))

end Change

theorem changeParamModel :
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient T M κ → SimpleTheory T →
    tau L ≤ μ → μ < κ → succ (tau L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ (S : L.ElementarySubstructure M), #(S : Set M) ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ (a : α → M) (b b' : β → M),
    (namedTheory L (S : Set M)).typeOf b = (namedTheory L (S : Set M)).typeOf b' →
    IndependentOver L κ (S : Set M) a (range b ∪ range b') →
    ∀ {γ : Type w}, lift.{u} (#γ) ≤ lift.{w} μ →
    ∀ (φ : L.Formula ((S : Set M) ⊕ (γ ⊕ α))) (ψ : L.Formula ((S : Set M) ⊕ (γ ⊕ β))),
    NonforkingConjunction L κ (S : Set M) φ a ψ b → NonforkingConjunction L κ (S : Set M) φ a ψ b' := by
  intro L T M _ _ κ μ hm hT ht hk hκ hl S ha α β hx hb a b b' eq hi γ hg φ ψ nf
  let A : Set M := S
  have sa : #A < κ := ha.trans_lt hk
  have sb : Below κ β := hb.trans_lt (lift_lt.mpr hk)
  have sx : Below κ α := hx.trans_lt (lift_lt.mpr hk)
  obtain ⟨q,hq,fs⟩ := exists_coheir S ((namedTheory L A).typeOf b)
  obtain ⟨s,r,is',ir,s₀,r₀,r₁⟩ := commonTail hm sa sb fs b b' hq.symm (hq.trans eq).symm
  let : Infinite ℕᵒᵈ := inferInstanceAs (Infinite ℕ)
  obtain ⟨t,it,t₀,t₁⟩ := stretchPair hm sa sb ir (show (0 : ℕ) < 1 by decide)
    (OrderDual.ofDual : ℕᵒᵈ → ℕ) true (fun _ _ h => h)
  change t 0 = r 1 at t₀
  change t 1 = r 0 at t₁
  rw [r₁] at t₀
  rw [r₀] at t₁
  let D := range b ∪ range b'
  have sd : #(A ∪ D : Set M) < κ := by
    unfold D
    rw [← union_assoc]
    exact enlarge hm (enlarge hm sa sb b) sb b'
  have sc : #(A ∪ (D ∪ range (s 1)) : Set M) < κ := by
    rw [← union_assoc]
    exact enlarge hm sd sb (s 1)
  obtain ⟨a',he,ind⟩ := independent_extension hm.2.2.2.1 sc sx hi
  obtain ⟨e,fix,ea⟩ := move hm sd sx he
  have fa : ∀ m ∈ A, e m = m := fun m g => fix m (.inl g)
  have fd : ∀ m ∈ D, e m = m := fun m g => fix m (.inr g)
  -- Transport the successor back along the automorphism taking the extension to a.
  let c := ⇑e ∘ s 1
  have total : IndependentOver L κ A a (D ∪ range c) := by
    have h := (independent_map e).mp ind
    rw [fixImage e fa,ea,image_union,fixImage e fd,← range_comp] at h
    exact h
  have step (u : ℕ → β → M) (hu : IsIndiscernibleOver L A u)
      (v w : β → M) (h₀ : ⇑e ∘ u 0 = v) (h₁ : ⇑e ∘ u 1 = w)
      (hv : range v ⊆ D ∪ range c) (hw : range w ⊆ D ∪ range c) :
      NonforkingConjunction L κ A φ a ψ v → NonforkingConjunction L κ A φ a ψ w := by
    have cond : IndependentOver L κ (A ∪ range v) a (range w) :=
      independent_mono (independent_base total subset_union_left
        (union_subset_union_right A hv)) hw id
    rw [← h₀,← h₁] at cond ⊢
    exact changeParamIndisc hm hT ht hk hκ hl ha hx hb _ 0 1 (by decide)
      (transportSeq hu e fa) a cond hg φ ψ
  have first := step s is' b c (by rw [s₀]; exact funext fun i => fd _ (.inl (mem_range_self i))) rfl
    (fun _ h => .inl (.inl h)) subset_union_right nf
  exact step t it c b' (by rw [t₀]) (by rw [t₁]; exact funext fun i => fd _ (.inr (mem_range_self i))) subset_union_right (fun _ h => .inl (.inr h)) first

end JointFoundations.FND03
