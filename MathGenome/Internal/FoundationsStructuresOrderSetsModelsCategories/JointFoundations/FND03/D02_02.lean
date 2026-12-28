import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D02_02
import Mathlib.Data.Finset.Max

open FirstOrder FirstOrder.Language Set WithBotTop
universe u v w z
namespace JointFoundations.FND03
namespace Transfer
variable {M : Type w}

section
variable [LinearOrder M]

private lemma gaps (D : Finset M) (b : WithBotTop M) (hb : ∀ x ∈ D, coe x < b)
    (h : ⊥ < b) :
    ∃ I : Finset (Set M), I.card ≤ D.card + 1 ∧
      (∀ U ∈ I, ∃ a c : WithBotTop M, a < c ∧ U = openInterval a c) ∧
      ∀ x, x ∈ ⋃₀ (I : Set (Set M)) ↔ coe x < b ∧ x ∉ D := by
  classical
  induction D using Finset.induction_on_max generalizing b with
  | empty =>
    refine ⟨{openInterval ⊥ b}, by simp, ?_, ?_⟩
    · simp only [Finset.mem_singleton]
      rintro _ rfl
      exact ⟨_,_,h,rfl⟩
    intro x
    simp [openInterval, bot_lt_iff_ne_bot.mpr (coe_ne_bot x)]
  | insert a D ha ih =>
    have ab := hb a (Finset.mem_insert_self _ _)
    have na : a ∉ D := fun e => (ha a e).false
    obtain ⟨I,hi,hw,he⟩ := ih (coe a) (fun x hx => coe_lt_coe.mpr (ha x hx))
      (bot_lt_iff_ne_bot.mpr (coe_ne_bot a))
    refine ⟨insert (openInterval (coe a) b) I, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem na]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hi)
    · intro U hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact ⟨_,_,ab,rfl⟩
      exact hw U hu
    intro x
    simp only [Finset.coe_insert, sUnion_insert, mem_union, he, Finset.mem_insert,
      openInterval, mem_ofPred_eq, coe_lt_coe]
    constructor
    · rintro (⟨ax,xb⟩|⟨xa,nx⟩)
      · exact ⟨xb,not_or.mpr ⟨ax.ne',fun e => (ha x e).not_ge ax.le⟩⟩
      exact ⟨(coe_lt_coe.mpr xa).trans ab,not_or.mpr ⟨xa.ne,nx⟩⟩
    rintro ⟨xb,nx⟩
    obtain ⟨ne,nd⟩ := not_or.mp nx
    exact (lt_or_gt_of_ne ne).elim (fun xa => .inr ⟨xa,nd⟩) (fun ax => .inl ⟨ax,xb⟩)

lemma pieces (S : Set M) (D : Finset M) {r : ℕ} (hr : D.card ≤ r)
    (sep : ∀ x y : M, x < y → (x ∈ S ↔ y ∈ S) ∨ ∃ c ∈ D, x ≤ c ∧ c ≤ y) :
    PieceBound S r := by
  classical
  obtain ⟨I,hi,hw,he⟩ := gaps D ⊤ (fun x _ => lt_top_iff_ne_top.mpr (coe_ne_top x)) bot_lt_top
  refine ⟨D.filter (· ∈ S), I.filter (· ⊆ S), (Finset.card_filter_le ..).trans hr,
    (Finset.card_filter_le ..).trans (hi.trans (Nat.succ_le_succ hr)),
    fun U hu => hw U (Finset.mem_filter.mp hu).1, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases xd : x ∈ D
    · exact .inl (Finset.mem_filter.mpr ⟨xd,hx⟩)
    obtain ⟨U,hu,xu⟩ := mem_sUnion.mp ((he x).mpr ⟨lt_top_iff_ne_top.mpr (coe_ne_top x),xd⟩)
    refine .inr (mem_sUnion.mpr ⟨U,Finset.mem_filter.mpr ⟨hu,?_⟩,xu⟩)
    obtain ⟨a,b,_,rfl⟩ := hw U hu
    have same (s t : M) (hs : s ∈ openInterval a b) (ht : t ∈ openInterval a b)
        (st : s < t) : s ∈ S ↔ t ∈ S := by
      rcases sep s t st with e|⟨c,hc,sc,ct⟩
      · exact e
      exact ((he c).mp (mem_sUnion.mpr ⟨_,hu,hs.1.trans_le (coe_le_coe.mpr sc),
        lt_of_le_of_lt (coe_le_coe.mpr ct) ht.2⟩)).2 hc |>.elim
    intro y yu
    rcases lt_trichotomy x y with e|rfl|e
    · exact (same x y xu yu e).mp hx
    · exact hx
    exact (same y x yu xu e).mpr hx
  rintro (h|h)
  · exact (Finset.mem_filter.mp h).2
  obtain ⟨U,hu,xu⟩ := mem_sUnion.mp h
  exact (Finset.mem_filter.mp hu).2 xu
end
variable {L : Language.{u,v}} [L.Structure M] {N : Type z} [L.Structure N]
  {R : L.Formula (Fin 2)} {m : ℕ}

lemma close_iff {α : Type} [Finite α] (f : L.Formula α) :
    M ⊨ (f.relabel (Sum.inr : α → Empty ⊕ α)).iAlls α ↔ ∀ p : α → M, f.Realize p := by
  simp [Sentence.Realize, Function.comp_def]

lemma transferAll [N ⊨ L.completeTheory M] {α : Type} [Finite α] (f : L.Formula α)
    (h : ∀ p : α → M, f.Realize p) : ∀ p : α → N, f.Realize p := by
  let σ : L.Sentence := (f.relabel (Sum.inr : α → Empty ⊕ α)).iAlls α
  exact (close_iff f).mp ((realize_iff_of_model_completeTheory M N σ).mpr ((close_iff f).mpr h))
def atom (R : L.Formula (Fin 2)) {α : Type} (x y : α) := R.relabel ![x,y]

lemma atom_iff {α : Type} {x y : α} {p : α → M} :
    (atom R x y).Realize p ↔ R.Realize ![p x,p y] := by
  rw [atom, Formula.realize_relabel]
  have e : p ∘ ![x,y] = ![p x,p y] := by funext i; fin_cases i <;> rfl
  rw [e]

noncomputable def splitAt (R : L.Formula (Fin 2)) (φ : L.Formula (Fin (m+1)))
    (s : ℕ) : L.Formula (Fin m) :=
  let x : (Fin m ⊕ Fin s) ⊕ Fin 2 := .inr 0
  let y : (Fin m ⊕ Fin s) ⊕ Fin 2 := .inr 1
  let c : Fin s → (Fin m ⊕ Fin s) ⊕ Fin 2 := fun i => .inl (.inr i)
  let test := fun (t : (Fin m ⊕ Fin s) ⊕ Fin 2) => φ.relabel (Fin.snoc (fun i => Sum.inl (Sum.inl i)) t)
  (((atom R x y).imp (((test x).iff (test y)) ⊔ Formula.iSup (fun i : Fin s =>
    (atom R (c i) x).not ⊓ (atom R y (c i)).not))).iAlls (Fin 2)).iExs (Fin s)

lemma split_iff [LinearOrder M] (hR : NamesLT R M) (φ : L.Formula (Fin (m+1)))
    (s : ℕ) (p : Fin m → M) :
    (splitAt R φ s).Realize p ↔ ∃ c : Fin s → M, ∀ x y : M, x < y →
      (φ.Realize (Fin.snoc p x) ↔ φ.Realize (Fin.snoc p y)) ∨
      ∃ i, x ≤ c i ∧ c i ≤ y := by
  unfold NamesLT at hR
  simp only [splitAt, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_iff, Formula.realize_iSup, Formula.realize_inf,
    Formula.realize_not, atom_iff, hR, Formula.realize_relabel, Fin.comp_snoc,
    Sum.elim_inl, Sum.elim_inr, not_lt]
  exact exists_congr fun c => ⟨fun h x y => h ![x,y], fun h t => h (t 0) (t 1)⟩


end Transfer
open Transfer Lift

theorem uniformPieces {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    (o : OMinimal L M) {m : ℕ} (φ : L.Formula (Fin (m+1))) : ∃ r : ℕ,
    ∀ (N : Type z) [L.Structure N] [N ⊨ L.completeTheory M] [LinearOrder N],
    ∀ R : L.Formula (Fin 2), NamesLT R M → NamesLT R N →
    ∀ p : Fin m → N, PieceBound {x : N | φ.Realize (Fin.snoc p x)} r := by
  let topology := Preorder.topology M
  let orderTop : OrderTopology M := ⟨rfl⟩
  let Y := {t : Power M (m+1) | φ.Realize t}
  have hY : (∅ : Set M).Definable L Y := empty_definable_iff.mpr ⟨φ,rfl⟩
  obtain ⟨r,hr⟩ := uniformFiniteness o ∅ m _ (frontierDef o.1 hY)
  refine ⟨r,?_⟩
  intro N _ _ _ R hM hN p
  let f := Formula.iSup fun s : Fin (r+1) => splitAt R φ s.val
  have hf (q : Fin m → M) : f.Realize q := by
    have hd := fiberDef hY q
    have fin := frontierFin o hd
    have bound : (frontier (fib Y q)).ncard ≤ r := by
      have h : (fib (liftOp frontier Y) q).Finite →
          (fib (liftOp frontier Y) q).ncard ≤ r := hr q
      rw [fibOp] at h
      exact h fin
    let D := fin.toFinset
    rw [ncard_eq_toFinset_card _ fin] at bound
    apply Formula.realize_iSup.mpr
    refine ⟨⟨D.card,Nat.lt_succ_of_le bound⟩,(split_iff hM φ D.card q).mpr
      ⟨fun i => (D.equivFin.symm i).val,?_⟩⟩
    intro x y xy
    change (x ∈ fib Y q ↔ y ∈ fib Y q) ∨ _
    by_cases h : x ∈ fib Y q ↔ y ∈ fib Y q
    · exact .inl h
    have witness : ∃ t ∈ Icc x y, t ∈ frontier (fib Y q) := by
      by_cases hx : x ∈ fib Y q
      · exact cross o hd xy hx (fun hy => h (iff_of_true hx hy))
      have hy : y ∈ fib Y q := by by_contra e; exact h (iff_of_false hx e)
      rw [← frontier_compl]
      exact cross (U := (fib Y q)ᶜ) o (Set.Definable.compl hd) xy hx (not_not.mpr hy)
    obtain ⟨t,ht,hm⟩ := witness
    let a : D := ⟨t,fin.mem_toFinset.mpr hm⟩
    right
    refine ⟨D.equivFin a,?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ht
  obtain ⟨s,hs⟩ := Formula.realize_iSup.mp (transferAll f hf p)
  obtain ⟨c,hc⟩ := (split_iff hN φ s.val p).mp hs
  apply pieces _ (Finset.univ.image c)
  · exact Finset.card_image_le.trans (by simpa using Nat.le_of_lt_succ s.isLt)
  intro x y xy
  rcases hc x y xy with h|⟨i,hi⟩
  · exact .inl h
  exact .inr ⟨c i, Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩


namespace Transfer
variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
  {R : L.Formula (Fin 2)}

noncomputable def orderTest (R : L.Formula (Fin 2)) : L.Formula (Fin 3) :=
  let x : Fin 3 ⊕ Fin 3 := .inl 0
  let y : Fin 3 ⊕ Fin 3 := .inl 1
  let z : Fin 3 ⊕ Fin 3 := .inl 2
  ((atom R x x).not ⊓
    (atom R x y ⊔ atom R y x ⊔ (Term.var x).equal (Term.var y)) ⊓
    ((atom R x y ⊓ atom R y z).imp (atom R x z)) ⊓
    atom R (.inr 0) x ⊓ atom R x (.inr 1) ⊓
    ((atom R x y).imp (atom R x (.inr 2) ⊓ atom R (.inr 2) y))).iExs (Fin 3)

def rel (R : L.Formula (Fin 2)) (x y : M) := R.Realize ![x,y]

lemma test_iff (p : Fin 3 → M) :
    (orderTest R).Realize p ↔
      ∃ q : Fin 3 → M, ((((¬ rel R (p 0) (p 0) ∧
        ((rel R (p 0) (p 1) ∨ rel R (p 1) (p 0)) ∨ p 0 = p 1)) ∧
        (rel R (p 0) (p 1) ∧ rel R (p 1) (p 2) → rel R (p 0) (p 2))) ∧
        rel R (q 0) (p 0)) ∧ rel R (p 0) (q 1)) ∧
        (rel R (p 0) (p 1) → rel R (p 0) (q 2) ∧ rel R (q 2) (p 1)) := by
  simp only [orderTest, Formula.realize_iExs, Formula.realize_inf, Formula.realize_not,
    Formula.realize_sup, Formula.realize_imp, Formula.realize_equal, Term.realize_var,
    atom_iff, Sum.elim_inl, Sum.elim_inr, rel]

lemma inducedOrder [LinearOrder M] (o : OrderedExpansion L M) (h : NamesLT R M)
    (N : Type z) [L.Structure N] [Nonempty N] [N ⊨ L.completeTheory M] :
    ∃ _ord : LinearOrder N, NamesLT R N ∧ OrderedExpansion L N := by
  classical
  obtain ⟨_,hd,hl,hu,_⟩ := o
  have hm (p : Fin 3 → M) : (orderTest R).Realize p := by
    apply (test_iff p).mpr
    unfold NamesLT at h
    simp only [rel,h]
    obtain ⟨a,ha⟩ := exists_lt (p 0)
    obtain ⟨b,hb⟩ := exists_gt (p 0)
    have tri : (p 0 < p 1 ∨ p 1 < p 0) ∨ p 0 = p 1 :=
      (eq_or_ne (p 0) (p 1)).symm.imp_left lt_or_gt_of_ne
    obtain ⟨c,hc⟩ : ∃ c, p 0 < p 1 → p 0 < c ∧ c < p 1 := by
      by_cases e : p 0 < p 1
      · obtain ⟨c,hc⟩ := exists_between e
        exact ⟨c,fun _ => hc⟩
      exact ⟨a,fun t => (e t).elim⟩
    exact ⟨![a,b,c],⟨⟨⟨⟨lt_irrefl _,tri⟩,fun t => t.1.trans t.2⟩,ha⟩,hb⟩,hc⟩
  have hn (x y z : N) : ∃ q : Fin 3 → N, ((((¬ rel R x x ∧
        ((rel R x y ∨ rel R y x) ∨ x = y)) ∧
        (rel R x y ∧ rel R y z → rel R x z)) ∧ rel R (q 0) x) ∧ rel R x (q 1)) ∧
        (rel R x y → rel R x (q 2) ∧ rel R (q 2) y) :=
    (test_iff ![x,y,z]).mp (transferAll (N := N) (orderTest R) hm ![x,y,z])
  let : IsStrictTotalOrder N (rel R) := {
    trichotomous := fun x y hxy hyx =>
      (hn x y x).choose_spec.1.1.1.1.2.resolve_left (not_or.mpr ⟨hxy,hyx⟩)
    irrefl := fun x => (hn x x x).choose_spec.1.1.1.1.1
    trans := fun x y z hxy hyz => (hn x y z).choose_spec.1.1.1.2 ⟨hxy,hyz⟩ }
  let := linearOrderOfSTO (rel R : N → N → Prop)
  refine ⟨inferInstance,fun _ _ => Iff.rfl,inferInstance,⟨fun x y xy =>
    ⟨(hn x y x).choose 2,(hn x y x).choose_spec.2 xy⟩⟩,
    ⟨fun x => ⟨_,(hn x x x).choose_spec.1.1.2⟩⟩,
    ⟨fun x => ⟨_,(hn x x x).choose_spec.1.2⟩⟩,?_⟩
  unfold Definable₂
  rw [empty_definable_iff]
  refine ⟨R,?_⟩
  ext p
  change R.Realize ![p 0,p 1] ↔ R.Realize p
  rw [show ![p 0,p 1] = p by funext i; fin_cases i <;> rfl]


lemma asFiber {A S : Set M} (h : A.Definable₁ L S) :
    ∃ m : ℕ, ∃ φ : L.Formula (Fin (m+1)), ∃ p : Fin m → M,
      S = {x | φ.Realize (Fin.snoc p x)} := by
  classical
  unfold Definable₁ at h
  obtain ⟨B,_,hb⟩ := definable_iff_finitely_definable.mp h
  obtain ⟨ψ,hψ⟩ := definable_iff_exists_formula_sum.mp hb
  let e := Fintype.equivFin B
  let m := Fintype.card B
  let g : (B : Set M) ⊕ Fin 1 → Fin (m+1) :=
    Sum.elim (fun b => (e b).castSucc) (fun _ => Fin.last m)
  let p : Fin m → M := fun i => (e.symm i).val
  refine ⟨m,ψ.relabel g,p,?_⟩
  ext x
  change x ∈ S ↔ (ψ.relabel g).Realize (Fin.snoc p x)
  rw [Formula.realize_relabel]
  have eq : Fin.snoc p x ∘ g = Sum.elim (fun b : (B : Set M) => b.val) (fun _ : Fin 1 => x) := by
    funext i
    cases i <;> simp [g,p]
  rw [eq]
  exact Set.ext_iff.mp hψ (fun _ => x)

end Transfer

lemma OrderedExpansion.exists_namesLT {L : Language.{u,v}} {M : Type w}
    [L.Structure M] [LinearOrder M] (o : OrderedExpansion L M) :
    ∃ R : L.Formula (Fin 2), NamesLT R M := by
  have hd : (∅ : Set M).Definable L {p : Fin 2 → M | p 0 < p 1} := o.2.2.2.2
  obtain ⟨R,hR⟩ := empty_definable_iff.mp hd
  exact ⟨R,fun x y => (Set.ext_iff.mp hR ![x,y]).symm⟩

theorem elementaryOMinimal {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    (o : OMinimal L M) (R : L.Formula (Fin 2)) (h : NamesLT R M)
    (N : Type z) [L.Structure N] [Nonempty N] (e : M ≅[L] N) :
    ∃ _ord : LinearOrder N, NamesLT R N ∧ OMinimal L N := by
  have : N ⊨ L.completeTheory M := e.theory_model
  obtain ⟨ord,hn,on'⟩ := inducedOrder o.1 h N
  refine ⟨ord,hn,on',?_⟩
  intro A S hs
  obtain ⟨m,φ,p,rfl⟩ := asFiber hs
  obtain ⟨r,hr⟩ := uniformPieces.{u,v,w,z} o φ
  obtain ⟨D,I,_,_,hw,he⟩ := hr N R h hn p
  let points := (fun x : N => ({x} : Set N)) '' (D : Set N)
  refine ⟨points ∪ (I : Set (Set N)), ((D.finite_toSet).image _).union I.finite_toSet,?_,?_⟩
  · rintro U (⟨x,_,rfl⟩|hu)
    · exact .inl ⟨x,rfl⟩
    exact .inr (hw U hu)
  rw [sUnion_union,he]
  have ep : ⋃₀ points = (D : Set N) := by
    ext x
    simp [points]
  rw [ep]

end JointFoundations.FND03

