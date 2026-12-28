import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Prism
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Prism
noncomputable section
universe u
namespace JointFoundations.FND08
namespace Stairs
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ}

def V (j : Fin (m+1)) (r : Fin (m+2)) (a : Fin (m+1)) (t : Fin 2) : Prop :=
  (t = 0 ∧ a ≤ j ∧ r.val = a.val) ∨ (t = 1 ∧ j ≤ a ∧ r.val = a.val + 1)

lemma vertex (j : Fin (m+1)) (r : Fin (m+2)) :
    V j r (j.predAbove r) (if r.castSucc < j.succ.castSucc then 0 else 1) := by
  unfold V
  by_cases h : r ≤ j.castSucc
  · rw [Fin.predAbove_of_le_castSucc _ _ h, ite_eq_left (by simpa [Fin.lt_def] using (show r.val < j.val+1 from Nat.lt_succ_of_le h))]
    left; exact ⟨rfl,h, rfl⟩
  · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge h), ite_eq_right (by simpa [Fin.lt_def] using (show ¬ r.val < j.val+1 from mt Nat.le_of_lt_succ h))]
    change ¬ r.val ≤ j.val at h
    right; simp [Fin.le_def, Fin.val_pred]; omega

lemma coord (j : Fin (m+1)) (s : Δ[m+1] _⦋n⦌) (i : Fin (n+1)) :
    V j (s i) (((chain.{u} j).app _ s).1 i) (((chain j).app _ s).2 i) :=
  vertex j (s i)

lemma chainMono (j : Fin (m+1)) : Mono (chain.{u} j) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  intro s t h
  ext i
  have a := coord j s i
  have c := coord j t i
  rw [h] at a
  unfold V at a c
  omega

lemma stageMono (m : ℕ) (b : Bool) : Monotone (stage.{u} m b) := by
  intro k l h n x hx
  rcases hx with hx|hx
  · exact .inl hx
  · exact .inr fun i e => lt_of_lt_of_le (hx i e) h

lemma last (m : ℕ) (b : Bool) : stage.{u} m b (m+1) = ⊤ := by
  apply top_unique
  intro n x _
  right
  intro i _
  unfold position
  split <;> omega

lemma overlap (b : Bool) (j : Fin (m+1)) :
    (stage.{u} m b (position b j)).preimage (chain j) = Λ[m+1, missing b j] := by
  ext ⟨⟨n⟩⟩ s
  let x := (chain.{u} j).app (op ⦋n⦌) s
  change (x.1 ∈ (∂Δ[m]).obj _ ∨ ∀ i, x.2 i ≠ time b →
    position b (x.1 i) < position b j) ↔ _
  rw [mem_boundary_iff_notMem_range, mem_horn_iff_notMem_range]
  have hv (i : Fin (n+1)) : V j (s i) (x.1 i) (x.2 i) := coord j s i
  unfold V at hv
  constructor
  · rintro (⟨a,ha⟩|h)
    · let r : Fin (m+2) := if a < j then a.castSucc else
        if j < a then a.succ else missing (!b) j
      have hr : r.val = if a < j then a.val else if j < a then a.val+1
          else if b then j.val else j.val+1 := by
        cases b <;> simp [r,missing, apply_ite Fin.val]
      refine ⟨r,?_,?_⟩
      · cases b <;> simp [missing,Fin.ext_iff] at hr ⊢ <;> split_ifs at hr <;> omega
      · rintro ⟨i,hi⟩
        apply ha
        refine ⟨i,?_⟩
        have := hv i
        split_ifs at hr <;> omega
    · refine ⟨missing (!b) j,?_,?_⟩
      · cases b <;> simp [missing,Fin.ext_iff]
      · rintro ⟨i,hi⟩
        have := hv i
        specialize h i
        cases b <;> simp [missing,time,position ] at hi h <;> simp [Fin.ext_iff] at hi <;> omega
  · rintro ⟨r,hr,hs⟩
    by_cases h : ∃ a, a ∉ Set.range x.1
    · exact .inl h
    right
    intro i hi
    have hv' := vertex j r
    unfold V at hv'
    push Not at h
    obtain ⟨k,hk⟩ := h (j.predAbove r)
    have hk' := hv k
    have hi' := hv i
    have ne (l : Fin (n+1)) : s l ≠ r := fun e => hs ⟨l,e⟩
    have ni := ne i
    have nk := ne k
    cases b <;> simp [missing,time,position ] at hr hi ⊢ <;> simp [Fin.ext_iff] at hr <;> omega

lemma attach (b : Bool) (j : Fin (m+1)) :
    stage.{u} m b (position b j + 1) =
      stage m b (position b j) ⊔ Subcomplex.range (chain j) := by
  apply le_antisymm
  · rintro ⟨⟨n⟩⟩ x hx
    rcases hx with h|h
    · exact Or.inl (.inl h)
    change ∀ i, x.2 i ≠ time b → position b (x.1 i) < position b j + 1 at h
    by_cases e : ∀ i, x.2 i ≠ time b → position b (x.1 i) < position b j
    · exact Or.inl (.inr e)
    right
    push Not at e
    obtain ⟨i,hi,ei⟩ := e
    have hi' := h i hi
    rw [Subcomplex.range_eq_ofSimplex,chain,Equiv.apply_symm_apply,
      ← Subcomplex.ofSimplex_le_iff,prodStdSimplex.ofSimplex_le_ofSimplex_iff]
    rintro _ ⟨k,rfl⟩
    have rel : (x.1 i ≤ x.1 k ∧ x.2 i ≤ x.2 k) ∨
        (x.1 k ≤ x.1 i ∧ x.2 k ≤ x.2 i) :=
      (le_total i k).imp (fun e => (prodStdSimplex.objEquiv x).monotone e) (fun e => (prodStdSimplex.objEquiv x).monotone e)
    have hk := h k
    have ex : ∃ r, V j r (x.1 k) (x.2 k) := by
      refine ⟨⟨(x.1 k).val + (x.2 k).val, by omega⟩,?_⟩
      unfold V
      dsimp only
      cases b <;> simp [time,position] at hi ei hi' hk <;> omega
    obtain ⟨r,hr⟩ := ex
    refine ⟨r,Prod.ext ?_ ?_⟩
    · change j.predAbove r = x.1 k
      have := vertex j r
      unfold V at this hr
      omega
    · change (if r.castSucc < j.succ.castSucc then (0 : Fin 2) else 1) = x.2 k
      have := vertex j r
      unfold V at this hr
      omega
  · refine sup_le (stageMono m b (Nat.le_succ _)) ?_
    rintro ⟨⟨n⟩⟩ _ ⟨s,rfl⟩
    right
    intro i hi
    have := coord.{u} j s i
    unfold V at this
    change ((chain j).app _ s).2 i ≠ time b at hi
    change position b (((chain j).app _ s).1 i) < _
    cases b <;> simp [time,position] at hi ⊢ <;> omega

end Stairs

theorem prismStaircases : Staircases.{u} :=
  fun m b => ⟨Stairs.last m b,fun j =>
    ⟨Stairs.chainMono j,Stairs.attach b j,Stairs.overlap b j⟩⟩

namespace Stairs
set_option backward.isDefEq.respectTransparency false
open Subcomplex
variable {X Y D P : SSet.{u}}

lemma glue {A B : P.Subcomplex} {H : D.Subcomplex} (f : D ⟶ P) [Mono f]
    (hb : B = A ⊔ Subcomplex.range f) (hh : A.preimage f = H)
    (p : X ⟶ Y) (a : (A : SSet) ⟶ X) (g : P ⟶ Y) (ha : a ≫ p = A.ι ≫ g)
    (l : (H : SSet) ⟶ (A : SSet)) (hl : l ≫ A.ι = H.ι ≫ f)
    (z : D ⟶ X) (hz : H.ι ≫ z = l ≫ a) (hp : z ≫ p = f ≫ g) :
    ∃ w : (B : SSet) ⟶ X, Subcomplex.homOfLE (show A ≤ B by rw [hb]; exact le_sup_left) ≫ w = a ∧
      w ≫ p = B.ι ≫ g := by
  have sq : Subcomplex.BicartSq (H.image f) A (Subcomplex.range f) B := by
    refine ⟨hb.symm,?_⟩
    subst H
    apply le_antisymm
    · rintro n y ⟨h, x,rfl⟩
      exact ⟨x,h,rfl⟩
    · exact le_inf (image_preimage_le A f) (image_le_range _ _)
  have po := sq.isPushout
  have e : H.toImage f ≫ Subcomplex.homOfLE sq.le₁₂ = l := by
    apply (cancel_mono A.ι).mp
    simp [hl]
  have d : H.toImage f ≫ Subcomplex.homOfLE sq.le₁₃ = H.ι ≫ toRange f := by
    apply (cancel_mono (Subcomplex.range f).ι).mp
    simp
  have c : Subcomplex.homOfLE sq.le₁₂ ≫ a = Subcomplex.homOfLE sq.le₁₃ ≫ inv (toRange f) ≫ z := by
    apply (cancel_epi (H.toImage f)).mp
    rw [← Category.assoc,e,← Category.assoc,d]
    simp [hz]
  refine ⟨po.desc a (inv (toRange f) ≫ z) c,po.inl_desc _ _ _,?_⟩
  apply po.hom_ext
  · rw [← Category.assoc,po.inl_desc,ha,homOfLE_ι_assoc]
  · rw [← Category.assoc,po.inr_desc,Category.assoc,hp,homOfLE_ι_assoc]
    apply (cancel_epi (toRange f)).mp
    simp

variable {m : ℕ}
def cross (j : Fin (m+1)) : ⦋1⦌ ⟶ ⦋m+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨j.val+i.val,by change _ < m+2; have : i.val < 2 := i.isLt; omega⟩,
    fun _ _ h => Nat.add_le_add_left h _⟩

lemma cross_eq (j : Fin (m+1)) :
    stdSimplex.map (cross j) ≫ chain.{u} j = vertical j := by
  apply yonedaEquiv.injective
  apply Prod.ext
  · ext i; apply congrArg Fin.val
    have h := vertex j ((cross j).toOrderHom i)
    change j.predAbove ((cross j).toOrderHom i) = j
    unfold V at h
    have e : ((cross j).toOrderHom i).val = j.val + i.val := rfl
    omega
  · ext i; apply congrArg Fin.val
    change (if ((cross j).toOrderHom i).castSucc < j.succ.castSucc then (0 : Fin 2) else 1) = i
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
    have e : ((cross j).toOrderHom i).val = j.val + i.val := rfl
    split <;> omega

lemma special [Quasicategory X] (p : X ⟶ Y) (hp : BothOuter p)
    (hm : 0 < m) (b : Bool) (j : Fin (m+1)) (hj : position b j = m) :
    OuterLift p (n := m+1) (missing b j) (cross j) := by
  cases m with
  | zero => omega
  | succ r =>
    cases b
    · have : j = 0 := by
        change r+1-j.val = r+1 at hj
        apply Fin.ext
        change j.val = 0
        omega
      subst j
      have aux (n : ℕ) (e : n = 2+r) (f : ⦋1⦌ ⟶ ⦋n⦌)
          (hf : ∀ i, (f.toOrderHom i).val = i.val) : OuterLift p (n := n) 0 f := by
        subst n
        have : f = Blocks.left ⦋1⦌ ⦋r⦌ := by
          ext i
          exact hf i
        rw [this]
        exact (hp r).1
      exact aux _ (by omega) _ (fun i => Nat.zero_add _)
    · have : j = Fin.last (r+1) := by simp [position] at hj; exact Fin.ext hj
      subst j
      exact (hp r).2

def inc (m : ℕ) (b : Bool) (k : ℕ) :=
  Subcomplex.homOfLE (stageMono.{u} m b (Nat.zero_le k))

lemma extend (p : X ⟶ Y) (b : Bool) (a : (stage m b 0 : SSet) ⟶ X)
    (g : Δ[m] ⊗ Δ[1] ⟶ Y) (ha : a ≫ p = (stage m b 0).ι ≫ g)
    (fill : ∀ (j : Fin (m+1))
      (l : (Λ[m+1,missing b j] : SSet) ⟶ (stage m b (position b j) : SSet))
      (w : (stage m b (position b j) : SSet) ⟶ X),
      l ≫ (stage m b (position b j)).ι = Λ[m+1,missing b j].ι ≫ chain j →
      inc m b (position b j) ≫ w = a →
      CommSq (l ≫ w) Λ[m+1,missing b j].ι p (chain j ≫ g) →
      ∃ z, Λ[m+1,missing b j].ι ≫ z = l ≫ w ∧ z ≫ p = chain j ≫ g) :
    ∃ z, (stage m b 0).ι ≫ z = a ∧ z ≫ p = g := by
  have step (k : ℕ) (hk : k ≤ m+1) : ∃ w : (stage m b k : SSet) ⟶ X,
      inc m b k ≫ w = a ∧ w ≫ p = (stage m b k).ι ≫ g := by
    induction k with
    | zero => exact ⟨a,rfl,ha⟩
    | succ k ih =>
      obtain ⟨w,hw,hw'⟩ := ih (by omega)
      obtain ⟨j,rfl⟩ : ∃ j : Fin (m+1), position b j = k := by
        cases b
        · exact ⟨⟨m-k,by omega⟩,by simp [position]; omega⟩
        · exact ⟨⟨k,by omega⟩,rfl⟩
      let A := stage.{u} m b (position b j)
      let H := Λ[m+1,missing b j]
      have le : Subcomplex.range (H.ι ≫ chain j) ≤ A := by
        rw [← Subcomplex.image_eq_range,Subcomplex.image_le_iff,overlap]
      let l := Subcomplex.lift _ le
      have hl : l ≫ A.ι = H.ι ≫ chain j := rfl
      obtain ⟨z,hz,hp⟩ := fill j l w hl hw ⟨by
        rw [Category.assoc,hw',← Category.assoc,hl,Category.assoc]⟩
      have := chainMono.{u} j
      obtain ⟨u,hu,hu'⟩ := glue _ (attach b j) (overlap b j) p w g hw' l hl z hz hp
      refine ⟨u,?_,hu'⟩
      rw [← hw,← hu]
      rfl
  obtain ⟨w,hw,hp⟩ := step (m+1) le_rfl
  have : IsIso (stage.{u} m b (m+1)).ι := by
    rw [last]
    exact (topIso _).isIso_hom
  refine ⟨inv (stage m b (m+1)).ι ≫ w,?_,?_⟩
  · rw [← Category.assoc,← hw]
    congr 1
    apply (cancel_mono (stage m b (m+1)).ι).mp
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    rfl
  · simp [hp]

end Stairs
open Stairs
set_option backward.isDefEq.respectTransparency false

theorem prismExtensions : Extensions.{u} := by
  constructor
  · intro X Y _ _ p hp m hm b a g ha he
    apply extend p b a g ha
    intro j l w hl hw sq
    by_cases hj : position b j = m
    · obtain ⟨e,he,hi⟩ := he
      have eq : (if b then Fin.last m else (0 : Fin (m+1))) = j := by
        cases b
        · change m-j.val = m at hj
          apply Fin.ext
          change 0 = j.val
          omega
        · exact Fin.ext hj.symm
      rw [eq] at he
      have le : Subcomplex.range (stdSimplex.map (cross j) : Δ[1] ⟶ (Δ[m+1] : SSet.{u})) ≤ Λ[m+1,missing b j] := by
        rw [← overlap,← Subcomplex.image_le_iff,← Subcomplex.range_comp,cross_eq,← he]
        rintro n _ ⟨x,rfl⟩
        exact stageMono m b (Nat.zero_le _) _ (e.app n x).property
      let d := Subcomplex.lift _ le
      have hd : d ≫ Λ[m+1,missing b j].ι = stdSimplex.map (cross j) := rfl
      have hdl : d ≫ l = e ≫ inc m b (position b j) := by
        apply (cancel_mono (stage m b (position b j)).ι).mp
        rw [Category.assoc,hl,← Category.assoc,hd,cross_eq,Category.assoc]
        exact he.symm
      apply special p (oneSidedLifts.2.1 p hp) hm b j hj _ _ sq.w d hd
      rw [← Category.assoc,hdl,Category.assoc,hw]
      exact hi
    · have lo : 0 < missing b j := by
        cases b <;> simp only [position,missing,Bool.false_eq_true,↓reduceIte,
          Fin.lt_def,Fin.val_zero,Fin.val_succ,Fin.val_castSucc] at hj ⊢ <;> omega
      have up : missing b j < Fin.last (m+1) := by
        cases b <;> simp only [position,missing,Bool.false_eq_true,↓reduceIte,
          Fin.lt_def,Fin.val_succ,Fin.val_castSucc,Fin.val_last] at hj ⊢ <;> omega
      have : HasLiftingProperty Λ[m+1,missing b j].ι p :=
        hp.mem _ (horn_ι_mem_innerHornInclusions lo up)
      exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩
  · intro X Y p hp m
    constructor
    intro a g sq
    obtain ⟨z,hz,hp'⟩ := extend p true a g sq.w (by
      intro j l w _ _ s
      have : HasLiftingProperty Λ[m+1,missing true j].ι p :=
        hp m j.succ (Fin.succ_pos _)
      exact ⟨s.lift,s.fac_left,s.fac_right⟩)
    exact ⟨⟨⟨z,hz,hp'⟩⟩⟩

end JointFoundations.FND08
