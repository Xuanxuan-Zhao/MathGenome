import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationGammaModel
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBarRealizationComparison
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped Simplicial ZeroObject Classical

universe u

namespace KTheoryFoundations.Exact.StabilizationGammaModel

open StabilizationGammaModelSpec GroupCompletionHomologySpec ReducedBarSpec
open DerivedBarSegalComparisonSpec (powerProjection)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

section Coproducts

variable {E : Type u} [SmallCategory E] [HasZeroObject E]
variable {A B C : FinitePointed}

private abbrev value (X : SumDiagram E A) (s : Subsets A) : E := X.obj.of.obj s

private abbrev inc (X : SumDiagram E A) {s t : Subsets A} (h : s ≤ t) :
    value X s ⟶ value X t := X.obj.of.map (homOfLE h)

private abbrev inj (X : SumDiagram E A) (s : Subsets A) (a : s.val) :=
  inc X (singleton_le a)

@[reassoc] private theorem inc_comp (X : SumDiagram E A) {s t r : Subsets A}
    (h : s ≤ t) (k : t ≤ r) :
    inc X h ≫ inc X k = inc X (h.trans k) :=
  (X.obj.of.map_comp (homOfLE h) (homOfLE k)).symm

@[simp] private theorem inc_refl (X : SumDiagram E A) (s : Subsets A) :
    inc X (le_refl s) = 𝟙 _ := X.obj.of.map_id s

private def colim (X : SumDiagram E A) (s : Subsets A) :
    IsColimit (subsetCofan X.obj.of s) := (X.property.2 s).some

private def desc (X : SumDiagram E A) (s : Subsets A) {T : E}
    (g : ∀ a : s.val, value X (memberSingleton s a) ⟶ T) : value X s ⟶ T :=
  Cofan.IsColimit.desc (colim X s) g

@[reassoc (attr := simp)] private theorem inj_desc (X : SumDiagram E A) (s : Subsets A)
    {T : E} (g : ∀ a : s.val, value X (memberSingleton s a) ⟶ T) (a : s.val) :
    inj X s a ≫ desc X s g = g a :=
  Cofan.IsColimit.fac (colim X s) g a

private theorem hom_ext (X : SumDiagram E A) (s : Subsets A) {T : E}
    {f g : value X s ⟶ T} (h : ∀ a : s.val, inj X s a ≫ f = inj X s a ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (colim X s) f g h

private abbrev pre (f : A ⟶ B) (s : Subsets B) : Subsets A := (preimage f).obj s

private theorem fiber_le (f : A ⟶ B) (s : Subsets B) (y : s.val) :
    pre f (memberSingleton s y) ≤ pre f s := fun _ h ↦ singleton_le y h

private theorem intoFiber (f : A ⟶ B) (s : Subsets B) (x : (pre f s).val) :
    memberSingleton (pre f s) x ≤ pre f (memberSingleton s ⟨f.hom.toFun x.val, x.property⟩) := by
  intro a ha
  change a = x.val at ha
  subst a
  rfl

/-- Regroup the singleton injections by the image of their indices. -/
private def fiberColimit (X : SumDiagram E A) (f : A ⟶ B) (s : Subsets B) :
    IsColimit (subsetCofan (preimage f ⋙ X.obj.of) s) := by
  let d (T : E) (g : ∀ y : s.val, value X (pre f (memberSingleton s y)) ⟶ T) :
      value X (pre f s) ⟶ T :=
    desc X (pre f s) (fun x ↦ inc X (intoFiber f s x) ≫ g ⟨f.hom.toFun x.val, x.property⟩)
  have fac (T : E) (g : ∀ y : s.val, value X (pre f (memberSingleton s y)) ⟶ T)
      (y : s.val) : inc X (fiber_le f s y) ≫ d T g = g y := by
    apply hom_ext
    intro a
    let x : (pre f s).val := ⟨a.val, fiber_le f s y a.property⟩
    have h₁ : f.hom.toFun a.val = y.val := a.property
    have h₂ : (⟨f.hom.toFun x.val, x.property⟩ : s.val) = y := Subtype.ext h₁
    rw [← Category.assoc, inc_comp]
    change inj X (pre f s) x ≫ d T g = _
    simp only [d, inj_desc]
    have compat (z z' : s.val) (e : z = z')
        (hz : memberSingleton (pre f s) x ≤ pre f (memberSingleton s z))
        (hz' : memberSingleton (pre f s) x ≤ pre f (memberSingleton s z')) :
        inc X hz ≫ g z = inc X hz' ≫ g z' := by
      subst z'
      rfl
    exact compat _ _ h₂ _ (singleton_le a)
  refine Cofan.IsColimit.mk _ (fun t ↦ d t.pt t.inj) (fun t y ↦ fac _ _ y) ?_
  intro t m hm
  apply hom_ext
  intro x
  let y : s.val := ⟨f.hom.toFun x.val, x.property⟩
  change inj X (pre f s) x ≫ m = inj X (pre f s) x ≫ d _ t.inj
  calc
    _ = inc X (intoFiber f s x) ≫ inc X (fiber_le f s y) ≫ m := by
      rw [← Category.assoc, inc_comp]
    _ = _ := by
      have hh : inc X (fiber_le f s y) ≫ m = t.inj y := hm y
      rw [hh]
      simp only [d, inj_desc]
      rfl

private def pushObj (f : A ⟶ B) (X : SumDiagram E A) : SumDiagram E B :=
  ⟨⟨preimage f ⋙ X.obj.of⟩, X.property.1, fun s ↦ ⟨fiberColimit X f s⟩⟩

/-- A finite pointed map acts by inverse image on the subset diagrams. -/
def push (f : A ⟶ B) : SumDiagram E A ⥤ SumDiagram E B where
  obj := pushObj f
  map g := ObjectProperty.homMk
    (((Functor.whiskeringLeft (Subsets B) (Subsets A) E).obj (preimage f)).core.map g.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

def gammaCategories (E : Type u) [SmallCategory E] [HasZeroObject E] :
    GammaCategories E where
  push := push
  push_id _ := rfl
  push_comp _ _ := rfl
  pullback _ := rfl

end Coproducts

section SingletonEvaluation

variable {E : Type u} [SmallCategory E] [HasZeroObject E] {A : FinitePointed}

private abbrev Nonbase (A : FinitePointed) := {a : A.obj // a ≠ A.obj.point}

private def labelled (s : Subsets A) (a : s.val) : Nonbase A :=
  ⟨a.val, fun h ↦ s.property (by simpa only [← h] using a.property)⟩

private def nonbaseEnumeration {n : ℕ} (e : A.obj ≃ Option (Fin n))
    (he : e A.obj.point = none) : Fin n ≃ Nonbase A :=
  Equiv.ofBijective (enumeratedPoint e he) (by
    constructor
    · intro i j h
      exact Option.some.inj (e.symm.injective (congrArg Subtype.val h))
    · intro a
      obtain h | ⟨i, h⟩ := Option.eq_none_or_eq_some (e a.val)
      · exact (a.property (e.injective (h.trans he.symm))).elim
      · exact ⟨i, Subtype.ext (e.symm_apply_eq.mpr h.symm)⟩)

private def singletonIsoMap {X Y : SumDiagram E A}
    (g : ∀ a : Nonbase A, value X (singleton a.val a.property) ≅
      value Y (singleton a.val a.property)) : X.obj.of ≅ Y.obj.of := by
  let forward (s : Subsets A) : value X s ⟶ value Y s :=
    desc X s (fun a ↦ (g (labelled s a)).hom ≫ inj Y s a)
  let backwardMap (s : Subsets A) : value Y s ⟶ value X s :=
    desc Y s (fun a ↦ (g (labelled s a)).inv ≫ inj X s a)
  refine NatIso.ofComponents (fun s ↦
    { hom := forward s
      inv := backwardMap s
      hom_inv_id := by
        apply hom_ext X s
        intro a
        simp [forward, backwardMap, Category.assoc]
      inv_hom_id := by
        apply hom_ext Y s
        intro a
        simp [forward, backwardMap, Category.assoc] }) ?_
  intro s t f
  apply hom_ext X s
  intro a
  let b : t.val := ⟨a.val, (leOfHom f) a.property⟩
  change inj X s a ≫ inc X (leOfHom f) ≫ forward t =
    inj X s a ≫ forward s ≫ inc Y (leOfHom f)
  rw [← Category.assoc, inc_comp]
  change inj X t b ≫ forward t = _
  rw [show inj X t b ≫ forward t = _ from inj_desc X t _ b]
  rw [show inj X s a ≫ forward s ≫ inc Y (leOfHom f) = _ from
    inj_desc_assoc X s _ a _]
  rw [Category.assoc, inc_comp]
  rfl

private theorem singletonIsoMap_apply {X Y : SumDiagram E A}
    (g : ∀ a : Nonbase A, value X (singleton a.val a.property) ≅
      value Y (singleton a.val a.property)) (a : Nonbase A) :
    (singletonIsoMap g).hom.app (singleton a.val a.property) = (g a).hom := by
  apply hom_ext X
  intro b
  have hb : b.val = a.val := b.property
  change inj X _ b ≫ desc X _ _ = _
  rw [inj_desc]
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb' =>
      dsimp at hb
      subst b
      change (g ⟨a, ha⟩).hom ≫ inc Y (le_refl _) =
        inc X (le_refl _) ≫ (g ⟨a, ha⟩).hom
      simp

private theorem isoMap_ext {X Y : SumDiagram E A} {f g : X ⟶ Y}
    (h : ∀ a : Nonbase A,
      f.hom.iso.hom.app (singleton a.val a.property) =
        g.hom.iso.hom.app (singleton a.val a.property)) : f = g := by
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply NatTrans.ext
  funext s
  apply hom_ext X s
  intro a
  exact (f.hom.iso.hom.naturality (homOfLE (singleton_le a))).trans
    ((congrArg (· ≫ inj Y s a) (h (labelled s a))).trans
      (g.hom.iso.hom.naturality (homOfLE (singleton_le a))).symm)

private instance evalFaithful {n : ℕ} (e : A.obj ≃ Option (Fin n)) (he : e A.obj.point = none) :
    (eval (E := E) e he).Faithful where
  map_injective {X Y f g} h := by
    apply isoMap_ext
    intro a
    obtain ⟨i, rfl⟩ := (nonbaseEnumeration e he).surjective a
    exact congrArg (fun k : (eval e he).obj X ⟶ (eval e he).obj Y ↦ (k i).iso.hom) h

private instance evalFull {n : ℕ} (e : A.obj ≃ Option (Fin n)) (he : e A.obj.point = none) :
    (eval (E := E) e he).Full where
  map_surjective {X Y} f := by
    let d := nonbaseEnumeration e he
    let g (a : Nonbase A) : value X (singleton a.val a.property) ≅
        value Y (singleton a.val a.property) :=
      d.apply_symm_apply a ▸ (f (d.symm a)).iso
    refine ⟨ObjectProperty.homMk ⟨singletonIsoMap g⟩, ?_⟩
    funext i
    apply Core.hom_ext
    change (singletonIsoMap g).hom.app (singleton (d i).val (d i).property) = (f i).iso.hom
    rw [singletonIsoMap_apply g (d i)]
    let P (a : Nonbase A) := value X (singleton a.val a.property) ≅
      value Y (singleton a.val a.property)
    have compat (j : Fin n) (h : d j = d i) : (h ▸ (f j).iso : P (d i)) = (f i).iso := by
      obtain rfl := d.injective h
      rfl
    exact congrArg Iso.hom (compat _ (d.apply_symm_apply (d i)))

variable [HasFiniteCoproducts E]

private abbrev family (x : Nonbase A → Core E) (s : Subsets A) (a : s.val) : E :=
  (x (labelled s a)).of

private instance subsetFinite (s : Subsets A) : Finite s.val := by
  let : Finite A.obj := A.property
  infer_instance

private def chosenCofan (x : Nonbase A → Core E) (s : Subsets A) :
    Cofan (family x s) :=
  if h : s = empty A then
    Cofan.mk (0 : E) (fun a ↦ (show False from (show a.val ∈ (empty A).val from h ▸ a.property)).elim)
  else Cofan.mk (∐ family x s) (Sigma.ι (family x s))

private def chosenColim (x : Nonbase A → Core E) (s : Subsets A) :
    IsColimit (chosenCofan x s) := by
  unfold chosenCofan
  split
  · rename_i h
    refine Cofan.IsColimit.mk _ (fun t ↦ (isZero_zero E).to_ t.pt) ?_ ?_
    · intro t a
      exact (show False from (show a.val ∈ (empty A).val from h ▸ a.property)).elim
    · intro t m _
      exact (isZero_zero E).eq_of_src _ _
  · exact coproductIsCoproduct _

private def chosenMap (x : Nonbase A → Core E) {s t : Subsets A} (h : s ≤ t) :
    (chosenCofan x s).pt ⟶ (chosenCofan x t).pt :=
  Cofan.IsColimit.desc (chosenColim x s) (fun a ↦ (chosenCofan x t).inj ⟨a.val, h a.property⟩)

@[reassoc (attr := simp)] private theorem chosenInj_map (x : Nonbase A → Core E)
    {s t : Subsets A} (h : s ≤ t) (a : s.val) :
    (chosenCofan x s).inj a ≫ chosenMap x h = (chosenCofan x t).inj ⟨a.val, h a.property⟩ :=
  Cofan.IsColimit.fac (chosenColim x s) _ a

private def chosenDiagram (x : Nonbase A → Core E) : Subsets A ⥤ E where
  obj s := (chosenCofan x s).pt
  map f := chosenMap x (leOfHom f)
  map_id s := by
    apply Cofan.IsColimit.hom_ext (chosenColim x s)
    intro a
    simp
  map_comp f g := by
    apply Cofan.IsColimit.hom_ext (chosenColim x _)
    intro a
    simp

private def chosenSingleton (x : Nonbase A → Core E) (a : Nonbase A) :
    (x a).of ≅ (chosenCofan x (singleton a.val a.property)).pt where
  hom := (chosenCofan x (singleton a.val a.property)).inj ⟨a.val, rfl⟩
  inv := Cofan.IsColimit.desc (chosenColim x _) (fun b ↦ eqToHom
    (congrArg (fun k : Nonbase A ↦ (x k).of) (Subtype.ext (show b.val = a.val from b.property))))
  hom_inv_id := by
    rw [Cofan.IsColimit.fac]
    rfl
  inv_hom_id := by
    apply Cofan.IsColimit.hom_ext (chosenColim x _)
    intro b
    have hb : b = ⟨a.val, rfl⟩ := Subtype.ext b.property
    subst b
    rw [Cofan.IsColimit.fac_assoc]
    simp

private theorem chosenSingleton_inc (x : Nonbase A → Core E) (s : Subsets A) (a : s.val) :
    (chosenSingleton x (labelled s a)).hom ≫ (chosenDiagram x).map (homOfLE (singleton_le a)) =
      (chosenCofan x s).inj a :=
  chosenInj_map x (singleton_le a) ⟨a.val, rfl⟩

private def chosenSum (x : Nonbase A → Core E) : SumDiagram E A := by
  refine ⟨⟨chosenDiagram x⟩, ?_, ?_⟩
  · change (chosenCofan x (empty A)).pt = 0
    simp [chosenCofan]
  · intro s
    let d (t : Cofan (fun a : s.val ↦ (chosenDiagram x).obj (memberSingleton s a))) :=
      Cofan.IsColimit.desc (chosenColim x s) (fun a ↦
        (chosenSingleton x (labelled s a)).hom ≫ t.inj a)
    refine ⟨Cofan.IsColimit.mk _ d ?_ ?_⟩
    · intro t a
      apply (cancel_epi (chosenSingleton x (labelled s a)).hom).mp
      change _ ≫ (chosenDiagram x).map (homOfLE (singleton_le a)) ≫ d t = _
      rw [← Category.assoc, chosenSingleton_inc]
      exact Cofan.IsColimit.fac (chosenColim x s) _ a
    · intro t m hm
      apply Cofan.IsColimit.hom_ext (chosenColim x s)
      intro a
      rw [show (chosenCofan x s).inj a ≫ d t = _ from
        Cofan.IsColimit.fac (chosenColim x s) _ a, ← chosenSingleton_inc, Category.assoc]
      exact congrArg ((chosenSingleton x (labelled s a)).hom ≫ ·) (hm a)

private instance evalEssSurj {n : ℕ} (e : A.obj ≃ Option (Fin n)) (he : e A.obj.point = none) :
    (eval (E := E) e he).EssSurj where
  mem_essImage x := by
    let d := nonbaseEnumeration e he
    let y (a : Nonbase A) := x (d.symm a)
    refine ⟨chosenSum y, ⟨?_⟩⟩
    apply Pi.isoMk
    intro i
    exact Core.isoMk ((chosenSingleton y (d i)).symm ≪≫ eqToIso (by simp [y]))

instance evalIsEquivalence {n : ℕ} (e : A.obj ≃ Option (Fin n)) (he : e A.obj.point = none) :
    (eval (E := E) e he).IsEquivalence where

end SingletonEvaluation

section Circle

open private GroupCompletionHomologySpec.circleRestriction from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.GroupCompletionHomology

private theorem finTwo_cases (x : Fin 2) : x = 0 ∨ x = 1 :=
  if h : x = 0 then Or.inl h else Or.inr (Fin.eq_one_of_ne_zero _ h)

private theorem circle_surjective {n : SimplexCategory} (g : n ⟶ ⦋1⦌)
    {i j : Fin (n.len + 1)} (hi : g.toOrderHom i = 0) (hj : g.toOrderHom j = 1) :
    Function.Surjective g.toOrderHom := by
  intro x
  rcases finTwo_cases x with rfl | rfl
  · exact ⟨i, hi⟩
  · exact ⟨j, hj⟩

/-- The nonconstant simplex for the cut after vertex `i`. -/
def cut (n : ℕ) (i : Fin n) : CircleEdge ⦋n⦌ := by
  let g : ⦋n⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom
    { toFun := fun j ↦ if i.val < j.val then 1 else 0
      monotone' := by
        intro a b hab
        change (if i.val < a.val then (1 : Fin 2) else 0) ≤
          (if i.val < b.val then 1 else 0)
        split_ifs <;> omega }
  refine ⟨g, circle_surjective g (i := i.castSucc) (j := i.succ) ?_ ?_⟩
  · change (if i.val < i.val then (1 : Fin 2) else 0) = 0
    simp
  · change (if i.val < i.val + 1 then (1 : Fin 2) else 0) = 1
    simp

@[simp] theorem cut_apply {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    (cut n i).val.toOrderHom j = if i.val < j.val then 1 else 0 := rfl

private theorem cut_injective (n : ℕ) : Function.Injective (cut n) := by
  intro i j h
  have h₁ := congrArg (fun g : CircleEdge ⦋n⦌ ↦ g.val.toOrderHom i.succ) h
  have h₂ := congrArg (fun g : CircleEdge ⦋n⦌ ↦ g.val.toOrderHom j.succ) h
  simp only [cut_apply, Fin.val_succ, Nat.lt_succ_self, ite_true] at h₁ h₂
  apply Fin.ext
  split at h₁ <;> split at h₂ <;> simp_all; omega

private theorem cut_surjective (n : ℕ) : Function.Surjective (cut n) := by
  intro g
  have h : ∃ k : ℕ, ∃ j : Fin (n + 1), j.val = k ∧ g.val.toOrderHom j = 1 := by
    obtain ⟨j, hj⟩ := g.property 1
    exact ⟨j.val, j, rfl, hj⟩
  obtain ⟨j, hj, hj₁⟩ := Nat.find_spec h
  obtain ⟨a, ha⟩ := g.property 0
  have haj : a < j := by
    by_contra! nh
    have hc := g.val.toOrderHom.monotone nh
    rw [hj₁, ha] at hc
    exact (by decide : ¬(1 : Fin 2) ≤ 0) hc
  let i : Fin n := ⟨j.val - 1, by omega⟩
  refine ⟨i, Subtype.ext (SimplexCategory.Hom.ext _ _ ?_)⟩
  apply OrderHom.ext
  funext b
  change (cut n i).val.toOrderHom b = g.val.toOrderHom b
  rw [cut_apply]
  by_cases hb : i.val < b.val
  · rw [ite_eq_left hb]
    have hjb : j ≤ b := by change j.val ≤ b.val; dsimp [i] at hb; omega
    have hlo : (1 : Fin 2) ≤ g.val.toOrderHom b := hj₁ ▸ g.val.toOrderHom.monotone hjb
    have hhi : g.val.toOrderHom b ≤ (1 : Fin 2) := Fin.le_last _
    exact le_antisymm hlo hhi
  · rw [ite_eq_right hb]
    rcases finTwo_cases (g.val.toOrderHom b) with h0 | h1
    · exact h0.symm
    · have hh := Nat.find_min' h ⟨b, rfl, h1⟩
      dsimp [i] at hb
      omega

def circleEnumeration (n : ℕ) : (circleLevel ⦋n⦌).obj ≃ Option (Fin n) :=
  (Equiv.optionCongr (Equiv.ofBijective (cut n) ⟨cut_injective n, cut_surjective n⟩)).symm

@[simp] theorem circleEnumeration_point (n : ℕ) :
    circleEnumeration n (circleLevel ⦋n⦌).obj.point = none := rfl

theorem consecutiveInterval (n : ℕ) (i : Fin n) :
    interval ⦋n⦌ i.castSucc i.succ = singleton (some (cut n i)) (by intro h; cases h) := by
  apply Subtype.ext
  ext x
  constructor
  · rintro ⟨g, rfl, h₀, h₁⟩
    obtain ⟨j, rfl⟩ := cut_surjective n g
    rw [cut_apply] at h₀ h₁
    have h : j = i := by
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.val_succ] at h₀ h₁
      split at h₀ <;> split at h₁ <;> simp_all; omega
    subst j
    rfl
  · intro h
    have hx : x = some (cut n i) := h
    exact ⟨cut n i, hx, by simp, by simp⟩

private theorem cut_one (i : Fin 1) : cut 1 i = circleGenerator := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  apply Subtype.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext b
  change (cut 1 0).val.toOrderHom b = b
  fin_cases b <;> rfl

private theorem interval_diagonal (n : SimplexCategory) (i : Fin (n.len + 1)) :
    interval n i i = empty (circleLevel n) := by
  apply Subtype.ext
  ext x
  constructor
  · rintro ⟨g, rfl, h₀, h₁⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)
  · intro h
    exact h.elim

private theorem interval_cover {n : SimplexCategory} {i j k : Fin (n.len + 1)}
    (x : (interval n i k).val) : x.val ∈ (interval n i j).val ∨ x.val ∈ (interval n j k).val := by
  obtain ⟨g, hx, h₀, h₁⟩ := x.property
  rcases finTwo_cases (g.val.toOrderHom j) with h | h
  · exact Or.inr ⟨g, hx, h, h₁⟩
  · exact Or.inl ⟨g, hx, h₀, h⟩

private theorem interval_disjoint {n : SimplexCategory} {i j k : Fin (n.len + 1)}
    {x : (circleLevel n).obj} :
    x ∈ (interval n i j).val → x ∈ (interval n j k).val → False := by
  rintro ⟨g, rfl, _, hg⟩ ⟨g', h, hg', _⟩
  obtain rfl := Option.some.inj h
  exact (by decide : (0 : Fin 2) ≠ 1) (hg'.symm.trans hg)

theorem preimageInterval {m n : SimplexCategory} (f : m ⟶ n)
    (i j : Fin (m.len + 1)) :
    (preimage (circle.map f.op)).obj (interval m i j) = interval n (f.toOrderHom i) (f.toOrderHom j) := by
  apply Subtype.ext
  ext (x : Option (CircleEdge n))
  cases x with
  | none =>
    change (none : Option (CircleEdge m)) ∈ (interval m i j).val ↔
      (none : Option (CircleEdge n)) ∈ (interval n _ _).val
    exact ⟨fun h ↦ ((interval m i j).property h).elim,
      fun h ↦ ((interval n _ _).property h).elim⟩
  | some g =>
    change GroupCompletionHomologySpec.circleRestriction f (some g) ∈ (interval m i j).val ↔
      some g ∈ (interval n (f.toOrderHom i) (f.toOrderHom j)).val
    change (if h : Function.Surjective (f ≫ g.val).toOrderHom then
      some (⟨f ≫ g.val, h⟩ : CircleEdge m) else none) ∈ (interval m i j).val ↔ _
    by_cases h : Function.Surjective (f ≫ g.val).toOrderHom
    · rw [dite_eq_left h]
      constructor
      · rintro ⟨a, ha, h₀, h₁⟩
        obtain rfl := Option.some.inj ha
        exact ⟨g, rfl, h₀, h₁⟩
      · rintro ⟨a, ha, h₀, h₁⟩
        obtain rfl := Option.some.inj ha
        exact ⟨⟨f ≫ g.val, h⟩, rfl, h₀, h₁⟩
    · rw [dite_eq_right h]
      constructor
      · exact fun hn ↦ ((interval m i j).property hn).elim
      · rintro ⟨a, ha, h₀, h₁⟩
        obtain rfl := Option.some.inj ha
        exact (h (circle_surjective (f ≫ g.val) (i := i) (j := j) h₀ h₁)).elim

end Circle

section IntervalRows

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
variable {A B : FinitePointed} {n m : SimplexCategory}

open scoped KTheoryFoundations.Stabilization

private theorem biprodDesc_isIso (X : SumDiagram E A) {s t r : Subsets A}
    (l : s ≤ r) (q : t ≤ r) (cover : ∀ x : r.val, x.val ∈ s.val ∨ x.val ∈ t.val)
    (apart : ∀ x, x ∈ s.val → x ∉ t.val) :
    IsIso (biprod.desc (inc X l) (inc X q)) := by
  let v : value X r ⟶ value X s ⊞ value X t :=
    desc X r fun x ↦ if h : x.val ∈ s.val then
      inc X (singleton_le (s := s) ⟨x.val, h⟩) ≫ biprod.inl
    else inc X (singleton_le (s := t) ⟨x.val, (cover x).resolve_left h⟩) ≫ biprod.inr
  refine ⟨⟨v, ?_, ?_⟩⟩
  · apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.comp_id]
      apply hom_ext X s
      intro a
      rw [← Category.assoc, inc_comp]
      let x : r.val := ⟨a.val, l a.property⟩
      change inj X r x ≫ v = _
      rw [show inj X r x ≫ v = _ from inj_desc X r _ x, dite_eq_left a.property]
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      apply hom_ext X t
      intro a
      rw [← Category.assoc, inc_comp]
      let x : r.val := ⟨a.val, q a.property⟩
      have h : x.val ∉ s.val := fun h ↦ apart x.val h a.property
      change inj X r x ≫ v = _
      rw [show inj X r x ≫ v = _ from inj_desc X r _ x, dite_eq_right h]
  · apply hom_ext X r
    intro x
    rw [← Category.assoc, show inj X r x ≫ v = _ from inj_desc X r _ x, Category.comp_id]
    split
    · rw [Category.assoc, biprod.inl_desc, inc_comp]
    · rw [Category.assoc, biprod.inr_desc, inc_comp]

/-- Subsets for the intervals of a simplex, with adjacent intervals forming
a disjoint decomposition of their concatenation. -/
private structure Intervals (A : FinitePointed) (n : SimplexCategory) where
  set : Fin (n.len + 1) → Fin (n.len + 1) → Subsets A
  diagonal : ∀ i, set i i = empty A
  left : ∀ {i j k}, j ≤ k → set i j ≤ set i k
  right : ∀ {i j k}, i ≤ j → set j k ≤ set i k
  cover : ∀ {i j k} (x : (set i k).val), x.val ∈ (set i j).val ∨ x.val ∈ (set j k).val
  disjoint : ∀ {i j k} (x : A.obj), x ∈ (set i j).val → x ∉ (set j k).val

private def circleIntervals (n : SimplexCategory) : Intervals (circleLevel n) n where
  set := interval n
  diagonal := interval_diagonal n
  left := firstInclusion
  right := secondInclusion
  cover := interval_cover
  disjoint := fun _ ↦ interval_disjoint

private def Intervals.pull (I : Intervals B n) (f : A ⟶ B) : Intervals A n where
  set i j := pre f (I.set i j)
  diagonal i := by rw [I.diagonal]; rfl
  left h := fun _ h' ↦ I.left h h'
  right h := fun _ h' ↦ I.right h h'
  cover x := I.cover ⟨f.hom.toFun x.val, x.property⟩
  disjoint x := I.disjoint (f.hom.toFun x)

private def Intervals.restrict (I : Intervals A n) (f : m ⟶ n) : Intervals A m where
  set i j := I.set (f.toOrderHom i) (f.toOrderHom j)
  diagonal i := I.diagonal (f.toOrderHom i)
  left h := I.left (f.toOrderHom.monotone h)
  right h := I.right (f.toOrderHom.monotone h)
  cover x := I.cover x
  disjoint x := I.disjoint x

private theorem Intervals.ext_set {I J : Intervals A n} (h : I.set = J.set) : I = J := by
  cases I
  cases J
  cases h
  rfl

private def Intervals.join (I : Intervals A n) (X : SumDiagram E A)
    {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k) :
    (⟨value X (I.set i j)⟩ : Core E) ⊗ ⟨value X (I.set j k)⟩ ⟶ ⟨value X (I.set i k)⟩ :=
  letI := biprodDesc_isIso X (I.left h') (I.right h) I.cover I.disjoint
  ⟨asIso (biprod.desc (inc X (I.left h')) (inc X (I.right h)))⟩

private def Intervals.string (I : Intervals A n) (X : SumDiagram E A) :
    MonoidalString (Core E) n where
  obj {i j} _ := ⟨value X (I.set i j)⟩
  diag i := congrArg Core.mk ((congrArg (value X) (I.diagonal i)).trans X.property.1)
  join := I.join X
  join_iso _ _ := inferInstance
  unit_left {i j} h := by
    apply Core.hom_ext
    change biprod.map _ (𝟙 _) ≫ biprod.desc (inc X (I.left h)) (inc X (le_refl (I.set i j))) =
      biprod.snd
    apply biprod.hom_ext'
    · exact (isZero_zero E).eq_of_src _ _
    · simp
  unit_right {i j} h := by
    apply Core.hom_ext
    change biprod.map (𝟙 _) _ ≫ biprod.desc (inc X (le_refl (I.set i j))) (inc X (I.right h)) =
      biprod.fst
    apply biprod.hom_ext'
    · simp
    · exact (isZero_zero E).eq_of_src _ _
  assoc {i j k l} h h' h'' := by
    apply Core.hom_ext
    change
      biprod.map (biprod.desc (inc X (I.left h')) (inc X (I.right h))) (𝟙 _) ≫
        biprod.desc (inc X (I.left h'')) (inc X (I.right (h.trans h'))) =
      (biprod.associator _ _ _).hom ≫
        biprod.map (𝟙 _) (biprod.desc (inc X (I.left h'')) (inc X (I.right h'))) ≫
        biprod.desc (inc X (I.left (h'.trans h''))) (inc X (I.right h))
    rw [KTheoryFoundations.Specs.C07.assoc_as_desc]
    apply biprod.hom_ext'
    · apply biprod.hom_ext' <;> simp [Category.assoc, inc_comp]
    · simp [Category.assoc, inc_comp]

private theorem diagram_naturality {X Y : SumDiagram E A} (f : X ⟶ Y)
    {s t : Subsets A} (h : s ≤ t) :
    inc X h ≫ f.hom.iso.hom.app t = f.hom.iso.hom.app s ≫ inc Y h :=
  f.hom.iso.hom.naturality (homOfLE h)

private def Intervals.functor (I : Intervals A n) :
    SumDiagram E A ⥤ MonoidalString (Core E) n where
  obj := I.string
  map {X Y} f :=
    { app := fun {i j} _ ↦ ⟨f.hom.iso.app (I.set i j)⟩
      diag_comm := by
        intro i
        apply Core.hom_ext
        exact (isZero_zero E).eq_of_src _ _
      join_comm := by
        intro i j k h h'
        apply Core.hom_ext
        change biprod.map _ _ ≫ biprod.desc (inc Y (I.left h')) (inc Y (I.right h)) =
          biprod.desc (inc X (I.left h')) (inc X (I.right h)) ≫ f.hom.iso.hom.app (I.set i k)
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
          exact (diagram_naturality f (I.left (i := i) h')).symm
        · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
          exact (diagram_naturality f (I.right (k := k) h)).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem Intervals.functor_pull (I : Intervals B n) (f : A ⟶ B) :
    (I.pull f).functor (E := E) = push f ⋙ I.functor := rfl

private theorem Intervals.functor_restrict (I : Intervals A n) (f : m ⟶ n) :
    (I.restrict f).functor (E := E) = I.functor ⋙ MonoidalString.restrict f := rfl

private def categoricalRows (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :
    circle ⋙ (gammaCategories E).toCat ⟶ monoidalBarCategories (Core E) where
  app n := (circleIntervals n.unop).functor.toCatHom
  naturality {n m} f := by
    change Functor.toCatHom (push (circle.map f) ⋙ (circleIntervals m.unop).functor) =
      Functor.toCatHom ((circleIntervals n.unop).functor ⋙ MonoidalString.restrict f.unop)
    rw [← Intervals.functor_pull, ← Intervals.functor_restrict]
    have h : (circleIntervals m.unop).pull (circle.map f) =
        (circleIntervals n.unop).restrict f.unop := by
      apply Intervals.ext_set
      funext i j
      exact preimageInterval f.unop i j
    rw [h]

private def evaluateSubsets {ι : Type} (s : ι → Subsets A) :
    SumDiagram E A ⥤ (ι → Core E) :=
  Functor.pi' fun i ↦ forgetDiagram E A ⋙ ((evaluation (Subsets A) E).obj (s i)).core

private theorem row_eval (n : ℕ) :
    (circleIntervals ⦋n⦌).functor (E := E) ⋙ MonoidalString.eval n =
      eval (circleEnumeration n) (circleEnumeration_point n) := by
  change evaluateSubsets (fun i : Fin n ↦ interval ⦋n⦌ i.castSucc i.succ) =
    evaluateSubsets (fun i : Fin n ↦ singleton
      (enumeratedPoint (circleEnumeration n) (circleEnumeration_point n) i).val
      (enumeratedPoint (circleEnumeration n) (circleEnumeration_point n) i).property)
  congr 1
  funext i
  exact consecutiveInterval n i

private instance rowEquivalence (n : SimplexCategory) :
    ((circleIntervals n).functor (E := E)).IsEquivalence := by
  obtain ⟨k⟩ := n
  have : ((circleIntervals ⦋k⦌).functor (E := E) ⋙ MonoidalString.eval k).IsEquivalence := by
    rw [row_eval]
    infer_instance
  exact Functor.isEquivalence_of_comp_right _ (MonoidalString.eval k)

def intervalComparison (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E] :
    IntervalComparison (gammaCategories E) where
  rows := categoricalRows E
  equivalence n := rowEquivalence n.unop
  intervalObj _ _ _ _ _ := rfl
  intervalMap := by intros; rfl
  join_eq := by intros; rfl

end IntervalRows

section GammaSpace

variable {E : Type u} [SmallCategory E] [HasZeroObject E] [HasFiniteCoproducts E]
variable {A : FinitePointed}

open ReducedBarRealizationComparisonSpec
open private realizedNerveEquivalence realizedIso_weakEquivalence realizedComp_weakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

private theorem zeroSet (s : Subsets (circleLevel ⦋0⦌)) : s = empty _ := by
  apply Subtype.ext
  ext x
  cases x with
  | none => exact ⟨fun h ↦ (s.property h).elim, False.elim⟩
  | some g =>
    obtain ⟨i, _⟩ := cut_surjective 0 g
    exact Fin.elim0 i

omit [HasFiniteCoproducts E] in
private theorem zeroValue (X : SumDiagram E (circleLevel ⦋0⦌)) (s : Subsets (circleLevel ⦋0⦌)) :
    value X s = 0 :=
  (congrArg (value X) (zeroSet s)).trans X.property.1

private instance zeroDiagramUnique : Unique (SumDiagram E (circleLevel ⦋0⦌)) where
  default := chosenSum (fun _ ↦ ⟨0⟩)
  uniq X := by
    let Y : SumDiagram E (circleLevel ⦋0⦌) := chosenSum (fun _ ↦ ⟨0⟩)
    change X = Y
    apply ObjectProperty.FullSubcategory.ext
    apply congrArg Core.mk
    let h (s : Subsets (circleLevel ⦋0⦌)) : value X s = value Y s :=
      (zeroValue X s).trans (zeroValue Y s).symm
    refine CategoryTheory.Functor.ext h ?_
    intro s t f
    exact (show IsZero (value X s) from (zeroValue X s).symm ▸ isZero_zero E).eq_of_src _ _

private instance zeroDiagramHomSubsingleton (X Y : SumDiagram E (circleLevel ⦋0⦌)) :
    Subsingleton (X ⟶ Y) where
  allEq f g := by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply NatTrans.ext
    funext s
    exact (show IsZero (value X s) from (zeroValue X s).symm ▸ isZero_zero E).eq_of_src _ _

private abbrev reducedGamma (k : SimplexCategoryᵒᵖ) :
    Unique (((gammaCategories E).diagram.obj (circleLevel ⦋0⦌)).obj k) := by
  change Unique (ComposableArrows (SumDiagram E (circleLevel ⦋0⦌)) k.unop.len)
  refine ⟨⟨(Functor.const _).obj default⟩, ?_⟩
  intro F
  exact CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem preimage_select (a : A.obj) (ha : a ≠ A.obj.point) :
    (preimage (selectPoint a ha)).obj (singleton (some circleGenerator) (by intro h; cases h)) =
      singleton a ha := by
  apply Subtype.ext
  ext b
  change (if b = a then some circleGenerator else none) = some circleGenerator ↔ b = a
  split <;> simp_all

omit [HasFiniteCoproducts E] in
theorem projectionTuple_eval {n : ℕ} (e : A.obj ≃ Option (Fin n))
    (he : e A.obj.point = none) :
    projectionTuple (gammaCategories E) e he ⋙ Functor.pi (fun _ : Fin n ↦ oneEval (E := E)) =
      eval e he := by
  let D (s : Fin n → Subsets A) : SumDiagram E A ⥤ (Fin n → Core E) :=
    Functor.pi' fun i ↦ forgetDiagram E A ⋙ ((evaluation (Subsets A) E).obj (s i)).core
  change D (fun i ↦ (preimage (selectPoint (enumeratedPoint e he i).val
      (enumeratedPoint e he i).property)).obj (singleton (some circleGenerator) _)) =
    D (fun i ↦ singleton (enumeratedPoint e he i).val (enumeratedPoint e he i).property)
  exact congrArg D (funext fun i ↦ preimage_select _ _)

omit [HasFiniteCoproducts E] in
private theorem eval_one :
    eval (E := E) (circleEnumeration 1) (circleEnumeration_point 1) ⋙
      Pi.eval (fun _ : Fin 1 ↦ Core E) 0 = oneEval := by
  let D (s : Subsets (circleLevel ⦋1⦌)) : SumDiagram E (circleLevel ⦋1⦌) ⥤ Core E :=
    forgetDiagram E _ ⋙ ((evaluation (Subsets (circleLevel ⦋1⦌)) E).obj s).core
  change D (singleton (A := circleLevel ⦋1⦌) (some (cut 1 0)) _) =
    D (singleton (A := circleLevel ⦋1⦌) (some circleGenerator) _)
  apply congrArg D
  apply Subtype.ext
  change ({some (cut 1 0)} : Set (Option (CircleEdge ⦋1⦌))) = {some circleGenerator}
  rw [cut_one]

instance oneEvalEquivalence : (oneEval (E := E)).IsEquivalence := by
  rw [← eval_one]
  let : (Pi.eval (fun _ : Fin 1 ↦ Core E) 0).IsEquivalence :=
    (MonoidalString.finOneEquivalence (Core E)).isEquivalence_functor
  infer_instance

private instance projectionTupleEquivalence {n : ℕ} (e : A.obj ≃ Option (Fin n))
    (he : e A.obj.point = none) : (projectionTuple (gammaCategories E) e he).IsEquivalence := by
  have h : (projectionTuple (gammaCategories E) e he ⋙
      Functor.pi (fun _ : Fin n ↦ oneEval (E := E))).IsEquivalence := by
    rw [projectionTuple_eval]
    infer_instance
  exact Functor.isEquivalence_of_comp_right _ (Functor.pi (fun _ : Fin n ↦ oneEval (E := E)))

omit [HasFiniteCoproducts E] in
theorem gammaSegal_projection {n : ℕ} (e : A.obj ≃ Option (Fin n))
    (he : e A.obj.point = none) (i : Fin n) :
    gammaSegalMap (gammaCategories E).diagram e he ≫
      powerProjection ((gammaCategories E).diagram.obj (circleLevel ⦋1⦌)) i =
    nerveMap ((gammaCategories E).push
      (selectPoint (enumeratedPoint e he i).val (enumeratedPoint e he i).property)) := rfl

omit [HasFiniteCoproducts E] in
theorem gammaSegal_factorization (hp : nervePowerIso_projection.{u}) {n : ℕ}
    (e : A.obj ≃ Option (Fin n)) (he : e A.obj.point = none) :
    gammaSegalMap (gammaCategories E).diagram e he =
      nerveMap (projectionTuple (gammaCategories E) e he) ≫
        (nervePowerIso (SumDiagram E (circleLevel ⦋1⦌)) n).hom := by
  let G := gammaCategories E
  let ePower := nervePowerIso (SumDiagram E (circleLevel ⦋1⦌)) n
  have h (i : Fin n) : gammaSegalMap G.diagram e he ≫
      powerProjection (G.diagram.obj (circleLevel ⦋1⦌)) i =
      (nerveMap (projectionTuple G e he) ≫ ePower.hom) ≫
        powerProjection (G.diagram.obj (circleLevel ⦋1⦌)) i := by
    rw [Category.assoc]
    exact (gammaSegal_projection e he i).trans
      ((congrArg (nerveMap (projectionTuple G e he) ≫ ·)
        (hp (SumDiagram E (circleLevel ⦋1⦌)) n i)).symm)
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro a
  funext i
  exact congrArg (fun q : G.diagram.obj A ⟶ G.diagram.obj (circleLevel ⦋1⦌) ↦ q.app k a) (h i)

/-- The nerve of the sum-diagram categories is reduced and special. -/
def coreGammaSpace (hp : nervePowerIso_projection.{u}) : CommutativeMonoidalSpace.{u} where
  diagram := (gammaCategories E).diagram
  reduced := reducedGamma
  special A n e he := by
    rw [gammaSegal_factorization hp]
    exact realizedComp_weakEquivalence _ _
      (realizedNerveEquivalence (projectionTuple (gammaCategories E) e he))
      (realizedIso_weakEquivalence _)

end GammaSpace

/-- A cut belongs to an interval precisely when its index lies in the half-open range. -/
theorem cut_mem_interval {n : ℕ} (i j : Fin (n + 1)) (a : Fin n) :
    some (cut n a) ∈ (interval ⦋n⦌ i j).val ↔ i.val ≤ a.val ∧ a.val < j.val := by
  constructor
  · rintro ⟨g, hg, h₀, h₁⟩
    obtain rfl := Option.some.inj hg
    simp only [cut_apply] at h₀ h₁
    constructor
    · by_contra! h
      simp [h] at h₀
    · by_contra! h
      simp [Nat.not_lt_of_ge h] at h₁
  · rintro ⟨hi, hj⟩
    exact ⟨cut n a, rfl, by simp [Nat.not_lt_of_ge hi], by simp [hj]⟩

private theorem oneInterval :
    interval ⦋1⦌ 0 1 = singleton (some circleGenerator) (by intro h; cases h) := by
  have h := consecutiveInterval 1 0
  apply Subtype.ext
  exact (congrArg Subtype.val h).trans
    (congrArg (fun g : CircleEdge ⦋1⦌ ↦ ({some g} : Set (Option (CircleEdge ⦋1⦌)))) (cut_one 0))

/-- Evaluation of a restricted row on its unique edge uses this preimage. -/
theorem circleEdge_preimage {n : ℕ} (f : ⦋1⦌ ⟶ ⦋n⦌) :
    (preimage (circle.map f.op)).obj (singleton (some circleGenerator) (by intro h; cases h)) =
      interval ⦋n⦌ (f.toOrderHom 0) (f.toOrderHom 1) := by
  rw [← oneInterval]
  exact preimageInterval f 0 1

private theorem circleOne_cases (x : (circleLevel ⦋1⦌).obj) :
    x = none ∨ x = some circleGenerator := by
  cases x with
  | none => exact Or.inl rfl
  | some g =>
    obtain ⟨i, rfl⟩ := cut_surjective 1 g
    exact Or.inr (congrArg some (cut_one i))

/-- The consecutive-edge maps in the circle are exactly the pointed singleton projections. -/
theorem circle_consecutiveEdge (n : ℕ) (i : Fin n) :
    circle.map (SimplexCategory.mkOfSucc i).op =
      selectPoint (some (cut n i)) (by intro h; cases h) := by
  have hs := (circleEdge_preimage (SimplexCategory.mkOfSucc i)).trans (consecutiveInterval n i)
  apply ObjectProperty.hom_ext
  apply Pointed.Hom.ext
  funext x
  have hx := Set.ext_iff.mp (congrArg Subtype.val hs) x
  change (circle.map (SimplexCategory.mkOfSucc i).op).hom.toFun x = some circleGenerator ↔
    x = some (cut n i) at hx
  change (circle.map (SimplexCategory.mkOfSucc i).op).hom.toFun x =
    (if x = some (cut n i) then some circleGenerator else none)
  by_cases h : x = some (cut n i)
  · rw [ite_eq_left h]
    exact hx.mpr h
  · rw [ite_eq_right h]
    exact (circleOne_cases _).resolve_right (h ∘ hx.mp)

/-- The outer faces of a two-simplex select its two singleton summands. -/
theorem circle_degreeTwo_projections :
    circle.map (SimplexCategory.δ (2 : Fin 3)).op =
        selectPoint (some (cut 2 0)) (by intro h; cases h) ∧
    circle.map (SimplexCategory.δ (0 : Fin 3)).op =
        selectPoint (some (cut 2 1)) (by intro h; cases h) := by
  constructor
  · rw [show SimplexCategory.δ (2 : Fin 3) = SimplexCategory.mkOfSucc (0 : Fin 2) by decide]
    exact circle_consecutiveEdge 2 0
  · rw [show SimplexCategory.δ (0 : Fin 3) = SimplexCategory.mkOfSucc (1 : Fin 2) by decide]
    exact circle_consecutiveEdge 2 1

/-- The middle face of a two-simplex evaluates on both summands. Its two
inclusions are the adjacent-interval inclusions of `IntervalComparison.join_eq`. -/
theorem circle_degreeTwo_middle :
    (preimage (circle.map (SimplexCategory.δ (1 : Fin 3)).op)).obj
        (singleton (some circleGenerator) (by intro h; cases h)) =
      (⟨{x | x ≠ (circleLevel ⦋2⦌).obj.point}, by simp⟩ : Subsets (circleLevel ⦋2⦌)) := by
  rw [circleEdge_preimage]
  change interval ⦋2⦌ 0 2 = _
  apply Subtype.ext
  ext x
  cases x with
  | none => exact ⟨fun h ↦ ((interval ⦋2⦌ 0 2).property h).elim, fun h ↦ (h rfl).elim⟩
  | some g =>
    obtain ⟨i, rfl⟩ := cut_surjective 2 g
    constructor
    · intro _ h
      cases h
    · intro _
      exact (cut_mem_interval 0 2 i).mpr ⟨Nat.zero_le _, i.isLt⟩

open scoped KTheoryFoundations.Stabilization in
/-- The categorical bar comparison evaluates the first row at the circle generator. -/
theorem intervalComparison_firstRow (E : Type u) [SmallCategory E] [Preadditive E]
    [HasFiniteBiproducts E] :
    ((intervalComparison E).rows.app (op ⦋1⦌)).toFunctor ⋙ MonoidalString.evalOne (Core E) =
      oneEval := by
  change ((circleIntervals ⦋1⦌).functor ⋙ MonoidalString.eval 1) ⋙
    Pi.eval (fun _ : Fin 1 ↦ Core E) 0 = oneEval
  rw [row_eval]
  exact eval_one

private theorem monoidalStruct_injective {E : Type u} [SmallCategory E]
    {M N : MonoidalCategory E} (h : M.toMonoidalCategoryStruct = N.toMonoidalCategoryStruct) :
    M = N := by
  cases M
  cases N
  cases h
  rfl

/-- The subset-sum Γ-model, under the ordered upstream comparison premises. -/
theorem coreGammaComparison_conditional.{w}
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.barLoopCW.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.barLoopMap_hasHomotopyInverse.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.barLoopWhitehead.{w,w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.classifyingModelHomotopy.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.classifyingPowerComparison.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.classifyingProductComparison.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.compareMonoidalClassifyingSpaces.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.completionMap_of_rowEquivalences.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.diagonalBarComparison.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.diagonalBarComparison_natural.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.monoidalClassifyingUnit_hasHomotopyInverse.{w})
    (_ : KTheoryFoundations.ReducedBarRealizationComparisonSpec.monoidalClassifyingUnit_natural.{w})
    (hp : KTheoryFoundations.ReducedBarRealizationComparisonSpec.nervePowerIso_projection.{w})
    : StabilizationGammaModelSpec.coreGammaComparison.{w} := by
  intro E _ _ _ M hM
  have h : M = KTheoryFoundations.Stabilization.coreMonoidal := monoidalStruct_injective hM
  subst M
  refine ⟨gammaCategories E, coreGammaSpace (E := E) hp, intervalComparison E, rfl, ?_⟩
  intro A n e he
  exact ⟨inferInstance, projectionTuple_eval e he, gammaSegal_factorization hp e he,
    gammaSegal_projection e he⟩

end KTheoryFoundations.Exact.StabilizationGammaModel

universe v8_closure_73c4fd3a2ab70a76_u0
theorem _root_.«KTheoryFoundations».«Exact».«StabilizationGammaModel».«coreGammaComparison» : _root_.«KTheoryFoundations».«StabilizationGammaModelSpec».«coreGammaComparison».{v8_closure_73c4fd3a2ab70a76_u0} :=
  @_root_.«KTheoryFoundations».«Exact».«StabilizationGammaModel».«coreGammaComparison_conditional».{v8_closure_73c4fd3a2ab70a76_u0} (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«barLoopCW».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«barLoopMap_hasHomotopyInverse».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«barLoopWhitehead».{v8_closure_73c4fd3a2ab70a76_u0, v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«classifyingModelHomotopy».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«classifyingPowerComparison».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«classifyingProductComparison».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«compareMonoidalClassifyingSpaces».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«completionMap_of_rowEquivalences».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«diagonalBarComparison».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«diagonalBarComparison_natural».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«monoidalClassifyingUnit_hasHomotopyInverse».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«monoidalClassifyingUnit_natural».{v8_closure_73c4fd3a2ab70a76_u0}) (@_root_.«KTheoryFoundations».«Topology».«ReducedBarRealizationComparison».«nervePowerIso_projection».{v8_closure_73c4fd3a2ab70a76_u0})
