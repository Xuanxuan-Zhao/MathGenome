import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.PowersetExtension
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Ultrafilter
import Batteries.Tactic.OpenPrivate

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace JointFoundations.BooleanProof
open private satEx satAnd satMem satEval satExact binF satBin from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01
open private satOr satNot from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Ultrafilter
open private FND02.power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local prefix:max "u" => Option.some

private theorem satAllIn (s : α → M) (a : α) (p : FND02.Form (Option α)) :
    satisfies E (ball a p) s ↔ ∀ x, E x (s a) → satisfies E p (fun i => i.elim x s) := by
  let := interpret E
  simp only [satisfies,ball,FND02.univClause,FirstOrder.Language.Formula.realize_imp]
  rfl

private theorem satSomeIn (s : α → M) (a : α) (p : FND02.Form (Option α)) :
    satisfies E (bex a p) s ↔ ∃ x, E x (s a) ∧ satisfies E p (fun i => i.elim x s) := by
  simp only [bex,satEx,satAnd,satMem,Option.elim]

private theorem interSet (H : modelsZF E) (a b : M) :
    ∃ c, ∀ x, E x c ↔ E x a ∧ E x b := by
  have q := (FND02.exactSubset E H (mem v0 (u 0)) (fun _ : Fin 1 => b) a).exists
  simp only [satMem,Option.elim] at q
  exact q

private theorem splitPower (H : modelsZF E) {W U a b : M} (h : powerUltrafilter E W U)
    (ha : boolSubset E a W) (hb : boolSubset E b W)
    (cover : ∃ d, E d U ∧ ∀ t, E t d → E t a ∨ E t b) : E a U ∨ E b U := by
  classical
  by_cases hit : ∀ d, E d U → ∃ t, E t d ∧ E t a
  · left
    obtain ⟨P,hP⟩ := FND02.power H W
    obtain ⟨V,hV⟩ := (FND02.exactSubset E H (n := 2)
      (bex (u 0) (ball v0 ((mem v0 (u u u 1) ⊓ (mem v0 v2).not).not))) ![U,a] P).exists
    have hv (c) : E c V ↔ boolSubset E c W ∧
        ∃ d, E d U ∧ ∀ t, E t d → E t a → E t c := by
      rw [hV,hP]
      simp only [satSomeIn,satAllIn,satNot,satAnd,satMem,Option.elim,not_and,not_not]
      rfl
    have inc : boolSubset E U V := fun c hc =>
      (hv c).mpr ⟨h.1.1.1 c hc,c,hc,fun _ ht _ => ht⟩
    have sub : ∀ c, E c V → boolSubset E c W := fun c hc => ((hv c).mp hc).1
    have p : properPowerFilter E W V := by
      refine ⟨⟨sub,inc W h.1.1.2.1,?_,?_⟩,?_⟩
      · intro c e hc he ce
        obtain ⟨_,d,hd,k⟩ := (hv c).mp hc
        exact (hv e).mpr ⟨he,d,hd,fun t ht ht' => ce t (k t ht ht')⟩
      · intro c e hc he
        obtain ⟨sc,d,hd,k⟩ := (hv c).mp hc
        obtain ⟨_,f,hf,l⟩ := (hv e).mp he
        obtain ⟨r,hr,g⟩ := h.1.1.2.2.2 d f hd hf
        obtain ⟨s,hs⟩ := interSet H c e
        exact ⟨s,(hv s).mpr ⟨fun t ht => sc t ((hs t).mp ht).1,r,hr,fun t ht ht' =>
          (hs t).mpr ⟨k t ((g t).mp ht).1 ht',l t ((g t).mp ht).2 ht'⟩⟩,hs⟩
      · intro c hc
        obtain ⟨_,d,hd,k⟩ := (hv c).mp hc
        obtain ⟨t,ht,ht'⟩ := hit d hd
        exact ⟨t,k t ht ht'⟩
    rw [← h.2 V p inc]
    exact (hv a).mpr ⟨ha,W,h.1.1.2.1,fun _ _ ht => ht⟩
  · right
    push Not at hit
    obtain ⟨d,hd,k⟩ := hit
    obtain ⟨e,he,l⟩ := cover
    obtain ⟨r,hr,g⟩ := h.1.1.2.2.2 d e hd he
    exact h.1.1.2.2.1 r b hr hb fun t ht =>
      (l t ((g t).mp ht).2).resolve_left (k t ((g t).mp ht).1)

-- Every condition has a refinement whose entire lower cone lies in a.
-- Two such requirements can be met successively by transitivity.
private def large (E : M → M → Prop) (W m a : M) :=
  ∀ x, E x W → ∃ y, E y W ∧ boolLE E m y x ∧
    ∀ t, E t W → boolLE E m t y → E t a

private theorem denseUltra (H : modelsZF E) (ext : powerFilterExtension E)
    (W m : M) (ne : ∃ t, E t W)
    (re : ∀ x, E x W → boolLE E m x x)
    (tr : ∀ x y t, E x W → E y W → E t W → boolLE E m x y →
      boolLE E m y t → boolLE E m x t) :
    ∃ U, powerUltrafilter E W U ∧ ∀ a, boolSubset E a W → large E W m a → E a U := by
  obtain ⟨P,hP⟩ := FND02.power H W
  obtain ⟨G,hG⟩ := (FND02.exactSubset E H (n := 2)
    (ball (u 0) (bex (u u 0) (binF (u u u 1) v0 v1 v0 ⊓
      ball (u u u 0) (binF (u u u u 1) v0 v1 v0 ⊓ (mem v0 v3).not).not))) ![W,m] P).exists
  have g (a) : E a G ↔ boolSubset E a W ∧ large E W m a := by
    rw [hG,hP]
    simp only [satAllIn,satSomeIn,satAnd,satBin,satNot,satMem,Option.elim,not_and,not_not]
    rfl
  have p : properPowerFilter E W G := by
    refine ⟨⟨fun a ha => ((g a).mp ha).1,(g W).mpr ⟨fun _ h => h,
      fun x hx => ⟨x,hx,re x hx,fun _ ht _ => ht⟩⟩,?_,?_⟩,?_⟩
    · intro a b ha hb ab
      refine (g b).mpr ⟨hb,?_⟩
      intro x hx
      obtain ⟨y,hy,k,l⟩ := ((g a).mp ha).2 x hx
      exact ⟨y,hy,k,fun t ht e => ab t (l t ht e)⟩
    · intro a b ha hb
      obtain ⟨c,hc⟩ := interSet H a b
      obtain ⟨sa,la⟩ := (g a).mp ha
      refine ⟨c,(g c).mpr ⟨fun t ht => sa t ((hc t).mp ht).1,?_⟩,hc⟩
      intro x hx
      obtain ⟨y,hy,k,l⟩ := la x hx
      obtain ⟨r,hr,i,j⟩ := ((g b).mp hb).2 y hy
      exact ⟨r,hr,tr r y x hr hy hx i k,fun t ht e =>
        (hc t).mpr ⟨l t ht (tr t r y ht hr hy e i),j t ht e⟩⟩
    · intro a ha
      obtain ⟨x,hx⟩ := ne
      obtain ⟨y,hy,_,l⟩ := ((g a).mp ha).2 x hx
      exact ⟨y,l y hy (re y hy)⟩
  obtain ⟨U,hU,inc⟩ := ext W G p
  exact ⟨U,hU,fun a sa la => inc a ((g a).mpr ⟨sa,la⟩)⟩

private theorem cone (H : modelsZF E) (W m x : M) :
    ∃ a, ∀ t, E t a ↔ E t W ∧ boolLE E m t x := by
  have q := (FND02.exactSubset E H (n := 2)
    (binF (u 0) v0 (u 1) v0) ![m,x] W).exists
  simp only [satBin,Option.elim] at q
  exact q

private theorem limitSet (H : modelsZF E) (W B m U : M) :
    ∃ V, ∀ x, E x V ↔ E x B ∧ ∃ a, E a U ∧ ∀ t, E t a ↔ E t W ∧ boolLE E m t x := by
  have q := (FND02.exactSubset E H (n := 3)
    (bex (u 0) (exactSet (mem v0 (u u u 1) ⊓ binF (u u u 2) v0 v2 v0) v0))
    ![U,W,m] B).exists
  simp only [satSomeIn,satExact,satAnd,satMem,satBin,Option.elim] at q
  exact q

private theorem compatibleSet (H : modelsZF E) (B n F : M) :
    ∃ W, ∀ t, E t W ↔ E t B ∧ ¬ ∃ y, E y F ∧ graphValue E n t y := by
  have q := (FND02.exactSubset E H (n := 2)
    (bex (u 0) (eval (u u 1) v1 v0)).not ![F,n] B).exists
  simp only [satNot,satSomeIn,satEval,Option.elim] at q
  exact q

private theorem unionWithin (H : modelsZF E) (W a b : M) :
    ∃ d, ∀ t, E t d ↔ E t W ∧ (E t a ∨ E t b) := by
  have q := (FND02.exactSubset E H (n := 2)
    (mem v0 (u 0) ⊔ mem v0 (u 1)) ![a,b] W).exists
  simp only [satOr,satMem,Option.elim] at q
  exact q

set_option maxHeartbeats 1000000 in
theorem _root_.JointFoundations.FND02.powersetExtension :
    Specs.JointFoundations.FND02.powersetExtension_type.{w} := by
  intro M _ E H ext B z o m j n A F p
  let X := {x : M // E x B}
  obtain ⟨L,hz,ho,le,mi,_,co⟩ := realizeAlgebra H A
  -- Conditions are elements whose complements are outside F.
  -- Splitting a condition along x leaves at least one compatible piece.
  -- Thus the union of the cones of x and its complement is large.
  obtain ⟨W,hW⟩ := compatibleSet H B n F
  have sub : boolSubset E W B := fun t ht => ((hW t).mp ht).1
  have pos (x : X) : E x.val W ↔ ¬ E xᶜ.val F := by
    rw [hW,and_iff_right x.property]
    simp only [co x,exists_eq_right]
  have top : E (⊤ : X).val W := (pos _).mpr (by simp [hz,p.2])
  obtain ⟨U,hU,dense⟩ := denseUltra H ext W m ⟨_,top⟩
    (fun x hx => (le ⟨x,sub x hx⟩ _).mpr le_rfl)
    (fun x y t hx hy ht e f => (le ⟨x,sub x hx⟩ ⟨t,sub t ht⟩).mpr
      (((le _ ⟨y,sub y hy⟩).mp e).trans ((le _ _).mp f)))
  obtain ⟨V,hV⟩ := limitSet H W B m U
  have vb : boolSubset E V B := fun t ht => ((hV t).mp ht).1
  have memV (x : X) : E x.val V ↔ ∃ a, E a U ∧
      ∀ t : X, E t.val a → t ≤ x := by
    rw [hV,and_iff_right x.property]
    constructor
    · rintro ⟨a,ha,g⟩
      exact ⟨a,ha,fun t ht => (le t x).mp ((g _).mp ht).2⟩
    · rintro ⟨a,ha,g⟩
      obtain ⟨b,hb⟩ := cone H W m x.val
      refine ⟨b,hU.1.1.2.2.1 a b ha (fun t ht => ((hb t).mp ht).1) ?_,hb⟩
      intro t ht
      have hw := hU.1.1.1 a ha t ht
      let r : X := ⟨t,sub t hw⟩
      exact (hb t).mpr ⟨hw,(le r x).mpr (g r ht)⟩
  have dichotomy (x : X) : E x.val V ∨ E xᶜ.val V := by
    obtain ⟨a,ha⟩ := cone H W m x.val
    obtain ⟨b,hb⟩ := cone H W m xᶜ.val
    obtain ⟨d,hd⟩ := unionWithin H W a b
    have dl : large E W m d := by
      intro r hr
      let y : X := ⟨r,sub r hr⟩
      have split : E (y ⊓ x).val W ∨ E (y ⊓ xᶜ).val W := by
        by_contra! h
        have f := Classical.byContradiction (mt (pos _).mpr h.1)
        have g := Classical.byContradiction (mt (pos _).mpr h.2)
        have k := p.1.2.2.2 _ _ _ f g ((mi _ _ _).mpr rfl)
        apply (pos y).mp hr
        rwa [← compl_sup, ← inf_sup_left, sup_compl_eq_top, inf_top_eq] at k
      rcases split with e|e
      · refine ⟨_,e,(le _ y).mpr inf_le_left,?_⟩
        intro t ht et
        let v : X := ⟨t,sub t ht⟩
        exact (hd t).mpr ⟨ht,.inl ((ha t).mpr ⟨ht,(le v x).mpr
          (((le v (y ⊓ x)).mp et).trans inf_le_right)⟩)⟩
      · refine ⟨_,e,(le _ y).mpr inf_le_left,?_⟩
        intro t ht et
        let v : X := ⟨t,sub t ht⟩
        exact (hd t).mpr ⟨ht,.inr ((hb t).mpr ⟨ht,(le v xᶜ).mpr
          (((le v (y ⊓ xᶜ)).mp et).trans inf_le_right)⟩)⟩
    have du := dense d (fun t ht => ((hd t).mp ht).1) dl
    rcases splitPower H hU (a := a) (b := b) (fun t ht => ((ha t).mp ht).1)
      (fun t ht => ((hb t).mp ht).1) ⟨d,du,fun t ht => ((hd t).mp ht).2⟩ with e|e
    · exact .inl ((hV _).mpr ⟨x.property,a,e,ha⟩)
    · exact .inr ((hV _).mpr ⟨xᶜ.property,b,e,hb⟩)
  have incompatible (x : X) (hx : E x.val F) (hc : E xᶜ.val V) : False := by
    obtain ⟨a,ha,k⟩ := (memV xᶜ).mp hc
    obtain ⟨t,ht⟩ := hU.1.2 a ha
    have hw := hU.1.1.1 a ha t ht
    let y : X := ⟨t,sub t hw⟩
    have e : x ≤ yᶜ := by simpa using compl_le_compl (k y ht)
    exact (pos y).mp hw (p.1.2.2.1 _ _ hx yᶜ.property ((le x yᶜ).mpr e))
  have inc : boolSubset E F V := by
    intro t ht
    let x : X := ⟨t,p.1.1 t ht⟩
    exact (dichotomy x).resolve_right (incompatible x ht)
  have pv : properBoolFilter E B z o m V := by
    refine ⟨⟨vb,inc _ p.1.2.1,?_,?_⟩,?_⟩
    · intro r t hr ht e
      let x : X := ⟨r,vb r hr⟩
      let y : X := ⟨t,ht⟩
      obtain ⟨a,ha,k⟩ := (memV x).mp hr
      exact (memV y).mpr ⟨a,ha,fun v hv => (k v hv).trans ((le x y).mp e)⟩
    · intro r t d hr ht e
      let x : X := ⟨r,vb r hr⟩
      let y : X := ⟨t,vb t ht⟩
      obtain rfl := (mi x y d).mp e
      obtain ⟨a,ha,k⟩ := (memV x).mp hr
      obtain ⟨b,hb,l⟩ := (memV y).mp ht
      obtain ⟨c,hc,g⟩ := hU.1.1.2.2.2 a b ha hb
      exact (memV _).mpr ⟨c,hc,fun v hv =>
        le_inf (k v ((g _).mp hv).1) (l v ((g _).mp hv).2)⟩
    · simpa [hz] using incompatible ⊤ (ho.symm ▸ p.1.2.1)
  refine ⟨V, (FND07.ultrafilterTests E H B z o m j n A V pv).2.1.mpr ?_,inc⟩
  intro r t hr ht
  let x : X := ⟨r,hr⟩
  obtain rfl := (co x t).mp ht
  exact ⟨fun hc hx => pv.2 (pv.1.2.2.2 _ _ _ hx hc ((mi x xᶜ z).mpr (by simp [hz]))),
    fun hx => (dichotomy x).resolve_left hx⟩

theorem _root_.JointFoundations.FND02.powersetValuation :
    Specs.JointFoundations.FND02.powersetValuation_type.{w} := by
  intro M _ E H ext B z o m j n A F p
  obtain ⟨U,hU,inc⟩ := FND02.powersetExtension E H ext B z o m j n A F p
  obtain ⟨T,l,h,i,s,c,D⟩ := FND07.existsTwoBoolean E H
  obtain ⟨f,g,k⟩ := ((FND07.ultrafilterTests E H B z o m j n A U hU.1).2.2 T l h i s c D).mp hU
  exact ⟨T,l,h,i,s,c,f,U,D,g,hU,inc,k⟩

end JointFoundations.BooleanProof
