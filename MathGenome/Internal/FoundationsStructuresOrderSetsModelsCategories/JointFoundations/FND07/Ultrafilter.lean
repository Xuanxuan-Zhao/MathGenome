import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Ultrafilter
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01
import Batteries.Tactic.OpenPrivate

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace JointFoundations.BooleanProof
open private satAnd satEx satMem satBin binF satEval satPair makeGraph transfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01
open private FND02.extSet FND02.graphExt FND02.two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {B z o m j n F T l h i s c f : M}
local notation "El" => {x : M // E x B}
local notation "v0" => none
local notation "v1" => some none
local notation "up2" x:max => some (some x)
open FirstOrder.Language
variable {α : Type}
private theorem satEq (v : α → M) (a b : α) :
    satisfies E (FND02.Core.eq a b) v ↔ v a = v b := Iff.rfl

private theorem satNot (v : α → M) (p : FND02.Form α) :
    satisfies E p.not v ↔ ¬ satisfies E p v := by
  let := interpret E
  exact Formula.realize_not

private theorem satOr (v : α → M) (p q : FND02.Form α) :
    satisfies E (p ⊔ q) v ↔ satisfies E p v ∨ satisfies E q v := by
  let := interpret E
  exact Formula.realize_sup

private def condF (p : FND02.Form α) (x l h : α) :=
  (p ⊓ FND02.Core.eq x h) ⊔ (p.not ⊓ FND02.Core.eq x l)

private theorem satCond (v : α → M) (p : FND02.Form α) (x l h : α) :
    satisfies E (condF p x l h) v ↔
    (satisfies E p v ∧ v x = v h) ∨ (¬ satisfies E p v ∧ v x = v l) := by
  simp only [condF,satOr,satNot,satAnd,satEq]

private theorem conditionalGraph (H : modelsZF E) (D l h : M) (P : M → Prop)
    {k : ℕ} (p : FND02.Form (Option (Option (Fin k)))) (v : Fin k → M)
    (hp : ∀ x y, instanceRel E p v x y ↔ (P x ∧ y = h) ∨ (¬ P x ∧ y = l)) :
    ∃ g, graphOn E g D ∧ ∀ x y, graphValue E g x y ↔
      E x D ∧ ((P x ∧ y = h) ∨ (¬ P x ∧ y = l)) := by
  apply makeGraph H p v D _ hp
  intro x _
  by_cases hx : P x
  · simp [hx]
  · simp [hx]


private theorem binaryTable (H : modelsZF E) (T d e : M) (hd : E d T) (he : E e T) :
    ∃ g, boolBinaryOp E T g ∧ ∀ x y t, E x T → E y T →
      (boolBinaryValue E g x y t ↔
        ((x = d ∧ y = d) ∧ t = d) ∨ (¬ (x = d ∧ y = d) ∧ t = e)) := by
  obtain ⟨D,hD⟩ := (FND02.existsProduct E H T T).exists
  obtain ⟨g,hg,gv⟩ := conditionalGraph H D e d (kuratowski E d d) (k := 2)
    (condF (pair (up2 0) (up2 0) v1) v0 (up2 1) (up2 0)) ![d,e]
    (by intros; simp only [instanceRel,satCond,satPair,Option.elim]; rfl)
  refine ⟨g,⟨D,hD,hg,?_⟩,?_⟩
  · intro a t _ ht
    rcases ((gv _ _).mp ht).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hd
    · exact he
  intro x y t hx hy
  obtain ⟨a,ha,ua⟩ := FND02.pairExists E H x y
  have eqv : kuratowski E d d a ↔ x = d ∧ y = d :=
    ⟨fun u => (FND02.pairEquality E H _ _ _ _ _ _ ha u).mp rfl,
     by rintro ⟨rfl,rfl⟩; exact ha⟩
  have memD := (hD a).mpr ⟨x,hx,y,hy,ha⟩
  rw [← eqv, ← (gv a t).trans (and_iff_right memD)]
  exact ⟨by rintro ⟨b,hb,hv⟩; rwa [ua b hb] at hv, fun hv => ⟨a,ha,hv⟩⟩


theorem _root_.JointFoundations.FND07.existsTwoBoolean :
    Specs.JointFoundations.FND07.existsTwoBoolean_type.{w} := by
  intro M _ E H
  obtain ⟨l,hl⟩ := (FND02.emptySetSemantics E).mp
    (H _ ((FND02.memZF _).mpr (.inr (.inl rfl))))
  obtain ⟨h,hh⟩ := FND02.two H l l
  have ne : l ≠ h := fun e => hl l (e.symm ▸ (hh l).mpr (.inl rfl))
  obtain ⟨T,ht⟩ := FND02.two H l h
  have a := (ht l).mpr (.inl rfl)
  have b := (ht h).mpr (.inr rfl)
  obtain ⟨i,hi,mi⟩ := binaryTable H T h l b a
  obtain ⟨s,hs,su⟩ := binaryTable H T l h a b
  obtain ⟨c,hc,co⟩ := conditionalGraph H T l h (fun x => x = l) (k := 2)
    (condF (FND02.Core.eq v1 (up2 0)) v0 (up2 0) (up2 1)) ![l,h]
    (by intros; simp only [instanceRel,satCond,satEq,Option.elim]; rfl)
  let P : Bool → M := fun x => if x then h else l
  have memP (x : Bool) : E (P x) T := by cases x; exact a; exact b
  have inj : Function.Injective P := by
    intro x y; cases x <;> cases y <;> simp [P,ne,Ne.symm ne]
  refine ⟨T,l,h,i,s,c,⟨ne,ht⟩,transfer P ?_ hi hs hc ?_ ?_ ?_ ?_ ?_⟩
  · intro t
    rw [ht]
    exact ⟨by rintro (rfl|rfl); exact ⟨false,rfl⟩; exact ⟨true,rfl⟩,
      by rintro ⟨x,rfl⟩; cases x; exact .inl rfl; exact .inr rfl⟩
  · intro x y t
    rw [mi _ _ _ (memP x) (memP y)]
    cases x <;> cases y <;> simp [P,ne]
  · intro x y t
    rw [su _ _ _ (memP x) (memP y)]
    cases x <;> cases y <;> simp [P,Ne.symm ne]
  · intro x t
    rw [co, and_iff_right (memP x)]
    cases x <;> simp [P,Ne.symm ne]
  · intro x y u v e d; rw [inj e,inj d]
  · intro x y u v e d; rw [inj e,inj d]


private theorem adjoinSet (H : modelsZF E) (B F m a : M) :
    ∃ G, ∀ b, E b G ↔ E b B ∧ ∃ x t, E x F ∧ boolBinaryValue E m x a t ∧ boolLE E m t b := by
  have q := (FND02.exactSubset E H (n := 3)
    (exist (exist (mem v1 (some (up2 0)) ⊓
      (binF (some (up2 1)) v1 (some (up2 2)) v0 ⊓
       binF (some (up2 1)) v0 (up2 none) v0)))) ![F,m,a] B).exists
  simp only [satEx,satAnd,satMem,satBin,Option.elim] at q
  exact q

private def decides (E : M → M → Prop) (B n F : M) :=
  ∀ x y, E x B → graphValue E n x y → (E y F ↔ ¬ E x F)

private theorem tests (H : modelsZF E) (A : isBooleanAlgebra E B z o m j n)
    (p : properBoolFilter E B z o m F) :
    (boolUltrafilter E B z o m F ↔ primeBoolFilter E B z o m j F) ∧
    (boolUltrafilter E B z o m F ↔ decides E B n F) := by
  obtain ⟨L,hz,ho,le,mi,su,co⟩ := realizeAlgebra H A
  have up (x y : El) (hx : E x.val F) (e : x ≤ y) : E y.val F :=
    p.1.2.2.1 _ _ hx y.property ((le x y).mpr e)
  have meet (x y : El) (hx : E x.val F) (hy : E y.val F) : E (x ⊓ y).val F :=
    p.1.2.2.2 _ _ _ hx hy ((mi x y _).mpr rfl)
  have top : E (⊤ : El).val F := ho.symm ▸ p.1.2.1
  have bot : ¬ E (⊥ : El).val F := hz.symm ▸ p.2
  have excl (x : El) (hc : E xᶜ.val F) (hx : E x.val F) : False :=
    bot (by simpa using meet x xᶜ hx hc)
  have maxD : boolUltrafilter E B z o m F → decides E B n F := by
    intro u a b ha hb
    let x : El := ⟨a,ha⟩
    obtain rfl := (co x b).mp hb
    refine ⟨excl x,?_⟩
    intro hx
    obtain ⟨G,hG⟩ := adjoinSet H B F m a
    have sub : boolSubset E G B := fun t ht => ((hG t).mp ht).1
    have gen (y : El) : E y.val G ↔ ∃ r : El, E r.val F ∧ r ⊓ x ≤ y := by
      rw [hG, and_iff_right y.property]
      constructor
      · rintro ⟨r,t,hr,ht,h⟩
        let v : El := ⟨r,p.1.1 r hr⟩
        rw [(mi v x t).mp ht] at h
        exact ⟨v,hr,(le _ _).mp h⟩
      · rintro ⟨r,hr,h⟩
        exact ⟨_,_,hr,(mi r x _).mpr rfl,(le _ _).mpr h⟩
    have inc : boolSubset E F G := fun t ht =>
      (gen ⟨t,p.1.1 t ht⟩).mpr ⟨_,ht,inf_le_left⟩
    have filt : boolFilter E B o m G := by
      refine ⟨sub,inc _ p.1.2.1,?_,?_⟩
      · intro r t hr ht h
        obtain ⟨v,hv,hv'⟩ := (gen ⟨r,sub r hr⟩).mp hr
        exact (gen ⟨t,ht⟩).mpr ⟨v,hv,hv'.trans ((le _ _).mp h)⟩
      · intro r t d hr ht hd
        let y : El := ⟨r,sub r hr⟩
        let w : El := ⟨t,sub t ht⟩
        obtain rfl := (mi y w d).mp hd
        obtain ⟨v,hv,hv'⟩ := (gen y).mp hr
        obtain ⟨k,hk,hk'⟩ := (gen w).mp ht
        exact (gen _).mpr ⟨v ⊓ k,meet v k hv hk,le_inf
          ((inf_le_inf_right x inf_le_left).trans hv')
          ((inf_le_inf_right x inf_le_right).trans hk')⟩
    have bad : E z G := by
      by_contra hn
      have hg := (gen x).mpr ⟨⊤,top,inf_le_right⟩
      rw [u.2 G ⟨filt,hn⟩ inc] at hg
      exact hx hg
    obtain ⟨v,hv,hv'⟩ := (gen ⊥).mp (hz.symm ▸ bad)
    exact up v xᶜ hv (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (le_bot_iff.mp hv')))
  have dMax : decides E B n F → boolUltrafilter E B z o m F := by
    intro d
    refine ⟨p, fun G g inc => FND02.extSet H fun t => ⟨?_,inc t⟩⟩
    intro ht
    by_contra h
    let x : El := ⟨t,g.1.1 t ht⟩
    have hc := (d _ _ x.property ((co x _).mpr rfl)).mpr h
    exact g.2 (g.1.2.2.2 _ _ _ ht (inc _ hc) ((mi x xᶜ z).mpr (by simp [hz])))
  refine ⟨⟨?_,?_⟩,maxD,dMax⟩
  · intro u
    refine ⟨p,?_⟩
    intro a b t ha hb ht h
    let x : El := ⟨a,ha⟩
    let y : El := ⟨b,hb⟩
    obtain rfl := (su x y t).mp ht
    by_contra! hne
    have hc := meet xᶜ yᶜ ((maxD u _ _ ha ((co x _).mpr rfl)).mpr hne.1)
      ((maxD u _ _ hb ((co y _).mpr rfl)).mpr hne.2)
    exact excl (x ⊔ y) (by rwa [compl_sup]) h
  · intro q
    apply dMax
    intro a b ha hb
    let x : El := ⟨a,ha⟩
    obtain rfl := (co x b).mp hb
    exact ⟨excl x,fun h => (q.2 _ _ _ ha xᶜ.property
      ((su x xᶜ _).mpr rfl) (by simpa using top)).resolve_left h⟩

private theorem tables (H : modelsZF E) (D : twoBoolean E T l h i s c) :
    (∀ x y t, E x T → E y T → E t T →
      (boolBinaryValue E i x y t ↔ (t = h ↔ x = h ∧ y = h))) ∧
    (∀ x y t, E x T → E y T → E t T →
      (boolBinaryValue E s x y t ↔ (t = h ↔ x = h ∨ y = h))) ∧
    (∀ x y, E x T → E y T → (graphValue E c x y ↔ (y = h ↔ x ≠ h))) := by
  obtain ⟨L,hl,hh,_,mi,su,co⟩ := realizeAlgebra H D.2
  let X := {x : M // E x T}
  have dich (x : X) : x = ⊥ ∨ x = ⊤ := by
    rcases (D.1.2 _).mp x.property with e|e
    · exact .inl (Subtype.ext (e.trans hl.symm))
    · exact .inr (Subtype.ext (e.trans hh.symm))
  have test (x y : X) : x.val = y.val ↔ (x.val = h ↔ y.val = h) := by
    rcases dich x with rfl|rfl <;> rcases dich y with rfl|rfl <;>
      simp [hl,hh,D.1.1,Ne.symm D.1.1]
  refine ⟨?_,?_,?_⟩
  · intro x y t hx hy ht
    let a : X := ⟨x,hx⟩
    let b : X := ⟨y,hy⟩
    rw [mi a b,test ⟨t,ht⟩ (a ⊓ b)]
    change (_ ↔ _) ↔ (_ ↔ a.val = h ∧ b.val = h)
    rcases dich a with e|e <;> rcases dich b with d|d <;> simp [e,d,hl,hh,D.1.1]
  · intro x y t hx hy ht
    let a : X := ⟨x,hx⟩
    let b : X := ⟨y,hy⟩
    rw [su a b,test ⟨t,ht⟩ (a ⊔ b)]
    change (_ ↔ _) ↔ (_ ↔ a.val = h ∨ b.val = h)
    rcases dich a with e|e <;> rcases dich b with d|d <;> simp [e,d,hl,hh,D.1.1]
  · intro x y hx hy
    let a : X := ⟨x,hx⟩
    rw [co a,test ⟨y,hy⟩ aᶜ]
    change (_ ↔ _) ↔ (_ ↔ a.val ≠ h)
    rcases dich a with e|e
    · rw [e,compl_bot,hl,hh]; simp [D.1.1]
    · rw [e,compl_top,hl,hh]; simp [D.1.1]

private def fiber (E : M → M → Prop) (F f h : M) :=
  ∀ x, E x F ↔ graphValue E f x h

omit [Nonempty M] in
private theorem fiberValue (g : graphOn E f B) (r : fiber E F f h)
    {x y : M} (v : graphValue E f x y) : y = h ↔ E x F :=
  ⟨fun e => (r x).mpr (e ▸ v),fun hx =>
    (g.1.2 x ((g.1.1 x).mpr ⟨y,v⟩)).unique v ((r x).mp hx)⟩

omit [Nonempty M] in
private theorem truth (D : twoBoolean E T l h i s c) (g : graphOn E f B)
    (rng : ∀ x y, E x B → graphValue E f x y → E y T) (r : fiber E F f h) :
    membershipTruthMap E B F l h f := by
  refine ⟨fun x hx => (g.1.1 x).mpr ⟨_,(r x).mp hx⟩,D.1.1,g,?_⟩
  intro x hx
  refine ⟨(r x).mp,?_⟩
  intro hn
  obtain ⟨y,hy⟩ := (g.1.2 x hx).exists
  have e := ((D.1.2 y).mp (rng x y hx hy)).resolve_right
    (fun e => hn ((fiberValue g r hy).mp e))
  exact e ▸ hy

private theorem truthExists (H : modelsZF E) (B F l h : M)
    (sub : boolSubset E F B) (ne : l ≠ h) :
    ∃ f, graphOn E f B ∧ (∀ x y, graphValue E f x y → y = l ∨ y = h) ∧ fiber E F f h := by
  obtain ⟨g,hg,gv⟩ := conditionalGraph H B l h (fun x => E x F) (k := 3)
    (condF (mem v1 (up2 0)) v0 (up2 1) (up2 2)) ![F,l,h]
    (by intros; simp only [instanceRel,satCond,satMem,Option.elim]; rfl)
  refine ⟨g,hg,?_,?_⟩
  · intro x y v
    exact (((gv _ _).mp v).2.imp And.right And.right).symm
  · intro x
    rw [gv]
    simp [Ne.symm ne,and_iff_right_of_imp (sub x)]

private theorem fiberExists (H : modelsZF E) (g : graphOn E f B) (h : M) :
    ∃ F, fiber E F f h := by
  obtain ⟨F,q⟩ := (FND02.exactSubset E H (n := 2)
    (eval (some 0) none (some 1)) ![f,h] B).exists
  simp only [satEval, Option.elim] at q
  exact ⟨F, fun x => (q x).trans (and_iff_right_of_imp fun v => (g.1.1 x).mpr ⟨h,v⟩)⟩

private theorem mapOfUltra (H : modelsZF E) (A : isBooleanAlgebra E B z o m j n)
    (D : twoBoolean E T l h i s c) (u : boolUltrafilter E B z o m F)
    (r : fiber E F f h) (t : membershipTruthMap E B F l h f)
    (rng : ∀ x y, E x B → graphValue E f x y → E y T) :
    booleanMap E B z o m j n T l h i s c f := by
  obtain ⟨L,hz,ho,le,mi,su,co⟩ := realizeAlgebra H A
  obtain ⟨ti,ts,tc⟩ := tables H D
  have val := @fiberValue M E B F h f t.2.2.1 r
  have up := u.1.1.2.2.1
  have d := tests H A u.1
  refine ⟨⟨t.2.2.1,rng,(t.2.2.2 _ A.1.1.1).2 u.1.2,(r _).mp u.1.1.2.1,?_,?_⟩,?_⟩
  · intro a b w x y v ha hb hw hx hy hv
    let p : El := ⟨a,ha⟩
    let q : El := ⟨b,hb⟩
    obtain rfl := (mi p q w).mp hw
    rw [ti _ _ _ (rng _ _ ha hx) (rng _ _ hb hy) (rng _ _ (p ⊓ q).property hv),
      val hv,val hx,val hy]
    exact ⟨fun e => ⟨up _ _ e ha ((le _ p).mpr inf_le_left),
      up _ _ e hb ((le _ q).mpr inf_le_right)⟩,
      fun e => u.1.1.2.2.2 _ _ _ e.1 e.2 hw⟩
  · intro a b w x y v ha hb hw hx hy hv
    let p : El := ⟨a,ha⟩
    let q : El := ⟨b,hb⟩
    obtain rfl := (su p q w).mp hw
    rw [ts _ _ _ (rng _ _ ha hx) (rng _ _ hb hy) (rng _ _ (p ⊔ q).property hv),
      val hv,val hx,val hy]
    exact ⟨(d.1.mp u).2 _ _ _ ha hb hw, Or.rec
      (fun e => up _ _ e (p ⊔ q).property ((le p _).mpr le_sup_left))
      (fun e => up _ _ e (p ⊔ q).property ((le q _).mpr le_sup_right))⟩
  · intro a b x y ha hb hx hy
    rw [tc _ _ (rng _ _ ha hx) (rng _ _ (A.2.2 a b ha hb).1 hy),val hy,Ne,val hx]
    exact d.2.mp u a b ha hb

private theorem ultraOfMap (H : modelsZF E) (A : isBooleanAlgebra E B z o m j n)
    (D : twoBoolean E T l h i s c) (g : booleanMap E B z o m j n T l h i s c f)
    (r : fiber E F f h) : boolUltrafilter E B z o m F := by
  obtain ⟨L,hz,ho,le,mi,su,co⟩ := realizeAlgebra H A
  obtain ⟨⟨on,rng,gl,gh,gi,gs⟩,gc⟩ := g
  have sub := (truth D on rng r).1
  have law (a b w : M) (ha : E a B) (hb : E b B) (hw : boolBinaryValue E m a b w) :
      E w F ↔ E a F ∧ E b F := by
    have hB : E w B := by
      rw [(mi ⟨a,ha⟩ ⟨b,hb⟩ w).mp hw]
      exact ((⟨a,ha⟩ : El) ⊓ ⟨b,hb⟩).property
    obtain ⟨x,hx⟩ := (on.1.2 a ha).exists
    obtain ⟨y,hy⟩ := (on.1.2 b hb).exists
    obtain ⟨v,hv⟩ := (on.1.2 w hB).exists
    rw [← fiberValue on r hv,← fiberValue on r hx,← fiberValue on r hy]
    exact ((tables H D).1 _ _ _ (rng _ _ ha hx) (rng _ _ hb hy) (rng _ _ hB hv)).mp
      (gi _ _ _ _ _ _ ha hb hw hx hy hv)
  have p : properBoolFilter E B z o m F :=
    ⟨⟨sub,(r _).mpr gh,fun a b ha hb e => ((law a b a (sub a ha) hb e).mp ha).2,
       fun a b w ha hb e => (law a b w (sub a ha) (sub b hb) e).mpr ⟨ha,hb⟩⟩,
     fun e => D.1.1 ((fiberValue on r gl).mpr e)⟩
  apply (tests H A p).2.mpr
  intro a b ha hb
  have hB := (A.2.2 a b ha hb).1
  obtain ⟨x,hx⟩ := (on.1.2 a ha).exists
  obtain ⟨y,hy⟩ := (on.1.2 b hB).exists
  rw [← fiberValue on r hy,← fiberValue on r hx]
  exact ((tables H D).2.2 _ _ (rng _ _ ha hx) (rng _ _ hB hy)).mp (gc _ _ _ _ ha hb hx hy)

omit [Nonempty M] in
private theorem truthSub {g : M} (p : membershipTruthMap E B F l h f)
    (q : membershipTruthMap E B F l h g) (x y : M) (v : graphValue E f x y) :
    graphValue E g x y := by
  have hx := (p.2.2.1.1.1 x).mpr ⟨y,v⟩
  have uniq {w : M} (hw : graphValue E f x w) := (p.2.2.1.1.2 x hx).unique v hw
  by_cases e : E x F
  · rw [uniq ((p.2.2.2 x hx).1 e)]
    exact (q.2.2.2 x hx).1 e
  · rw [uniq ((p.2.2.2 x hx).2 e)]
    exact (q.2.2.2 x hx).2 e

theorem _root_.JointFoundations.FND07.ultrafilterCorrespondence :
    Specs.JointFoundations.FND07.ultrafilterCorrespondence_type.{w} := by
  intro M _ E H B z o m j n A T l h i s c D
  constructor
  · intro F u
    obtain ⟨f,on,ran,r⟩ := truthExists H B F l h u.1.1.1 D.1.1
    have rng : ∀ x y, E x B → graphValue E f x y → E y T :=
      fun x y _ v => (D.1.2 y).mpr (ran x y v)
    have t := truth D on rng r
    refine ⟨f,⟨mapOfUltra H A D u r t rng,t,r⟩,?_⟩
    rintro g ⟨_,q,_⟩
    exact FND02.graphExt H q.2.2.1 on fun x y => ⟨truthSub q t x y,truthSub t q x y⟩
  · intro f g
    obtain ⟨F,r⟩ := fiberExists H g.1.1 h
    refine ⟨F,⟨ultraOfMap H A D g r,truth D g.1.1 g.1.2.1 r,r⟩,?_⟩
    rintro G ⟨_,_,q⟩
    exact FND02.extSet H fun x => (q x).trans (r x).symm

theorem _root_.JointFoundations.FND07.ultrafilterTests :
    Specs.JointFoundations.FND07.ultrafilterTests_type.{w} := by
  intro M _ E H B z o m j n A F p
  have d := tests H A p
  refine ⟨d.1,d.2,?_⟩
  intro T l h i s c D
  constructor
  · intro u
    obtain ⟨f,g,_,r⟩ :=
      ((FND07.ultrafilterCorrespondence E H B z o m j n A T l h i s c D).1 F u).exists
    exact ⟨f,g,r⟩
  · rintro ⟨f,g,r⟩
    exact ultraOfMap H A D g r

end JointFoundations.BooleanProof
